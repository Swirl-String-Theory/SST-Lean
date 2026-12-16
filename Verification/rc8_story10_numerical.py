"""Independent CPU binary64 diagnostics for the RC8 finite-core field.

The spatial route integrates the physical Biot–Savart kernel. A Duffy
substitution integrates the near-diagonal boxes without clipping the kernel.
The second route integrates the Gauss kernel of two separately chosen strands.
"""
from __future__ import annotations

import itertools
import json
import math
from dataclasses import asdict, dataclass, replace
from functools import lru_cache

import numpy as np

import rc7_finite_core_vorticity_numerical as rc7

SPAN = 2 * math.pi
THIRD_TURN = SPAN / 3
COARSE = (5, 5, 4, 8)
MEDIUM = (7, 6, 5, 10)
FINE = (9, 8, 6, 12)
PAIR_ORDERS = (256, 512, 1024)


@dataclass(frozen=True)
class Field:
    R0: float
    b: float
    a: float
    mode: str
    m: int
    profile_power: int = 1
    gamma: float = 1.

    def rates(self, t):
        if self.mode == "arclength":
            return SPAN * self.m / rc7.period_length(self.b) * rc7.speed(self.b, t)
        return np.full_like(t, self.m if self.mode == "angular" else 0)

    def density(self, xi):
        return rc7.rho(xi)**self.profile_power / (
            math.pi * self.a**2 * normalization(self.profile_power)
        )

    def source(self, p):
        x, chart, _ = rc7.geometry(self.R0, self.b, p)
        t, u, v = p.T
        rate = self.rates(t)
        w = self.gamma * self.density((u*u + v*v) / self.a**2)[:, None] * np.column_stack(
            (np.ones_like(t), -rate * v, rate * u)
        )
        return x, np.einsum("nij,nj->ni", chart, w)


@lru_cache(maxsize=None)
def normalization(power):
    x, w = rc7.gauss01(96)
    return float(w @ (rc7.rho(x)**power))


@lru_cache(maxsize=None)
def cube(order):
    x, w = rc7.gauss01(order)
    q = np.stack(np.meshgrid(x, x, x, indexing="ij"), axis=-1).reshape(-1, 3)
    weights = np.prod(np.stack(np.meshgrid(w, w, w, indexing="ij"), axis=-1), axis=-1).ravel()
    return q, weights


def disk_grid(field, nt, nr, na, turn=SPAN):
    r, rw = rc7.gauss01(nr)
    r = field.a * r
    angles = (np.arange(na) + 0.5) * SPAN / na
    t, rad, theta = np.meshgrid(np.arange(nt) * turn / nt, r, angles, indexing="ij")
    p = np.column_stack((t.ravel(), (rad*np.cos(theta)).ravel(), (rad*np.sin(theta)).ravel()))
    return p, np.tile(np.repeat(field.a*rw*r, na), nt) * (turn/nt) * (SPAN/na)


def integrate_kernel(x, y, current):
    d = x - y
    radius_sq = rc7.dot(d, d)
    if np.any(radius_sq <= 0):
        raise ValueError("A quadrature node hit the Biot–Savart singularity")
    return np.sum(np.cross(current, d)*radius_sq[:, None]**-1.5, axis=0)/(4*math.pi)


class VolumeVelocity:
    def __init__(self, field, order):
        self.field = field
        self.window = field.a / field.R0
        nodes, weights = cube(order)
        self.duffy_nodes = []
        for axis in range(3):
            block = np.empty_like(nodes)
            block[:, axis] = nodes[:, 0]
            block[:, (axis+1) % 3] = nodes[:, 0]*nodes[:, 1]
            block[:, (axis+2) % 3] = nodes[:, 0]*nodes[:, 2]
            self.duffy_nodes.append(block)
        self.duffy_weights = weights * nodes[:, 0]**2
        knots = np.geomspace(self.window, math.pi, math.ceil(math.log2(math.pi/self.window))+1)
        far_nodes, far_weights = [], []
        for left, right in zip(knots, knots[1:]):
            widths = np.array([right-left, 2*field.a, 2*field.a])
            block = nodes*widths + [left, -field.a, -field.a]
            far_nodes.extend((block, block * [-1, 1, 1]))
            far_weights.extend((weights*np.prod(widths),)*2)
        self.far_nodes = np.concatenate(far_nodes)
        self.far_weights = np.concatenate(far_weights)

    def at(self, p):
        a = self.field.a
        u, v = np.clip(p[1:], -a, a)
        anchor = np.array([p[0], u, v])
        x = rc7.geometry(self.field.R0, self.field.b, p[None, :])[0][0]
        nodes = [self.far_nodes + [p[0], 0, 0]]
        weights = [self.far_weights]
        for widths in itertools.product((-self.window, self.window), (-a-u, a-u), (-a-v, a-v)):
            volume = abs(math.prod(widths))
            if volume:
                nodes.extend(anchor + block*widths for block in self.duffy_nodes)
                weights.extend((self.duffy_weights*volume,)*3)
        sources = np.concatenate(nodes)
        mask = rc7.dot(sources[:, 1:], sources[:, 1:]) < a*a
        y, current = self.field.source(sources[mask])
        return integrate_kernel(x, y, current*np.concatenate(weights)[mask, None])


def spatial_helicity(field, level):
    order, nt, nr, na = level
    p, w = disk_grid(field, nt, nr, na, turn=THIRD_TURN)
    _, current = field.source(p)
    velocity = VolumeVelocity(field, order)
    u = np.array([velocity.at(point) for point in p])
    return float(3*np.dot(rc7.dot(current, u), w))


def strand(field, label, t):
    C, V, _, N, B, Nt, Bt = rc7.frame(field.R0, field.b, t)
    phase, rate = rc7.phase(field.mode, field.m, field.b, t)
    cos, sin = np.cos(phase), np.sin(phase)
    u = cos*label[0] - sin*label[1]
    v = sin*label[0] + cos*label[1]
    return (C + u[:, None]*N + v[:, None]*B,
            V + u[:, None]*Nt + v[:, None]*Bt - (rate*v)[:, None]*N + (rate*u)[:, None]*B)


def discrete_link(x, v, y, w):
    total, min_r2 = 0.0, math.inf
    for start in range(0, len(x), 96):
        d = x[start:start+96, None, :] - y[None, :, :]
        r2 = rc7.dot(d, d)
        min_r2 = min(min_r2, float(r2.min()))
        if min_r2 <= 0:
            raise ValueError("Quadrature strands collide")
        total += float(np.sum(rc7.dot(np.cross(v[start:start+96, None, :], w), d)*r2**-1.5))
    return total, math.sqrt(min_r2)


def gauss_link(field, order):
    t = np.arange(order)*SPAN/order
    a = field.a
    x, v = strand(field, a*np.array([0.24, 0.10]), t)
    y, w = strand(field, a*np.array([-0.40, 0.35]), t)
    total, sep = discrete_link(x, v, y, w)
    return total*(SPAN/order)**2/(4*math.pi), sep/a

# Distinct target/source angular grids avoid sampling the diagonal.
PROFILE_PAIR_LEVELS = ((1, 2, 2, 2, 256), (2, 3, 3, 3, 512), (2, 3, 4, 4, 1024))


def transverse_labels(field, radial_order, angular_order, angular_shift):
    xi, weights = rc7.gauss01(radial_order)
    weights = weights * rc7.rho(xi)**field.profile_power
    radii = field.a*np.sqrt(xi)
    labels = []
    for r, weight in zip(radii, weights/weights.sum()):
        for theta in SPAN*(np.arange(angular_order)+angular_shift)/angular_order:
            labels.append((r*np.array([np.cos(theta),np.sin(theta)]), float(weight/angular_order)))
    return labels


@lru_cache(maxsize=None)
def average_link(field):
    values, minimum_separations = [], []
    for nr1,nr2,na1,na2,n in PROFILE_PAIR_LEVELS:
        left = transverse_labels(field,nr1,na1,0.)
        right = transverse_labels(field,nr2,na2,0.5)
        t = np.arange(n)*SPAN/n
        first = [(strand(field,a,t),w) for a,w in left]
        second = [(strand(field,a,t),w) for a,w in right]
        results = [(discrete_link(x,v,y,w), wx*wy)
                   for ((x,v),wx),((y,w),wy) in itertools.product(first,second)]
        values.append(math.fsum(value*weight for (value,_),weight in results)*(SPAN/n)**2/(4*math.pi))
        minimum_separations.append(min(sep for (_,sep),_ in results)/field.a)
    return values, minimum_separations



def curl_divergence_and_stokes(field, order):
    v = VolumeVelocity(field, order)
    p = np.array([0.31, 0.32*field.a, -0.24*field.a])
    _, matrix, _ = rc7.geometry(field.R0, field.b, p[None, :])
    chart = matrix[0]
    h = np.diag([0.001/field.R0, 0.005, 0.005]) * field.a
    derivatives = np.stack([(v.at(p + d) - v.at(p - d))/(2*d[i]) for i,d in enumerate(h)], axis=-1)
    J = derivatives @ np.linalg.inv(chart)
    curl = np.array([J[2,1]-J[1,2], J[0,2]-J[2,0], J[1,0]-J[0,1]])
    _, current = field.source(p[None, :])
    omega = current[0]/np.linalg.det(chart)
    angles = np.arange(32)*SPAN/32
    section = np.column_stack((np.full_like(angles, 0.31), field.a*np.cos(angles), field.a*np.sin(angles)))
    _, D, _ = rc7.geometry(field.R0, field.b, section)
    dl = -section[:, 2, None]*D[:, :, 1] + section[:, 1, None]*D[:, :, 2]
    circulation = float(np.sum(rc7.dot(np.array([v.at(point) for point in section]), dl))*SPAN/32)
    return {
        "curl_error": float(np.linalg.norm(curl-omega)*field.a**2),
        "divergence_error": float(abs(np.trace(J))*field.a**2),
        "stokes_error": abs(circulation-1),
        "circulation": circulation,
    }


def far_field(field, order):
    p, w = disk_grid(field, order*4, max(4, order//2), order*2)
    y, current = field.source(p)
    current *= w[:, None]
    z, wz = rc7.gauss01(order)
    az = np.arange(2*order)*SPAN/(2*order)
    ct, theta = np.meshgrid(2*z-1, az, indexing="ij")
    st = np.sqrt(1-ct*ct)
    sphere = np.column_stack(((st*np.cos(theta)).ravel(), (st*np.sin(theta)).ravel(), ct.ravel()))
    area = np.repeat(2*wz, len(az)) * SPAN/len(az)
    radii = [4*field.R0, 8*field.R0, 16*field.R0, 32*field.R0]
    magnitudes = []
    shells = []
    for r in radii:
        speeds2 = [rc7.dot(u, u) for u in (integrate_kernel(r*d,y,current) for d in sphere)]
        magnitudes.append(math.sqrt(float(np.dot(area,speeds2))/(4*math.pi)))
    q, qw = rc7.gauss01(3)
    for lower, upper in zip(radii, radii[1:]):
        shell = 0.0
        for r, weight in zip(lower+(upper-lower)*q, (upper-lower)*qw):
            u = np.array([integrate_kernel(r*d,y,current) for d in sphere])
            shell += 0.5*r*r*weight*float(np.dot(area,rc7.dot(u,u)))
        shells.append(shell)
    return magnitudes, shells


def strand_current_error(field, nt, nr, na):
    p, w = disk_grid(field, nt, nr, na)
    x, weighted_omega = field.source(p)
    def test(x):
        return np.column_stack((np.sin(x[:, 1]), np.cos(x[:, 2]), np.sin(x[:, 0] + x[:, 2])))
    volume_value = float(np.dot(rc7.dot(test(x), weighted_omega),w))
    t = (np.arange(nt) + 0.5)*SPAN/nt
    r, wr = rc7.gauss01(nr)
    r = field.a*r
    values = []
    for radius, weight in zip(r,field.a*wr*r):
        for angular in (np.arange(na)+0.5)*SPAN/na:
            points, tangents = strand(field, radius*np.array([np.cos(angular), np.sin(angular)]),t)
            values.append(float(np.sum(rc7.dot(test(points),tangents))) * weight
                          * field.density((radius/field.a)**2))
    strand_value = field.gamma * math.fsum(values)*(SPAN/nt)*(SPAN/na)
    return volume_value,strand_value



LIMITS = {
    "spatial_scaled_error": 0.02,
    "spatial_scaled_final_step": 0.02,
    "gauss_error": 0.005,
    "curl_scaled_error": 0.01,
    "divergence_scaled_error": 0.01,
    "stokes_error": 0.005,
    "strand_current_scaled_error": 0.001,
    "minimum_far_decay_exponent": 2.8,
    "maximum_shell_ratio": 0.18,
    "far_order_scaled_change": 0.01,
}


def require(condition, label):
    if not condition:
        raise ValueError(f"RC8 Story 10: {label}")


def run():
    reference = rc7.run()
    rc7.validate_report(reference)
    pair_sweep = []
    spatial = []
    field_checks = []
    cases = (
        Field(1., .150, .08, "angular", -12),
        Field(.5, .152, .04, "arclength", 12, 2),
        Field(1., .154, .08, "native", 0),
        Field(2., .156, .18, "arclength", -6, 2),
        Field(1., .154, .08, "angular", 6),
        Field(1., .150, .08, "angular", -12, gamma=-1.),
        Field(1., .150, .08, "angular", -12, gamma=0.),
        Field(.5, .152, .04, "arclength", 12, 2, gamma=2.),
    )
    for b in rc7.AMPLITUDES:
        for mode, windings in (("native", (0,)), ("angular", rc7.WINDINGS), ("arclength", rc7.WINDINGS)):
            for m in windings:
                field = Field(1., b, .08, mode, m)
                pairs = [gauss_link(field, n) for n in PAIR_ORDERS]
                values, separations = map(list, zip(*pairs))
                errors = [abs(v-(m-6)) for v in values]
                require(errors[-1] <= LIMITS["gauss_error"] and errors[-1] < errors[0],
                        f"Gauss refinement for {field}: {values}")
                pair_sweep.append({"field": asdict(field), "linking": values, "errors": errors,
                                   "sampled_minimum_separation_over_a": separations})
    for field in cases:
        target = field.gamma**2 * (field.m - 6)
        values = [spatial_helicity(field, level) for level in (COARSE, MEDIUM, FINE)]
        errors = [abs(v-target) for v in values]
        scale = max(abs(target), field.gamma**2, 1.)
        final_step = abs(values[-1]-values[-2])
        require((errors == [0., 0., 0.]) if field.gamma == 0 else
                (errors[-1] <= LIMITS["spatial_scaled_error"]*scale and
                 final_step <= LIMITS["spatial_scaled_final_step"]*scale and errors[-1] < errors[0]),
                f"spatial helicity refinement for {field}: {values}")
        link_values, separations = average_link(replace(field, gamma=1.))
        pair_values = [field.gamma**2*v for v in link_values]
        pair_errors = [abs(v-target) for v in pair_values]
        require(pair_errors[-1] <= LIMITS["spatial_scaled_error"]*scale and
                pair_errors[-1] <= pair_errors[0] and
                abs(pair_values[-1]-values[-1]) <= LIMITS["spatial_scaled_error"]*scale,
                f"profile-averaged Gauss and spatial agreement for {field}: {pair_values} and {values}")
        spatial.append({"field": asdict(field), "target": target, "values": values, "errors": errors,
                        "profile_pair_helicity_values": pair_values, "profile_pair_errors": pair_errors,
                        "profile_pair_sampled_minimum_separation_over_a": separations,
                        "final_scaled_step": final_step/scale})
    require(spatial[0]["values"] == spatial[5]["values"], "circulation reversal preserves helicity")
    for field in (cases[0],cases[1],cases[2],cases[3],cases[4]):
        checks = [curl_divergence_and_stokes(field,n) for n in (5,8,11)]
        for key, limit in (("curl_error", "curl_scaled_error"),
                           ("divergence_error", "divergence_scaled_error"),
                           ("stokes_error", "stokes_error")):
            require(checks[-1][key] <= LIMITS[limit], f"{key} for {field}: {checks}")
        current = [strand_current_error(field, nt, nr, na) for nt,nr,na in
                   ((24,4,11),(48,6,17),(96,9,23))]
        current_errors = [abs(a-b)/max(1.,abs(a),abs(b)) for a,b in current]
        require(current_errors[-1] <= LIMITS["strand_current_scaled_error"],
                f"independent strand current for {field}: {current}")
        field_checks.append({"field": asdict(field), "curl_div_stokes": checks,
                             "volume_and_strand_pairings": current, "current_errors": current_errors})
    far = [far_field(cases[2], n) for n in (5,7)]
    speeds, shells = far[-1]
    exponents = [math.log2(x/y) for x,y in zip(speeds,speeds[1:])]
    ratios = [float(y/x) for x,y in zip(shells,shells[1:])]
    require(min(exponents) >= LIMITS["minimum_far_decay_exponent"], "far-field decay")
    require(max(ratios) <= LIMITS["maximum_shell_ratio"], "dyadic kinetic-energy tail")
    require(max(abs(x-y)/abs(y) for before, after in zip(*far)
                for x,y in zip(before, after)) <= LIMITS["far_order_scaled_change"], "far-field quadrature refinement")
    return {
        "backend": "reference CPU binary64",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "intel_arc_sycl_dd32": "NOT_RUN",
        "cuda": "NOT_RUN",
        "cpp": "NOT_RUN",
        "reference_v8": reference,
        "pair_orders": PAIR_ORDERS,
        "profile_pair_levels": PROFILE_PAIR_LEVELS,
        "spatial_levels": [COARSE,MEDIUM,FINE],
        "pair_sweep": pair_sweep,
        "spatial_helicity": spatial,
        "field_check_orders": [5,8,11],
        "field_checks": field_checks,
        "far_field": {"orders": [5,7], "radii_over_R0": [4,8,16,32], "values": far,
                      "decay_exponents": exponents, "shell_ratios": ratios},
        "near_field": "Duffy and geometric longitudinal panels; no distance clipping",
        "limits": LIMITS,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, allow_nan=False))

