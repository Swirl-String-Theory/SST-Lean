"""Reconstruct frozen ring fits on independent meridional finite-difference grids."""

import argparse
import hashlib
import json
import platform
from pathlib import Path
from time import perf_counter

import numpy as np
import scipy
from scipy.interpolate import RectBivariateSpline
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import splu
from scipy.special import exp1

from grad_shafranov_ring_benchmark import GLUE_SCALE, meridional_points, core_function, sample_grid, source


ROOT = Path(__file__).resolve().parents[1]
PREQUAL = ROOT / "Integration/FraenkelNorburyRingBenchmark_Evidence.json"
P2 = ROOT / "Integration/RC10_P2_TOPOLOGY_WITNESS.json"
CONTRACT = Path(__file__).with_name("ConstructiveEulerEquilibriumContract.md")
STEPS = (0.02, 0.01, 0.005)
BASE = (0.2, 1.8, -0.8, 0.8)
EXPANDED = (0.1, 2.1, -1.0, 1.0)
METRICS = ("helmholtz", "lamb", "pressure")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def d4(field, step, axis):
    return (np.roll(field, 2, axis) - 8 * np.roll(field, 1, axis)
            + 8 * np.roll(field, -1, axis) - np.roll(field, -2, axis)) / (12 * step)


def exp_integral(q, scale):
    result = np.zeros_like(q)
    positive = q > 0
    ratio = scale / q[positive]
    result[positive] = q[positive] * np.exp(-ratio) - scale * exp1(ratio)
    return result


class MeridionalBox:
    def __init__(self, bounds, step):
        r0, r1, z0, z1 = bounds
        self.r = np.linspace(r0, r1, round((r1 - r0) / step) + 1)
        self.z = np.linspace(z0, z1, round((z1 - z0) / step) + 1)
        self.step = step
        rr = self.r[1:-1]
        self.lower = -1 / step**2 - 1 / (2 * step * rr)
        self.upper = -1 / step**2 + 1 / (2 * step * rr)
        self.axial_off = -1 / step**2
        nr, nz = len(rr), len(self.z) - 2
        radial = diags((self.lower[1:], np.full(nr, 2 / step**2), self.upper[:-1]),
                       (-1, 0, 1), format="csc")
        axial = diags((self.axial_off, 2 / step**2, self.axial_off),
                      (-1, 0, 1), shape=(nz, nz), format="csc")
        self.solve = splu(kron(radial, eye(nz), format="csc") + kron(eye(nr), axial, format="csc")).solve

    def reconstruct(self, model):
        r, z = np.meshgrid(self.r, self.z, indexing="ij")
        edge = np.ones(r.shape, dtype=bool)
        edge[1:-1, 1:-1] = False
        q = np.zeros_like(r)
        q[edge] = model.boundary(r[edge], z[edge])
        ri, zi = r[1:-1, 1:-1], z[1:-1, 1:-1]
        if model.smooth:
            rhs = cell_average(model, ri, zi, self.step, 4)
        else:
            half_diagonal = self.step / np.sqrt(2)
            gap, slope = model.interface_gap(ri, zi, half_diagonal)
            cut = np.abs(gap) <= half_diagonal * (1 + slope)
            rhs = model.coefficient * (ri**2 + self.step**2 / 12) * (gap < 0)
            rhs[cut] = cell_average(model, ri[cut], zi[cut], self.step, 16)
        rhs[0] -= self.lower[0] * q[0, 1:-1]
        rhs[-1] -= self.upper[-1] * q[-1, 1:-1]
        rhs[:, 0] -= self.axial_off * q[1:-1, 0]
        rhs[:, -1] -= self.axial_off * q[1:-1, -1]
        q[1:-1, 1:-1] = self.solve(rhs.ravel()).reshape(rhs.shape)
        return r, z, q


def cell_average(model, r, z, step, count):
    value = np.zeros_like(r)
    offsets = step * ((np.arange(count) + 0.5) / count - 0.5)
    for dr in offsets:
        for dz in offsets:
            rr = r + dr
            value += rr * model.forcing(rr, z + dz)
    return value / count**2


def direct_stream(r, z, source_r, source_z, strengths):
    """Direct azimuth integration, only used off the support on the box boundary."""
    cosine = np.cos(2 * np.pi * np.arange(48) / 48)
    values = np.empty(len(r))
    for start in range(0, len(r), 12):
        points = slice(start, start + 12)
        rr, dz = r[points, None], z[points, None] - source_z
        distance = rr**2 + source_r**2 + dz**2
        product = 2 * rr * source_r
        mean = np.mean(cosine / np.sqrt(distance[..., None] - product[..., None] * cosine), axis=2)
        values[points] = np.sum(product * mean * strengths, axis=1) / 4
    return values


class FrozenRing:
    def __init__(self, alpha, row, smooth):
        self.alpha, self.smooth = alpha, smooth
        self.shape = np.array(row["boundary_free_cosine_coefficients_2_to_6"])
        self.speed, self.level = row["speed"], row["level"]
        self.core = np.array(row.get("core_coefficients", []))
        coefficients = np.r_[-np.sum(self.shape[1::2]), self.shape]
        scale = alpha / np.sqrt(1 + np.sum(coefficients**2) / 2)
        self.radius_floor = scale * (1 - np.sum(np.abs(coefficients)))
        self.angular_slope = scale * np.dot(np.arange(1, 7), np.abs(coefficients))
        params = np.r_[self.shape, self.speed, self.level, self.core]
        self.coefficient = source(alpha, params, sample_grid(64, 384))[3]
        t, theta, weights = sample_grid(20, 96)
        r, z, radius = meridional_points(alpha, self.shape, t, theta)
        self.boundary_source = r, z, weights * t * radius**2 * self.forcing(r, z)

    def coordinates(self, r, z):
        theta = np.arctan2(z, r - 1)
        _, _, radius = meridional_points(self.alpha, self.shape, np.ones(theta.size), theta.ravel())
        return np.hypot(r - 1, z) / radius.reshape(theta.shape), theta

    def forcing(self, r, z):
        t, theta = self.coordinates(r, z)
        inside = t < 1
        values = inside.astype(float)
        if self.smooth:
            core = core_function(t[inside], theta[inside], self.core)
            values[inside] = np.exp(-GLUE_SCALE / core)
        return self.coefficient * r * values

    def interface_coordinate(self, r, z):
        return self.coordinates(r, z)[0]

    def interface_gap(self, r, z, half_diagonal):
        distance = np.hypot(r - 1, z)
        theta = np.arctan2(z, r - 1)
        _, _, radius = meridional_points(self.alpha, self.shape, np.ones(theta.size), theta.ravel())
        # A cell near the interface stays beyond half the minimum core radius.
        slope = (2 * self.angular_slope / self.radius_floor
                 if half_diagonal < self.radius_floor / 2 else np.inf)
        return distance - radius.reshape(theta.shape), slope

    def boundary(self, r, z):
        return direct_stream(r, z, *self.boundary_source) - self.speed * r**2 / 2 - self.level

    def interface(self):
        step = 2 * np.pi / 192
        theta = step * np.arange(192)
        r, z, _ = meridional_points(self.alpha, self.shape, np.ones_like(theta), theta)
        return r, z, d4(z, step, 0), -d4(r, step, 0)


class HillSphere:
    coefficient = 7.5
    speed = 1.0
    smooth = False

    interface_coordinate = staticmethod(np.hypot)

    def forcing(self, r, z):
        return self.coefficient * r * (np.hypot(r, z) < 1)

    @staticmethod
    def interface_gap(r, z, _half_diagonal):
        return np.hypot(r, z) - 1, 0

    @staticmethod
    def boundary(r, z):
        distance = np.hypot(r, z)
        return np.where(distance <= 1, 0.75 * r**2 * (1 - distance**2),
                        0.5 * r**2 * (distance**-3 - 1))

    @staticmethod
    def interface():
        theta = np.linspace(-0.7, 0.7, 192)
        r, z = np.cos(theta), np.sin(theta)
        return r, z, r, z


def evaluate_volume(box, model, collar):
    r, z, q = box.reconstruct(model)
    step = box.step
    wr, wz = -d4(q, step, 1) / r, d4(q, step, 0) / r
    rr, rz = d4(wr, step, 0), d4(wr, step, 1)
    zr, zz = d4(wz, step, 0), d4(wz, step, 1)
    divergence, curl = rr + wr / r + zz, rz - zr
    omega = model.forcing(r, z)
    t = model.interface_coordinate(r, z)
    window = (r >= 0.42 - 1e-12) & (r <= 1.58 + 1e-12) & (np.abs(z) <= 0.58 + 1e-12)
    inside, outside = window & (t <= 1 - collar), window & (t >= 1 + collar)
    b = np.where(t < 1, -model.coefficient * (exp_integral(q, GLUE_SCALE) if model.smooth else q), 0)
    p = b - (wr**2 + wz**2) / 2
    squared = {
        "helmholtz": divergence**2 + (curl - omega)**2,
        "lamb": (-wz * omega - d4(b, step, 0))**2 + (wr * omega - d4(b, step, 1))**2,
        "pressure": (wr * rr + wz * rz + d4(p, step, 0))**2
                    + (wr * zr + wz * zz + d4(p, step, 1))**2,
    }
    weights = 2 * np.pi * r * step**2
    masks = {"interior": inside, "exterior": outside, "interface_collar": window & ~(inside | outside)}
    included = window if model.smooth else inside | outside

    def l2(squared_value, mask):
        return float(np.sqrt(np.sum(weights[mask] * squared_value[mask])))

    momentum = l2((np.hypot(wr, wz) * omega)**2, included)
    references = {"helmholtz": l2(omega**2, included), "lamb": momentum, "pressure": momentum}
    norms = {name: l2(value, included) for name, value in squared.items()}
    cr, cz, nr, nz = model.interface()
    normal = (RectBivariateSpline(box.r, box.z, wr).ev(cr, cz) * nr
              + RectBivariateSpline(box.r, box.z, wz).ev(cr, cz) * nz) / np.hypot(nr, nz)
    trace = RectBivariateSpline(box.r, box.z, q).ev(cr, cz)
    jump = model.coefficient * np.abs(exp_integral(trace, GLUE_SCALE) if model.smooth else trace)
    return {
        "spacing": step, "grid_shape": list(r.shape),
        "normalized": {name: value / references[name] for name, value in norms.items()},
        "reference_l2": references, "raw_l2": norms,
        "regions": {label: {"points": int(mask.sum()), "volume": float(weights[mask].sum()),
                            "raw_l2": {name: l2(value, mask) for name, value in squared.items()}}
                    for label, mask in masks.items()},
        "boundary_normal_max": float(np.max(np.abs(normal))),
        "boundary_normal_rms": float(np.sqrt(np.mean(normal**2))),
        "pressure_jump_over_speed_squared": float(np.max(jump) / model.speed**2),
    }


def assess(rows, extended):
    middle, fine = rows[-2:]
    limits = {"fine_residuals": max(fine["normalized"].values()) <= 0.05,
              "expanded_residuals": max(extended["normalized"].values()) <= 0.05,
              "refinement": max(abs(fine["normalized"][k] - middle["normalized"][k]) for k in METRICS) <= 0.025,
              "truncation": max(abs(fine["normalized"][k] - extended["normalized"][k]) for k in METRICS) <= 0.01,
              "normal_speed": max(fine["boundary_normal_max"], extended["boundary_normal_max"]) <= 0.005,
              "pressure_trace": max(fine["pressure_jump_over_speed_squared"],
                                    extended["pressure_jump_over_speed_squared"]) <= 0.02}
    return {"grids": rows, "expanded_box": extended, "checks": limits,
            "status": "PASS" if all(limits.values()) else "INCONCLUSIVE"}


def cartesian_control(n, abc, wrong_pressure=False):
    if abc:
        axis, step = np.linspace(0, 2 * np.pi, n, endpoint=False, retstep=True)
    else:
        axis, step = np.linspace(-1.2, 1.2, n, retstep=True)
    x, y, z = np.meshgrid(axis, axis, axis, indexing="ij")
    if abc:
        w = np.array([np.sin(z) + np.cos(y), np.sin(x) + np.cos(z), np.sin(y) + np.cos(x)])
        omega = w
        p = -np.sum(w**2, axis=0) / 2
        drift = rotation_term = 0
        region = (...,)
    else:
        q = np.maximum(1 - x**2 - y**2, 0)
        shape = np.zeros_like(q)
        inside = q > 0
        shape[inside] = np.exp(-1 / q[inside])
        axial_vorticity = 2 * shape
        axial_vorticity[inside] -= 2 * (1 - q[inside]) * shape[inside] / q[inside]**2
        w = np.array([-y * shape, x * shape, np.zeros_like(x)])
        omega = np.array([np.zeros_like(x), np.zeros_like(x), axial_vorticity])
        p = (np.exp(-2) - 2 * exp1(2) - exp_integral(q, 2)) / 2
        drift = 0.4 * np.array([-y, x, np.zeros_like(x)])
        rotation_term = 0.4 * np.array([-w[1], w[0], np.zeros_like(x)])
        fixed_window = slice(np.searchsorted(axis, -0.75), np.searchsorted(axis, 0.75, side="right"))
        region = (slice(None), fixed_window, fixed_window, fixed_window)
    if wrong_pressure:
        p = np.zeros_like(p)
    jacobian = np.stack([d4(w, step, j + 1) for j in range(3)], axis=1)
    curl = np.array([jacobian[2, 1] - jacobian[1, 2], jacobian[0, 2] - jacobian[2, 0],
                     jacobian[1, 0] - jacobian[0, 1]])
    divergence = np.einsum("ii...->...", jacobian)
    bernoulli = p + np.sum(w**2, axis=0) / 2
    lamb = np.cross(w, omega, axisa=0, axisb=0, axisc=0) - np.array([d4(bernoulli, step, i) for i in range(3)])
    pressure = np.einsum("ij...,j...->i...", jacobian, w - drift) + rotation_term + np.array(
        [d4(p, step, i) for i in range(3)])
    momentum = np.linalg.norm(np.linalg.norm(w[region], axis=0) * np.linalg.norm(omega[region], axis=0))
    return {"points_per_axis": n,
            "helmholtz": float(np.linalg.norm(np.concatenate([(curl - omega)[region], divergence[None][region]]))
                               / np.linalg.norm(omega[region])),
            "lamb": float(np.linalg.norm(lamb[region]) / momentum),
            "pressure": float(np.linalg.norm(pressure[region]) / momentum)}


def run():
    start = perf_counter()
    frozen = json.loads(PREQUAL.read_bytes())
    old_solver = Path(__file__).with_name("grad_shafranov_ring_benchmark.py").resolve()
    if frozen["source_sha256"] != sha(old_solver):
        raise ValueError("Frozen ring evidence and its fit source have different hashes")
    expected_cases = {(a, p) for a in (0.1, 0.2, 0.35) for p in ("constant", "smooth")}
    cases = frozen["cases"]
    if len(cases) != len(expected_cases) or {(c["alpha"], c["profile"]) for c in cases} != expected_cases:
        raise ValueError("The audit requires exactly the six frozen profile/radius cases")
    models = [(FrozenRing(c["alpha"], c["grids"][-1], c["profile"] == "smooth"), 0.2) for c in cases]
    models.extend([(HillSphere(), 0.08), (FrozenRing(0.1, frozen["circular_constant_patch_control"], False), 0.2)])
    rows = []
    for bounds, step in [(BASE, h) for h in STEPS] + [(EXPANDED, STEPS[-1])]:
        print(f"Volume audit: box {bounds}, spacing {step}", flush=True)
        box = MeridionalBox(bounds, step)
        rows.append([evaluate_volume(box, model, collar) for model, collar in models])
    audits = [assess(grids[:3], grids[3]) for grids in zip(*rows, strict=True)]
    positive = {}
    for key in ("abc_beltrami", "smooth_swirl_column"):
        samples = [cartesian_control(n, key == "abc_beltrami") for n in (24, 36, 54)]
        roundoff = 128 * np.finfo(float).eps
        ok = all(samples[-1][k] <= 0.005 and (
            samples[-1][k] < samples[0][k] or max(samples[0][k], samples[-1][k]) <= roundoff)
                 for k in METRICS)
        positive[key] = {"grids": samples, "status": "PASS" if ok else "INCONCLUSIVE"}
    positive["hill_sphere"] = audits[-2]
    fault = cartesian_control(54, True, wrong_pressure=True)
    p2_data = json.loads(P2.read_bytes())
    p2 = next(case for case in p2_data["results"] if case["key"] == "unknotted_ring")
    negative = {"abc_wrong_pressure": {"metrics": fault, "detected": fault["pressure"] > 0.10},
                "circular_constant_patch": {"audit": audits[-1],
                                            "detected": all(row[-1]["boundary_normal_max"] > 0.005
                                                            for row in rows[-2:])},
                "historical_p2": {"evidence": P2.name, "record": p2}}
    p2_ok = p2["verdict"] == "OBSTRUCTED" and p2["strain_enclosure"][0] > 0
    gates = {"six_prequalification_cases": all(c["screen"] == "PASS" for c in cases),
             "six_independent_volume_cases": all(a["status"] == "PASS" for a in audits[:6]),
             "positive_controls": all(a["status"] == "PASS" for a in positive.values()),
             "negative_controls": all(n["detected"] for n in (negative["abc_wrong_pressure"],
                                                              negative["circular_constant_patch"])) and p2_ok}
    print("Sensitivity: thin patch at spacing 0.0025 and 90-point smooth column", flush=True)
    thin = next(model for case, (model, _) in zip(cases, models[:6], strict=True)
                if case["alpha"] == 0.1 and case["profile"] == "constant")
    sensitivity = {"thin_constant": evaluate_volume(MeridionalBox(BASE, 0.0025), thin, 0.2),
                   "smooth_swirl_column": cartesian_control(90, False)}
    return {"ring_benchmark_gate": "PASS" if all(gates.values()) else "INCONCLUSIVE",
            "gate_checks": gates,
            "cases": [{"alpha": c["alpha"], "profile": c["profile"], "earlier_screen": c["screen"], **a}
                      for c, a in zip(cases, audits[:6], strict=True)],
            "positive_controls": positive, "negative_controls": negative,
            "sensitivity_outside_fixed_ladder": sensitivity,
            "sources_sha256": {p.relative_to(ROOT).as_posix(): sha(p)
                               for p in (PREQUAL, P2, CONTRACT, Path(__file__).resolve(), old_solver)},
            "base_box": BASE, "expanded_box": EXPANDED, "backend": "CPU FP64",
            "python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
            "duration_seconds": perf_counter() - start}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.write_text(json.dumps(run(), indent=2, allow_nan=False) + "\n", encoding="utf-8")
