"""Independent binary64 checks of the RC7 finite-core field.

Use analytic torus frame derivatives for the field, finite differences of
position for reconstruction, and finite differences of the spatial field in
chart directions for divergence. The latter are converted back to Cartesian
directions with the inverse chart differential. Errors use circulation and
support-radius scaling. Central differences have second-order truncation
error; the divergence check also requires refinement at three step sizes.
Polar flux uses a separate quadrature from the profile normalization.
"""

from __future__ import annotations

from functools import lru_cache
import itertools
import json
import math

import numpy as np

from rc64_ruban_reach_numerical import acceleration, centerline, velocity


AMPLITUDES = (0.150, 0.152, 0.154, 0.156)
TUBE_RATIOS = (0.02, 0.08, 0.14)
SUPPORT_RATIOS = (0.30, 0.65, 0.92)
SCALES = (0.5, 1.0, 2.0)
GAMMAS = (-2.0, 0.0, 2.0)
WINDINGS = tuple(range(-12, 13))
GRID_PHASES = (("native", 0), ("angular", -9), ("angular", 9),
               ("arclength", -9), ("arclength", 9))
FD_STEPS = (2e-3, 1e-3, 5e-4)
TURN = 2 * math.pi
TOLERANCES = {
    "reconstruction": 8e-7,
    "divergence": 3e-5,
    "divergence_refinement_ratio": 0.35,
    "flux": 8e-9,
    "frame_covariance": 2e-12,
    "phase": 2e-10,
    "phase_rate_fd": 2e-7,
    "scale_covariance": 2e-12,
    "axis_refinement_ratio": 0.15,
    "boundary_refinement_ratio": 0.03,
    "zero_field": 0.0,
}


@lru_cache(maxsize=None)
def gauss01(n: int) -> tuple[np.ndarray, np.ndarray]:
    nodes, weights = np.polynomial.legendre.leggauss(n)
    return (nodes + 1) / 2, weights / 2


def rho(xi: np.ndarray) -> np.ndarray:
    delta = 1 - xi
    out = np.zeros_like(delta)
    pos = delta > 0
    out[pos] = np.exp(-1 / delta[pos])
    return out


@lru_cache(maxsize=1)
def profile_integral() -> float:
    x, w = gauss01(96)
    return float(w @ rho(x))


def speed(b: float, t: np.ndarray) -> np.ndarray:
    return np.sqrt(4 * (1 + b * np.cos(3 * t))**2 + 9 * b**2)


@lru_cache(maxsize=None)
def period_length(b: float) -> float:
    x, w = gauss01(96)
    return TURN * float(w @ speed(b, TURN * x))


def phase(mode: str, m: int, b: float, t: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    if mode == "native":
        return np.zeros_like(t), np.zeros_like(t)
    if mode == "angular":
        return m * t, np.full_like(t, m)
    if mode != "arclength":
        raise ValueError(f"Unknown phase {mode}")
    x, w = gauss01(96)
    scale = TURN * m / period_length(b)
    return scale * t * (speed(b, t[:, None] * x) @ w), scale * speed(b, t)


def dot(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.einsum("...i,...i->...", a, b)


def frame(R0: float, b: float, t: np.ndarray) -> tuple[np.ndarray, ...]:
    C = centerline(R0, b, t)
    V = velocity(R0, b, t)
    A = acceleration(R0, b, t)
    speed_val = np.linalg.norm(V, axis=1)
    T = V / speed_val[:, None]
    Tt = (A - dot(A, T)[:, None] * T) / speed_val[:, None]
    c, s = np.cos(3 * t)[:, None], np.sin(3 * t)[:, None]
    er = np.column_stack((np.cos(2 * t), np.sin(2 * t), np.zeros_like(t)))
    eθ = np.column_stack((-np.sin(2 * t), np.cos(2 * t), np.zeros_like(t)))
    ez = np.array([0, 0, 1])
    N = c * er + s * ez
    Nt = -3 * s * er + 2 * c * eθ + 3 * c * ez
    B = np.cross(T, N)
    Bt = np.cross(Tt, N) + np.cross(T, Nt)
    return C, V, T, N, B, Nt, Bt


def geometry(R0: float, b: float, p: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    t, u, v = p.T
    C, V, T, N, B, Nt, Bt = frame(R0, b, t)
    X = C + u[:, None] * N + v[:, None] * B
    D = np.stack((V + u[:, None] * Nt + v[:, None] * Bt, N, B), axis=-1)
    return X, D, T


def parameter_field(p: np.ndarray, a: float, gamma: float, rate: np.ndarray) -> np.ndarray:
    _, u, v = p.T
    G = gamma / (math.pi * a * a * profile_integral()) * rho((u*u + v*v) / (a*a))
    return G[:, None] * np.column_stack((np.ones_like(u), -rate * v, rate * u))


def spatial_field(R0: float, b: float, a: float, gamma: float, mode: str, m: int,
                  p: np.ndarray) -> np.ndarray:
    _, D, _ = geometry(R0, b, p)
    W = parameter_field(p, a, gamma, phase(mode, m, b, p[:, 0])[1])
    return np.einsum("nij,nj->ni", D, W) / np.linalg.det(D)[:, None]


def derivative_fd(f, p: np.ndarray, steps: tuple[float, ...]) -> np.ndarray:
    columns = []
    for axis, step in enumerate(steps):
        offset = np.zeros(3)
        offset[axis] = step
        columns.append((f(p + offset) - f(p - offset)) / (2 * step))
    return np.stack(columns, axis=-1)


def rotated_field(R0: float, b: float, a: float, gamma: float, mode: str, m: int,
                  p: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    t, u, v = p.T
    chi, chit = 3 * t + .25 * np.sin(t), 3 + .25 * np.cos(t)
    c, s = np.cos(chi), np.sin(chi)
    U, V = c * u + s * v, -s * u + c * v
    C, Ct, _, N, B, Nt, Bt = frame(R0, b, t)
    Nrot, Brot = c[:, None] * N + s[:, None] * B, -s[:, None] * N + c[:, None] * B
    Nrt = c[:, None] * Nt + s[:, None] * Bt + chit[:, None] * Brot
    Brt = -s[:, None] * Nt + c[:, None] * Bt - chit[:, None] * Nrot
    D = np.stack((Ct + U[:, None] * Nrt + V[:, None] * Brt, Nrot, Brot), axis=-1)
    rate = phase(mode, m, b, t)[1]
    W = parameter_field(np.column_stack((t, U, V)), a, gamma, rate - chit)
    w0 = parameter_field(p, a, gamma, rate)
    dg_w = np.column_stack((w0[:, 0], chit * V * w0[:, 0] + c * w0[:, 1] + s * w0[:, 2],
                            -chit * U * w0[:, 0] - s * w0[:, 1] + c * w0[:, 2]))
    X = C + U[:, None] * Nrot + V[:, None] * Brot
    return X, W - dg_w, np.einsum("nij,nj->ni", D, W) / np.linalg.det(D)[:, None]


def flux(R0: float, b: float, a: float, gamma: float, t: float, n: int) -> float:
    x, w = gauss01(n)
    r = a * x
    angles = np.arange(16) * TURN / 16
    u, v = r[:, None] * np.cos(angles), r[:, None] * np.sin(angles)
    p = np.column_stack((np.full(u.size, t), u.ravel(), v.ravel()))
    _, _, T = geometry(R0, b, p)
    om = spatial_field(R0, b, a, gamma, "arclength", 9, p)
    return float(w @ (a * TURN * r * dot(om, T).reshape(n, -1).mean(axis=1)))


def peak(a: np.ndarray) -> float:
    return float(np.max(np.abs(a)))


def run() -> dict:
    errors = dict.fromkeys(TOLERANCES, 0.0)

    def store(key: str, err: float) -> None:
        if not math.isfinite(err):
            raise ValueError(f"Nonfinite {key} error")
        errors[key] = max(errors[key], err)

    t = np.linspace(.11, TURN - .17, 9)
    angles = np.linspace(.2, 4.7, len(t))
    radii = np.linspace(.09, .78, len(t))
    normalized = np.column_stack((t, radii * np.cos(angles), radii * np.sin(angles)))
    phase_cases = 0
    t_grid = np.linspace(0, TURN, 129)
    for b in AMPLITUDES:
        for mode, ms in (("native", (0,)), ("angular", WINDINGS), ("arclength", WINDINGS)):
            for m in ms:
                vals, rates = phase(mode, m, b, t_grid)
                unwrap = np.unwrap(np.angle(np.exp(1j * vals)))
                store("phase", abs((unwrap[-1] - unwrap[0]) / TURN - m))
                h = 2e-5
                fd_rate = (phase(mode, m, b, t_grid + h)[0] - phase(mode, m, b, t_grid - h)[0]) / (2*h)
                store("phase_rate_fd", peak(fd_rate - rates))
                phase_cases += 1

    grid_cases = 0
    min_det_over_R0 = math.inf
    orientation = {"negative": 0, "zero": 0, "positive": 0}
    sections = (.13, 2.7, 5.8)
    for R0, b, ratio, fraction, gamma in itertools.product(
            SCALES, AMPLITUDES, TUBE_RATIOS, SUPPORT_RATIOS, GAMMAS):
        a = R0 * ratio * fraction
        gscale = max(abs(gamma), 1.) / a**2
        p = normalized * np.array([1., a, a])
        X, D, T = geometry(R0, b, p)
        min_det_over_R0 = min(min_det_over_R0, float(np.min(np.linalg.det(D))) / R0)
        invD = np.linalg.inv(D)
        Dfd = derivative_fd(lambda q: geometry(R0, b, q)[0], p, (2e-5, a * 2e-5, a * 2e-5))
        for mode, m in GRID_PHASES:
            om = spatial_field(R0, b, a, gamma, mode, m, p)
            w = parameter_field(p, a, gamma, phase(mode, m, b, p[:, 0])[1])
            recon = np.einsum("nij,nj->ni", Dfd, w) / np.linalg.det(Dfd)[:, None]
            store("reconstruction", peak(recon - om) / gscale)
            xr, werr, omr = rotated_field(R0, b, a, gamma, mode, m, p)
            for err in (peak(xr - X) / R0, peak(werr) / gscale, peak(omr - om) / gscale):
                store("frame_covariance", err)
            drift = derivative_fd(lambda q: spatial_field(R0, b, a, gamma, mode, m, q), p,
                                  (FD_STEPS[-1], a * FD_STEPS[-1], a * FD_STEPS[-1]))
            store("divergence", peak(np.trace(drift @ invD, axis1=-2, axis2=-1)) * a / gscale)
            longitudinal = dot(om, T)
            regime = "positive" if gamma > 0 else "negative" if gamma < 0 else "zero"
            if gamma == 0:
                store("zero_field", peak(om))
            elif not np.all(np.sign(longitudinal) == np.sign(gamma)):
                raise ValueError("Circulation sign differs from the longitudinal sign")
            orientation[regime] += 1
            grid_cases += 1
        for t_section in sections:
            store("flux", abs(flux(R0, b, a, gamma, t_section, 40) - gamma))

    a = .1 * .65
    p = normalized * np.array([1., a, a])
    _, A, _ = geometry(1., .154, p)
    inv = np.linalg.inv(A)
    field = lambda q: spatial_field(1., .154, a, 2., "arclength", 12, q)
    errors_by_resolution = []
    for step in FD_STEPS:
        dp = derivative_fd(field, p, (step, step * a, step * a))
        errors_by_resolution.append(peak(np.trace(dp @ inv, axis1=-2, axis2=-1)) * a**3 / 2)
    store("divergence_refinement_ratio", max(b / a0 for a0, b in zip(errors_by_resolution, errors_by_resolution[1:])))
    flux_errors = [abs(flux(1., .154, a, 2., 2.7, n) - 2.) for n in (8, 16, 40)]
    if not flux_errors[2] < flux_errors[1] < flux_errors[0]:
        raise ValueError("Polar flux quadrature did not refine")

    q_axis = np.column_stack((t, np.zeros_like(t), np.zeros_like(t)))
    axis_errors = []
    for h in (.01, .001):
        q = q_axis + h * a * np.column_stack((np.zeros_like(t), np.cos(angles), np.sin(angles)))
        axis_errors.append(peak(field(q) - field(q_axis)) * a**2 / 2)
    store("axis_refinement_ratio", axis_errors[-1] / axis_errors[0])
    boundary_errors = []
    for radius in (.9, .95, .975, 1., 1.01):
        q = q_axis + radius * a * np.column_stack((np.zeros_like(t), np.ones_like(t), np.zeros_like(t)))
        boundary_errors.append(peak(field(q)) * a**2 / 2)
    store("boundary_refinement_ratio", max(boundary_errors[i+1] / boundary_errors[i] for i in range(2)))
    store("zero_field", max(boundary_errors[-2:]))
    for k in SCALES:
        scaled = spatial_field(k, .154, a * k, 2., "arclength", 12, p * (1., k, k))
        store("scale_covariance", peak(k**2 * scaled - field(p)) * a**2 / 2)
    if min_det_over_R0 <= 0:
        raise ValueError("Sampled tube chart determinant is nonpositive")

    return {
        "backend": "reference CPU binary64", "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "intel_arc": "NOT_RUN", "cuda": "NOT_RUN", "cpp": "NOT_RUN",
        "regimes": {"b": AMPLITUDES, "a_over_R0": TUBE_RATIOS, "aStar_over_a": SUPPORT_RATIOS,
                    "R0": SCALES, "Gamma": GAMMAS, "windings": WINDINGS, "grid_phases": GRID_PHASES},
        "grid_cases": grid_cases, "phase_cases": phase_cases, "orientation": orientation,
        "max_errors": errors, "tolerances": TOLERANCES, "minimum_det_over_R0": min_det_over_R0,
        "refinement": {"fd_steps": FD_STEPS, "divergence": errors_by_resolution,
                       "flux_orders": [8, 16, 40], "flux": flux_errors, "axis": axis_errors,
                       "axis_steps_over_aStar": [.01, .001], "boundary": boundary_errors,
                       "boundary_radii_over_aStar": [.9, .95, .975, 1., 1.01]},
    }


def validate_report(report: dict) -> None:
    if (report["backend"] != "reference CPU binary64"
            or report["scientific_status"] != "EXPLORATORY_NOT_CERTIFIED"
            or any(report[key] != "NOT_RUN" for key in ("intel_arc", "cuda", "cpp"))):
        raise ValueError("Unexpected RC7 numerical backend or status")
    count = len(AMPLITUDES) * len(TUBE_RATIOS) * len(SUPPORT_RATIOS) * len(SCALES) * len(GRID_PHASES)
    if (report["grid_cases"] != count * len(GAMMAS)
            or report["phase_cases"] != len(AMPLITUDES) * (1 + 2 * len(WINDINGS))
            or report["orientation"] != dict.fromkeys(("negative", "zero", "positive"), count)):
        raise ValueError("Incomplete RC7 numerical coverage")
    det = report["minimum_det_over_R0"]
    if not math.isfinite(det) or det <= 0:
        raise ValueError("Invalid sampled chart determinant")
    if report["tolerances"] != TOLERANCES or set(report["max_errors"]) != set(TOLERANCES):
        raise ValueError("RC7 numerical tolerance or error keys differ")
    for key, threshold in TOLERANCES.items():
        err = report["max_errors"][key]
        if not math.isfinite(err) or not 0 <= err <= threshold:
            raise ValueError(f"RC7 {key}: observed {err}, bound {threshold}")


if __name__ == "__main__":
    result = run()
    validate_report(result)
    print(json.dumps(result, indent=2, allow_nan=False))
