"""Fit an axisymmetric translating vortex ring by meridional quadrature."""

import argparse
import hashlib
import json
import platform
from pathlib import Path
from time import perf_counter

import numpy as np
import scipy
from scipy.optimize import least_squares
from scipy.special import ellipe, ellipkm1, roots_legendre


RADII = (0.10, 0.20, 0.35)
GRIDS = ((12, 72), (20, 120), (32, 192))
MODES = 5
GLUE_SCALE = 0.02
REFERENCE_SPEED = {0.10: (1.0195, 1.0195), 0.20: (0.8488, 0.8488), 0.35: (0.6586, 0.7402)}
REFERENCE_TOLERANCE = 0.005
BOUNDARY_TOLERANCE = 0.005
REFINEMENT_TOLERANCE = 0.002
INTERIOR_TOLERANCE = 0.02


def stream_function(r, z, source_r, source_z, strengths):
    """Free-space Stokes stream function of azimuthal vorticity."""
    values = np.empty(len(r))
    for start in range(0, len(r), 12):
        points = slice(start, start + 12)
        rr, zz = r[points, None], z[points, None]
        distance = (rr + source_r) ** 2 + (zz - source_z) ** 2
        complement = ((rr - source_r) ** 2 + (zz - source_z) ** 2) / distance
        parameter = 1 - complement
        kernel = np.sqrt(distance) * ((1 + complement) * ellipkm1(complement)
                                      - 2 * ellipe(parameter)) / (4 * np.pi)
        values[points] = np.sum(kernel * strengths, axis=1)
    return values


def meridional_points(alpha, shape, t, theta):
    coefficients = np.r_[-np.sum(shape[1::2]), shape]
    modes = np.arange(1, len(coefficients) + 1)
    scale = alpha / np.sqrt(1 + np.sum(coefficients**2) / 2)
    radius = scale * (1 + np.cos(theta[:, None] * modes) @ coefficients)
    return 1 + t * radius * np.cos(theta), t * radius * np.sin(theta), radius


def core_function(t, theta, coefficients):
    x = t * np.cos(theta)
    terms = np.array([np.ones_like(t), x, x**2, t**2, x**3, x * t**2, x**4, t**4])
    return (1 - t**2) * np.exp(np.sum(terms * coefficients[:, None], axis=0))


def sample_grid(nr, na):
    t, weights = roots_legendre(nr)
    theta, t = np.meshgrid(2 * np.pi * (np.arange(na) + 0.5) / na, (1 + t) / 2)
    return t.ravel(), theta.ravel(), np.repeat(weights / 2, na) * (2 * np.pi / na)


def source(alpha, params, grid):
    t, theta, weights = grid
    r, z, radius = meridional_points(alpha, params[:MODES], t, theta)
    patch = len(params) == MODES + 2
    profile = 1 if patch else np.exp(-GLUE_SCALE / core_function(t, theta, params[MODES + 2:]))
    strengths = weights * t * radius**2 * r * profile
    normalization = 1 / np.sum(strengths)
    return r, z, normalization * strengths, normalization


def relative_stream(alpha, params, points, vorticity):
    t, theta = points
    r, z, _ = meridional_points(alpha, params[:MODES], t, theta)
    speed, level = params[MODES:MODES + 2]
    psi = stream_function(r, z, *vorticity[:3])
    return psi - speed * r**2 / 2 - level


def fit_ring(alpha, grid, initial, smooth=False):
    quadrature = sample_grid(*grid)
    angles = np.pi * (np.arange(24) + 0.5) / 24
    boundary = np.ones_like(angles), angles
    interior = tuple(a.ravel() for a in np.meshgrid([0.19, 0.43, 0.66, 0.87], angles[::2]))

    def residual(params):
        vorticity = source(alpha, params, quadrature)
        error = relative_stream(alpha, params, boundary, vorticity) / alpha
        if smooth:
            consistent = relative_stream(alpha, params, interior, vorticity)
            consistent -= core_function(*interior, params[MODES + 2:])
            error = np.concatenate((error, consistent))
        return error

    lower = np.r_[np.full(MODES, -0.12), 0., -1.]
    upper = np.r_[np.full(MODES, 0.12), 1., 1.]
    if smooth:
        lower = np.r_[lower, -6., np.full(7, -3.)]
        upper = np.r_[upper, 0., np.full(7, 3.)]
    return least_squares(residual, initial, bounds=(lower, upper), x_scale="jac",
                         ftol=1e-9, xtol=1e-9, gtol=1e-8, max_nfev=100)


def boundary_check(alpha, params, grid):
    angles = 2 * np.pi * (np.arange(96) + 0.25) / 96
    points = np.ones_like(angles), angles
    vorticity = source(alpha, params, sample_grid(2 * grid[0], 2 * grid[1]))
    error = relative_stream(alpha, params, points, vorticity)
    r, z, _ = meridional_points(alpha, params[:MODES], *points)
    frequencies = np.fft.fftfreq(len(angles), 1 / len(angles))

    def derivative(values):
        return np.fft.ifft(1j * frequencies * np.fft.fft(values)).real

    absolute_normal_speed = np.abs(derivative(error)) / (r * np.hypot(derivative(r), derivative(z)))
    result = {
        "normal_speed_max": float(np.max(absolute_normal_speed)),
        "normal_speed_rms": float(np.sqrt(np.mean(absolute_normal_speed**2))),
        "stream_function_spread": float(np.ptp(error)),
        "circulation": float(np.sum(vorticity[2])),
        "speed": float(params[MODES]),
        "boundary_free_cosine_coefficients_2_to_6": params[:MODES].tolist(),
        "level": float(params[MODES + 1]),
    }
    if len(params) == MODES + 2:
        result["norbury_speed"] = float(params[MODES] / (vorticity[3] * alpha**2))
    else:
        probes = tuple(a.ravel() for a in np.meshgrid([0.27, 0.53, 0.75, 0.92], angles[::6]))
        error = relative_stream(alpha, params, probes, vorticity) - core_function(*probes, params[MODES + 2:])
        result["interior_consistency_max"] = float(np.max(np.abs(error)))
        result["core_coefficients"] = params[MODES + 2:].tolist()
    return result


def circular_control(alpha):
    """Best translating circular patch in the same normalization."""
    params = np.zeros(MODES + 2)
    grid = GRIDS[-1]
    theta = 2 * np.pi * (np.arange(96) + 0.25) / 96
    boundary = np.ones_like(theta), theta
    r, _, _ = meridional_points(alpha, params[:MODES], *boundary)
    psi = relative_stream(alpha, params, boundary, source(alpha, params, sample_grid(*grid)))
    params[MODES:] = np.linalg.lstsq(np.column_stack((r**2 / 2, np.ones_like(r))), psi,
                                      rcond=None)[0]
    return boundary_check(alpha, params, grid)


def run(smooth=True):
    start = perf_counter()
    cases = []
    for alpha in RADII:
        initial = np.r_[np.zeros(MODES), (np.log(8 / alpha) - 0.25) / (4 * np.pi), 0.]
        for profile in (("constant", "smooth") if smooth else ("constant",)):
            if profile == "smooth":
                initial = np.r_[initial, -2.6, np.zeros(7)]
            rows = []
            for grid in GRIDS:
                fit = fit_ring(alpha, grid, initial, smooth=profile == "smooth")
                initial = fit.x
                row = boundary_check(alpha, initial, grid)
                rows.append({**row, "grid": list(grid), "optimizer_converged": bool(fit.success),
                             "optimizer_evaluations": fit.nfev, "optimizer_message": fit.message,
                             "optimizer_optimality": float(fit.optimality),
                             "fit_residual_norm": float(np.linalg.norm(fit.fun))})
            previous, finest = rows[-2:]
            refined = abs(previous["speed"] - finest["speed"]) <= REFINEMENT_TOLERANCE
            boundary_ok = finest["normal_speed_max"] <= BOUNDARY_TOLERANCE
            if profile == "constant":
                lo, hi = REFERENCE_SPEED[alpha]
                profile_ok = lo - REFERENCE_TOLERANCE <= finest["norbury_speed"] <= hi + REFERENCE_TOLERANCE
            else:
                profile_ok = finest["interior_consistency_max"] <= INTERIOR_TOLERANCE
            checks = {"speed_refinement": refined, "boundary_normal_speed": boundary_ok,
                      "reference_speed" if profile == "constant" else "interior_consistency": profile_ok,
                      "optimizer": all(row["optimizer_converged"] for row in rows)}
            cases.append({"alpha": alpha, "profile": profile, "grids": rows, "checks": checks,
                          "screen": "PASS" if all(checks.values()) else "INCONCLUSIVE"})
    thin_grid = (48, 288)
    thin = cases[0]["grids"][-1]
    thin_initial = np.r_[thin["boundary_free_cosine_coefficients_2_to_6"], thin["speed"], thin["level"]]
    refined = fit_ring(RADII[0], thin_grid, thin_initial)
    thin_sensitivity = boundary_check(RADII[0], refined.x, thin_grid)
    thin_sensitivity.update(grid=list(thin_grid), optimizer_converged=bool(refined.success))
    return {"backend": "CPU FP64", "python": platform.python_version(),
            "numpy": np.__version__, "scipy": scipy.__version__, "cases": cases,
            "circular_constant_patch_control": circular_control(RADII[0]),
            "thin_constant_patch_sensitivity": thin_sensitivity,
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "reference_doi": "10.1017/S0022112073001266",
            "smooth_glue_scale": GLUE_SCALE,
            "screen_tolerances": {"boundary_max": BOUNDARY_TOLERANCE, "refinement": REFINEMENT_TOLERANCE,
                                  "reference_speed": REFERENCE_TOLERANCE, "smooth_interior": INTERIOR_TOLERANCE},
            "duration_seconds": perf_counter() - start,
            "ring_benchmark_gate": "NOT_RUN",
            "open_checks": ["independent Lamb and pressure residuals", "Helmholtz residual",
                            "positive and negative controls for the full residual pipeline"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--constant-only", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.write_text(json.dumps(run(smooth=not args.constant_only), indent=2, allow_nan=False) + "\n",
                           encoding="utf-8")
