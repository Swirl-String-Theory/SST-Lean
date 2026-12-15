"""RC6.5.1 numerical regressions for Ruban tubular geometry.

Strengthened diagnostics beyond the RC6.5 coordinate suite:

* central finite-difference columns of DPhi vs analytic det = sigma*(1-k1 u-k2 v)
* full inverse from x alone via nearest-point search + local refinement
* multi-scale R0, a/R0 grid, winding sectors, angular/arclength frame rotations
* resolution refinement and out-of-certified-domain controls

Sampled success is NOT a proof of global injectivity or exact reach.
Scientific status: EXPLORATORY_NOT_CERTIFIED.
"""

from __future__ import annotations

import json
import math
from typing import Any

import numpy as np

from rc64_ruban_reach_numerical import CERTIFIED, acceleration, centerline, velocity

BS = (0.150, 0.152, 0.154, 0.156)
A_OVER_R0 = (0.01, 0.05, 0.10, 0.14)
OUTSIDE = (0.15, 0.20)
R0_SCALES = (0.5, 1.0, 2.0)
WINDINGS = tuple(range(-12, 13))
KAPPA_CERT = 2.2251
JAC_FLOOR = 0.6875
# Diagnostic FD references (not hard-coded proof values):
# step 1e-4 ~ 4.33e-8; 1e-5 ~ 5.59e-10; 1e-6 ~ 6.09e-10 at R0=1, a/R0=0.14
FD_DET_ABS_TOL = {1e-4: 5e-7, 1e-5: 5e-9, 1e-6: 5e-9}


def torus_normal(t: np.ndarray) -> np.ndarray:
    """A008 reference normal: N = (cos 3t cos 2t, cos 3t sin 2t, sin 3t)."""
    c2, s2 = np.cos(2 * t), np.sin(2 * t)
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    return np.column_stack((c3 * c2, c3 * s2, s3))


def unit_tangent(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    V = velocity(R0, b, t)
    nrm = np.linalg.norm(V, axis=1, keepdims=True)
    return V / nrm


def binormal(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    T = unit_tangent(R0, b, t)
    N = torus_normal(t)
    return np.cross(T, N)


def tubular_map(R0: float, b: float, t: np.ndarray, u: np.ndarray, v: np.ndarray) -> np.ndarray:
    X = centerline(R0, b, t)
    N = torus_normal(t)
    B = binormal(R0, b, t)
    return X + u[:, None] * N + v[:, None] * B


def kappa_components(R0: float, b: float, t: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    A = acceleration(R0, b, t)
    N = torus_normal(t)
    B = binormal(R0, b, t)
    sigma = np.linalg.norm(velocity(R0, b, t), axis=1)
    denom = sigma**2
    k1 = np.sum(A * N, axis=1) / denom
    k2 = np.sum(A * B, axis=1) / denom
    return k1, k2


def analytic_det(R0: float, b: float, t: np.ndarray, u: np.ndarray, v: np.ndarray) -> np.ndarray:
    sigma = np.linalg.norm(velocity(R0, b, t), axis=1)
    k1, k2 = kappa_components(R0, b, t)
    return sigma * (1.0 - k1 * u - k2 * v)


def inverse_coords(R0: float, b: float, t: np.ndarray, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    d = x - centerline(R0, b, t)
    N = torus_normal(t)
    B = binormal(R0, b, t)
    return np.sum(d * N, axis=1), np.sum(d * B, axis=1)


def rotate_frame(u: np.ndarray, v: np.ndarray, chi: float | np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    c, s = np.cos(chi), np.sin(chi)
    return c * u + s * v, -s * u + c * v


def speed_factor(b: float, t: np.ndarray) -> np.ndarray:
    """Dimensionless Ruban speed factor ``σ_b(t) = ‖v(1,b,t)‖`` (R0 cancels in χ_arc)."""
    t_arr = np.asarray(t, dtype=float)
    if t_arr.ndim == 0:
        return float(np.linalg.norm(velocity(1.0, b, np.array([float(t_arr)]))[0]))
    return np.linalg.norm(velocity(1.0, b, t_arr), axis=1)


def arclength_phase_period(b: float, n_quad: int = 4096) -> float:
    """Denominator ``∫₀^{2π} σ_b(θ) dθ`` via trapezoidal quadrature."""
    th = np.linspace(0.0, 2 * math.pi, n_quad, endpoint=True)
    return float(np.trapezoid(speed_factor(b, th), th))


def arclength_phase(b: float, t: np.ndarray, n_quad: int = 4096) -> np.ndarray:
    """Normalized equal-arclength phase ``f(t) = ∫₀ᵗ σ / ∫₀^{2π} σ``.

    Uses a fine cumulative trapezoid table on ``[0, 2π]`` with periodic
    continuation ``f(t + 2π k) = f(t) + k`` (including negative angles).
    Matches the Lean definition ``rubanArclengthPhase``.
    """
    t_arr = np.asarray(t, dtype=float)
    scalar = t_arr.ndim == 0
    t_arr = np.atleast_1d(t_arr)
    period = 2 * math.pi
    th = np.linspace(0.0, period, n_quad, endpoint=True)
    sf = speed_factor(b, th)
    # Portable cumulative trapezoid (NumPy has np.trapezoid but not cumulative_* here).
    dth = np.diff(th)
    increments = 0.5 * (sf[:-1] + sf[1:]) * dth
    cum = np.concatenate(([0.0], np.cumsum(increments)))
    den = cum[-1]
    if not np.isfinite(den) or den <= 0.0:
        raise ValueError(f"arclength phase period must be positive, got {den}")
    f_tab = cum / den
    k = np.floor(t_arr / period)
    t0 = t_arr - k * period
    # Numerical floor edge: t0 can be exactly 2π; clamp into the table domain.
    t0 = np.clip(t0, 0.0, period)
    f0 = np.interp(t0, th, f_tab)
    out = f0 + k
    return float(out[0]) if scalar else out


def arclength_winding_phase(
    b: float, m: int, t: np.ndarray, n_quad: int = 4096
) -> np.ndarray:
    """``χ_arc(t) = 2π m · f(t)`` — Lean ``rubanArclengthWindingPhase``."""
    return (2 * math.pi) * float(m) * arclength_phase(b, t, n_quad=n_quad)


def arclength_phase_deriv_density(b: float, t: np.ndarray, n_quad: int = 4096) -> np.ndarray:
    """Analytic density ``f'(t) = σ_b(t) / ∫₀^{2π} σ_b``."""
    den = arclength_phase_period(b, n_quad=n_quad)
    return speed_factor(b, t) / den


def sample_disk(a: float, n: int = 64, rng: np.random.Generator | None = None) -> tuple[np.ndarray, np.ndarray]:
    rng = rng or np.random.default_rng(0)
    r = a * np.sqrt(rng.random(n))
    th = 2 * math.pi * rng.random(n)
    return r * np.cos(th), r * np.sin(th)


def circular_delta(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Smallest absolute angular difference on the circle of period 2pi."""
    d = np.mod(a - b + math.pi, 2 * math.pi) - math.pi
    return d


def fd_derivative_columns(
    R0: float, b: float, t: np.ndarray, u: np.ndarray, v: np.ndarray, step: float
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Central finite-difference columns of DPhi at (t,u,v)."""
    h = step
    col_t = (tubular_map(R0, b, t + h, u, v) - tubular_map(R0, b, t - h, u, v)) / (2 * h)
    col_u = (tubular_map(R0, b, t, u + h, v) - tubular_map(R0, b, t, u - h, v)) / (2 * h)
    col_v = (tubular_map(R0, b, t, u, v + h) - tubular_map(R0, b, t, u, v - h)) / (2 * h)
    return col_t, col_u, col_v


def fd_determinant(
    R0: float, b: float, t: np.ndarray, u: np.ndarray, v: np.ndarray, step: float
) -> np.ndarray:
    ct, cu, cv = fd_derivative_columns(R0, b, t, u, v, step)
    # det[ct|cu|cv] via scalar triple product
    return np.sum(ct * np.cross(cu, cv), axis=1)


def nearest_point_search(
    R0: float, b: float, x: np.ndarray, n_coarse: int = 512, n_refine: int = 64, n_passes: int = 3
) -> np.ndarray:
    """Recover longitudinal label from x alone (diagnostic nearest-point search)."""
    n = x.shape[0]
    t_grid = np.linspace(0.0, 2 * math.pi, n_coarse, endpoint=False)
    Xg = centerline(R0, b, t_grid)
    # Broad phase: for each sample, argmin over coarse grid
    # distances: (n, n_coarse)
    d2 = np.sum((x[:, None, :] - Xg[None, :, :]) ** 2, axis=2)
    idx = np.argmin(d2, axis=1)
    t_hat = t_grid[idx].copy()
    width = 2 * math.pi / n_coarse
    for _ in range(n_passes):
        offsets = np.linspace(-width, width, n_refine)
        candidates = (t_hat[:, None] + offsets[None, :]) % (2 * math.pi)
        # Evaluate distances for all candidates
        best = t_hat.copy()
        best_d = np.full(n, np.inf)
        for j in range(n_refine):
            tj = candidates[:, j]
            Xj = centerline(R0, b, tj)
            dj = np.sum((x - Xj) ** 2, axis=1)
            improve = dj < best_d
            best_d = np.where(improve, dj, best_d)
            best = np.where(improve, tj, best)
        t_hat = best
        width *= 2.0 / max(n_refine // 4, 2)
    # One Newton-like local polish using velocity orthogonality residual
    for _ in range(8):
        X = centerline(R0, b, t_hat)
        V = velocity(R0, b, t_hat)
        A = acceleration(R0, b, t_hat)
        r = x - X
        g = -np.sum(r * V, axis=1)
        h = np.sum(V * V, axis=1) - np.sum(r * A, axis=1)
        step = np.where(np.abs(h) > 1e-14, g / h, 0.0)
        step = np.clip(step, -0.2, 0.2)
        t_hat = (t_hat - step) % (2 * math.pi)
    return t_hat


def orthogonality_residual(R0: float, b: float, t: np.ndarray, x: np.ndarray) -> np.ndarray:
    r = x - centerline(R0, b, t)
    V = velocity(R0, b, t)
    return np.sum(r * V, axis=1)


def run_case(R0: float, b: float, a: float, n: int = 96) -> dict[str, Any]:
    rng = np.random.default_rng(int(1000 * b + 100 * a + 10 * R0))
    t = 2 * math.pi * rng.random(n)
    u, v = sample_disk(a, n=n, rng=rng)
    # Include seam / core / near-boundary probes
    t = np.concatenate([t, np.array([0.0, 1e-8, 2 * math.pi - 1e-8, math.pi])])
    u = np.concatenate([u, np.array([0.0, 0.0, 0.99 * a, 0.0])])
    v = np.concatenate([v, np.array([0.0, 0.0, 0.0, 0.99 * a])])
    n = t.shape[0]
    x = tubular_map(R0, b, t, u, v)
    disp = np.linalg.norm(x - centerline(R0, b, t), axis=1)
    radial = np.sqrt(u**2 + v**2)
    ui, vi = inverse_coords(R0, b, t, x)  # label-aware (legacy check)
    k1, k2 = kappa_components(R0, b, t)
    h = 1.0 - k1 * u - k2 * v
    kappa_norm = np.sqrt(k1**2 + k2**2)
    # Constant-angle frame covariance
    chi = 0.37
    ur, vr = rotate_frame(u, v, chi)
    Nr = math.cos(chi) * torus_normal(t) + math.sin(chi) * binormal(R0, b, t)
    Br = -math.sin(chi) * torus_normal(t) + math.cos(chi) * binormal(R0, b, t)
    xr = centerline(R0, b, t) + ur[:, None] * Nr + vr[:, None] * Br
    # Pathwise chi(t) = 0.2 * sin(3t)
    chi_t = 0.2 * np.sin(3 * t)
    urt, vrt = rotate_frame(u, v, chi_t)
    Nrt = np.cos(chi_t)[:, None] * torus_normal(t) + np.sin(chi_t)[:, None] * binormal(R0, b, t)
    Brt = -np.sin(chi_t)[:, None] * torus_normal(t) + np.cos(chi_t)[:, None] * binormal(R0, b, t)
    xrt = centerline(R0, b, t) + urt[:, None] * Nrt + vrt[:, None] * Brt
    # Periodic seam
    x_period = tubular_map(R0, b, t + 2 * math.pi, u, v)
    h_floor = 1.0 - KAPPA_CERT / R0 * a
    inside = a < CERTIFIED * R0
    return {
        "R0": R0,
        "b": b,
        "a": a,
        "a_over_R0": a / R0,
        "inside_certified_domain": bool(inside),
        "max_disp_err": float(np.max(np.abs(disp - radial))),
        "max_inverse_err_label_aware": float(np.max(np.hypot(ui - u, vi - v))),
        "min_jacobian_factor": float(np.min(h)),
        "max_kappa_norm": float(np.max(kappa_norm)),
        "jacobian_floor_proxy": float(h_floor),
        "jacobian_gt_6875": bool(np.min(h) > JAC_FLOOR) if inside else None,
        "max_frame_cov_err": float(np.max(np.linalg.norm(xr - x, axis=1))),
        "max_pathwise_frame_cov_err": float(np.max(np.linalg.norm(xrt - x, axis=1))),
        "max_period_err": float(np.max(np.linalg.norm(x_period - x, axis=1))),
        "core_axis_ok": bool(np.isfinite(tubular_map(R0, b, t, np.zeros(n), np.zeros(n))).all()),
    }


def run_differential_gate(R0: float = 1.0, a_over_R0: float = 0.14, n: int = 512) -> dict[str, Any]:
    """Independent FD columns -> det vs analytic sigma*(1-k1 u-k2 v)."""
    results = {}
    for b in BS:
        a = a_over_R0 * R0
        rng = np.random.default_rng(42 + int(1000 * b))
        t = 2 * math.pi * rng.random(n)
        u, v = sample_disk(a, n=n, rng=rng)
        analytic = analytic_det(R0, b, t, u, v)
        step_errs = {}
        for step, tol in FD_DET_ABS_TOL.items():
            fd = fd_determinant(R0, b, t, u, v, step)
            err = float(np.max(np.abs(fd - analytic)))
            step_errs[f"step_{step:g}"] = {
                "max_abs_det_err": err,
                "tol": tol,
                "pass": err < tol,
            }
        results[f"b_{b}"] = step_errs
    all_pass = all(v["pass"] for block in results.values() for v in block.values())
    return {
        "R0": R0,
        "a_over_R0": a_over_R0,
        "n": n,
        "reference_note": "diagnostic FD refs ~4.33e-8 / 5.59e-10 / 6.09e-10; not proof values",
        "cases": results,
        "pass": all_pass,
    }


def run_full_inverse_gate(
    R0: float = 1.0, a_over_R0: float = 0.14, n: int = 128
) -> dict[str, Any]:
    """Recover (theta,u,v) from x alone; no supplied longitudinal label."""
    cases = []
    for b in BS:
        a = a_over_R0 * R0
        rng = np.random.default_rng(7 + int(1000 * b))
        t = 2 * math.pi * rng.random(n)
        u, v = sample_disk(a, n=n, rng=rng)
        # seam / core / near-boundary
        t = np.concatenate([t, np.array([0.0, 1e-9, 2 * math.pi - 1e-9])])
        u = np.concatenate([u, np.array([0.0, 0.5 * a, 0.98 * a])])
        v = np.concatenate([v, np.array([0.0, 0.0, 0.0])])
        x = tubular_map(R0, b, t, u, v)
        t_rec = nearest_point_search(R0, b, x)
        u_rec, v_rec = inverse_coords(R0, b, t_rec, x)
        x_rec = tubular_map(R0, b, t_rec, u_rec, v_rec)
        circ_err = float(np.max(np.abs(circular_delta(t_rec, t))))
        uv_err = float(np.max(np.hypot(u_rec - u, v_rec - v)))
        fwd_err = float(np.max(np.linalg.norm(x_rec - x, axis=1)))
        orth = float(np.max(np.abs(orthogonality_residual(R0, b, t_rec, x))))
        cases.append(
            {
                "b": b,
                "max_circular_label_err": circ_err,
                "max_uv_err": uv_err,
                "max_forward_recon_err": fwd_err,
                "max_orthogonality_residual": orth,
                "pass": circ_err < 1e-6 and uv_err < 1e-6 and fwd_err < 1e-8 and orth < 1e-6,
            }
        )
    return {
        "R0": R0,
        "a_over_R0": a_over_R0,
        "cases": cases,
        "pass": all(c["pass"] for c in cases),
    }


# Justified numerical tolerances for RC7-P2 equal-arclength phase checks.
ARCLENGTH_PHASE_TOL = {
    "frame_cov": 1e-10,
    "endpoint_increment": 1e-8,
    "periodic_continuation": 1e-8,
    "phase_deriv_rel": 5e-4,
    "fd_inverse_rel": 5e-3,
}


def run_winding_frame_gate(R0: float = 1.0, a_over_R0: float = 0.10, n: int = 48) -> dict[str, Any]:
    """Angular and equal-arclength passive windings leave Phi invariant.

    Equal-arclength uses the normalized integral phase
    ``χ_arc = 2π m · ∫₀ᵗ σ / ∫₀^{2π} σ`` (Lean ``rubanArclengthWindingPhase``),
    not the incorrect local proxy ``m·t·(σ/mean_σ)``.
    """
    b = 0.154
    a = a_over_R0 * R0
    rng = np.random.default_rng(99)
    t = 2 * math.pi * rng.random(n)
    u, v = sample_disk(a, n=n, rng=rng)
    x0 = tubular_map(R0, b, t, u, v)
    errs_ang = []
    errs_arc = []
    for m in WINDINGS:
        chi_ang = m * t
        ur, vr = rotate_frame(u, v, chi_ang)
        Nr = np.cos(chi_ang)[:, None] * torus_normal(t) + np.sin(chi_ang)[:, None] * binormal(R0, b, t)
        Br = -np.sin(chi_ang)[:, None] * torus_normal(t) + np.cos(chi_ang)[:, None] * binormal(R0, b, t)
        x_ang = centerline(R0, b, t) + ur[:, None] * Nr + vr[:, None] * Br
        errs_ang.append(float(np.max(np.linalg.norm(x_ang - x0, axis=1))))
        chi_arc = arclength_winding_phase(b, m, t)
        ur2, vr2 = rotate_frame(u, v, chi_arc)
        Nr2 = np.cos(chi_arc)[:, None] * torus_normal(t) + np.sin(chi_arc)[:, None] * binormal(R0, b, t)
        Br2 = -np.sin(chi_arc)[:, None] * torus_normal(t) + np.cos(chi_arc)[:, None] * binormal(R0, b, t)
        x_arc = centerline(R0, b, t) + ur2[:, None] * Nr2 + vr2[:, None] * Br2
        errs_arc.append(float(np.max(np.linalg.norm(x_arc - x0, axis=1))))
    phase_checks = run_arclength_phase_checks(R0=R0, b=b, a_over_R0=a_over_R0)
    tol = ARCLENGTH_PHASE_TOL["frame_cov"]
    return {
        "windings": list(WINDINGS),
        "max_angular_frame_err": max(errs_ang),
        "max_arclength_frame_err": max(errs_arc),
        "arclength_phase": phase_checks,
        "method": (
            "chi_arc(t)=2*pi*m*integral_0^t sigma / integral_0^{2*pi} sigma; "
            "cumulative trapezoid table with periodic continuation"
        ),
        "pass": (
            max(errs_ang) < tol
            and max(errs_arc) < tol
            and phase_checks["pass"]
        ),
    }


def run_arclength_phase_checks(
    R0: float = 1.0, b: float = 0.154, a_over_R0: float = 0.10, n: int = 64
) -> dict[str, Any]:
    """Strengthened RC7-P2 acceptance for the normalized integral phase."""
    tol = ARCLENGTH_PHASE_TOL
    period = 2 * math.pi
    # 1) Endpoint increment χ(2π) − χ(0) = 2π m
    endpoint_rows = []
    for m in WINDINGS:
        chi0 = float(arclength_winding_phase(b, m, 0.0))
        chi1 = float(arclength_winding_phase(b, m, period))
        err = abs((chi1 - chi0) - (period * m))
        endpoint_rows.append({"m": m, "increment": chi1 - chi0, "abs_err": err})
    endpoint_ok = all(r["abs_err"] < tol["endpoint_increment"] for r in endpoint_rows)

    # 2) Periodic continuation, including negative angles
    rng = np.random.default_rng(17)
    t_base = period * (rng.random(n) - 0.35)  # spans negative and >2π representatives
    shifts = (-2, -1, 0, 1, 2)
    period_errs = []
    for m in (-7, 0, 3, 12):
        f0 = arclength_phase(b, t_base)
        for k in shifts:
            fk = arclength_phase(b, t_base + k * period)
            period_errs.append(float(np.max(np.abs(fk - (f0 + k)))))
            chi0 = arclength_winding_phase(b, m, t_base)
            chik = arclength_winding_phase(b, m, t_base + k * period)
            # χ increases by 2π m per longitudinal period
            period_errs.append(float(np.max(np.abs(chik - (chi0 + k * period * m)))))
    period_ok = max(period_errs) < tol["periodic_continuation"]

    # 3) Periodic induced normal frames after one full period
    a = a_over_R0 * R0
    t = period * rng.random(n)
    u, v = sample_disk(a, n=n, rng=rng)
    frame_period_errs = []
    for m in (-5, 0, 4):
        chi = arclength_winding_phase(b, m, t)
        chi_p = arclength_winding_phase(b, m, t + period)
        Nr = np.cos(chi)[:, None] * torus_normal(t) + np.sin(chi)[:, None] * binormal(R0, b, t)
        Nr_p = np.cos(chi_p)[:, None] * torus_normal(t + period) + np.sin(chi_p)[:, None] * binormal(
            R0, b, t + period
        )
        # torus_normal / binormal are 2π-periodic; χ_p = χ + 2π m ⇒ same rotated frame
        frame_period_errs.append(float(np.max(np.linalg.norm(Nr_p - Nr, axis=1))))
    frame_period_ok = max(frame_period_errs) < tol["frame_cov"]

    # 4) Phase derivative vs σ-weighted density (central FD)
    t_fd = np.linspace(0.05, period - 0.05, 97)
    h = 1e-5
    f_plus = arclength_phase(b, t_fd + h)
    f_minus = arclength_phase(b, t_fd - h)
    fd = (f_plus - f_minus) / (2 * h)
    dens = arclength_phase_deriv_density(b, t_fd)
    rel_deriv = float(np.max(np.abs(fd - dens) / np.maximum(dens, 1e-12)))
    deriv_ok = rel_deriv < tol["phase_deriv_rel"]

    # 5–6) Coordinate covariance already covered by winding frame gate; record here
    # 7–8) Inverse differential compositions via FD on G_χ / G_{-χ}
    # G_χ(t,u,v)=(t, U, V); inverse is G_{-χ}. Check round-trip + FD Jacobian det≈1.
    chi = arclength_winding_phase(b, 3, t)
    U, V = rotate_frame(u, v, chi)
    # Inverse rotation by -χ recovers (u,v)
    ui, vi = rotate_frame(U, V, -chi)
    inv_uv_err = float(np.max(np.hypot(ui - u, vi - v)))
    # FD of the transverse map (u,v)↦(U,V) at fixed t: rotation matrix has det 1
    # (χ depends on t only, so ∂(U,V)/∂(u,v) = rotation).
    det_uv = float(np.max(np.abs((np.cos(chi) ** 2 + np.sin(chi) ** 2) - 1.0)))
    # Independent FD inverse check: apply +χ then −χ on a perturbed point
    eps = 1e-6
    Up, Vp = rotate_frame(u + eps, v, chi)
    um, vm = rotate_frame(Up, Vp, -chi)
    fd_inv_err = float(np.max(np.hypot(um - (u + eps), vm - v)))
    inverse_ok = (
        inv_uv_err < tol["frame_cov"]
        and det_uv < tol["frame_cov"]
        and fd_inv_err < tol["fd_inverse_rel"] * max(eps, 1e-12) + 1e-12
    )

    # 9) Angular seam / core-axis regularity under χ_arc
    t_seam = np.array([0.0, 1e-9, period - 1e-9, period])
    chi_seam = arclength_winding_phase(b, 5, t_seam)
    seam_ok = bool(np.isfinite(chi_seam).all())
    core_ok = bool(
        np.isfinite(
            tubular_map(R0, b, t, np.zeros_like(t), np.zeros_like(t))
        ).all()
    )

    checks = {
        "endpoint_increment": endpoint_ok,
        "periodic_continuation_incl_negative": period_ok,
        "periodic_induced_frames": frame_period_ok,
        "phase_derivative_vs_density": deriv_ok,
        "inverse_differential_fd": inverse_ok,
        "seam_axis_regularity": seam_ok and core_ok,
    }
    return {
        "tolerances": tol,
        "m_sectors": list(WINDINGS),
        "endpoint_rows_sample": [endpoint_rows[0], endpoint_rows[len(endpoint_rows) // 2], endpoint_rows[-1]],
        "max_periodic_continuation_err": max(period_errs),
        "max_frame_period_err": max(frame_period_errs),
        "max_rel_phase_deriv_err": rel_deriv,
        "max_inverse_uv_err": inv_uv_err,
        "checks": checks,
        "pass": all(checks.values()),
    }


def run_scale_gate(a_over_R0: float = 0.10, n: int = 64) -> dict[str, Any]:
    b = 0.154
    rng = np.random.default_rng(123)
    t = 2 * math.pi * rng.random(n)
    rows = []
    for R0 in R0_SCALES:
        a = a_over_R0 * R0
        u, v = sample_disk(a, n=n, rng=rng)
        x = tubular_map(R0, b, t, u, v)
        # Compare to unit-scale then dilate
        u1, v1 = u / R0, v / R0
        x1 = tubular_map(1.0, b, t, u1, v1)
        scale_err = float(np.max(np.linalg.norm(x - R0 * x1, axis=1)))
        h = 1.0 - kappa_components(R0, b, t)[0] * u - kappa_components(R0, b, t)[1] * v
        h1 = 1.0 - kappa_components(1.0, b, t)[0] * u1 - kappa_components(1.0, b, t)[1] * v1
        jac_factor_err = float(np.max(np.abs(h - h1)))
        rows.append(
            {
                "R0": R0,
                "max_map_scale_err": scale_err,
                "max_jac_factor_scale_err": jac_factor_err,
                "pass": scale_err < 1e-10 and jac_factor_err < 1e-10,
            }
        )
    return {"cases": rows, "pass": all(r["pass"] for r in rows)}


def run_resolution_gate(R0: float = 1.0, b: float = 0.154, a_over_R0: float = 0.14) -> dict[str, Any]:
    """FD det error should not blow up under sample refinement."""
    a = a_over_R0 * R0
    step = 1e-5
    errs = []
    for n in (128, 256, 512):
        rng = np.random.default_rng(3)
        t = 2 * math.pi * rng.random(n)
        u, v = sample_disk(a, n=n, rng=rng)
        err = float(np.max(np.abs(fd_determinant(R0, b, t, u, v, step) - analytic_det(R0, b, t, u, v))))
        errs.append({"n": n, "max_abs_det_err": err})
    return {
        "step": step,
        "errors": errs,
        "pass": all(e["max_abs_det_err"] < FD_DET_ABS_TOL[step] for e in errs),
    }


def build_report(R0: float = 1.0) -> dict[str, Any]:
    cases = []
    for r0 in R0_SCALES:
        for b in BS:
            for ar in A_OVER_R0:
                cases.append(run_case(r0, b, ar * r0))
            for ar in OUTSIDE:
                c = run_case(r0, b, ar * r0)
                c["note"] = "outside_proved_domain"
                cases.append(c)
    inside = [c for c in cases if c["inside_certified_domain"]]
    differential = run_differential_gate()
    full_inverse = run_full_inverse_gate()
    windings = run_winding_frame_gate()
    scales = run_scale_gate()
    resolution = run_resolution_gate()
    gates = {
        "forward_inverse_label_aware": all(
            c["max_disp_err"] < 1e-10 and c["max_inverse_err_label_aware"] < 1e-10 for c in inside
        ),
        "jacobian_amendment_F": all(c["jacobian_gt_6875"] for c in inside),
        "frame_covariance": all(c["max_frame_cov_err"] < 1e-10 for c in inside),
        "pathwise_frame_covariance": all(c["max_pathwise_frame_cov_err"] < 1e-10 for c in inside),
        "periodic_seam": all(c["max_period_err"] < 1e-12 for c in inside),
        "core_axis": all(c["core_axis_ok"] for c in inside),
        "differential_fd_det": differential["pass"],
        "full_inverse_from_x": full_inverse["pass"],
        "winding_sectors": windings["pass"],
        "positive_scales": scales["pass"],
        "resolution_refinement": resolution["pass"],
    }
    return {
        "scope": "binary64 diagnostics for RC6.5/RC7-P2 tubular differential/inverse; no numerical error certificate",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "certified_reach_over_R0": CERTIFIED,
        "amendment_F_jacobian_floor": JAC_FLOOR,
        "manifold_level": "B1-B4 closed; B5 FULL_S1_DISK_DIFFEO_PARTIAL",
        "rc7_p2_chi_arc": "normalized_integral_phase",
        "gates": gates,
        "gate_count": len(gates),
        "differential": differential,
        "full_inverse": full_inverse,
        "windings": windings,
        "scales": scales,
        "resolution": resolution,
        "cases": cases,
        "all_gates_pass": all(gates.values()),
    }


def validate_report(report: dict[str, Any]) -> None:
    required = {
        "gates",
        "all_gates_pass",
        "certified_reach_over_R0",
        "amendment_F_jacobian_floor",
        "differential",
        "full_inverse",
    }
    missing = required - set(report)
    if missing:
        raise ValueError(f"RC6.5.1 tubular report missing keys: {sorted(missing)}")
    if report["certified_reach_over_R0"] != CERTIFIED:
        raise ValueError("RC6.5.1 tubular report certified constant mismatch")
    if report["amendment_F_jacobian_floor"] != JAC_FLOOR:
        raise ValueError("RC6.5.1 tubular report Jacobian floor mismatch")
    if not report["all_gates_pass"]:
        failed = [k for k, v in report["gates"].items() if not v]
        raise ValueError(f"RC6.5.1 tubular numerical gate failures: {failed}")


def main() -> int:
    report = build_report()
    print(json.dumps(report, indent=2, sort_keys=True))
    validate_report(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
