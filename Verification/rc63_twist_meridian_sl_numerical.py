"""RC6.3 numerical diagnostics for twist adapter, meridian linking, and SL(m)=m-6.

Independent binary64 Gauss / trapezoidal checks. Not a substitute for Lean proofs.
Scientific status: EXPLORATORY_NOT_CERTIFIED.
"""

from __future__ import annotations

import json
import math
from typing import Iterable

import numpy as np


def centerline(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    c2, s2 = np.cos(2 * t), np.sin(2 * t)
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    r = R0 * (1 + b * c3)
    return np.column_stack((r * c2, r * s2, R0 * b * s3))


def velocity(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    c2, s2 = np.cos(2 * t), np.sin(2 * t)
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    rp = -3 * R0 * b * s3
    r = R0 * (1 + b * c3)
    return np.column_stack(
        (rp * c2 - 2 * r * s2, rp * s2 + 2 * r * c2, 3 * R0 * b * c3)
    )


def torus_normal(t: np.ndarray) -> np.ndarray:
    """Exact Lean `rubanTorusNormal`: tube-normal (cos 3t·e_r + sin 3t·e_z)."""
    c2, s2 = np.cos(2 * t), np.sin(2 * t)
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    return np.column_stack((c3 * c2, c3 * s2, s3))


def unit_tangent(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    v = velocity(R0, b, t)
    n = np.linalg.norm(v, axis=1, keepdims=True)
    return v / n


def binormal(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    T = unit_tangent(R0, b, t)
    N = torus_normal(t)
    return np.cross(T, N)


def twisted_normal(R0: float, b: float, m: int, t: np.ndarray) -> np.ndarray:
    chi = m * t
    N = torus_normal(t)
    B = binormal(R0, b, t)
    return np.cos(chi)[:, None] * N + np.sin(chi)[:, None] * B


def twist_density_samples(R0: float, b: float, m: int, n: int) -> np.ndarray:
    """Ribbon-label samples on s in [0,1); T · (N × Nt) / (2π)."""
    s = np.linspace(0.0, 1.0, n, endpoint=False)
    t = 2 * np.pi * s
    dt = 2 * np.pi  # d/ds = 2π d/dt via periodicCore
    # finite-difference normal tangent in s
    h = 1.0 / n
    Np = twisted_normal(R0, b, m, 2 * np.pi * ((s + h) % 1.0))
    Nm = twisted_normal(R0, b, m, 2 * np.pi * ((s - h) % 1.0))
    Nt = (Np - Nm) / (2 * h)
    T = unit_tangent(R0, b, t)
    N = twisted_normal(R0, b, m, t)
    triple = np.einsum("ij,ij->i", T, np.cross(N, Nt))
    return triple / (2 * np.pi)


def integrated_twist(R0: float, b: float, m: int, n: int = 4096) -> float:
    dens = twist_density_samples(R0, b, m, n)
    return float(np.mean(dens))  # parameterMeasure on [0,1]


def safe_radius(R0: float, b: float) -> float:
    return R0 * min(b / 2.0, (1.0 - b) ** 2 / 10.0)


def meridian_curve(R0: float, b: float, eps: float, phi: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    P = np.array([R0 * (1 + b), 0.0, 0.0])
    N0 = np.array([1.0, 0.0, 0.0])
    bn = math.sqrt(4 * (1 + b) ** 2 + 9 * b**2)
    B0 = np.array([0.0, 3 * b / bn, -2 * (1 + b) / bn])
    pos = P + eps * (np.cos(phi)[:, None] * N0 + np.sin(phi)[:, None] * B0)
    tan = eps * (-np.sin(phi)[:, None] * N0 + np.cos(phi)[:, None] * B0)
    return pos, tan


def gauss_link(C: np.ndarray, Ct: np.ndarray, D: np.ndarray, Dt: np.ndarray) -> float:
    """Periodic trapezoidal Gauss linking on equal sample grids."""
    n = C.shape[0]
    total = 0.0
    for start in range(0, n, 64):
        block = slice(start, start + 64)
        delta = C[block, None] - D[None, :]
        cross = np.cross(Ct[block, None], Dt[None, :])
        num = np.einsum("ijk,ijk->ij", delta, cross)
        dist2 = np.einsum("ijk,ijk->ij", delta, delta)
        total += float(np.sum(num / dist2**1.5))
    ds = 2 * np.pi / n
    return total * ds * ds / (4 * np.pi)


def push_off(R0: float, b: float, m: int, eps: float, t: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    C = centerline(R0, b, t)
    N = twisted_normal(R0, b, m, t)
    # tangent of push-off ≈ C' + eps N'
    h = 1e-6
    Np = twisted_normal(R0, b, m, t + h)
    Nm = twisted_normal(R0, b, m, t - h)
    Nt = (Np - Nm) / (2 * h)
    Ct = velocity(R0, b, t)
    return C + eps * N, Ct + eps * Nt


def circle_pair_link(
    c: np.ndarray, r: float, P: np.ndarray, eps: float, n: int, orientation: int
) -> float:
    """Linking of a once-covered planar circle about c against the xz meridian at P."""
    t = np.linspace(0.0, 2 * np.pi, n, endpoint=False)
    C = c + r * np.column_stack((np.cos(t), np.sin(t), np.zeros_like(t)))
    Ct = r * np.column_stack((-np.sin(t), np.cos(t), np.zeros_like(t)))
    phi = np.linspace(0.0, 2 * np.pi, n, endpoint=False)
    # meridian after tilt into xz: cos φ e_x − sin φ e_z (orientation=1)
    M = P + eps * np.column_stack((np.cos(phi), np.zeros_like(phi), -orientation * np.sin(phi)))
    Mt = eps * np.column_stack((-np.sin(phi), np.zeros_like(phi), -orientation * np.cos(phi)))
    return gauss_link(C, Ct, M, Mt)


def run_suite(R0: float = 1.0, b: float = 0.154, n: int = 1024) -> dict:
    safe = safe_radius(R0, b)
    # Prefer mid/large admissible widths for high-|m| SL; tiny widths need huge N.
    widths = [0.35 * safe, 0.6 * safe, 0.85 * safe]
    t = np.linspace(0.0, 2 * np.pi, n, endpoint=False)

    tw0 = integrated_twist(R0, b, 0, n=4096)
    twist_increments = []
    for m in range(-12, 13):
        twm = integrated_twist(R0, b, m, n=4096)
        twist_increments.append(
            {
                "m": m,
                "Tw_m": twm,
                "Tw_m_minus_Tw_0": twm - tw0,
                "abs_err_vs_m": abs((twm - tw0) - m),
            }
        )

    meridian_links = []
    for eps in widths:
        C, Ct = centerline(R0, b, t), velocity(R0, b, t)
        M, Mt = meridian_curve(R0, b, eps, t)
        meridian_links.append({"eps": eps, "Lk_C_M": gauss_link(C, Ct, M, Mt)})

    # circle controls (outer/inner at y=0 meridian orientation)
    P = np.array([R0 * (1 + b), 0.0, 0.0])
    c_plus = np.array([b * R0 / 2, 0.0, 0.0])
    c_minus = np.array([-b * R0 / 2, 0.0, 0.0])
    r_plus = R0 * (1 + b / 2)
    r_minus = R0 * (1 - b / 2)
    eps0 = 0.2 * safe
    outer = circle_pair_link(c_plus, r_plus, P, eps0, n, orientation=1)
    inner = circle_pair_link(c_minus, r_minus, P, eps0, n, orientation=1)

    sl_rows = []
    for eps in widths:
        C, Ct = centerline(R0, b, t), velocity(R0, b, t)
        for m in range(-12, 13):
            Y, Yt = push_off(R0, b, m, eps, t)
            sl = gauss_link(C, Ct, Y, Yt)
            sl_rows.append(
                {
                    "m": m,
                    "eps": eps,
                    "SL": sl,
                    "target": m - 6,
                    "abs_err": abs(sl - (m - 6)),
                }
            )

    # orientation / scale controls on outer circle
    outer_flip = circle_pair_link(c_plus, r_plus, P, eps0, n, orientation=-1)
    outer_scaled = circle_pair_link(2 * c_plus, 2 * r_plus, 2 * P, 2 * eps0, n, orientation=1)

    dens0 = twist_density_samples(R0, b, 0, n=512)
    dens3 = twist_density_samples(R0, b, 3, n=512)
    dens_diff = dens3 - dens0

    return {
        "scope": "binary64 diagnostics for RC6.3 S1.4–S1.6; no numerical error certificate",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "R0": R0,
        "b": b,
        "safeRadius": safe,
        "sample_count_linking": n,
        "native_twist_Tw0": tw0,
        "twist_increments_m_minus12_to_12": twist_increments,
        "max_abs_twist_increment_error": max(r["abs_err_vs_m"] for r in twist_increments),
        "mean_density_diff_m3_minus_m0": float(np.mean(dens_diff)),
        "meridian_linking": meridian_links,
        "inner_circle_linking": inner,
        "outer_circle_linking": outer,
        "outer_circle_reversed_orientation": outer_flip,
        "outer_circle_uniform_scale_2": outer_scaled,
        "self_linking_m_minus12_to_12": sl_rows,
        "max_abs_SL_error": max(r["abs_err"] for r in sl_rows),
        "gates": {
            "twist_increment_near_m": max(r["abs_err_vs_m"] for r in twist_increments) < 0.05,
            "meridian_near_plus_one": all(abs(r["Lk_C_M"] - 1.0) < 0.05 for r in meridian_links),
            "inner_near_zero": abs(inner) < 0.05,
            "outer_near_plus_one": abs(outer - 1.0) < 0.05,
            "SL_near_m_minus_6": max(r["abs_err"] for r in sl_rows) < 0.05,
            "scale_control_stable": abs(outer_scaled - outer) < 0.05,
            "orientation_flips_sign": outer_flip * outer < 0,
        },
    }


def main() -> None:
    report = run_suite()
    print(json.dumps(report, indent=2, allow_nan=False))
    failed = [k for k, v in report["gates"].items() if not v]
    if failed:
        raise SystemExit(f"numerical gate failures: {failed}")


if __name__ == "__main__":
    main()
