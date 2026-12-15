"""RC6.4 numerical diagnostics for Ruban chord / curvature / reach.

Independent binary64 checks against Lean identities. Dense sampling cannot replace
the global mathematical proof. Scientific status: EXPLORATORY_NOT_CERTIFIED.
"""

from __future__ import annotations

import json
import math
from typing import Iterable

import numpy as np


CERTIFIED = 0.140385
DELTA = 0.2
BS = (0.150, 0.152, 0.154, 0.156)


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


def acceleration(R0: float, b: float, t: np.ndarray) -> np.ndarray:
    """Closed-form Amendment D acceleration in cylindrical basis."""
    er = np.column_stack((np.cos(2 * t), np.sin(2 * t), np.zeros_like(t)))
    ephi = np.column_stack((-np.sin(2 * t), np.cos(2 * t), np.zeros_like(t)))
    ez = np.column_stack((np.zeros_like(t), np.zeros_like(t), np.ones_like(t)))
    c3, s3 = np.cos(3 * t), np.sin(3 * t)
    return (
        -(R0 * (4 + 13 * b * c3))[:, None] * er
        - (R0 * (12 * b * s3))[:, None] * ephi
        - (R0 * (9 * b * s3))[:, None] * ez
    )


def chord_sq_exact(R0: float, b: float, s: np.ndarray, t: np.ndarray) -> np.ndarray:
    d = s - t
    rs = 1 + b * np.cos(3 * s)
    rt = 1 + b * np.cos(3 * t)
    return R0**2 * (
        4 * b**2 * np.sin(1.5 * d) ** 2 + 4 * rs * rt * np.sin(d) ** 2
    )


def finite_diff_velocity(R0: float, b: float, t: np.ndarray, h: float = 1e-6) -> np.ndarray:
    return (centerline(R0, b, t + h) - centerline(R0, b, t - h)) / (2 * h)


def finite_diff_acceleration(R0: float, b: float, t: np.ndarray, h: float = 1e-6) -> np.ndarray:
    return (velocity(R0, b, t + h) - velocity(R0, b, t - h)) / (2 * h)


def region_thresholds(b: float) -> dict:
    """Region thresholds matching Lean RC6.4 vs sharper analytical candidates.

    The kernel-checked near-region proof uses the weaker double-MVT estimate
    `|f(h)| ≤ M h²` (not Taylor with factor 1/2). Formal near threshold:

        (99/50)² (1-b)² / (2 (4+15b))

    Intermediate / antipodal formal certificates use the rational Lean forms
    `(19/100)(1-b)` and `(191/200) b`. Sharper plan-table candidates are reported
    separately and are **not** claimed kernel-checked.
    """
    near_coeff = 2 * (1 - b) * (1 - DELTA**2 / 6)
    accel_D = 4 + 15 * b
    accel_fallback = 4 + 22 * b
    # Formal (kernel-checked) near: squared chord coeff (99/50)(1-b) over 2 M
    near_formal_double_mvt = ((99 / 50) * (1 - b)) ** 2 / (2 * accel_D)
    intermediate_formal = (19 / 100) * (1 - b)
    antipodal_formal = (191 / 200) * b
    # Sharper analytical candidates (not the Lean near proof)
    near_sharper_taylor_D = near_coeff**2 / accel_D
    near_sharper_taylor_fallback = near_coeff**2 / accel_fallback
    intermediate_plan_candidate = (1 - b) * (DELTA - DELTA**3 / 6)
    antipodal_plan_candidate = b * (1 - (1.5 * DELTA) ** 2 / 2)
    formal = (near_formal_double_mvt, intermediate_formal, antipodal_formal)
    return {
        "b": b,
        "near_chord_coeff_plan": near_coeff,
        "accel_D": accel_D,
        "accel_fallback_4_22b": accel_fallback,
        "near_radius_formal_double_mvt": near_formal_double_mvt,
        "intermediate_formal_half_chord": intermediate_formal,
        "antipodal_formal_half_chord": antipodal_formal,
        "near_radius_sharper_taylor_D": near_sharper_taylor_D,
        "near_radius_sharper_taylor_fallback": near_sharper_taylor_fallback,
        "intermediate_plan_candidate": intermediate_plan_candidate,
        "antipodal_plan_candidate": antipodal_plan_candidate,
        "certified": CERTIFIED,
        "formal_all_exceed_certified": all(v > CERTIFIED for v in formal),
        # Backward-compatible alias: gate uses formal (kernel-checked) thresholds.
        "all_exceed_certified": all(v > CERTIFIED for v in formal),
        "note": (
            "formal_* match RubanReach.lean double-MVT / rational certificates; "
            "sharper_* / plan candidates are analytical only, not kernel-checked"
        ),
    }


def sample_nearest_point_check(R0: float, b: float, n: int = 512, trials: int = 200) -> dict:
    """Sample random normals with ||n|| < CERTIFIED*R0 and check unique nearest among grid."""
    rng = np.random.default_rng(0)
    t_grid = np.linspace(0.0, 2 * np.pi, n, endpoint=False)
    C = centerline(R0, b, t_grid)
    V = velocity(R0, b, t_grid)
    fails = 0
    max_gap = 0.0
    for _ in range(trials):
        i = int(rng.integers(0, n))
        # random vector in normal plane to V[i]
        raw = rng.normal(size=3)
        raw = raw - np.dot(raw, V[i]) / np.dot(V[i], V[i]) * V[i]
        nrm = np.linalg.norm(raw)
        if nrm < 1e-15:
            continue
        nvec = (0.99 * CERTIFIED * R0) * (raw / nrm)
        x = C[i] + nvec
        dists = np.linalg.norm(C - x[None, :], axis=1)
        j = int(np.argmin(dists))
        # unique among discrete samples: nearest index should be i (or periodic equal)
        gap = float(np.partition(dists, 1)[1] - dists[j])
        max_gap = max(max_gap, gap)
        if j != i:
            fails += 1
    return {
        "grid": n,
        "trials": trials,
        "nearest_index_mismatches": fails,
        "max_second_gap": max_gap,
        "pass": fails == 0,
    }


def run_suite(R0: float = 1.0, n: int = 2048) -> dict:
    t = np.linspace(0.0, 2 * np.pi, n, endpoint=False)
    reports = []
    for b in BS:
        C = centerline(R0, b, t)
        V = velocity(R0, b, t)
        A = acceleration(R0, b, t)
        Vfd = finite_diff_velocity(R0, b, t)
        Afd = finite_diff_acceleration(R0, b, t)
        # chord identity on random pairs
        rng = np.random.default_rng(int(1000 * b))
        idx = rng.integers(0, n, size=(400, 2))
        s = t[idx[:, 0]]
        u = t[idx[:, 1]]
        chord_num = np.sum((centerline(R0, b, s) - centerline(R0, b, u)) ** 2, axis=1)
        chord_ex = chord_sq_exact(R0, b, s, u)
        speed = np.linalg.norm(V, axis=1)
        accel = np.linalg.norm(A, axis=1)
        curv_proxy = accel / np.maximum(speed**2, 1e-30)
        kappa_D = (4 + 15 * b) / (4 * (1 - b) ** 2 * R0)
        kappa_rational = (198125 / 89042) / R0
        # seam approach: |s-t|->0 and |s-t|->pi
        seam = np.array([1e-4, 1e-3, math.pi - 1e-3, math.pi - 1e-4])
        s0 = np.zeros_like(seam)
        chord_seam = np.sqrt(chord_sq_exact(R0, b, s0, seam))
        thresh = region_thresholds(b)
        nearest = sample_nearest_point_check(R0, b)
        reports.append(
            {
                "b": b,
                "max_abs_velocity_fd_error": float(np.max(np.linalg.norm(V - Vfd, axis=1))),
                "max_abs_acceleration_fd_error": float(np.max(np.linalg.norm(A - Afd, axis=1))),
                "max_abs_chord_identity_error": float(np.max(np.abs(chord_num - chord_ex))),
                "min_speed": float(np.min(speed)),
                "speed_lower_bound": 2 * (1 - b) * R0,
                "max_accel": float(np.max(accel)),
                "accel_bound_D": (4 + 15 * b) * R0,
                "max_curvature_proxy": float(np.max(curv_proxy)),
                "curvature_bound_D": kappa_D,
                "curvature_bound_rational_window": kappa_rational,
                "curvature_proxy_le_D": bool(np.max(curv_proxy) <= kappa_D + 1e-9),
                "region_thresholds": thresh,
                "seam_chords": chord_seam.tolist(),
                "nearest_point_sample": nearest,
            }
        )

    gates = {
        "derivatives_match_fd": all(
            r["max_abs_velocity_fd_error"] < 1e-6 and r["max_abs_acceleration_fd_error"] < 1e-5
            for r in reports
        ),
        "chord_identity": all(r["max_abs_chord_identity_error"] < 1e-10 for r in reports),
        "speed_accel_curvature_bounds": all(
            r["min_speed"] >= r["speed_lower_bound"] - 1e-12
            and r["max_accel"] <= r["accel_bound_D"] + 1e-10
            and r["curvature_proxy_le_D"]
            for r in reports
        ),
        "region_thresholds_exceed_certified": all(
            r["region_thresholds"]["all_exceed_certified"] for r in reports
        ),
        "sampled_nearest_point": all(r["nearest_point_sample"]["pass"] for r in reports),
    }
    return {
        "scope": "binary64 diagnostics for RC6.4 reach; no numerical error certificate",
        "scientific_status": "EXPLORATORY_NOT_CERTIFIED",
        "R0": R0,
        "certified_reach_over_R0": CERTIFIED,
        "note": (
            "Lower bound only; not claimed exact reach. Dense sampling validates Lean identities. "
            "Region threshold gates use formal double-MVT / rational certificates, not sharper Taylor candidates."
        ),
        "amplitudes": list(BS),
        "reports": reports,
        "gates": gates,
        "backend": "reference CPU binary64",
    }


def validate_report(report: dict) -> None:
    required = {
        "derivatives_match_fd",
        "chord_identity",
        "speed_accel_curvature_bounds",
        "region_thresholds_exceed_certified",
        "sampled_nearest_point",
    }
    gates = report.get("gates", {})
    missing = required - set(gates)
    if missing:
        raise ValueError(f"RC6.4 reach report missing gates: {sorted(missing)}")
    failed = [k for k in required if not gates[k]]
    if failed:
        raise ValueError(f"RC6.4 reach numerical gate failures: {failed}")
    if abs(float(report.get("certified_reach_over_R0", 0.0)) - CERTIFIED) > 1e-12:
        raise ValueError("RC6.4 reach report certified constant mismatch")


def main() -> None:
    report = run_suite()
    print(json.dumps(report, indent=2, allow_nan=False))
    validate_report(report)


if __name__ == "__main__":
    main()
