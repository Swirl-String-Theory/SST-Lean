"""CPU smoke: Gauss linking of T(p,q) centerline against its tube meridian.

Estimates Lk(C, M_ε) for the outer-equator normal circle. Pre-registered gate:
|Lk - 1| ≤ 0.05 on the finest grid for each listed (p,q) specimen.
Not a Lean proof. EXPLORATORY_NOT_CERTIFIED.
"""

from __future__ import annotations

import json
import math
import platform

import numpy as np

from rc63_twist_meridian_sl_numerical import gauss_link


SPECIMENS = ((2, 3), (3, 5), (4, 5), (3, 2), (5, 4), (1, 8))
R0, B = 1.0, 0.22
ORDERS = (1024, 2048, 4096)
EPS_FRAC = 0.6
TOL = 0.05


def centerline(p: int, q: int, t: np.ndarray) -> np.ndarray:
    cp, sp = np.cos(p * t), np.sin(p * t)
    cq, sq = np.cos(q * t), np.sin(q * t)
    r = R0 * (1 + B * cq)
    return np.column_stack((r * cp, r * sp, R0 * B * sq))


def velocity(p: int, q: int, t: np.ndarray) -> np.ndarray:
    cp, sp = np.cos(p * t), np.sin(p * t)
    cq, sq = np.cos(q * t), np.sin(q * t)
    r = R0 * (1 + B * cq)
    rp = -R0 * B * q * sq
    return np.column_stack(
        (rp * cp - p * r * sp, rp * sp + p * r * cp, R0 * B * q * cq)
    )


def native_normal(p: int, q: int, t: np.ndarray) -> np.ndarray:
    cp, sp = np.cos(p * t), np.sin(p * t)
    cq, sq = np.cos(q * t), np.sin(q * t)
    return np.column_stack((cq * cp, cq * sp, sq))


def unit_tangent(p: int, q: int, t: np.ndarray) -> np.ndarray:
    v = velocity(p, q, t)
    return v / np.linalg.norm(v, axis=1, keepdims=True)


def binormal(p: int, q: int, t: np.ndarray) -> np.ndarray:
    return np.cross(unit_tangent(p, q, t), native_normal(p, q, t))


def meridian(p: int, q: int, eps: float, phi: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    t0 = np.array([0.0])
    P = centerline(p, q, t0)[0]
    N = native_normal(p, q, t0)[0]
    Bvec = binormal(p, q, t0)[0]
    pos = P + eps * (np.cos(phi)[:, None] * N + np.sin(phi)[:, None] * Bvec)
    tan = eps * (-np.sin(phi)[:, None] * N + np.cos(phi)[:, None] * Bvec)
    return pos, tan


def main() -> int:
    # Safe width proxy: R0 * min(B/2, (1-B)^2/10) as in Ruban smoke.
    safe = R0 * min(B / 2.0, (1.0 - B) ** 2 / 10.0)
    eps = EPS_FRAC * safe
    rows = []
    for p, q in SPECIMENS:
        estimates = []
        for n in ORDERS:
            t = np.linspace(0.0, 2 * math.pi, n, endpoint=False)
            C, Ct = centerline(p, q, t), velocity(p, q, t)
            M, Mt = meridian(p, q, eps, t)
            estimates.append(gauss_link(C, Ct, M, Mt))
        rows.append(
            {
                "p": p,
                "q": q,
                "eps": eps,
                "estimates": estimates,
                "fine_error_vs_one": abs(estimates[-1] - 1.0),
                "refinement_difference": abs(estimates[-1] - estimates[-2]),
            }
        )
    passed = all(row["fine_error_vs_one"] <= TOL for row in rows)
    print(
        json.dumps(
            {
                "status": "PASS" if passed else "FAIL",
                "backend": "CPU binary64",
                "python": platform.python_version(),
                "numpy": np.__version__,
                "R0": R0,
                "b": B,
                "eps": eps,
                "orders": ORDERS,
                "tolerance": TOL,
                "cases": rows,
                "cpp": "NOT_RUN",
                "intel_arc": "NOT_RUN",
                "cuda": "NOT_RUN",
            },
            indent=2,
            allow_nan=False,
        )
    )
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
