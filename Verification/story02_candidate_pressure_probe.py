#!/usr/bin/env python3
"""Story 02 reproducible candidate pressure-residual probe (exploratory numerical).

Evaluates the exact T064 antipodal normal-strain obstruction functional
    R(t0, th0) = <e_n(t0, th0), v(y+) - v(y-)>
on the support torus boundary Sigma of three pinned Ruban T(2,3) configurations
(all sharing R0 = 1, b = 77/500, a = 28077/400000, aStar = 28077/800000, Gamma = 1):

1. Control (P1 native circular-core): m = 0, eps = 0.
2. Candidate 1 (twistedCandidate, P3 helicity H = -3 sector): m = 3, eps = 0.
3. Candidate 2 (P4A quadrupole-deformed circular-core): m = 0, eps = 3/250 = 0.012, phi0 = 0
   (plus comparison at eps = 0.08, phi0 = 0 and phi0 = pi/4).

Any nonzero antipodal normal strain R(t0, th0) != 0 obstructs all EulerRigidMotion
in SE(3) simultaneously for that boundary geometry (cf. Verification/RubanPressureResidual.lean
and Verification/MaterialEnergyPressure.lean).

This is an exploratory two-resolution deterministic quadrature probe (coarse vs fine);
it is NOT an interval-arithmetic proof certificate.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np


R0 = 1.0
B_PARAM = 77.0 / 500.0
A_TUBE = 28077.0 / 400000.0
A_STAR = 28077.0 / 800000.0
GAMMA = 1.0


def ruban_frame(t: np.ndarray, b: float = B_PARAM):
    """Exact Ruban T(2,3) centerline and orthonormal frame (C, V, N, B, Nt, Bt)."""
    c2, s2 = np.cos(2.0 * t), np.sin(2.0 * t)
    c3, s3 = np.cos(3.0 * t), np.sin(3.0 * t)
    r = R0 + b * c3
    dr = -3.0 * b * s3
    ddr = -9.0 * b * c3

    C = np.stack([r * c2, r * s2, b * s3], axis=-1)
    V = np.stack([dr * c2 - 2.0 * r * s2, dr * s2 + 2.0 * r * c2, 3.0 * b * c3], axis=-1)
    A = np.stack([(ddr - 4.0 * r) * c2 - 4.0 * dr * s2,
                  (ddr - 4.0 * r) * s2 + 4.0 * dr * c2,
                  -9.0 * b * s3], axis=-1)

    spd = np.linalg.norm(V, axis=-1, keepdims=True)
    T = V / spd
    AT = np.sum(A * T, axis=-1, keepdims=True)
    Tt = (A - AT * T) / spd

    N = np.stack([c3 * c2, c3 * s2, s3], axis=-1)
    Nt = np.stack([-3.0 * s3 * c2 - 2.0 * c3 * s2,
                   -3.0 * s3 * s2 + 2.0 * c3 * c2,
                   3.0 * c3], axis=-1)

    B = np.cross(T, N)
    Bt = np.cross(Tt, N) + np.cross(T, Nt)
    return C, V, N, B, Nt, Bt


def quad_mat(eps: float, phi0: float):
    """Area-preserving n=2 quadrupole matrix Psi(eps, phi0) with det = 1."""
    c, s = math.cos(phi0), math.sin(phi0)
    ep, em = math.exp(eps), math.exp(-eps)
    return (
        ep * c * c + em * s * s,
        (ep - em) * c * s,
        ep * s * s + em * c * c,
    )


def eval_antipodal_strain(
    t0: float,
    th0: float,
    m_twist: float,
    eps: float,
    phi0: float,
    n_t: int,
    n_s: int,
    n_phi: int,
):
    """Evaluate <e_n, v(y+) - v(y-)> via exact Piola-pulled-back Biot-Savart quadrature."""
    m11, m12, m22 = quad_mat(eps, phi0)
    im11, im12, im22 = quad_mat(-eps, phi0)

    C0, _, N0, B0, _, _ = ruban_frame(np.array([t0]))
    C0, N0, B0 = C0[0], N0[0], B0[0]

    cth, sth = math.cos(th0), math.sin(th0)
    u0 = A_STAR * (m11 * cth + m12 * sth)
    v0 = A_STAR * (m12 * cth + m22 * sth)
    y_p = C0 + u0 * N0 + v0 * B0
    y_m = C0 - u0 * N0 - v0 * B0

    # Unit outward normal to deformed ellipse: proportional to Psi^{-T} (cos th0, sin th0)
    nu = im11 * cth + im12 * sth
    nv = im12 * cth + im22 * sth
    n_norm = math.hypot(nu, nv)
    e_n = (nu / n_norm) * N0 + (nv / n_norm) * B0

    # Radial bump weights normalized to exact unit cross-sectional flux (Gamma = 1)
    ds = 0.96 / n_s
    s_arr = (np.arange(n_s) + 0.5) * ds
    w_s = np.exp(-1.0 / (1.0 - s_arr * s_arr)) * s_arr * ds
    w_s = w_s / np.sum(w_s)

    dt = 2.0 * math.pi / n_t
    t_arr = t0 + (np.arange(n_t) + 0.5) * dt
    C, V, N, B, Nt, Bt = ruban_frame(t_arr)

    dphi = 2.0 * math.pi / n_phi
    phi_arr = th0 + (np.arange(n_phi) + 0.5) * dphi
    cphi, sphi = np.cos(phi_arr), np.sin(phi_arr)

    # Local disk coordinates (n_s, n_phi)
    r_arr = A_STAR * s_arr[:, None]
    uc = r_arr * cphi[None, :]
    vc = r_arr * sphi[None, :]
    u = m11 * uc + m12 * vc
    v = m12 * uc + m22 * vc

    # Flattened disk grid (M = n_s * n_phi)
    u_f = u.reshape(-1)
    v_f = v.reshape(-1)
    uc_f = uc.reshape(-1)
    vc_f = vc.reshape(-1)
    w_f = np.repeat(w_s, n_phi) * (GAMMA * dt / (4.0 * math.pi * n_phi))

    # For twisted field W = G * (1, -m * vc, m * uc), pushed forward by D(Phi o Psi):
    # (D Psi) (-m vc, m uc) = m * ( -m11 vc + m12 uc, -m12 vc + m22 uc )
    wu_f = m_twist * (-m11 * vc_f + m12 * uc_f)
    wv_f = m_twist * (-m12 * vc_f + m22 * uc_f)

    v_p = 0.0
    v_m = 0.0
    # Loop over t slices to keep memory tiny while vectorizing across disk points
    for i in range(n_t):
        X = C[i] + u_f[:, None] * N[i] + v_f[:, None] * B[i]
        omega_J = (
            V[i]
            + u_f[:, None] * Nt[i]
            + v_f[:, None] * Bt[i]
            + wu_f[:, None] * N[i]
            + wv_f[:, None] * B[i]
        )

        dP = y_p - X
        r2P = np.sum(dP * dP, axis=-1)
        inv3P = 1.0 / (r2P * np.sqrt(r2P))
        cP = np.cross(omega_J, dP)
        v_p += float(np.sum(w_f * (cP @ e_n) * inv3P))

        dM = y_m - X
        r2M = np.sum(dM * dM, axis=-1)
        inv3M = 1.0 / (r2M * np.sqrt(r2M))
        cM = np.cross(omega_J, dM)
        v_m += float(np.sum(w_f * (cM @ e_n) * inv3M))

    return {"v_plus": v_p, "v_minus": v_m, "strain": v_p - v_m}


def main():
    t_start = time.perf_counter()

    probe_points = [
        ("t=0, th=pi/4", 0.0, math.pi / 4.0),
        ("t=pi/6, th=pi/4", math.pi / 6.0, math.pi / 4.0),
        ("t=pi/4, th=pi/4", math.pi / 4.0, math.pi / 4.0),
        ("t=pi/3, th=pi/4", math.pi / 3.0, math.pi / 4.0),
        ("t=pi/6, th=0", math.pi / 6.0, 0.0),
        ("t=pi/6, th=pi/2", math.pi / 6.0, math.pi / 2.0),
    ]

    candidates = [
        {
            "id": "p1_control_m0_eps0",
            "label": "P1 native circular-core control (m=0, eps=0)",
            "m_twist": 0.0,
            "eps": 0.0,
            "phi0": 0.0,
        },
        {
            "id": "candidate1_twisted_m3_eps0",
            "label": "Candidate 1: twistedCandidate circular-core (m=3, H=-3, eps=0)",
            "m_twist": 3.0,
            "eps": 0.0,
            "phi0": 0.0,
        },
        {
            "id": "candidate2_quadrupole_eps0012_phi0",
            "label": "Candidate 2: P4A quadrupole-deformed (m=0, eps=3/250=0.012, phi0=0)",
            "m_twist": 0.0,
            "eps": 3.0 / 250.0,
            "phi0": 0.0,
        },
        {
            "id": "candidate2b_quadrupole_eps008_phi0",
            "label": "Candidate 2b: P4A quadrupole-deformed (m=0, eps=0.08, phi0=0)",
            "m_twist": 0.0,
            "eps": 0.08,
            "phi0": 0.0,
        },
    ]

    coarse = (360, 18, 28)
    fine = (520, 24, 36)

    results = []
    for cand in candidates:
        rows = []
        max_abs_fine = 0.0
        max_abs_diff = 0.0
        for label, t0, th0 in probe_points:
            c = eval_antipodal_strain(t0, th0, cand["m_twist"], cand["eps"], cand["phi0"], *coarse)
            f = eval_antipodal_strain(t0, th0, cand["m_twist"], cand["eps"], cand["phi0"], *fine)
            diff = abs(f["strain"] - c["strain"])
            max_abs_fine = max(max_abs_fine, abs(f["strain"]))
            max_abs_diff = max(max_abs_diff, diff)
            rows.append(
                {
                    "point": label,
                    "t0": round(t0, 6),
                    "th0": round(th0, 6),
                    "strain_coarse": round(c["strain"], 6),
                    "strain_fine": round(f["strain"], 6),
                    "abs_diff": round(diff, 6),
                    "sign_stable": (c["strain"] * f["strain"] > 0) and (abs(f["strain"]) > 5.0 * diff),
                }
            )
        results.append(
            {
                "id": cand["id"],
                "label": cand["label"],
                "parameters": {
                    "R0": R0,
                    "b": B_PARAM,
                    "a": A_TUBE,
                    "aStar": A_STAR,
                    "Gamma": GAMMA,
                    "m_twist": cand["m_twist"],
                    "eps": cand["eps"],
                    "phi0": cand["phi0"],
                    "exp_abs_eps_times_aStar": round(math.exp(abs(cand["eps"])) * A_STAR, 6),
                    "within_injective_tube": math.exp(abs(cand["eps"])) * A_STAR < A_TUBE,
                },
                "max_abs_strain_fine": round(max_abs_fine, 6),
                "max_abs_resolution_diff": round(max_abs_diff, 6),
                "nonzero_residual_detected": any(r["sign_stable"] for r in rows),
                "probes": rows,
            }
        )

    payload = {
        "schema": "sst-story02-candidate-pressure-probe-v1",
        "method": "Deterministic two-resolution Piola Biot-Savart quadrature (exploratory; not interval-certified)",
        "resolutions": {"coarse": list(coarse), "fine": list(fine)},
        "elapsed_s": round(time.perf_counter() - t_start, 2),
        "equilibrium_existence_status": "OPEN",
        "candidates": results,
    }

    out_path = Path("Integration/STORY02_CANDIDATE_PRESSURE_PROBE.json")
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} in {payload['elapsed_s']}s")
    for r in results:
        print(
            f"  {r['id']}: max|strain|={r['max_abs_strain_fine']:.6f}, "
            f"max_diff={r['max_abs_resolution_diff']:.6f}, "
            f"nonzero={r['nonzero_residual_detected']}"
        )


if __name__ == "__main__":
    main()
