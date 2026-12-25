"""Conditional Hamiltonian Krein-signature & Floquet multiplier stability tracker.

Implements Story 03 (Araya Day & Beenakker, arXiv:2612.36945v1):
- Enforces Story 01's pre-Floquet Kelvin-mode gate (`pre_floquet_kelvin_gate == PASS`)
  before reporting any Ruban-Floquet sweep admission.
- Enforces strict Hamiltonian / symplectic verification (`delta_symp <= tol`)
  before assigning any Krein signature (`NOT_HAMILTONIAN_KREIN_BLOCKED` otherwise).
- Tracks Floquet multipliers mu_j and Krein signatures kappa_j = sgn(Re(-i v^H J v))
  across parameter sweeps (core radius a or twist tau), flags approaching
  opposite-signature pairs, and requires cross-resolution reproducibility before
  emitting `LINEAR_STABILITY_REFUTED_FOR_ORBIT`.
- Strictly separates BEC phonon/RMT self-check references (Eqs. 3.6 & B12) from
  incompressible Euler dynamics (explicit non-transfer boundary).
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any, Callable

import numpy as np
from scipy.linalg import eig, expm

ROOT = Path(__file__).resolve().parents[1]
ADB_PDF_SHA256 = "48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5"
DEFAULT_LEE_EVIDENCE = ROOT / "Integration" / "LeeQ_Vortex_Benchmark_Evidence.json"


def canonical_symplectic_J(d: int) -> np.ndarray:
    """Canonical 2d x 2d skew-symmetric matrix J = [[0, I], [-I, 0]]."""
    I = np.eye(d, dtype=np.float64)
    Z = np.zeros((d, d), dtype=np.float64)
    return np.block([[Z, I], [-I, Z]])


def require_lee_gate(evidence_path: Path | str = DEFAULT_LEE_EVIDENCE) -> dict[str, Any]:
    """Verify that Story 01's Lee Kelvin-mode benchmark gate is PASS."""
    p = Path(evidence_path)
    if not p.is_file():
        return {
            "admitted": False,
            "verdict": "BLOCKED_UPSTREAM_LEE_GATE",
            "reason": f"Missing Story 01 Lee evidence file: {p}",
        }
    data = json.loads(p.read_text(encoding="utf-8"))
    gate = data.get("pre_floquet_kelvin_gate")
    if gate != "PASS":
        return {
            "admitted": False,
            "verdict": "BLOCKED_UPSTREAM_LEE_GATE",
            "reason": f"Story 01 Lee gate is {gate!r}, expected 'PASS'",
        }
    rp = p.resolve()
    rel_str = str(rp.relative_to(ROOT).as_posix()) if rp.is_relative_to(ROOT) else p.as_posix()
    return {
        "admitted": True,
        "verdict": "UPSTREAM_LEE_GATE_PASS",
        "evidence_path": rel_str,
        "lee_checks_passed": int(sum(1 for v in data.get("checks", {}).values() if v)),
        "lee_checks_total": int(len(data.get("checks", {}))),
    }


def check_symplectic_defect(M: np.ndarray, J: np.ndarray, tol: float = 1e-8) -> dict[str, Any]:
    """Check whether real/complex monodromy matrix M preserves skew form J:
    ||M^T J M - J||_F / ||J||_F <= tol (or M^H (-i J) M = -i J)."""
    M = np.asarray(M, dtype=np.complex128)
    J = np.asarray(J, dtype=np.float64)
    G = -1j * J.astype(np.complex128)
    skew_err = float(np.linalg.norm(J.T + J, ord="fro") / max(np.linalg.norm(J, ord="fro"), 1e-30))
    defect = float(np.linalg.norm(M.conj().T @ G @ M - G, ord="fro") / max(np.linalg.norm(G, ord="fro"), 1e-30))
    return {
        "symplectic_defect": defect,
        "skew_defect": skew_err,
        "tol": float(tol),
        "is_symplectic": bool(defect <= tol and skew_err <= tol),
    }


def check_pseudo_hermitian_defect(H: np.ndarray, eta: np.ndarray, tol: float = 1e-8) -> dict[str, Any]:
    """Check continuous-time pseudo-Hermiticity ||H^H eta - eta H||_F / ||eta H||_F <= tol."""
    H = np.asarray(H, dtype=np.complex128)
    eta = np.asarray(eta, dtype=np.complex128)
    herm_err = float(np.linalg.norm(eta.conj().T - eta, ord="fro") / max(np.linalg.norm(eta, ord="fro"), 1e-30))
    scale = max(float(np.linalg.norm(eta @ H, ord="fro")), 1.0)
    defect = float(np.linalg.norm(H.conj().T @ eta - eta @ H, ord="fro") / scale)
    return {
        "pseudo_hermitian_defect": defect,
        "metric_hermitian_defect": herm_err,
        "tol": float(tol),
        "is_pseudo_hermitian": bool(defect <= tol and herm_err <= tol),
    }


def classify_floquet_spectrum(
    M: np.ndarray,
    J: np.ndarray,
    *,
    unit_tol: float = 1e-5,
    symp_tol: float = 1e-8,
    krein_zero_tol: float = 1e-9,
) -> dict[str, Any]:
    """Classify Floquet multipliers and Krein signatures ONLY if M is symplectic."""
    symp = check_symplectic_defect(M, J, tol=symp_tol)
    if not symp["is_symplectic"]:
        return {
            "verdict": "NOT_HAMILTONIAN_KREIN_BLOCKED",
            "symplectic_check": symp,
            "modes": [],
            "rho_floquet": None,
            "max_multiplier_abs": None,
            "off_unit_circle_count": 0,
        }

    G = -1j * np.asarray(J, dtype=np.complex128)
    evals, evecs = eig(np.asarray(M, dtype=np.complex128))
    modes = []
    for k in range(len(evals)):
        mu = complex(evals[k])
        v = evecs[:, k]
        vn = float(np.linalg.norm(v))
        if vn > 0.0:
            v = v / vn
        kn = complex(np.vdot(v, G @ v))
        abs_mu = abs(mu)
        angle = math.atan2(mu.imag, mu.real)
        on_unit = abs(abs_mu - 1.0) <= unit_tol
        if not on_unit:
            sig = 0
        elif kn.real > krein_zero_tol:
            sig = 1
        elif kn.real < -krein_zero_tol:
            sig = -1
        else:
            sig = 0  # degenerate / collision point
        modes.append({
            "mu_real": float(mu.real),
            "mu_imag": float(mu.imag),
            "abs_mu": float(abs_mu),
            "angle": float(angle),
            "on_unit_circle": bool(on_unit),
            "krein_norm_real": float(kn.real),
            "krein_norm_imag": float(kn.imag),
            "krein_signature": int(sig),
        })

    # Sort deterministically by angle then |mu|
    modes.sort(key=lambda m: (round(m["angle"], 8), round(m["abs_mu"], 8)))
    abs_list = [m["abs_mu"] for m in modes]
    rho_fl = float(max(abs(a - 1.0) for a in abs_list)) if abs_list else 0.0
    max_abs = float(max(abs_list)) if abs_list else 0.0
    off_modes = [m for m in modes if not m["on_unit_circle"]]

    # Check reciprocal partner symmetry for every off-unit-circle mode with |mu| > 1
    reciprocal_ok = True
    for m in off_modes:
        if m["abs_mu"] > 1.0 + unit_tol:
            target = 1.0 / m["abs_mu"]
            if not any(abs(o["abs_mu"] - target) <= max(1e-4, 10.0 * unit_tol) for o in off_modes):
                reciprocal_ok = False

    # Flag closest opposite-signature pair on the unit circle (upper half-plane / full circle)
    unit_modes = [m for m in modes if m["on_unit_circle"] and m["krein_signature"] != 0]
    min_opp_gap = math.inf
    opp_pair = None
    for i in range(len(unit_modes)):
        for j in range(i + 1, len(unit_modes)):
            if unit_modes[i]["krein_signature"] * unit_modes[j]["krein_signature"] == -1:
                d_ang = abs(unit_modes[i]["angle"] - unit_modes[j]["angle"])
                d_ang = min(d_ang, 2.0 * math.pi - d_ang)
                if d_ang < min_opp_gap:
                    min_opp_gap = d_ang
                    opp_pair = (unit_modes[i], unit_modes[j])

    verdict = "SPECTRAL_ELLIPTIC_ON_UNIT_CIRCLE"
    if len(off_modes) > 0 and max_abs > 1.0 + unit_tol:
        verdict = "UNSTABLE_PAIR_OFF_UNIT_CIRCLE" if reciprocal_ok else "OFF_UNIT_CIRCLE_UNMATCHED_RECIPROCAL"

    return {
        "verdict": verdict,
        "symplectic_check": symp,
        "rho_floquet": rho_fl,
        "max_multiplier_abs": max_abs,
        "off_unit_circle_count": len(off_modes),
        "reciprocal_partner_verified": bool(reciprocal_ok),
        "min_opposite_signature_angle_gap": float(min_opp_gap) if math.isfinite(min_opp_gap) else None,
        "closest_opposite_signature_pair": opp_pair,
        "modes": modes,
    }


def track_parameter_sweep(
    param_values: list[float],
    monodromy_coarse: Callable[[float], np.ndarray],
    monodromy_fine: Callable[[float], np.ndarray],
    J: np.ndarray,
    *,
    unit_tol: float = 1e-5,
    symp_tol: float = 1e-8,
    repro_rel_tol: float = 1e-2,
) -> dict[str, Any]:
    """Track Krein signatures and Floquet multipliers along a parameter sweep
    (e.g., core radius a or twist tau) at TWO independent discretization levels.
    Emits `LINEAR_STABILITY_REFUTED_FOR_ORBIT` only when a Hamiltonian/symplectic
    off-unit-circle pair is reproducible across both levels."""
    records = []
    any_non_hamiltonian = False
    reproducible_unstable_points = []
    collision_approaches = []

    for val in param_values:
        Mc = monodromy_coarse(float(val))
        Mf = monodromy_fine(float(val))
        sc = classify_floquet_spectrum(Mc, J, unit_tol=unit_tol, symp_tol=symp_tol)
        sf = classify_floquet_spectrum(Mf, J, unit_tol=unit_tol, symp_tol=symp_tol)
        if sc["verdict"] == "NOT_HAMILTONIAN_KREIN_BLOCKED" or sf["verdict"] == "NOT_HAMILTONIAN_KREIN_BLOCKED":
            any_non_hamiltonian = True
            records.append({
                "param": float(val),
                "verdict": "NOT_HAMILTONIAN_KREIN_BLOCKED",
                "coarse": sc,
                "fine": sf,
            })
            continue

        repro_unstable = False
        if (
            sc["verdict"] == "UNSTABLE_PAIR_OFF_UNIT_CIRCLE"
            and sf["verdict"] == "UNSTABLE_PAIR_OFF_UNIT_CIRCLE"
            and sf["reciprocal_partner_verified"]
        ):
            g_c = sc["max_multiplier_abs"] - 1.0
            g_f = sf["max_multiplier_abs"] - 1.0
            rel_diff = abs(g_f - g_c) / max(abs(g_f), 1e-12)
            if rel_diff <= repro_rel_tol:
                repro_unstable = True
                reproducible_unstable_points.append({
                    "param": float(val),
                    "max_abs_mu_coarse": sc["max_multiplier_abs"],
                    "max_abs_mu_fine": sf["max_multiplier_abs"],
                    "growth_rel_diff": float(rel_diff),
                })

        gap = sf["min_opposite_signature_angle_gap"]
        if gap is not None and gap < 0.25:
            collision_approaches.append({"param": float(val), "angle_gap": gap})

        records.append({
            "param": float(val),
            "verdict": "LINEAR_STABILITY_REFUTED_FOR_ORBIT" if repro_unstable else sf["verdict"],
            "reproducible_off_unit_circle": bool(repro_unstable),
            "max_multiplier_abs_fine": sf["max_multiplier_abs"],
            "rho_floquet_fine": sf["rho_floquet"],
            "min_opposite_signature_angle_gap": gap,
            "symplectic_defect_fine": sf["symplectic_check"]["symplectic_defect"],
        })

    if any_non_hamiltonian:
        overall = "NOT_HAMILTONIAN_KREIN_BLOCKED"
    elif len(reproducible_unstable_points) > 0:
        overall = "LINEAR_STABILITY_REFUTED_FOR_ORBIT"
    else:
        overall = "ELLIPTIC_WITHIN_SWEPT_WINDOW"

    return {
        "overall_verdict": overall,
        "reproducible_unstable_count": len(reproducible_unstable_points),
        "reproducible_unstable_points": reproducible_unstable_points,
        "opposite_signature_approaches": collision_approaches,
        "sweep": records,
    }


def canonical_4x4_hamiltonian_monodromy(
    omega1: float,
    omega2: float,
    kappa1: int,
    kappa2: int,
    coupling: float,
    T: float = 1.0,
    steps: int = 0,
) -> np.ndarray:
    """Build an exact 4x4 real symplectic monodromy M = exp(T J S) for two
    harmonic oscillators with Krein signatures kappa1, kappa2 in {+1, -1}:
    H = 0.5 * (kappa1 * omega1 * (q1^2 + p1^2) + kappa2 * omega2 * (q2^2 + p2^2))
        + coupling * (q1 * q2 + p1 * p2).
    When kappa1 * kappa2 == -1, increasing coupling across |omega1 - omega2|/2
    triggers a genuine Hamiltonian Krein collision leaving the unit circle;
    when kappa1 * kappa2 == +1, it produces an avoided crossing on S^1.
    If steps > 0, integrates via symmetric 2nd-order symplectic splitting (Strang)
    for independent cross-resolution reproducibility testing."""
    J = canonical_symplectic_J(2)
    # Ordering: (q1, q2, p1, p2)
    S_diag = np.diag([kappa1 * omega1, kappa2 * omega2, kappa1 * omega1, kappa2 * omega2]).astype(np.float64)
    p_sign = float(kappa1 * kappa2)
    S_cpl = np.array(
        [
            [0.0, coupling, 0.0, 0.0],
            [coupling, 0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, p_sign * coupling],
            [0.0, 0.0, p_sign * coupling, 0.0],
        ],
        dtype=np.float64,
    )
    if steps <= 0:
        return expm(T * (J @ (S_diag + S_cpl)))
    dt = T / steps
    M_half = expm(0.5 * dt * (J @ S_diag))
    M_cpl = expm(dt * (J @ S_cpl))
    M_step = M_half @ M_cpl @ M_half
    return np.linalg.matrix_power(M_step, steps)


def bec_semicircle_reference_check() -> dict[str, Any]:
    """Self-check of Araya Day & Beenakker Eqs. (3.6) and (B12) on the 2x2
    pseudo-Hermitian model. Explicitly NON-TRANSFERABLE to incompressible Euler."""
    w = 0.25 + 0.1j
    abs_w = abs(w)
    E_a = 1.0
    # Verify Eq. B12 semicircle integral: int_{E_a - 2|w|}^{E_a + 2|w|} sqrt(|w|^2 - (E-E_a)^2/4) dE = pi |w|^2
    grid = np.linspace(E_a - 2.0 * abs_w, E_a + 2.0 * abs_w, 4001)
    eta = np.diag([1.0, -1.0]).astype(np.complex128)
    gammas = []
    for E_j in grid:
        H = np.array([[E_j, w], [-w.conjugate(), E_a]], dtype=np.complex128)
        ev = np.linalg.eigvals(H)
        gammas.append(float(np.max(np.abs(ev.imag))))
    integral_num = float(np.trapezoid(gammas, grid))
    integral_exact = math.pi * (abs_w ** 2)
    rel_err = abs(integral_num - integral_exact) / integral_exact

    # Verify Eq. (3.6) conservation n_a + n_pairs = kappa_neg on a (5+1)x(5+1) toy BdG matrix
    N_pos = 5
    rng = np.random.default_rng(2026)
    A_pos = rng.normal(size=(N_pos, N_pos))
    A_pos = 0.5 * (A_pos + A_pos.T) + 2.0 * np.eye(N_pos)
    v_cpl = 0.8 * rng.normal(size=(N_pos, 1))
    E_anom = 2.1
    H_toy = np.block([[A_pos, v_cpl], [-v_cpl.T, np.array([[E_anom]])]]).astype(np.complex128)
    eta_toy = np.diag([1.0] * N_pos + [-1.0]).astype(np.complex128)
    pH_chk = check_pseudo_hermitian_defect(H_toy, eta_toy)
    ev_toy, evec_toy = eig(H_toy)
    n_pairs = sum(1 for z in ev_toy if z.imag > 1e-8)
    n_anom_real = 0
    for k, z in enumerate(ev_toy):
        if abs(z.imag) <= 1e-8:
            kn = complex(np.vdot(evec_toy[:, k], eta_toy @ evec_toy[:, k])).real
            if kn < -1e-8:
                n_anom_real += 1

    return {
        "tag": "BEC_MODEL_REFERENCE_NON_TRANSFERABLE",
        "transfers_to_incompressible_euler": False,
        "eq_B12_semicircle_integral_num": integral_num,
        "eq_B12_semicircle_integral_exact": integral_exact,
        "eq_B12_rel_error": float(rel_err),
        "eq_3p6_pseudo_hermitian_pass": pH_chk["is_pseudo_hermitian"],
        "eq_3p6_n_anom_real": int(n_anom_real),
        "eq_3p6_n_complex_pairs": int(n_pairs),
        "eq_3p6_sum_equals_kappa_1": bool(n_anom_real + n_pairs == 1),
    }


def run_evidence_suite(lee_evidence_path: Path = DEFAULT_LEE_EVIDENCE) -> dict[str, Any]:
    lee_gate = require_lee_gate(lee_evidence_path)
    J4 = canonical_symplectic_J(2)
    couplings = [0.0, 0.05, 0.10, 0.14, 0.18, 0.22, 0.30]

    # Case 1: Opposite-signature Hamiltonian Krein collision (omega1=1.3, omega2=1.0 -> threshold c = 0.15)
    case_collision = track_parameter_sweep(
        couplings,
        lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, -1, c, T=1.0, steps=16),
        lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, -1, c, T=1.0, steps=64),
        J4,
    )

    # Case 2: Same-signature avoided crossing (stays on unit circle S^1 throughout sweep)
    case_same_sig = track_parameter_sweep(
        couplings,
        lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, +1, c, T=1.0, steps=16),
        lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, +1, c, T=1.0, steps=64),
        J4,
    )

    # Case 3: Non-Hamiltonian dissipative negative control (must block Krein classification)
    M_diss = 0.92 * canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, -1, 0.05, T=1.0, steps=0)
    case_non_ham = classify_floquet_spectrum(M_diss, J4)

    # Case 4: BEC model self-check (explicitly non-transferable to Euler)
    bec_ref = bec_semicircle_reference_check()

    checks = {
        "upstream_lee_gate_pass": bool(lee_gate["admitted"]),
        "opposite_signature_collision_refutes_stability": bool(
            case_collision["overall_verdict"] == "LINEAR_STABILITY_REFUTED_FOR_ORBIT"
            and case_collision["reproducible_unstable_count"] == 3
        ),
        "same_signature_stays_elliptic_on_S1": bool(
            case_same_sig["overall_verdict"] == "ELLIPTIC_WITHIN_SWEPT_WINDOW"
            and case_same_sig["reproducible_unstable_count"] == 0
        ),
        "non_hamiltonian_dissipative_blocked": bool(
            case_non_ham["verdict"] == "NOT_HAMILTONIAN_KREIN_BLOCKED"
        ),
        "bec_reference_b12_and_eq3p6_consistent": bool(
            bec_ref["eq_B12_rel_error"] < 1e-4
            and bec_ref["eq_3p6_sum_equals_kappa_1"]
            and not bec_ref["transfers_to_incompressible_euler"]
        ),
    }

    return {
        "schema": "SST-KREIN-FLOQUET-TRACKER-1",
        "source_pdf_sha256": ADB_PDF_SHA256,
        "lean_module": "Verification/HamiltonianKreinStability.lean",
        "kks_symplectic_anchor": "Verification/EulerImpulseReduction.lean",
        "upstream_lee_gate": lee_gate,
        "cases": {
            "opposite_signature_krein_collision": case_collision,
            "same_signature_avoided_crossing": case_same_sig,
            "non_hamiltonian_negative_control": case_non_ham,
            "bec_model_reference_non_transferable": bec_ref,
        },
        "checks": checks,
        "tracker_qualification_gate": "PASS" if all(checks.values()) else "FAIL",
        "epistemic_scope": (
            "Conditional Hamiltonian/symplectic Krein-signature and Floquet stability tracker. "
            "Requires verified symplecticity and Story 01 Lee Kelvin-mode qualification. "
            "Reproducible off-unit-circle pairs refute linear stability ONLY for that specific orbit. "
            "BEC phonon channels and RMT instability probabilities erf(xi) do NOT transfer to "
            "incompressible Euler dynamics."
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lee-evidence", type=Path, default=DEFAULT_LEE_EVIDENCE)
    parser.add_argument(
        "--out",
        type=Path,
        default=ROOT / "Integration" / "KreinFloquetTracker_Evidence.json",
    )
    args = parser.parse_args()
    ev = run_evidence_suite(args.lee_evidence)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(ev, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    n_pass = sum(1 for v in ev["checks"].values() if v)
    print(f"Krein-Floquet tracker gate: {ev['tracker_qualification_gate']} ({n_pass}/{len(ev['checks'])} checks)")


if __name__ == "__main__":
    main()
