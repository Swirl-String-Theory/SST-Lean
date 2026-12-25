"""Separate geometric normal-tube injectivity certifier for Ruban T(2,3) and T(2,5).

Implements Story 02 (Uyar normal-tube thickness & overlap-rejection boundary):
- Checks BOTH local normal-tube injectivity (curvature radius 1/kappa_max,
  Jacobian margin 1 - a*kappa_max, adjacent normal-plane crossing) AND nonlocal
  far-arc injectivity (minimum far-arc chord, doubly-critical self-distance,
  and an exact normal-disk overlap solver).
- Any demonstrated overlap witness (i, j, u_i, v_i, u_j, v_j, P*) with
  max(r_i, r_j) < a strictly rejects that seed at core radius a
  (`REJECTED_OVERLAP`).
- Produces TWO strictly separate JSON certificates:
  1. Integration/RubanTrefoilTubeCertificate.json (T(2,3))
  2. Integration/RubanCinquefoilTubeCertificate.json (T(2,5) / 5_1)

Epistemic boundary: Uyar's existential linear ropelength bound
`Rop(K) <= C * cr(K)` (PDF SHA-256 2606dccc...) was NOT independently rebuilt
in Lean 4.37.0 (`UYAR_REBUILD = NOT_RUN`) and certifies NO specific Ruban seed,
energy minimum, or twist sector.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.spatial import cKDTree

ROOT = Path(__file__).resolve().parents[1]
UYAR_PDF_SHA256 = "2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951"
RUBAN_T23_FIXTURE = (
    ROOT / "Integration" / "fixtures" / "ruban_t23" / "RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"
)
RUBAN_T23_FIXTURE_SHA256 = "127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89"
DEFAULT_A003_DIR = Path(
    "C:/workspace/projects/SST-Workbench/02_libraries/A_knot_libraries/"
    "A003_Fourier_Knot_Seed_Atlas/A003-v0.1.1/xyz"
)


def file_sha256_raw_and_lf(path: Path) -> tuple[str, str]:
    raw = path.read_bytes()
    lf = raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
    return hashlib.sha256(raw).hexdigest(), hashlib.sha256(lf).hexdigest()


def load_xyz_polyline(path: Path) -> tuple[np.ndarray, str, str]:
    raw_sha, lf_sha = file_sha256_raw_and_lf(path)
    pts = np.loadtxt(path, dtype=np.float64, comments="#")
    if pts.ndim != 2 or pts.shape[1] != 3 or len(pts) < 16:
        raise ValueError(f"Invalid xyz polyline in {path}: shape={pts.shape}")
    # Drop duplicated closing vertex if present
    if np.linalg.norm(pts[0] - pts[-1]) < 1e-12:
        pts = pts[:-1]
    return np.ascontiguousarray(pts, dtype=np.float64), raw_sha, lf_sha


def torus_centerline(p: int, q: int, t: np.ndarray, R0: float = 1.0, b: float = 0.154) -> np.ndarray:
    r = 1.0 + b * np.cos(q * t)
    x = R0 * r * np.cos(p * t)
    y = R0 * r * np.sin(p * t)
    z = R0 * b * np.sin(q * t)
    return np.stack([x, y, z], axis=-1)


def sample_torus_equal_arclength(
    p: int, q: int, N: int = 2048, R0: float = 1.0, b: float = 0.154, fine: int = 32768
) -> np.ndarray:
    t_fine = np.linspace(0.0, 2.0 * math.pi, fine + 1)
    # Exact speed |C'(t)| = R0 * sqrt(p^2 (1 + b cos(qt))^2 + q^2 b^2)
    speed = R0 * np.sqrt((p * (1.0 + b * np.cos(q * t_fine))) ** 2 + (q * b) ** 2)
    dt = (2.0 * math.pi) / fine
    s_cum = np.zeros(fine + 1, dtype=np.float64)
    s_cum[1:] = np.cumsum(0.5 * (speed[:-1] + speed[1:]) * dt)
    L_total = float(s_cum[-1])
    s_targets = np.linspace(0.0, L_total, N, endpoint=False)
    t_eq = np.interp(s_targets, s_cum, t_fine)
    return torus_centerline(p, q, t_eq, R0=R0, b=b)


def compute_polyline_geometry(pts: np.ndarray) -> dict[str, Any]:
    """Compute segment lengths, arclengths, unit tangents, orthonormal normal
    frames (N, B), and discrete Menger curvature for a closed 3D polyline."""
    pts = np.asarray(pts, dtype=np.float64)
    n = len(pts)
    pm = np.roll(pts, 1, axis=0)
    pp = np.roll(pts, -1, axis=0)
    seg_fwd = pp - pts
    seg_bwd = pts - pm
    chord2 = pp - pm
    h_fwd = np.linalg.norm(seg_fwd, axis=1)
    h_bwd = np.linalg.norm(seg_bwd, axis=1)
    h_c2 = np.linalg.norm(chord2, axis=1)

    # Centered unit tangents
    T = chord2 / np.maximum(h_c2[:, None], 1e-30)

    # Menger curvature kappa_i = 2 |a x b| / (|a| |b| |a + b|)
    cross_ab = np.linalg.norm(np.cross(seg_bwd, seg_fwd), axis=1)
    denom = h_bwd * h_fwd * h_c2
    kappa = np.zeros(n, dtype=np.float64)
    valid = denom > 1e-18
    kappa[valid] = 2.0 * cross_ab[valid] / denom[valid]

    # Build orthonormal normal basis (N_i, B_i) spanning T_i^perp
    # Pick a reference vector not parallel to T_i
    ref = np.zeros_like(T)
    use_z = np.abs(T[:, 2]) < 0.9
    ref[use_z, 2] = 1.0
    ref[~use_z, 0] = 1.0
    N_vec = np.cross(T, ref)
    N_vec /= np.maximum(np.linalg.norm(N_vec, axis=1, keepdims=True), 1e-30)
    B_vec = np.cross(T, N_vec)
    B_vec /= np.maximum(np.linalg.norm(B_vec, axis=1, keepdims=True), 1e-30)

    # Cumulative arclength
    s = np.zeros(n, dtype=np.float64)
    s[1:] = np.cumsum(h_fwd[:-1])
    L_total = float(np.sum(h_fwd))

    return {
        "points": pts,
        "N": n,
        "L": L_total,
        "s": s,
        "h_mean": float(np.mean(h_fwd)),
        "h_max": float(np.max(h_fwd)),
        "h_min": float(np.min(h_fwd)),
        "T": T,
        "N_vec": N_vec,
        "B_vec": B_vec,
        "kappa": kappa,
        "kappa_max": float(np.max(kappa)),
    }


def solve_normal_disk_pair_overlap(
    C1: np.ndarray,
    T1: np.ndarray,
    N1: np.ndarray,
    B1: np.ndarray,
    C2: np.ndarray,
    T2: np.ndarray,
    N2: np.ndarray,
    B2: np.ndarray,
) -> dict[str, Any] | None:
    """Find the point P* lying in BOTH normal planes T1.(P-C1)=0 and T2.(P-C2)=0
    that minimizes max(|P - C1|, |P - C2|). Returns None if the two normal
    planes are parallel and disjoint."""
    w = np.cross(T1, T2)
    wn = float(np.linalg.norm(w))
    if wn < 1e-10:
        # Parallel or antiparallel tangents: planes coincide iff T1.(C2 - C1) == 0
        plane_gap = abs(float(np.dot(T1, C2 - C1)))
        if plane_gap > 1e-7:
            return None
        P_star = 0.5 * (C1 + C2)
        # Project exactly onto plane 1 (planes coincide up to plane_gap)
        P_star = P_star - float(np.dot(T1, P_star - C1)) * T1
    else:
        w_hat = w / wn
        mid = 0.5 * (C1 + C2)
        A = np.vstack([T1, T2, w_hat])
        rhs = np.array([float(np.dot(T1, C1)), float(np.dot(T2, C2)), float(np.dot(w_hat, mid))])
        P0 = np.linalg.solve(A, rhs)
        # Parameterize intersection line P(s) = P0 + s * w_hat
        d1_vec = P0 - C1
        d2_vec = P0 - C2
        # Components parallel/perp to w_hat
        s1 = -float(np.dot(d1_vec, w_hat))
        s2 = -float(np.dot(d2_vec, w_hat))
        d1_perp_sq = float(np.dot(d1_vec + s1 * w_hat, d1_vec + s1 * w_hat))
        d2_perp_sq = float(np.dot(d2_vec + s2 * w_hat, d2_vec + s2 * w_hat))
        candidates = [s1, s2]
        if abs(s2 - s1) > 1e-15:
            s_eq = (d2_perp_sq - d1_perp_sq + s2 * s2 - s1 * s1) / (2.0 * (s2 - s1))
            candidates.append(s_eq)
        best_s = min(
            candidates,
            key=lambda s: max(d1_perp_sq + (s - s1) ** 2, d2_perp_sq + (s - s2) ** 2),
        )
        P_star = P0 + best_s * w_hat

    v1 = P_star - C1
    v2 = P_star - C2
    u1, w1 = float(np.dot(v1, N1)), float(np.dot(v1, B1))
    u2, w2 = float(np.dot(v2, N2)), float(np.dot(v2, B2))
    phi1 = C1 + u1 * N1 + w1 * B1
    phi2 = C2 + u2 * N2 + w2 * B2
    r1 = math.hypot(u1, w1)
    r2 = math.hypot(u2, w2)
    return {
        "P_star": [float(x) for x in P_star],
        "u1": u1,
        "v1": w1,
        "r1": r1,
        "u2": u2,
        "v2": w2,
        "r2": r2,
        "overlap_radius": max(r1, r2),
        "plane_mismatch": float(np.linalg.norm(phi1 - phi2)),
    }


def analyze_seed_geometry(pts: np.ndarray) -> dict[str, Any]:
    """Compute intrinsic local curvature radius and nonlocal far-arc separation
    + minimum normal-disk overlap radius for a closed centerline polyline."""
    geom = compute_polyline_geometry(pts)
    P = geom["points"]
    T = geom["T"]
    N_vec = geom["N_vec"]
    B_vec = geom["B_vec"]
    s = geom["s"]
    L = geom["L"]
    n = geom["N"]
    h_max = geom["h_max"]
    kappa_max = geom["kappa_max"]
    r_local = (1.0 / kappa_max) if kappa_max > 0.0 else math.inf

    # Local exclusion window s_loc <= pi/(2*kappa_max) (guaranteed free of local
    # normal-disk intersections whenever a < 1/kappa_max) and <= L/4.
    s_loc = min(L / 4.0, math.pi / (2.0 * max(kappa_max, 1e-6)))
    min_index_gap = max(4, int(math.ceil(s_loc / max(geom["h_min"], 1e-12))))

    # 1. Adjacent normal-plane crossing radius (local discretization check)
    adj_min_r = math.inf
    adj_min_pair = None
    for i in range(n):
        j = (i + 1) % n
        sol = solve_normal_disk_pair_overlap(
            P[i], T[i], N_vec[i], B_vec[i], P[j], T[j], N_vec[j], B_vec[j]
        )
        if sol is not None and sol["plane_mismatch"] < 1e-6 and sol["overlap_radius"] < adj_min_r:
            adj_min_r = sol["overlap_radius"]
            adj_min_pair = (i, j)

    # 2. Global far-arc minimum chord and doubly-critical self-distance via cKDTree
    # Choose search radius large enough to capture global minimum far-arc chord
    # Compute exact minimum far-arc chord on a coarse stride first to set safe query radius
    stride = max(1, n // 256)
    P_sub = P[::stride]
    s_sub = s[::stride]
    diff_sub = P_sub[:, None, :] - P_sub[None, :, :]
    dist_sub = np.linalg.norm(diff_sub, axis=2)
    arc_sub = np.abs(s_sub[:, None] - s_sub[None, :])
    arc_sub = np.minimum(arc_sub, L - arc_sub)
    far_sub = arc_sub >= s_loc
    coarse_far_min = float(np.min(dist_sub[far_sub])) if np.any(far_sub) else math.inf

    query_r = min(max(2.5 * coarse_far_min, 0.5), L / 2.0)
    tree = cKDTree(P)
    pairs = tree.query_pairs(r=query_r, output_type="ndarray")

    far_min_chord = math.inf
    far_min_pair = None
    dcsd_min = math.inf
    dcsd_pair = None
    best_far_overlap: dict[str, Any] | None = None
    best_far_overlap_r = math.inf

    if len(pairs) > 0:
        i_idx = pairs[:, 0]
        j_idx = pairs[:, 1]
        d_arc = np.abs(s[i_idx] - s[j_idx])
        d_arc = np.minimum(d_arc, L - d_arc)
        far_mask = d_arc >= s_loc
        if np.any(far_mask):
            fi = i_idx[far_mask]
            fj = j_idx[far_mask]
            farc = d_arc[far_mask]
            vecs = P[fj] - P[fi]
            dists = np.linalg.norm(vecs, axis=1)
            k_min = int(np.argmin(dists))
            far_min_chord = float(dists[k_min])
            far_min_pair = (int(fi[k_min]), int(fj[k_min]), float(farc[k_min]))

            # Doubly-critical self-distance candidates: nearly orthogonal to both tangents
            unit_v = vecs / np.maximum(dists[:, None], 1e-30)
            c1 = np.abs(np.sum(T[fi] * unit_v, axis=1))
            c2 = np.abs(np.sum(T[fj] * unit_v, axis=1))
            dc_mask = (c1 < 0.05) & (c2 < 0.05)
            if np.any(dc_mask):
                dc_dists = dists[dc_mask]
                dc_i = fi[dc_mask]
                dc_j = fj[dc_mask]
                dc_arc = farc[dc_mask]
                k_dc = int(np.argmin(dc_dists))
                dcsd_min = float(dc_dists[k_dc])
                dcsd_pair = (int(dc_i[k_dc]), int(dc_j[k_dc]), float(dc_arc[k_dc]))

            # Direct normal-disk overlap search over the closest far-arc candidates
            # (plus doubly-critical candidates)
            n_check = min(len(dists), 4000)
            top_idx = np.argpartition(dists, n_check - 1)[:n_check] if len(dists) > n_check else np.arange(len(dists))
            for idx_k in top_idx:
                ii = int(fi[idx_k])
                jj = int(fj[idx_k])
                sol = solve_normal_disk_pair_overlap(
                    P[ii], T[ii], N_vec[ii], B_vec[ii],
                    P[jj], T[jj], N_vec[jj], B_vec[jj],
                )
                if sol is not None and sol["plane_mismatch"] < 1e-6:
                    if sol["overlap_radius"] < best_far_overlap_r:
                        best_far_overlap_r = sol["overlap_radius"]
                        best_far_overlap = {
                            "i": ii,
                            "j": jj,
                            "arc_separation": float(farc[idx_k]),
                            "chord_distance": float(dists[idx_k]),
                            **sol,
                        }

    r_far_conservative = max(0.0, 0.5 * far_min_chord - 0.5 * h_max)
    r_dcsd_half = 0.5 * dcsd_min if math.isfinite(dcsd_min) else math.inf
    r_overlap_min = min(adj_min_r, best_far_overlap_r)

    return {
        "N": n,
        "L": L,
        "h_mean": geom["h_mean"],
        "h_max": h_max,
        "h_min": geom["h_min"],
        "kappa_max": kappa_max,
        "local_curvature_radius": r_local,
        "local_arc_window_s_loc": s_loc,
        "min_index_gap_s_loc": min_index_gap,
        "adjacent_plane_min_overlap_radius": adj_min_r,
        "adjacent_plane_min_pair": list(adj_min_pair) if adj_min_pair is not None else None,
        "far_arc_min_chord": far_min_chord,
        "far_arc_min_pair": list(far_min_pair) if far_min_pair is not None else None,
        "far_arc_conservative_half_chord": r_far_conservative,
        "dcsd_min": dcsd_min if math.isfinite(dcsd_min) else None,
        "dcsd_half": r_dcsd_half if math.isfinite(r_dcsd_half) else None,
        "dcsd_pair": list(dcsd_pair) if dcsd_pair is not None else None,
        "min_far_normal_disk_overlap_radius": best_far_overlap_r if math.isfinite(best_far_overlap_r) else None,
        "min_far_overlap_witness": best_far_overlap,
        "estimated_embedded_tube_radius_upper_bound": r_overlap_min if math.isfinite(r_overlap_min) else None,
        "conservative_certified_discrete_radius": min(r_local * 0.999, r_far_conservative, r_overlap_min),
    }


def evaluate_core_radius(summary: dict[str, Any], a: float, label: str = "") -> dict[str, Any]:
    """Evaluate a prescribed core radius a against BOTH local and nonlocal checks.
    Demonstrated overlap rejects the seed (`REJECTED_OVERLAP`)."""
    r_local = float(summary["local_curvature_radius"])
    adj_r = float(summary["adjacent_plane_min_overlap_radius"])
    r_far_cons = float(summary["far_arc_conservative_half_chord"])
    far_ov = summary["min_far_overlap_witness"]
    far_ov_r = float(summary["min_far_normal_disk_overlap_radius"]) if summary["min_far_normal_disk_overlap_radius"] is not None else math.inf

    kappa_a = float(summary["kappa_max"]) * a
    local_curvature_pass = kappa_a < 1.0
    local_adjacent_pass = a < adj_r
    local_pass = bool(local_curvature_pass and local_adjacent_pass)

    far_chord_pass = bool(a < r_far_cons)
    far_overlap_found = bool(far_ov is not None and far_ov_r < a)
    local_overlap_found = bool(adj_r < a)
    overlap_detected = bool(far_overlap_found or local_overlap_found)
    far_pass = bool(far_chord_pass and not far_overlap_found)

    if overlap_detected:
        verdict = "REJECTED_OVERLAP"
    elif local_pass and far_pass:
        verdict = "CERTIFIED_DISCRETE_EMBEDDED_TUBE"
    elif not local_pass:
        verdict = "REJECTED_LOCAL_CURVATURE_OR_JACOBIAN"
    else:
        verdict = "REJECTED_NONLOCAL_MARGIN"

    return {
        "core_radius_a": float(a),
        "label": label,
        "local": {
            "kappa_max_times_a": kappa_a,
            "jacobian_min_estimate": 1.0 - kappa_a,
            "local_curvature_radius": r_local,
            "adjacent_plane_min_overlap_radius": adj_r,
            "local_pass": local_pass,
        },
        "nonlocal_far_arc": {
            "far_arc_conservative_half_chord": r_far_cons,
            "min_far_normal_disk_overlap_radius": far_ov_r if math.isfinite(far_ov_r) else None,
            "far_chord_pass": far_chord_pass,
            "far_overlap_detected": far_overlap_found,
            "far_pass": far_pass,
        },
        "overlap_detected": overlap_detected,
        "overlap_witness": far_ov if far_overlap_found else None,
        "verdict": verdict,
    }


def certify_trefoil_seeds() -> dict[str, Any]:
    """Generate the dedicated Ruban T(2,3) trefoil geometric tube certificate."""
    radii = [
        (0.017437, "Ruban_xi_healing_scale"),
        (0.05, "Ruban_delta_thin_tube_1_over_20"),
        (0.140385, "Lean_certified_Federer_reach_T23"),
        (0.16, "Above_b_0p154_analytic_overlap"),
        (0.42, "A047_baseline_sigma_0p42_overlap"),
    ]
    seeds_out = []

    # 1. Pinned bundled fixture
    pts_fix, raw_sha, lf_sha = load_xyz_polyline(RUBAN_T23_FIXTURE)
    if raw_sha != RUBAN_T23_FIXTURE_SHA256:
        raise ValueError(f"Pinned T(2,3) fixture SHA mismatch: {raw_sha}")
    geom_fix = analyze_seed_geometry(pts_fix)
    evals_fix = [evaluate_core_radius(geom_fix, a, lbl) for a, lbl in radii]
    seeds_out.append({
        "seed_id": "RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH",
        "source": str(RUBAN_T23_FIXTURE.relative_to(ROOT).as_posix()),
        "sha256_raw": raw_sha,
        "sha256_lf": lf_sha,
        "geometry": geom_fix,
        "radius_evaluations": evals_fix,
    })

    # 2. Analytic T(2,3) equal-arclength N=2048
    pts_ana = sample_torus_equal_arclength(2, 3, N=2048, R0=1.0, b=0.154)
    geom_ana = analyze_seed_geometry(pts_ana)
    evals_ana = [evaluate_core_radius(geom_ana, a, lbl) for a, lbl in radii]
    seeds_out.append({
        "seed_id": "ANALYTIC_T23_R0_1_b_0p154_N2048_EQUAL_ARCLENGTH",
        "source": "analytic_torus_centerline(p=2,q=3,R0=1,b=77/500)",
        "geometry": geom_ana,
        "radius_evaluations": evals_ana,
    })

    return {
        "schema": "SST-UYAR-NORMAL-TUBE-CERTIFICATE-1",
        "topology": "Ruban_T23_Trefoil",
        "knot_type": "3_1 / T(2,3)",
        "source_pdf_sha256": UYAR_PDF_SHA256,
        "uyar_lean_437_rebuild": "NOT_RUN",
        "lean_certificate_module": "Verification/RubanCinquefoilTubularCertificate.lean",
        "lean_certified_reach_radius": 0.140385,
        "lean_certified_overlap_ceiling_b": 0.154,
        "epistemic_boundary": (
            "Separate normal-tube injectivity certificate for Ruban T(2,3) seeds only. "
            "Demonstrated overlap rejects a seed as an embedded vortex tube. "
            "Uyar's existential linear ropelength bound certifies no specific Ruban seed, "
            "energy minimum, or twist sector."
        ),
        "seeds": seeds_out,
    }


def certify_cinquefoil_seeds(a003_dir: Path | None = DEFAULT_A003_DIR) -> dict[str, Any]:
    """Generate the dedicated Ruban T(2,5) cinquefoil geometric tube certificate."""
    radii_t25 = [
        (0.025, "Prior_T25_injective_1_over_40"),
        (0.05, "Lean_certified_Federer_reach_T25_1_over_20"),
        (0.10, "Intermediate_discrete_tube_0p10"),
        (0.16, "Above_b_0p154_analytic_overlap"),
        (0.42, "A047_baseline_sigma_0p42_overlap"),
    ]
    seeds_out = []

    # 1. Analytic T(2,5) N=2048
    pts_2048 = sample_torus_equal_arclength(2, 5, N=2048, R0=1.0, b=0.154)
    geom_2048 = analyze_seed_geometry(pts_2048)
    seeds_out.append({
        "seed_id": "ANALYTIC_T25_R0_1_b_0p154_N2048_EQUAL_ARCLENGTH",
        "source": "analytic_torus_centerline(p=2,q=5,R0=1,b=77/500)",
        "geometry": geom_2048,
        "radius_evaluations": [evaluate_core_radius(geom_2048, a, lbl) for a, lbl in radii_t25],
    })

    # 2. Analytic T(2,5) N=4096 refinement check
    pts_4096 = sample_torus_equal_arclength(2, 5, N=4096, R0=1.0, b=0.154)
    geom_4096 = analyze_seed_geometry(pts_4096)
    seeds_out.append({
        "seed_id": "ANALYTIC_T25_R0_1_b_0p154_N4096_EQUAL_ARCLENGTH",
        "source": "analytic_torus_centerline(p=2,q=5,R0=1,b=77/500)",
        "geometry": geom_4096,
        "radius_evaluations": [
            evaluate_core_radius(geom_4096, a, lbl)
            for a, lbl in [
                (0.025, "Prior_T25_injective_1_over_40"),
                (0.05, "Lean_certified_Federer_reach_T25_1_over_20"),
                (0.16, "Above_b_0p154_analytic_overlap"),
                (0.42, "A047_baseline_sigma_0p42_overlap"),
            ]
        ],
    })

    # 3. Optional read-only audit of A003-v0.1.1 5_1 polyline seeds when present
    optional_workbench = []
    if a003_dir is not None and a003_dir.is_dir():
        for fname in (
            "torus_5_1_direct_uniform_s_polyline_N2400.xyz",
            "torus_5_1_hoste_uniform_s_polyline_N2400.xyz",
        ):
            fpath = a003_dir / fname
            if fpath.is_file():
                pts_wb, raw_sha, lf_sha = load_xyz_polyline(fpath)
                geom_wb = analyze_seed_geometry(pts_wb)
                r_est = float(geom_wb["conservative_certified_discrete_radius"])
                # Test one safe radius (0.5 * r_est) and one overlap radius (1.5 * r_est)
                wb_radii = [
                    (0.05, "Absolute_radius_0p05"),
                    (round(0.5 * r_est, 6), "Half_estimated_safe_radius"),
                    (round(1.5 * max(r_est, 0.05), 6), "Above_estimated_tube_radius_overlap"),
                ]
                optional_workbench.append({
                    "seed_id": fname,
                    "source": "read_only_SST_Workbench_A003_v0.1.1",
                    "sha256_raw": raw_sha,
                    "sha256_lf": lf_sha,
                    "geometry": geom_wb,
                    "radius_evaluations": [evaluate_core_radius(geom_wb, a, lbl) for a, lbl in wb_radii],
                })

    return {
        "schema": "SST-UYAR-NORMAL-TUBE-CERTIFICATE-1",
        "topology": "Ruban_T25_Cinquefoil",
        "knot_type": "5_1 / T(2,5)",
        "source_pdf_sha256": UYAR_PDF_SHA256,
        "uyar_lean_437_rebuild": "NOT_RUN",
        "lean_certificate_module": "Verification/RubanCinquefoilTubularCertificate.lean",
        "lean_certified_reach_radius": 0.05,
        "lean_certified_overlap_ceiling_b": 0.154,
        "epistemic_boundary": (
            "Separate normal-tube injectivity certificate for Ruban T(2,5) / 5_1 seeds only. "
            "Demonstrated overlap rejects a seed as an embedded vortex tube. "
            "Uyar's existential linear ropelength bound certifies no specific Ruban seed, "
            "energy minimum, or twist sector."
        ),
        "seeds": seeds_out,
        "optional_readonly_workbench_a003_seeds": optional_workbench,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--trefoil-out",
        type=Path,
        default=ROOT / "Integration" / "RubanTrefoilTubeCertificate.json",
    )
    parser.add_argument(
        "--cinquefoil-out",
        type=Path,
        default=ROOT / "Integration" / "RubanCinquefoilTubeCertificate.json",
    )
    parser.add_argument(
        "--workbench-a003-dir",
        type=Path,
        default=DEFAULT_A003_DIR,
    )
    args = parser.parse_args()

    trefoil_cert = certify_trefoil_seeds()
    cinquefoil_cert = certify_cinquefoil_seeds(args.workbench_a003_dir)

    args.trefoil_out.parent.mkdir(parents=True, exist_ok=True)
    args.trefoil_out.write_text(json.dumps(trefoil_cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    args.cinquefoil_out.parent.mkdir(parents=True, exist_ok=True)
    args.cinquefoil_out.write_text(json.dumps(cinquefoil_cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    t23_fix = trefoil_cert["seeds"][0]["geometry"]
    t25_2048 = cinquefoil_cert["seeds"][0]["geometry"]
    print(
        f"T(2,3) fixture: r_loc={t23_fix['local_curvature_radius']:.6f}, "
        f"far_half_chord={t23_fix['far_arc_conservative_half_chord']:.6f}, "
        f"min_far_ov={t23_fix['min_far_normal_disk_overlap_radius']:.6f}"
    )
    print(
        f"T(2,5) N=2048:  r_loc={t25_2048['local_curvature_radius']:.6f}, "
        f"far_half_chord={t25_2048['far_arc_conservative_half_chord']:.6f}, "
        f"min_far_ov={t25_2048['min_far_normal_disk_overlap_radius']:.6f}"
    )
    print(f"Optional A003 5_1 seeds audited: {len(cinquefoil_cert['optional_readonly_workbench_a003_seeds'])}")


if __name__ == "__main__":
    main()
