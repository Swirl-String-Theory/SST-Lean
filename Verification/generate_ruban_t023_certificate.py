#!/usr/bin/env python3
"""Generate Integration/RubanT023GeometryCertificate.json from the frozen Ruban XYZ."""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p1_discrete_trefoil_campaign import (  # noqa: E402
    circular_index_distance,
    load_xyz,
    polyline_geometry,
    sha256_file,
)

EXPECTED_SHA = "127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89"
BUNDLED_XYZ = ROOT / "Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"
DEFAULT_XYZ = BUNDLED_XYZ if BUNDLED_XYZ.is_file() else (
    ROOT.parent
    / "SST-Workbench/01_research/A_falsifiers/A075_hydrodynamische_resonante_invanging"
    / "A075-v0.2.9/inputs/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"
)


def continuum_envelope(L: float, K: float, h: float, d: float) -> float:
    error_bound = 2.0 + 4.0 * K * h + (L / 2.0) / d + abs(math.log(h / (2.0 * L)))
    return error_bound / (4.0 * math.pi)


def main() -> int:
    xyz = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_XYZ
    pts = load_xyz(xyz)
    pts, tangents, ds, length, h_mesh, _d_min = polyline_geometry(pts)
    n = len(pts)
    dT = np.linalg.norm(np.roll(tangents, -1, axis=0) - tangents, axis=1)
    K_est = float(np.max(dT / np.maximum(ds, 1e-300)))
    h = min(length / 2.0, 0.5 / max(K_est, 1e-12) * 0.99)
    exclude = max(2, int(math.ceil(h / h_mesh)))
    d_far = float("inf")
    for i in range(n):
        for j in range(i + 1, n):
            if circular_index_distance(i, j, n) < exclude:
                continue
            dist = float(np.linalg.norm(pts[j] - pts[i]))
            if 0.0 < dist < d_far:
                d_far = dist
    digest = sha256_file(xyz)
    sha_match = digest == EXPECTED_SHA
    delta = continuum_envelope(length, K_est, h, d_far)
    t034_shift = 2.0 * math.sqrt(delta / math.pi)
    y0 = 1.0 / (2.0 * math.pi)
    cert = {
        "schema_version": 1,
        "theorem_id": "SST_T036",
        "scientific_status": "REFERENCE_NOT_PROMOTED",
        "seed": {
            "name": "RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz",
            "path_bundled": "Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz",
            "path_workbench": str(xyz.as_posix()),
            "sha256": digest,
            "expected_sha256": EXPECTED_SHA,
            "sha_match": sha_match,
            "n_points": n,
            "framework_version": "1.1.2",
            "trajectory_generator_version": "0.4.0",
        },
        "geometry_estimates": {
            "method": "discrete_polyline_from_frozen_xyz",
            "L": length,
            "mesh_h_mean": h_mesh,
            "K_discrete_tangent": K_est,
            "local_window_h": h,
            "Kh": K_est * h,
            "Kh_le_half": K_est * h <= 0.5,
            "far_separation_d": d_far,
            "cutoff_kappa": 1.0,
            "exclude_neighbor_indices": exclude,
            "continuum_remainder_envelope_delta": delta,
            "t034_uniform_shift_bound": t034_shift,
            "target_free_root": y0,
            "precision_radius_capable": False,
            "notes": [
                "K is a discrete tangent difference quotient, not a certified C1 Lipschitz constant of a smooth filament.",
                "d is a discrete chord lower bound excluding near-index neighbors; Separated(h,d) for a smooth lift remains a Lean hypothesis.",
                "DiscreteToSmoothFilamentGap is an explicit unresolved obligation in RubanGeometryCertificate.",
                f"Absolute T023 envelope delta≈{delta:.5f} yields T034 shift≈{t034_shift:.3f} ≫ y0≈{y0:.3f}; insufficient for precision radius closure.",
            ],
        },
        "t023_hypotheses_status": {
            "periodic_arclength_filament": "OPEN_DISCRETIZATION_GAP",
            "unit_tangent_lipschitz": "DISCRETE_ESTIMATE_ONLY",
            "local_window_Kh_le_half": (
                "PASS_ON_DISCRETE_ESTIMATE" if K_est * h <= 0.5 else "FAIL"
            ),
            "far_separation": "DISCRETE_ESTIMATE_ONLY",
            "cutoff_kappa": "FIXED_TO_1",
        },
        "related_artifacts": {
            "p1_summary": "Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/summary.json",
            "lean_module": "SST/FiniteCore/RubanGeometry.lean",
            "remainder_research_spec": "Integration/T035_RemainderBoundResearchSpec.md",
        },
    }
    summary = {
        "sha_match": sha_match,
        "delta": delta,
        "t034_shift": t034_shift,
        "L": length,
        "Kh_le_half": K_est * h <= 0.5,
    }
    print(json.dumps(summary, indent=2))
    if not sha_match:
        print(f"SHA mismatch: got {digest}, expected {EXPECTED_SHA}", file=sys.stderr)
        return 1
    out = ROOT / "Integration/RubanT023GeometryCertificate.json"
    out.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
