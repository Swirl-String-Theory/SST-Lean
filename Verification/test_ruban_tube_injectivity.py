"""Fast, hermetic G6 regression tests for separate Ruban T(2,3) and T(2,5)
normal-tube injectivity certificates and overlap rejection."""

from __future__ import annotations

import unittest

import numpy as np

from ruban_tube_injectivity_certifier import (
    RUBAN_T23_FIXTURE,
    RUBAN_T23_FIXTURE_SHA256,
    analyze_seed_geometry,
    compute_polyline_geometry,
    evaluate_core_radius,
    load_xyz_polyline,
    sample_torus_equal_arclength,
    solve_normal_disk_pair_overlap,
)


class RubanTubeInjectivityTests(unittest.TestCase):
    def test_t23_pinned_fixture_local_and_far_arc_certify_and_reject_overlap(self):
        pts, raw_sha, _ = load_xyz_polyline(RUBAN_T23_FIXTURE)
        self.assertEqual(raw_sha, RUBAN_T23_FIXTURE_SHA256)
        # Subsample every 2nd vertex (N=1024) for fast G6 runtime
        summary = analyze_seed_geometry(pts[::2])

        # Local curvature radius (~0.91) and far-arc half-chord (~0.151) both admit a = 0.05
        ev_005 = evaluate_core_radius(summary, 0.05, "thin_tube")
        self.assertEqual(ev_005["verdict"], "CERTIFIED_DISCRETE_EMBEDDED_TUBE")
        self.assertTrue(ev_005["local"]["local_pass"])
        self.assertTrue(ev_005["nonlocal_far_arc"]["far_pass"])
        self.assertFalse(ev_005["overlap_detected"])

        # Certified Lean reach radius 0.140385 passes cleanly
        ev_reach = evaluate_core_radius(summary, 0.140385, "lean_reach")
        self.assertEqual(ev_reach["verdict"], "CERTIFIED_DISCRETE_EMBEDDED_TUBE")

        # Radii above b = 0.154 (0.16 and A047 baseline 0.42) MUST be rejected with an exact overlap witness
        for bad_a in (0.16, 0.42):
            ev_bad = evaluate_core_radius(summary, bad_a, f"overlap_{bad_a}")
            self.assertEqual(ev_bad["verdict"], "REJECTED_OVERLAP")
            self.assertTrue(ev_bad["overlap_detected"])
            w = ev_bad["overlap_witness"]
            self.assertIsNotNone(w)
            self.assertLess(w["overlap_radius"], bad_a)
            self.assertLess(w["plane_mismatch"], 1e-11)
            # Overlap occurs near b = 0.154 across opposite strands (arc sep > 1.0)
            self.assertGreater(w["arc_separation"], 1.0)
            self.assertAlmostEqual(w["overlap_radius"], 0.154, delta=0.005)

    def test_t25_cinquefoil_separate_certificate_and_overlap_rejection(self):
        pts = sample_torus_equal_arclength(2, 5, N=1024, R0=1.0, b=0.154)
        summary = analyze_seed_geometry(pts)

        # Prior 1/40 and upgraded Lean Federer reach 1/20 = 0.05 both pass local + far-arc
        for good_a in (0.025, 0.05):
            ev = evaluate_core_radius(summary, good_a, f"t25_{good_a}")
            self.assertEqual(ev["verdict"], "CERTIFIED_DISCRETE_EMBEDDED_TUBE")
            self.assertTrue(ev["local"]["local_pass"])
            self.assertTrue(ev["nonlocal_far_arc"]["far_pass"])

        # Above b = 0.154 (0.16 and A047 baseline 0.42) MUST be rejected by exact far-arc overlap
        for bad_a in (0.16, 0.42):
            ev_bad = evaluate_core_radius(summary, bad_a, f"t25_bad_{bad_a}")
            self.assertEqual(ev_bad["verdict"], "REJECTED_OVERLAP")
            self.assertTrue(ev_bad["overlap_detected"])
            w = ev_bad["overlap_witness"]
            self.assertIsNotNone(w)
            self.assertLess(w["overlap_radius"], bad_a)
            self.assertLess(w["plane_mismatch"], 1e-11)
            self.assertAlmostEqual(w["overlap_radius"], 0.154, delta=0.005)

    def test_exact_analytic_overlap_witness_at_0_and_pi(self):
        # Verify the exact overlap witness P* = (1, 0, 0) between t=0 and t=pi for both T(2,3) and T(2,5)
        for q in (3, 5):
            pts = sample_torus_equal_arclength(2, q, N=512, R0=1.0, b=0.154)
            geom = compute_polyline_geometry(pts)
            # Index 0 is t=0; index 256 is t=pi by symmetry of equal-arclength torus knots
            i, j = 0, 256
            sol = solve_normal_disk_pair_overlap(
                geom["points"][i], geom["T"][i], geom["N_vec"][i], geom["B_vec"][i],
                geom["points"][j], geom["T"][j], geom["N_vec"][j], geom["B_vec"][j],
            )
            self.assertIsNotNone(sol)
            self.assertAlmostEqual(sol["overlap_radius"], 0.154, places=5)
            self.assertLess(sol["plane_mismatch"], 1e-12)
            self.assertLess(float(np.linalg.norm(np.array(sol["P_star"]) - np.array([1.0, 0.0, 0.0]))), 1e-5)

    def test_local_curvature_rejection_on_unit_circle(self):
        # Unit circle has exact curvature kappa = 1 (local radius 1.0, no far-arc crossing < 2)
        theta = np.linspace(0.0, 2.0 * np.pi, 512, endpoint=False)
        circle = np.stack([np.cos(theta), np.sin(theta), np.zeros_like(theta)], axis=-1)
        summary = analyze_seed_geometry(circle)
        self.assertAlmostEqual(summary["kappa_max"], 1.0, places=3)
        ev_ok = evaluate_core_radius(summary, 0.5, "half_radius")
        self.assertEqual(ev_ok["verdict"], "CERTIFIED_DISCRETE_EMBEDDED_TUBE")
        ev_bad = evaluate_core_radius(summary, 1.05, "exceeds_curvature_radius")
        self.assertNotEqual(ev_bad["verdict"], "CERTIFIED_DISCRETE_EMBEDDED_TUBE")
        self.assertFalse(ev_bad["local"]["local_pass"])


if __name__ == "__main__":
    unittest.main()
