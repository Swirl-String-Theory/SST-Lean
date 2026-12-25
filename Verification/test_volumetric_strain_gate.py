"""G6 regression tests for Story 04 (Yang) volumetric maximum-strain resolution gate."""

from __future__ import annotations

import math
import unittest

import numpy as np

from volumetric_strain_gate import (
    EXPECTED_RUBAN_T23_SHA256,
    evaluate_spatial_strain_gate,
    load_pinned_ruban_t23_xyz,
    run_ruban_volumetric_euler,
    run_taylor_green_analytic_control,
    run_yang_zero_vorticity_origin_strain_control,
    symmetric_3x3_abs_eigenvalues_cardano,
)


class VolumetricStrainGateTests(unittest.TestCase):
    def test_cardano_matches_eigvalsh_on_random_symmetric_fields(self) -> None:
        rng = np.random.default_rng(20261220)
        shape = (8, 8, 8)
        s00 = rng.standard_normal(shape)
        s11 = rng.standard_normal(shape)
        s22 = rng.standard_normal(shape)
        s01 = rng.standard_normal(shape)
        s02 = rng.standard_normal(shape)
        s12 = rng.standard_normal(shape)
        # Include exact isotropic (p = 0) and Yang diagonal diag(l, l, -2l) edge cases
        s00[0, 0, 0] = s11[0, 0, 0] = s22[0, 0, 0] = 3.5
        s01[0, 0, 0] = s02[0, 0, 0] = s12[0, 0, 0] = 0.0
        s00[1, 1, 1] = s11[1, 1, 1] = 2.5
        s22[1, 1, 1] = -5.0
        s01[1, 1, 1] = s02[1, 1, 1] = s12[1, 1, 1] = 0.0

        e1, e2, e3 = symmetric_3x3_abs_eigenvalues_cardano(s00, s11, s22, s01, s02, s12)
        op_cardano = np.maximum(np.abs(e1), np.maximum(np.abs(e2), np.abs(e3)))

        mat = np.zeros(shape + (3, 3), dtype=np.float64)
        mat[..., 0, 0] = s00
        mat[..., 1, 1] = s11
        mat[..., 2, 2] = s22
        mat[..., 0, 1] = mat[..., 1, 0] = s01
        mat[..., 0, 2] = mat[..., 2, 0] = s02
        mat[..., 1, 2] = mat[..., 2, 1] = s12
        eig_ref = np.linalg.eigvalsh(mat)
        op_ref = np.max(np.abs(eig_ref), axis=-1)

        self.assertLess(float(np.max(np.abs(op_cardano - op_ref))), 1e-13)
        self.assertAlmostEqual(float(op_cardano[0, 0, 0]), 3.5, places=13)
        self.assertAlmostEqual(float(op_cardano[1, 1, 1]), 5.0, places=13)

    def test_taylor_green_analytic_strain_and_vorticity(self) -> None:
        res = run_taylor_green_analytic_control(N=16)
        self.assertTrue(res["pass"])
        self.assertAlmostEqual(res["computed_omega_max"], 2.0, places=12)
        self.assertAlmostEqual(res["computed_strain_op_max"], 1.0, places=12)
        self.assertAlmostEqual(res["computed_strain_frob_max"], math.sqrt(2.0), places=12)
        self.assertLess(res["strain_trace_max"], 1e-12)
        self.assertLess(res["cardano_vs_eigvalsh_max_err"], 1e-13)

    def test_yang_zero_vorticity_origin_strain_amplification(self) -> None:
        res = run_yang_zero_vorticity_origin_strain_control(N=24, L=6.0)
        self.assertTrue(res["pass"])
        self.assertTrue(res["all_zero_origin_vorticity"])
        self.assertTrue(res["all_zero_origin_skew"])
        self.assertTrue(res["all_diag_ratio_minus_2"])
        self.assertTrue(res["strictly_amplifies_strain_at_fixed_omega_inf"])

    def test_spatial_resolution_gate_verdict_cases(self) -> None:
        # Case 1: vorticity converges, strain fails -> UNDECIDED_UNCONVERGED_STRAIN
        runs_unconv_strain = [
            {"N": 32, "omega_max": 5.00, "bkm_integral": 0.0500, "strain_op_max": 2.00, "strain_integral": 0.020},
            {"N": 48, "omega_max": 5.04, "bkm_integral": 0.0504, "strain_op_max": 2.80, "strain_integral": 0.028},
            {"N": 64, "omega_max": 5.05, "bkm_integral": 0.0505, "strain_op_max": 4.20, "strain_integral": 0.042},
        ]
        g1 = evaluate_spatial_strain_gate(runs_unconv_strain, rel_tol=0.02)
        self.assertEqual(g1["verdict"], "UNDECIDED_UNCONVERGED_STRAIN")
        self.assertTrue(g1["vorticity_converged"])
        self.assertFalse(g1["strain_converged"])
        self.assertFalse(g1["core_stability_decided"])
        self.assertFalse(g1["proves_trefoil_singularity"])

        # Case 2: both converge monotonically -> RESOLVED_WITHIN_HORIZON
        runs_resolved = [
            {"N": 32, "omega_max": 5.00, "bkm_integral": 0.0500, "strain_op_max": 2.00, "strain_integral": 0.0200},
            {"N": 48, "omega_max": 5.04, "bkm_integral": 0.0504, "strain_op_max": 2.04, "strain_integral": 0.0204},
            {"N": 64, "omega_max": 5.05, "bkm_integral": 0.0505, "strain_op_max": 2.05, "strain_integral": 0.0205},
        ]
        g2 = evaluate_spatial_strain_gate(runs_resolved, rel_tol=0.02)
        self.assertEqual(g2["verdict"], "RESOLVED_WITHIN_HORIZON")
        self.assertTrue(g2["core_stability_decided"])
        self.assertFalse(g2["proves_trefoil_singularity"])

        # Case 3: strain converges, vorticity diverges -> UNDECIDED_UNCONVERGED_VORTICITY
        runs_unconv_vort = [
            {"N": 32, "omega_max": 5.00, "bkm_integral": 0.0500, "strain_op_max": 2.00, "strain_integral": 0.0200},
            {"N": 48, "omega_max": 7.00, "bkm_integral": 0.0700, "strain_op_max": 2.04, "strain_integral": 0.0204},
            {"N": 64, "omega_max": 10.50, "bkm_integral": 0.1050, "strain_op_max": 2.05, "strain_integral": 0.0205},
        ]
        g3 = evaluate_spatial_strain_gate(runs_unconv_vort, rel_tol=0.02)
        self.assertEqual(g3["verdict"], "UNDECIDED_UNCONVERGED_VORTICITY")
        self.assertFalse(g3["proves_trefoil_singularity"])

    def test_ruban_volumetric_euler_smoke(self) -> None:
        pts, sha = load_pinned_ruban_t23_xyz()
        self.assertEqual(sha, EXPECTED_RUBAN_T23_SHA256)
        run = run_ruban_volumetric_euler(pts, N=16, L=6.0, sigma=0.55, T=0.001, dt=0.0005)
        self.assertLess(run["div_max"], 1e-13)
        self.assertLess(run["strain_trace_max"], 1e-13)
        self.assertLess(run["energy_rel_drift"], 1e-6)
        self.assertGreater(run["strain_op_max"], 0.0)
        self.assertGreater(run["strain_integral"], 0.0)
        self.assertLessEqual(run["strain_op_max"], run["strain_frob_max"] + 1e-12)


if __name__ == "__main__":
    unittest.main()
