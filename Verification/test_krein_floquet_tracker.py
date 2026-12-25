"""Fast, hermetic G6 regression tests for the Hamiltonian Krein-Floquet tracker."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from krein_floquet_tracker import (
    bec_semicircle_reference_check,
    canonical_4x4_hamiltonian_monodromy,
    canonical_symplectic_J,
    check_symplectic_defect,
    classify_floquet_spectrum,
    require_lee_gate,
    track_parameter_sweep,
)


class KreinFloquetTrackerTests(unittest.TestCase):
    def test_opposite_signature_krein_collision_refutes_linear_stability(self):
        J = canonical_symplectic_J(2)
        sweep = track_parameter_sweep(
            [0.05, 0.14, 0.22],
            lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, -1, c, T=1.0, steps=16),
            lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, -1, c, T=1.0, steps=64),
            J,
        )
        self.assertEqual(sweep["overall_verdict"], "LINEAR_STABILITY_REFUTED_FOR_ORBIT")
        # Below threshold (0.05, 0.14): on S^1 with approaching opposite signatures
        self.assertEqual(sweep["sweep"][0]["verdict"], "SPECTRAL_ELLIPTIC_ON_UNIT_CIRCLE")
        self.assertEqual(sweep["sweep"][1]["verdict"], "SPECTRAL_ELLIPTIC_ON_UNIT_CIRCLE")
        self.assertLess(
            sweep["sweep"][1]["min_opposite_signature_angle_gap"],
            sweep["sweep"][0]["min_opposite_signature_angle_gap"],
        )
        # Above threshold (0.22 > 0.15): reproducible off-unit-circle pair
        self.assertEqual(sweep["sweep"][2]["verdict"], "LINEAR_STABILITY_REFUTED_FOR_ORBIT")
        self.assertGreater(sweep["sweep"][2]["max_multiplier_abs_fine"], 1.1)
        self.assertLess(sweep["sweep"][2]["symplectic_defect_fine"], 1e-12)

    def test_same_signature_avoided_crossing_stays_on_unit_circle(self):
        J = canonical_symplectic_J(2)
        sweep = track_parameter_sweep(
            [0.0, 0.15, 0.30],
            lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, +1, c, T=1.0, steps=16),
            lambda c: canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, +1, c, T=1.0, steps=64),
            J,
        )
        self.assertEqual(sweep["overall_verdict"], "ELLIPTIC_WITHIN_SWEPT_WINDOW")
        self.assertEqual(sweep["reproducible_unstable_count"], 0)
        for row in sweep["sweep"]:
            self.assertLess(row["rho_floquet_fine"], 1e-10)

    def test_non_hamiltonian_dissipative_matrix_blocks_krein_analysis(self):
        J = canonical_symplectic_J(2)
        M_diss = 0.90 * canonical_4x4_hamiltonian_monodromy(1.3, 1.0, +1, -1, 0.05, T=1.0, steps=0)
        symp = check_symplectic_defect(M_diss, J)
        self.assertFalse(symp["is_symplectic"])
        spec = classify_floquet_spectrum(M_diss, J)
        self.assertEqual(spec["verdict"], "NOT_HAMILTONIAN_KREIN_BLOCKED")
        self.assertEqual(spec["modes"], [])

    def test_upstream_lee_gate_blocks_on_missing_or_failed_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "missing.json"
            self.assertFalse(require_lee_gate(missing)["admitted"])
            self.assertEqual(require_lee_gate(missing)["verdict"], "BLOCKED_UPSTREAM_LEE_GATE")

            failed = Path(tmp) / "failed.json"
            failed.write_text(json.dumps({"pre_floquet_kelvin_gate": "FAIL"}), encoding="utf-8")
            self.assertFalse(require_lee_gate(failed)["admitted"])

            passed = Path(tmp) / "passed.json"
            passed.write_text(json.dumps({"pre_floquet_kelvin_gate": "PASS", "checks": {"a": True}}), encoding="utf-8")
            self.assertTrue(require_lee_gate(passed)["admitted"])

    def test_bec_reference_checks_marked_non_transferable(self):
        ref = bec_semicircle_reference_check()
        self.assertFalse(ref["transfers_to_incompressible_euler"])
        self.assertLess(ref["eq_B12_rel_error"], 1e-4)
        self.assertTrue(ref["eq_3p6_pseudo_hermitian_pass"])
        self.assertTrue(ref["eq_3p6_sum_equals_kappa_1"])


if __name__ == "__main__":
    unittest.main()
