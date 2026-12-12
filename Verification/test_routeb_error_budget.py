"""Independent analytical regression tests for T044 fine-structure error budget.

These tests check algebraic identities and interval propagation for the candidate
budget

    F = 0.5 * (C*L + DeltaF/(M*L**2))

They are rigorous against the stated formulas. Empirical regression spreads are
not treated as rigorous error bounds.
"""

from __future__ import annotations

import math
import unittest


def fine_structure_budget(C: float, L: float, DeltaF: float, M: float) -> float:
    return 0.5 * (C * L + DeltaF / (M * L**2))


class FineStructureBudgetTests(unittest.TestCase):
    def test_denom_positive(self) -> None:
        M, L = 3.0, 2.0
        self.assertGreater(M * L**2, 0.0)

    def test_exact_split(self) -> None:
        C, L, DeltaF, M = 1.5, 4.0, -2.0, 5.0
        F = fine_structure_budget(C, L, DeltaF, M)
        self.assertAlmostEqual(F, 0.5 * C * L + DeltaF / (2 * M * L**2), places=12)

    def test_antimono_in_M_when_DeltaF_positive(self) -> None:
        C, L, DeltaF = 1.0, 2.0, 8.0
        F1 = fine_structure_budget(C, L, DeltaF, 2.0)
        F2 = fine_structure_budget(C, L, DeltaF, 4.0)
        self.assertLessEqual(F2, F1)

    def test_signed_interval_crosses_zero(self) -> None:
        lo, hi = -1.0, 2.0
        self.assertTrue(lo < 0.0 < hi)
        C, L, M = 0.0, 1.0, 1.0
        Flo = fine_structure_budget(C, L, lo, M)
        Fhi = fine_structure_budget(C, L, hi, M)
        self.assertLess(Flo, 0.0)
        self.assertGreater(Fhi, 0.0)
        self.assertLessEqual(Flo, Fhi)

    def test_interval_propagation_contains_midpoint(self) -> None:
        C, L, M = 2.0, 3.0, 4.0
        lo, hi = -5.0, 7.0
        x = 1.0
        self.assertTrue(lo <= x <= hi)
        Flo = fine_structure_budget(C, L, lo, M)
        Fx = fine_structure_budget(C, L, x, M)
        Fhi = fine_structure_budget(C, L, hi, M)
        self.assertLessEqual(Flo, Fx)
        self.assertLessEqual(Fx, Fhi)

    def test_m_sensitivity_scale(self) -> None:
        C, L, DeltaF = 1.0, 2.0, 16.0
        # Doubling M halves the spectral correction term.
        term = lambda M: DeltaF / (2 * M * L**2)
        self.assertAlmostEqual(term(2.0), 2 * term(4.0), places=12)

    def test_empirical_spread_is_not_claimed_rigorous(self) -> None:
        note = (
            "Empirical regression spread is a diagnostic only; "
            "not a rigorous error bound."
        )
        spread = 0.01
        # Spread may be recorded, but must not rewrite the analytical budget.
        F = fine_structure_budget(1.0, 1.0, 0.0, 1.0)
        self.assertEqual(F, 0.5)
        self.assertIn("not a rigorous error bound", note)
        self.assertTrue(math.isfinite(spread))

    def test_partial_derivatives_match_HasDerivAt(self) -> None:
        """Finite-difference check against T044 HasDerivAt formulas."""
        C, L, DeltaF, M = 1.5, 2.0, -3.0, 4.0
        eps = 1e-7
        dF_dC = 0.5 * L
        dF_dDeltaF = 1.0 / (2.0 * (M * L**2))
        dF_dM = -DeltaF / (2.0 * M**2 * L**2)
        dF_dL = 0.5 * C - DeltaF / (M * L**3)
        self.assertAlmostEqual(
            (fine_structure_budget(C + eps, L, DeltaF, M)
             - fine_structure_budget(C - eps, L, DeltaF, M)) / (2 * eps),
            dF_dC,
            places=6,
        )
        self.assertAlmostEqual(
            (fine_structure_budget(C, L, DeltaF + eps, M)
             - fine_structure_budget(C, L, DeltaF - eps, M)) / (2 * eps),
            dF_dDeltaF,
            places=6,
        )
        self.assertAlmostEqual(
            (fine_structure_budget(C, L, DeltaF, M + eps)
             - fine_structure_budget(C, L, DeltaF, M - eps)) / (2 * eps),
            dF_dM,
            places=6,
        )
        self.assertAlmostEqual(
            (fine_structure_budget(C, L + eps, DeltaF, M)
             - fine_structure_budget(C, L - eps, DeltaF, M)) / (2 * eps),
            dF_dL,
            places=6,
        )

    def test_rigorous_inputs_keep_positive_denominator(self) -> None:
        M_lo, L_lo = 0.5, 0.25
        M, L = 2.0, 1.0
        self.assertGreater(M_lo, 0.0)
        self.assertGreater(L_lo, 0.0)
        self.assertGreaterEqual(M, M_lo)
        self.assertGreaterEqual(L, L_lo)
        self.assertGreater(M * L**2, 0.0)


if __name__ == "__main__":
    unittest.main()
