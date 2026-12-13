"""Analytical/numerical regressions for the unit-circle E_norm formulas (RC2 P1).

Exact closed form:

    E_exact(a) = [log((2 + sqrt(4 - a^2))/a) - sqrt(4 - a^2)] / (4*pi)
                 for 0 < a < 2

Asymptotic truncation through a^2:

    E_a2(a) = [log(4/a) - 2 + 3*a^2/16] / (4*pi)
"""

from __future__ import annotations

import math
import unittest
from unit_circle_quadrature import comparison


def e_exact(a: float) -> float:
    return (math.log((2.0 + math.sqrt(4.0 - a * a)) / a) - math.sqrt(4.0 - a * a)) / (
        4.0 * math.pi
    )


def e_through_a2(a: float) -> float:
    return (math.log(4.0 / a) - 2.0 + 3.0 * a * a / 16.0) / (4.0 * math.pi)


def e_leading(a: float) -> float:
    return (math.log(4.0 / a) - 2.0) / (4.0 * math.pi)


def chord(theta: float) -> float:
    return 2.0 * abs(math.sin(theta / 2.0))


class UnitCircleEnergyTests(unittest.TestCase):
    def test_independent_cartesian_quadrature(self) -> None:
        result = comparison()
        self.assertEqual(result["status"], "PASS", result["cases"])

    def test_chord_identity_samples(self) -> None:
        for theta in (0.0, 0.1, math.pi / 2, math.pi, -0.3):
            # Chord of unit circle between angles 0 and theta.
            dx = math.cos(theta) - 1.0
            dy = math.sin(theta)
            self.assertAlmostEqual(math.hypot(dx, dy), chord(theta), places=12)

    def test_exact_finite_on_open_interval(self) -> None:
        for a in (0.01, 0.1, 0.5, 1.0, 1.5, 1.9):
            val = e_exact(a)
            self.assertTrue(math.isfinite(val))

    def test_asymptotic_matches_exact_for_small_a(self) -> None:
        a = 1e-3
        # Through a^2 truncation should track exact within O(a^4).
        self.assertAlmostEqual(e_exact(a), e_through_a2(a), places=6)

    def test_a2_correction_term(self) -> None:
        a = 0.2
        self.assertAlmostEqual(
            e_through_a2(a) - e_leading(a),
            (3.0 * a * a / 16.0) / (4.0 * math.pi),
            places=12,
        )

    def test_log_coefficient(self) -> None:
        self.assertAlmostEqual(1.0 / (4.0 * math.pi), 0.07957747154594767, places=12)

    def test_exact_diverges_like_log_as_a_to_zero(self) -> None:
        e1 = e_exact(1e-4)
        e2 = e_exact(1e-6)
        self.assertGreater(e2, e1)


if __name__ == "__main__":
    unittest.main()
