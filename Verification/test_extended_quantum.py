"""Numerical cross-checks for the finite quantum and bridge models."""

import cmath
import math
import unittest


class ExtendedQuantumTests(unittest.TestCase):
    def test_qubit_born_and_luders_repeat(self) -> None:
        p, coherence = 0.37, 0.2 + 0.1j
        density = ((p, coherence), (coherence.conjugate(), 1 - p))
        self.assertGreater(p * (1 - p) - abs(coherence) ** 2, 0)
        weights = [density[index][index] for index in range(2)]
        self.assertAlmostEqual(sum(weights), 1)
        for outcome, weight in enumerate(weights):
            projected = tuple(
                tuple(entry if row == col == outcome else 0 for col, entry in enumerate(entries))
                for row, entries in enumerate(density)
            )
            updated = tuple(tuple(entry / weight for entry in row) for row in projected)
            self.assertEqual(updated[outcome][outcome], 1)
            self.assertEqual(updated[1 - outcome][1 - outcome], 0)

    def test_ehrenfest_precession(self) -> None:
        omega, time = 0.42, 0.73

        def expectation(t):
            up, down = cmath.exp(-0.5j * omega * t), cmath.exp(0.5j * omega * t)
            return (up.conjugate() * down).real

        step = 1e-5
        observed = (expectation(time + step) - expectation(time - step)) / (2 * step)
        self.assertAlmostEqual(observed, -omega * math.sin(omega * time), places=9)

    def test_rt_constant_rates_and_interval(self) -> None:
        rate_rt, rate_tr, initial = 0.3, 0.8, 0.7
        total = rate_rt + rate_tr
        fixed = rate_rt / total

        def population(t):
            return fixed + (initial - fixed) * math.exp(-total * t)

        self.assertAlmostEqual(population(0), initial)
        for time in (0.0, 0.25, 2.4, 20.0):
            value = population(time)
            step = 1e-5
            derivative = (population(time + step) - population(time - step)) / (2 * step)
            self.assertTrue(0 <= value <= 1)
            self.assertAlmostEqual(derivative, rate_rt * (1 - value) - rate_tr * value, places=9)

    def test_quadratic_bohm_scaling(self) -> None:
        mass = 1.8
        for amplitude, laplace in ((1.2, 0.8), (0.4, -0.5), (1.1, 0)):
            coefficient = -laplace / (2 * mass * amplitude)
            at_one = coefficient
            for scale in (0.5, 0.1, 0.01):
                pressure = -(scale**2 / (2 * mass)) * (laplace / amplitude)
                self.assertAlmostEqual(pressure, scale**2 * at_one)
                self.assertLessEqual(abs(pressure), (1.25 / (2 * mass)) * scale**2 + 1e-16)


if __name__ == "__main__":
    unittest.main()
