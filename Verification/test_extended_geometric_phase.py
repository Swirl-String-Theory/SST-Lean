"""Numerical cross-checks for the geometric-phase and flat torus models."""

import cmath
import math
import unittest


class ExtendedGeometricPhaseTests(unittest.TestCase):
    def test_spin_half_latitude_holonomy_and_equator(self) -> None:
        steps = 2048

        def spinor(theta, phi, positive):
            c, s = math.cos(theta / 2), math.sin(theta / 2)
            if positive:
                return c, cmath.exp(1j * phi) * s
            return -cmath.exp(-1j * phi) * s, c

        for theta in (0.25, 1.0, math.pi / 2, 2.5):
            for positive in (True, False):
                sign = -1 if positive else 1
                expected = cmath.exp(sign * 1j * math.pi * (1 - math.cos(theta)))
                for winding in (-2, 0, 3):
                    pairs = []
                    for index in range(steps + 1):
                        phi = math.tau * index / steps
                        gauge = cmath.exp(1j * winding * phi)
                        pairs.append(tuple(gauge * a for a in spinor(theta, phi, positive)))
                    phase = 1 + 0j
                    for before, after in zip(pairs, pairs[1:]):
                        overlap = sum(a.conjugate() * b for a, b in zip(after, before))
                        phase *= overlap / abs(overlap)
                    self.assertLess(abs(phase - expected), 3e-6)

    def test_shifted_flat_torus_mode(self) -> None:
        radius, minor_radius = 2.7, 0.9
        holonomy, longitudinal, meridional = 0.83, -2, 3
        shifted = longitudinal + holonomy / math.tau
        theta, phi = 0.21, 0.18

        def mode(theta, phi):
            return cmath.exp(1j * (shifted * theta + meridional * phi))

        value = mode(theta, phi)
        self.assertAlmostEqual(abs(mode(theta + math.tau, phi) - cmath.exp(1j * holonomy) * value), 0)
        step = 0.0005
        dtheta2 = (mode(theta + step, phi) - 2 * value + mode(theta - step, phi)) / step**2
        dphi2 = (mode(theta, phi + step) - 2 * value + mode(theta, phi - step)) / step**2
        numerical = -dtheta2 / radius**2 - dphi2 / minor_radius**2
        expected = ((shifted / radius) ** 2 + (meridional / minor_radius) ** 2) * value
        self.assertLess(abs(numerical - expected), 3e-6)

    def test_cubic_sum_gap_limit_and_spacing(self) -> None:
        zeta_three = 1.2020569031595943
        for spacing in (0.8, 3.2):
            scaled_sums = [
                math.fsum((spacing / math.hypot(gap, spacing * n)) ** 3 for n in range(1, 20001))
                for gap in (0.5, 0.1, 0.0)
            ]
            self.assertLess(scaled_sums[0], scaled_sums[1])
            self.assertLess(scaled_sums[1], scaled_sums[2])
            self.assertAlmostEqual(scaled_sums[2], zeta_three, places=8)


if __name__ == "__main__":
    unittest.main()
