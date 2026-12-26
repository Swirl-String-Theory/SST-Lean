"""Numerical cross-checks for the finite entanglement and CHSH models."""

import itertools
import math
import unittest


class ExtendedEntanglementTests(unittest.TestCase):
    def test_all_deterministic_classical_strategies(self) -> None:
        for a0, a1, b0, b1 in itertools.product((-1, 1), repeat=4):
            self.assertEqual(abs(a0 * (b0 + b1) + a1 * (b0 - b1)), 2)

    def test_singlet_and_triangular_readouts(self) -> None:
        angles = (math.pi / 4,) * 3 + (3 * math.pi / 4,)
        signs = (1, 1, 1, -1)
        cosine = sum(sign * math.cos(angle) for sign, angle in zip(signs, angles))
        triangle = sum(sign * (1 - 2 * abs(angle) / math.pi) for sign, angle in zip(signs, angles))
        self.assertAlmostEqual(cosine, 2 * math.sqrt(2))
        self.assertAlmostEqual(triangle, 2)

    def test_singlet_marginal_for_two_bob_bases(self) -> None:
        scale = 1 / math.sqrt(2)
        for basis in (((1, 0), (0, 1)), ((scale, scale), (scale, -scale))):
            weights = [abs(scale * vector[1]) ** 2 for vector in basis]
            self.assertAlmostEqual(sum(weights), 0.5)

    def test_visibility_threshold(self) -> None:
        scale = 2 * math.sqrt(2)
        threshold = 1 / math.sqrt(2)
        self.assertLess((threshold - 1e-5) * scale, 2)
        self.assertGreater((threshold + 1e-5) * scale, 2)


if __name__ == "__main__":
    unittest.main()
