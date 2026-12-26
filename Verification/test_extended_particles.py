"""Numerical cross-checks for the particle benchmark models."""

from fractions import Fraction
import unittest


class ExtendedParticleTests(unittest.TestCase):
    def test_alexander_identity_and_examples(self) -> None:
        candidates = {
            (2, 3): (1, -1, 1),
            (2, 5): (1, -1, 1, -1, 1),
            (2, 7): (1, -1, 1, -1, 1, -1, 1),
            (3, 4): (1, -1, 0, 1, 0, -1, 1),
        }
        signatures = set()
        for (p, q), coeffs in candidates.items():
            for value in (-3, -1, 0, 2, 3):
                polynomial = sum(a * value**i for i, a in enumerate(coeffs))
                self.assertEqual((value**p - 1) * (value**q - 1) * polynomial,
                                 (value**(p*q) - 1) * (value - 1))
            signature = len(coeffs) - 1, abs(sum(a * (-1)**i for i, a in enumerate(coeffs)))
            self.assertNotIn(signature, signatures)
            signatures.add(signature)
        self.assertIn((6, 3), signatures)

    def test_odd_winding_minimizers(self) -> None:
        for q in (3, 5, 7):
            windings = range(-11, 12, 2)
            minimum = min(7 + 4*w*w for w in windings)
            labels = {2*q + w for w in windings if 7 + 4*w*w == minimum}
            self.assertEqual(labels, {2*q - 1, 2*q + 1})

    def test_nominal_hierarchy_rejects_ladder(self) -> None:
        electron = Fraction("0.51099895")
        muon = Fraction("105.6583745") / electron
        tau = Fraction("1776.86") / electron
        self.assertGreater(muon, max(Fraction(5, 3), Fraction(25, 9)))
        self.assertGreater(tau, max(Fraction(7, 3), Fraction(49, 9)))

    def test_fractional_sectors(self) -> None:
        def charge(winding):
            return Fraction(winding, 3)
        self.assertEqual(charge(2), Fraction(2, 3))
        self.assertEqual(charge(-2), -charge(2))
        self.assertEqual(charge(2 - 3), charge(2) + charge(-3))


if __name__ == "__main__":
    unittest.main()
