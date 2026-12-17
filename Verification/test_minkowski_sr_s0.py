"""Scalar checks for SST_T081 Minkowski / boost algebra (Story S0)."""

from __future__ import annotations

import math
import unittest


def lorentz_gamma(beta: float) -> float:
    return 1.0 / math.sqrt(1.0 - beta * beta)


def compose_boost(b1: float, b2: float) -> float:
    return (b1 + b2) / (1.0 + b1 * b2)


def minkowski_inner(x: tuple[float, float, float, float], y: tuple[float, float, float, float]) -> float:
    return -(x[0] * y[0]) + x[1] * y[1] + x[2] * y[2] + x[3] * y[3]


def boost(beta: float, v: tuple[float, float, float, float]) -> tuple[float, float, float, float]:
    g = lorentz_gamma(beta)
    t, x, y, z = v
    return (g * (t - beta * x), g * (x - beta * t), y, z)


class MinkowskiSRS0Tests(unittest.TestCase):
    def test_gamma_mul_sqrt(self) -> None:
        for beta in (-0.9, -0.5, 0.0, 0.3, 0.8):
            g = lorentz_gamma(beta)
            self.assertAlmostEqual(g * math.sqrt(1.0 - beta * beta), 1.0, places=12)

    def test_compose_abs_lt_one(self) -> None:
        for b1, b2 in ((0.5, 0.5), (-0.7, 0.4), (0.9, -0.9), (0.2, 0.3)):
            c = compose_boost(b1, b2)
            self.assertLess(abs(c), 1.0)

    def test_boost_preserves_inner(self) -> None:
        beta = 0.6
        x = (1.0, 0.5, 0.2, -0.1)
        y = (2.0, -0.3, 0.4, 0.7)
        lx = boost(beta, x)
        ly = boost(beta, y)
        self.assertAlmostEqual(minkowski_inner(lx, ly), minkowski_inner(x, y), places=10)

    def test_boost_compose(self) -> None:
        b1, b2 = 0.4, -0.25
        v = (1.2, 0.3, -0.4, 0.5)
        left = boost(b1, boost(b2, v))
        right = boost(compose_boost(b1, b2), v)
        for a, b in zip(left, right):
            self.assertAlmostEqual(a, b, places=10)

    def test_null_preserved(self) -> None:
        # Lightlike: t^2 = x^2 + y^2 + z^2
        v = (5.0, 3.0, 4.0, 0.0)
        self.assertAlmostEqual(minkowski_inner(v, v), 0.0, places=12)
        lv = boost(0.3, v)
        self.assertAlmostEqual(minkowski_inner(lv, lv), 0.0, places=10)


if __name__ == "__main__":
    unittest.main()
