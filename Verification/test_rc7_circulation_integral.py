"""Numerical smoke check for RC7-V5 circulation integral = Gamma.

Uses the same G-normalization as Lean:
  G(xi) = Gamma / (pi * aStar**2) * F'(xi)
  int_disk G dA = Gamma * (F(1) - F(0)) = Gamma
with F' = rho / Z, rho(xi) = exp(-1/max(1-xi,0)+) style glue approximated by a
smooth cutoff that vanishes for xi >= 1.

This is a regression of the integral identity, not a Lean proof replay.
"""

from __future__ import annotations

import math
import unittest

import numpy as np


def exp_neg_inv_glue(t: np.ndarray) -> np.ndarray:
    """Mathlib-style flat glue: positive for t>0, zero for t<=0, C-inf."""
    out = np.zeros_like(t, dtype=float)
    pos = t > 0
    out[pos] = np.exp(-1.0 / t[pos])
    return out


def rho(xi: np.ndarray) -> np.ndarray:
    return exp_neg_inv_glue(1.0 - xi)


def circulation_integral(gamma: float, a_star: float, n_r: int = 512, n_th: int = 512) -> float:
    """Nested polar quadrature of G over the disk u^2+v^2 <= aStar^2."""
    assert a_star > 0
    # Z = int_0^1 rho
    xi_nodes = np.linspace(0.0, 1.0, 4097)
    z = float(np.trapezoid(rho(xi_nodes), xi_nodes))
    assert z > 0

    r = np.linspace(0.0, a_star, n_r)
    th = np.linspace(0.0, 2.0 * math.pi, n_th)
    # For each r: G(r^2/aStar^2) * r ; integrate r then * 2pi (G independent of theta)
    xi = (r / a_star) ** 2
    fderiv = rho(xi) / z
    g = gamma / (math.pi * a_star**2) * fderiv
    radial = float(np.trapezoid(g * r, r))
    return 2.0 * math.pi * radial


class TestRC7CirculationIntegral(unittest.TestCase):
    def test_equals_gamma_unit(self) -> None:
        for gamma in (1.0, -2.5, 0.0, 7.0):
            got = circulation_integral(gamma, a_star=0.05)
            self.assertAlmostEqual(got, gamma, places=4)

    def test_scale_invariant_in_a_star(self) -> None:
        gamma = 3.0
        a = circulation_integral(gamma, 0.03)
        b = circulation_integral(gamma, 0.08)
        self.assertAlmostEqual(a, gamma, places=4)
        self.assertAlmostEqual(b, gamma, places=4)

    def test_sign_controls(self) -> None:
        self.assertEqual(circulation_integral(0.0, 0.04), 0.0)
        self.assertGreater(circulation_integral(1.0, 0.04), 0.0)
        self.assertLess(circulation_integral(-1.0, 0.04), 0.0)


if __name__ == "__main__":
    unittest.main()
