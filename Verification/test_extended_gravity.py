"""FP64 numerical verification checks for Story 03 (SST_T086-T087 Gravity & UFF/WEP)."""

from __future__ import annotations

import math
import unittest


def simpson(f, a: float, b: float, n: int = 2000) -> float:
    h = (b - a) / n
    s = f(a) + f(b)
    for k in range(1, n):
        s += (4.0 if k % 2 == 1 else 2.0) * f(a + k * h)
    return s * h / 3.0


class ExtendedGravityTests(unittest.TestCase):
    def test_newton_shell_theorem_interior_and_exterior_quadrature(self) -> None:
        G, M, R = 6.67430e-11, 5.972e24, 6.371e6
        # Exterior point r = 2.5 R -> -G M / r
        r_ext = 2.5 * R
        phi_ext = simpson(lambda u: -(G * M / 2.0) / math.sqrt(r_ext ** 2 + R ** 2 - 2.0 * r_ext * R * u), -1.0, 1.0)
        self.assertAlmostEqual(phi_ext / (-(G * M / r_ext)), 1.0, places=10)
        # Interior points r = 0.2 R and r = 0.6 R -> constant -G M / R
        for frac in (0.2, 0.6):
            r_in = frac * R
            phi_in = simpson(lambda u: -(G * M / 2.0) / math.sqrt(r_in ** 2 + R ** 2 - 2.0 * r_in * R * u), -1.0, 1.0)
            self.assertAlmostEqual(phi_in / (-(G * M / R)), 1.0, places=10)

    def test_sst73_no_monopole_and_no_dipole_gaussian_stress(self) -> None:
        # Smooth localized Gaussian stress Sigma_xx(x,y,z) = exp(-(x^2+y^2+z^2))
        # d^2/dx^2 exp(-x^2) = (4 x^2 - 2) exp(-x^2): integral and x-moment vanish
        f0 = lambda x: (4.0 * x * x - 2.0) * math.exp(-x * x)
        f1 = lambda x: x * (4.0 * x * x - 2.0) * math.exp(-x * x)
        self.assertAlmostEqual(simpson(f0, -8.0, 8.0, n=4000), 0.0, places=12)
        self.assertAlmostEqual(simpson(f1, -8.0, 8.0, n=4000), 0.0, places=12)

    def test_optical_lagrangian_newtonian_limit_and_pn_remainder(self) -> None:
        m = 1.0
        c = 2.99792458e8
        for u_val in (-0.3, -0.01, 0.01, 0.3, 0.75):
            # Take v = 0, Phi = -u c^2 / 2 so (v/c)^2 - 2 Phi / c^2 = u
            phi = -0.5 * u_val * c * c
            l_opt = -m * c * c * math.sqrt(1.0 + 2.0 * phi / (c * c))
            l_newt = -m * phi
            rem = l_opt - (-m * c * c + l_newt)
            s = math.sqrt(1.0 - u_val)
            exact_rem = (0.5 * m * c * c) * (u_val ** 2) / ((1.0 + s) ** 2)
            self.assertAlmostEqual(rem / (m * c * c), exact_rem / (m * c * c), places=14)
            self.assertGreaterEqual(rem, 0.0)
            self.assertLessEqual(rem, (2.0 / 9.0) * m * c * c * (u_val ** 2) + 1e-15 * m * c * c)

    def test_gswirl_compton_reduction_and_microscope_eotvos(self) -> None:
        G = 6.67430e-11
        M_e = 9.1093837015e-31
        hbar = 1.054571817e-34
        c = 2.99792458e8
        v_star = 1.09384563e6
        omega_c = M_e * c * c / hbar
        r_c = v_star / omega_c
        t_p_sq = hbar * G / (c ** 5)
        g_swirl = v_star * (c ** 3) * t_p_sq / (r_c * M_e)
        self.assertAlmostEqual(g_swirl / G, 1.0, places=14)
        self.assertAlmostEqual(M_e * c * c / (hbar * omega_c), 1.0, places=14)
        # MICROSCOPE rejects K=1 vs K=2 (eta = 2/3 >> 3 * 1.5e-15)
        eta_12 = 2.0 * abs(2.0 - 1.0) / (1.0 + 2.0)
        self.assertAlmostEqual(eta_12, 2.0 / 3.0, places=14)
        self.assertGreater(eta_12, 3.0 * 1.5e-15)


if __name__ == "__main__":
    unittest.main()
