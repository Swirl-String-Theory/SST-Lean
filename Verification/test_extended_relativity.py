"""FP64 numerical verification checks for Story 02 (SST_T084-T085 Relativity & PPN)."""

from __future__ import annotations

import math
import unittest


def boost3d(beta: tuple[float, float, float]) -> list[list[float]]:
    bx, by, bz = beta
    b2 = bx * bx + by * by + bz * bz
    g = 1.0 / math.sqrt(1.0 - b2)
    a = (g * g) / (g + 1.0)
    return [
        [g, -g * bx, -g * by, -g * bz],
        [-g * bx, 1.0 + a * bx * bx, a * bx * by, a * bx * bz],
        [-g * by, a * by * bx, 1.0 + a * by * by, a * by * bz],
        [-g * bz, a * bz * bx, a * bz * by, 1.0 + a * bz * bz],
    ]


def matmul4(a: list[list[float]], b: list[list[float]]) -> list[list[float]]:
    return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def simpson(f, a: float, b: float, n: int = 2000) -> float:
    h = (b - a) / n
    s = f(a) + f(b)
    for k in range(1, n):
        s += (4.0 if k % 2 == 1 else 2.0) * f(a + k * h)
    return s * h / 3.0


class ExtendedRelativityTests(unittest.TestCase):
    def test_boost3d_inverse_and_thomas_wigner_noncommutativity(self) -> None:
        beta = (0.3, -0.4, 0.2)
        b_fwd = boost3d(beta)
        b_inv = boost3d((-beta[0], -beta[1], -beta[2]))
        prod = matmul4(b_inv, b_fwd)
        for i in range(4):
            for j in range(4):
                self.assertAlmostEqual(prod[i][j], 1.0 if i == j else 0.0, places=12)
        bx = boost3d((0.6, 0.0, 0.0))
        by = boost3d((0.0, 0.6, 0.0))
        ab = matmul4(bx, by)
        ba = matmul4(by, bx)
        self.assertGreater(abs(ab[1][2] - ba[1][2]), 0.4)

    def test_bernoulli_swirl_clock_optical_locking_quartic_bound(self) -> None:
        c = 2.99792458e8
        rho_f = 7.0e-7
        for frac in (0.01, 0.1, 0.3, 0.5):
            v = frac * c
            s = math.sqrt(1.0 - frac * frac)
            n_gamma = 1.0 / s
            dp = -0.5 * rho_f * v * v
            dn_lock = -dp / (rho_f * c * c)
            rem = (n_gamma - 1.0) - dn_lock
            exact_rem = (frac ** 4) * (2.0 + s) / (2.0 * s * (1.0 + s) ** 2)
            self.assertAlmostEqual(rem, exact_rem, places=15)
            self.assertGreaterEqual(rem, 0.0)
            self.assertLessEqual(rem, 1.5 * (frac ** 4))

    def test_ppn_light_deflection_and_shapiro_quadrature(self) -> None:
        # Solar grazing parameters (SI)
        G = 6.67430e-11
        M_sun = 1.98847e30
        c = 2.99792458e8
        b = 6.957e8
        for gamma_ppn in (0.0, 1.0):
            L = 1.0e13
            f_def = lambda x: ((1.0 + gamma_ppn) * G * M_sun / (c * c)) * (b / (x * x + b * b) ** 1.5)
            exact_fin = (1.0 + gamma_ppn) * (2.0 * G * M_sun / (c * c * b)) * (L / math.sqrt(L * L + b * b))
            # Check on moderate span [-10b, 10b] where Simpson is exact to >10 digits
            L_mod = 10.0 * b
            exact_mod = (1.0 + gamma_ppn) * (2.0 * G * M_sun / (c * c * b)) * (L_mod / math.sqrt(L_mod * L_mod + b * b))
            num_mod = simpson(f_def, -L_mod, L_mod, n=2000)
            self.assertAlmostEqual(num_mod / exact_mod, 1.0, places=9)
            # Shapiro delay on [-5b, 8b]
            xE, xR = 5.0 * b, 8.0 * b
            f_sh = lambda x: ((1.0 + gamma_ppn) * G * M_sun / (c ** 3)) / math.sqrt(x * x + b * b)
            num_sh = simpson(f_sh, -xE, xR, n=2000)
            rE, rR = math.sqrt(xE * xE + b * b), math.sqrt(xR * xR + b * b)
            exact_sh = ((1.0 + gamma_ppn) * G * M_sun / (c ** 3)) * math.log(((xE + rE) * (xR + rR)) / (b * b))
            self.assertAlmostEqual(num_sh / exact_sh, 1.0, places=10)
        # Solar limb GR deflection ~ 1.75 arcsec; clock-only is half (~ 0.875 arcsec)
        theta_gr_arcsec = (4.0 * G * M_sun / (c * c * b)) * (180.0 / math.pi) * 3600.0
        self.assertAlmostEqual(theta_gr_arcsec, 1.751, places=2)

    def test_cassini_rejects_clock_only_gamma_zero(self) -> None:
        gamma_ref = 1.000021
        sigma = 2.3e-5
        self.assertGreater(abs(0.0 - gamma_ref), 3.0 * sigma + 0.2)
        self.assertLessEqual(abs(1.0 - gamma_ref), sigma)


if __name__ == "__main__":
    unittest.main()
