"""FP64 numerical verification checks for Story 04 (SST_T088-T089 Radiation & T^{mu nu})."""

from __future__ import annotations

import math
import unittest


class ExtendedRadiationTests(unittest.TestCase):
    def test_radiation_normalization_nogo_scaling(self) -> None:
        rho_eff, K_gamma = 7.0e-7, 6.3e10
        dtA, curlA = (1.2, -0.5, 0.3), (0.4, 0.8, -0.2)
        norm2 = lambda v: sum(x * x for x in v)
        L0 = 0.5 * rho_eff * norm2(dtA) - 0.5 * K_gamma * norm2(curlA)
        c2_0 = K_gamma / rho_eff
        for s in (0.1, 3.7, 1e4):
            L1 = 0.5 * (rho_eff / s ** 2) * (s ** 2 * norm2(dtA)) - 0.5 * (K_gamma / s ** 2) * (s ** 2 * norm2(curlA))
            c2_1 = (K_gamma / s ** 2) / (rho_eff / s ** 2)
            self.assertAlmostEqual(L1 / L0, 1.0, places=13)
            self.assertAlmostEqual(c2_1 / c2_0, 1.0, places=13)

    def test_a044_dispersion_group_speed_and_subluminality(self) -> None:
        E_star = 1.0e12
        for n in (1, 2):
            E = 1.0e11
            x = (E / E_star) ** n
            vg_exact = math.sqrt(1.0 + x) / (1.0 + (1.0 + 0.5 * n) * x)
            eps = 1e-6 * E
            p = lambda e: e * math.sqrt(1.0 + (e / E_star) ** n)
            dp_dE = (p(E + eps) - p(E - eps)) / (2.0 * eps)
            self.assertAlmostEqual(1.0 / dp_dE, vg_exact, places=9)
            self.assertGreater(vg_exact, 0.0)
            self.assertLess(vg_exact, 1.0)

    def test_kelvin_bending_ir_vanishing_vs_luminal(self) -> None:
        Gamma, a, C = 9.6836e-9, 1.409e-15, 0.5
        prev = float("inf")
        for k in (1e10, 1e8, 1e6, 1e4):
            v_phase = (Gamma / (4.0 * math.pi)) * k * (math.log(1.0 / (k * a)) + C)
            self.assertLess(v_phase, prev)
            prev = v_phase
        self.assertLess(prev, 1.0)

    def test_maxwell_stress_trace_and_plane_wave_pressure(self) -> None:
        eps0 = 8.8541878128e-12
        mu0 = 1.25663706212e-6
        c = 1.0 / math.sqrt(eps0 * mu0)
        E0 = 1200.0
        E = (0.0, E0, 0.0)
        B = (0.0, 0.0, E0 / c)
        u_em = 0.5 * eps0 * sum(x * x for x in E) + 0.5 / mu0 * sum(x * x for x in B)
        sig_diag = [eps0 * E[i] ** 2 + (1.0 / mu0) * B[i] ** 2 - u_em for i in range(3)]
        self.assertAlmostEqual(sum(sig_diag) / (-u_em), 1.0, places=14)
        self.assertAlmostEqual(-sig_diag[0] / u_em, 1.0, places=14)
        self.assertAlmostEqual(abs(sig_diag[1]) / u_em, 0.0, places=14)
        self.assertAlmostEqual(abs(sig_diag[2]) / u_em, 0.0, places=14)


if __name__ == "__main__":
    unittest.main()
