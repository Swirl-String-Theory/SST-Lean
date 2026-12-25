"""Fast G6 regression tests for the two-layer Lee viscous q-vortex Kelvin benchmark."""

from __future__ import annotations

import math
import unittest

import numpy as np

from lee_q_vortex_benchmark import (
    LEE_REFERENCES,
    MappedLegendreQVortex,
    PeriodicColumnLinearizedNS,
    base_q_vortex,
    classify_kelvin_branch,
    linearized_ns_rhs_3d_full,
    truncated_wall_chebyshev_kelvin,
)


class LeeQVortexBenchmarkTests(unittest.TestCase):
    def test_base_q_vortex_vorticity_rotation_identity(self):
        r = np.array([0.05, 0.5, 1.0, 2.5, 6.0])
        h = 1e-6
        b = base_q_vortex(r, inv_q=0.25)
        bp = base_q_vortex(r + h, inv_q=0.25)
        bm = base_q_vortex(r - h, inv_q=0.25)
        dOmega = (bp["Omega"] - bm["Omega"]) / (2.0 * h)
        lhs = 2.0 * b["Omega"] + r * dOmega
        self.assertLess(float(np.max(np.abs(lhs - b["omega_z"]))), 1e-9)
        self.assertTrue(np.all(dOmega < 0.0))

    def test_mapped_legendre_energy_gram_matches_physical_quadrature(self):
        solver = MappedLegendreQVortex(m=1, kappa=1.0, inv_q=0.0, M=24, L=3.5)
        rng = np.random.default_rng(7)
        v = rng.normal(size=2 * solver.M) + 1j * rng.normal(size=2 * solver.M)
        e_gram = solver.energy_norm(v) ** 2
        ur, uphi, uz = solver.velocity_from_state(v)
        # r dr = (L^2 / (1 - zeta)^2) dzeta
        rdr_w = solver.weights * (solver.L ** 2) / (solver.omz ** 2)
        e_quad = float(np.sum((np.abs(ur) ** 2 + np.abs(uphi) ** 2 + np.abs(uz) ** 2) * rdr_w))
        self.assertLess(abs(e_gram - e_quad) / e_quad, 1e-11)

    def test_layer1_lamb_oseen_kelvin_accuracy_and_L_invariance(self):
        ref = LEE_REFERENCES["lamb_oseen_1_1"]
        sigmas = []
        for L_val in (3.3, 3.5, 3.7):
            solver = MappedLegendreQVortex(m=1, kappa=1.0, inv_q=0.0, M=64, L=L_val)
            evals, evecs = solver.eigensystem(1e4)
            idx = int(np.argmin(np.abs(evals - ref["kelvin_cograde1_re1e4"])))
            sig = complex(evals[idx])
            res = solver.eigen_residual(1e4, sig, evecs[:, idx])
            self.assertLess(res, 1e-11)
            self.assertLess(abs(sig - ref["kelvin_cograde1_re1e4"]), 1e-6)
            sigmas.append(sig)
        spread = max(abs(s - sigmas[1]) for s in sigmas)
        self.assertLess(spread, 1e-9)

    def test_layer1_kelvin_re_minus_1_scaling_and_biorthogonal_shift(self):
        ref = LEE_REFERENCES["lamb_oseen_1_1"]
        solver = MappedLegendreQVortex(m=1, kappa=1.0, inv_q=0.0, M=64, L=3.5)
        bio = solver.first_order_biorthogonal_kelvin_shift(ref["kelvin_counter1_inviscid"])
        self.assertAlmostEqual(bio["sigma0"].imag, ref["kelvin_counter1_inviscid"].imag, places=6)
        self.assertAlmostEqual(bio["sigma1"].real, ref["kelvin_counter1_sigma1"], places=3)

        re_vals = [1e3, 1e4, 1e5]
        rems = []
        damps = []
        for Re in re_vals:
            evals, _ = solver.eigensystem(Re)
            target = bio["sigma0"] + bio["sigma1"] / Re
            sig = complex(evals[int(np.argmin(np.abs(evals - target)))])
            damps.append(abs(sig.real))
            rems.append(abs(sig - target))
        slope = float(np.polyfit(np.log10(re_vals), np.log10(damps), 1)[0])
        rem_slope = float(np.polyfit(np.log10(re_vals), np.log10(rems), 1)[0])
        self.assertTrue(-1.02 <= slope <= -0.98)
        self.assertTrue(-2.05 <= rem_slope <= -1.95)

    def test_layer1_pseudospectrum_and_gate_rejection(self):
        # Shifting mode MUST be rejected regardless of tiny residual
        verdict_shift = classify_kelvin_branch(
            residual=1e-14, grid_shift=0.0, domain_shift=1e-3, re_slope=-1.0
        )
        self.assertEqual(verdict_shift, "REJECTED_GRID_OR_DOMAIN_SHIFT")

        verdict_pass = classify_kelvin_branch(
            residual=1e-12, grid_shift=1e-11, domain_shift=1e-12, re_slope=-1.00
        )
        self.assertEqual(verdict_pass, "DISCRETE_KELVIN")

        # Deep inside sigma^nu_p, energy-norm sigma_min << 1e-8 while right half-plane is O(1)
        solver = MappedLegendreQVortex(m=1, kappa=1.0, inv_q=0.0, M=150, L=2.5)
        s_pseudo, s_rhp = solver.pseudospectral_sigma_min(1e4, [-0.25 - 0.40j, 0.6 - 0.5j])
        self.assertLess(s_pseudo, 1e-8)
        self.assertGreater(s_rhp, 1e-1)

    def test_chebyshev_truncated_wall_control(self):
        ref = LEE_REFERENCES["lamb_oseen_1_1"]
        c = truncated_wall_chebyshev_kelvin(
            m=1, kappa=1.0, inv_q=0.0, Re=1e4, R_max=10.0, N_cheb=35,
            target=ref["kelvin_cograde1_re1e4"],
        )
        self.assertLess(c["residual"], 1e-9)
        self.assertLess(abs(c["sigma"] - ref["kelvin_cograde1_re1e4"]), 1e-3)

    def test_layer2_3d_a047_fft_slice_parity_and_box_shift(self):
        op16 = PeriodicColumnLinearizedNS(N_perp=16, L_perp=8.0, kappa=1.0, Re=1e4)
        rng = np.random.default_rng(123)
        z = rng.normal(size=op16.dim) + 1j * rng.normal(size=op16.dim)
        u_slice = op16.unpack(z)
        rhs_slice = op16.rhs_fourier(u_slice)
        u_3d = np.zeros((3, 16, 16, 8), dtype=np.complex128)
        u_3d[..., 1] = u_slice
        rhs_3d = linearized_ns_rhs_3d_full(
            u_3d, op16.U_bar, op16.W_bar, 8.0, 2.0 * math.pi, 1e4
        )
        rel = float(np.linalg.norm(rhs_3d[..., 1] - rhs_slice) / np.linalg.norm(rhs_3d[..., 1]))
        self.assertLess(rel, 1e-12)
        self.assertLess(op16.divergence_max(z), 1e-13)

        # Verify Countergrade 1 mode on small vs larger periodic box (N_perp=18 is fast: 242 DOFs)
        target = complex(-2.1404 / 1e4, 0.2527134)
        r_small = PeriodicColumnLinearizedNS(N_perp=18, L_perp=6.0, kappa=1.0, Re=1e4).find_mode_near(target)
        r_large = PeriodicColumnLinearizedNS(N_perp=18, L_perp=10.0, kappa=1.0, Re=1e4).find_mode_near(target)
        self.assertLess(r_large["residual"], 1e-10)
        self.assertLess(r_large["divergence_max"], 1e-12)
        self.assertLess(abs(r_large["sigma"] - target), abs(r_small["sigma"] - target))


if __name__ == "__main__":
    unittest.main()
