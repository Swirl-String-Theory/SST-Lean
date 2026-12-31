import unittest

import numpy as np

from grad_shafranov_ring_benchmark import stream_function
from ring_volume_verification import MeridionalBox, cartesian_control, direct_stream, exp_integral


class RingVolumeVerificationTests(unittest.TestCase):
    def test_direct_azimuth_integral_agrees_with_elliptic_kernel_away_from_core(self):
        r, z = np.array([0.2, 1.8]), np.array([0.2, -0.5])
        sources = (np.array([0.86, 1.13]), np.array([0.07, -0.13]), np.array([0.41, 0.59]))
        np.testing.assert_allclose(direct_stream(r, z, *sources), stream_function(r, z, *sources),
                                   atol=1e-14)

    def test_dirichlet_solve_recovers_harmonic_stream_function(self):
        class HarmonicFlow:
            smooth = True

            @staticmethod
            def boundary(r, z):
                return r**2 * z

            @staticmethod
            def forcing(r, z):
                return np.zeros_like(r)

        model = HarmonicFlow()
        r, z, q = MeridionalBox((0.2, 1.8, -0.8, 0.8), 0.04).reconstruct(model)
        np.testing.assert_allclose(q, model.boundary(r, z), atol=1e-12)

    def test_smooth_bernoulli_primitive_matches_vorticity_law(self):
        q = np.array([0.015, 0.04, 0.14])
        eps = 1e-7
        computed = (exp_integral(q + eps, 0.02) - exp_integral(q - eps, 0.02)) / (2 * eps)
        np.testing.assert_allclose(computed, np.exp(-0.02 / q), atol=1e-9)
        np.testing.assert_array_equal(exp_integral(np.array([-1., 0.]), 0.02), [0., 0.])

    def test_nonconstant_pressure_is_required_for_abc_control(self):
        correct = cartesian_control(24, abc=True)
        fault = cartesian_control(24, abc=True, wrong_pressure=True)
        self.assertLess(correct["pressure"], 0.005)
        self.assertGreater(fault["pressure"], 0.10)
