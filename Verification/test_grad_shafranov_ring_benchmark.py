import unittest

import numpy as np
from scipy.integrate import quad

from grad_shafranov_ring_benchmark import (
    core_function,
    meridional_points,
    sample_grid,
    source,
    stream_function,
)


class RingQuadratureTests(unittest.TestCase):
    def test_elliptic_kernel_matches_azimuthal_integral(self):
        r, z, source_r, source_z = 0.9, 0.1, 1.2, -0.3

        def integrand(angle):
            return np.cos(angle) / np.sqrt(r**2 + source_r**2
                                           - 2 * r * source_r * np.cos(angle)
                                           + (z - source_z)**2)

        expected = r * source_r / (4 * np.pi) * quad(integrand, 0, 2 * np.pi)[0]
        result = stream_function(np.array([r]), np.array([z]), np.array([source_r]),
                                 np.array([source_z]), np.ones(1))
        self.assertAlmostEqual(result[0], expected, places=12)

    def test_area_midpoint_and_circulation(self):
        alpha = 0.35
        shape = np.array([-0.07, 0.02, 0.02, 0.01, 0.004])
        theta = 2 * np.pi * np.arange(64) / 64
        r, _, radii = meridional_points(alpha, shape, np.ones_like(theta), theta)
        self.assertAlmostEqual(r[0] + r[32], 2.)
        self.assertAlmostEqual(np.mean(radii**2), alpha**2)
        for additional in ([], [-2.6, *np.zeros(7)]):
            params = np.r_[shape, 0.3, 0., additional]
            _, _, circulation_weights, normalization = source(alpha, params, sample_grid(12, 72))
            self.assertAlmostEqual(np.sum(circulation_weights), 1.)
            self.assertGreater(normalization, 0.)
            self.assertTrue(np.all(circulation_weights > 0.))

    def test_smooth_core_has_positive_interior_and_zero_trace(self):
        traces = core_function(np.array([0., 0.5, 1.]), np.zeros(3), np.zeros(8))
        np.testing.assert_allclose(traces, [1., 0.75, 0.])
