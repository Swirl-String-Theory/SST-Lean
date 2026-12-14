"""Numerical regressions for the excised Hopf Gauss integral."""

import unittest

import numpy as np

from hopf_integral_numerical import OUTER, boundary_sides, integrate_rectangle, jacobian, primitive, run


class HopfIntegralTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = run()

    def test_area_primitive_curl(self):
        u = np.array([-0.61, -0.36, 0.09, 0.16])
        v = np.array([0.19, -0.16, 0.41, 0.21])
        h = 2e-6
        ds = (primitive(u + h, v)[1] - primitive(u - h, v)[1]) / (2 * h)
        dt = (primitive(u, v + h)[0] - primitive(u, v - h)[0]) / (2 * h)
        np.testing.assert_allclose(ds - dt, jacobian(u, v), rtol=2e-8, atol=2e-8)

    def test_each_oriented_angular_side(self):
        for case in self.report["cases"]:
            with self.subTest(epsilon=case["epsilon"]):
                np.testing.assert_allclose(case["angular_sides"], np.pi / 2, rtol=0, atol=2e-12)
                self.assertAlmostEqual(sum(case["angular_sides"]), 2 * np.pi, places=11)

    def test_inner_boundary_values_and_limit(self):
        targets = (11.012643442745, 12.172008567855, 12.550579274653, 12.566212700689)
        observed = [row["inner_boundary"] for row in self.report["cases"]]
        np.testing.assert_allclose(observed, targets, rtol=0, atol=5e-9)
        errors = np.abs(np.array(observed) - self.report["limit"])
        self.assertTrue(np.all(np.diff(errors) < 0))
        self.assertLess(errors[-1], 0.00016)

    def test_excluded_integral_bound(self):
        for case in self.report["cases"]:
            with self.subTest(epsilon=case["epsilon"]):
                self.assertLessEqual(abs(case["excluded_integral"]), case["excluded_integral_bound"])

    def test_excision_and_periodic_outer_boundary(self):
        np.testing.assert_allclose(sum(boundary_sides(OUTER)), 0, atol=5e-13)
        r = 0.05
        a, b, c, d = OUTER
        pieces = ((a, -r, c, d), (r, b, c, d), (-r, r, c, -r), (-r, r, r, d))
        exterior = sum(integrate_rectangle(jacobian, piece) for piece in pieces)
        self.assertAlmostEqual(exterior, -sum(boundary_sides((-r, r, -r, r))), places=10)

    def test_direct_gauss_quadrature_and_reversal(self):
        self.assertAlmostEqual(self.report["jacobian_integral"], -4 * np.pi, places=10)
        self.assertAlmostEqual(self.report["orientation_reversed_jacobian_integral"], 4 * np.pi, places=10)


if __name__ == "__main__":
    unittest.main()
