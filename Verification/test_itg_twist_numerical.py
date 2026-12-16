import unittest

from itg_twist_numerical import coeff, remainder_constant, run


class ITGTwistNumericalTests(unittest.TestCase):
    def test_t32_reference_coefficients(self):
        second, fourth = coeff(2 / 3)
        self.assertAlmostEqual(second, 5 / 18)
        self.assertAlmostEqual(fourth, -47 / 216)

    def test_remainder_constant_matches_expanded_coefficients(self):
        k, beta = 2 / 3, 0.156
        d = 1 + k**2
        h = 2 * (1 + d * beta)
        r = 1 / (1 - beta)
        expected = (
            231 / 1024 * h**6 * r**13
            + 315 / 256 * h**4 * d * r**11
            + 105 / 64 * h**2 * d**2 * r**9
            + 5 / 16 * d**3 * r**7
        )
        self.assertAlmostEqual(remainder_constant(k, beta), expected)

    def test_handoff_scan(self):
        report = run()
        self.assertEqual(report["N"], [2048, 4096])
        self.assertEqual(report["cases"], 70)
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(
            report["checks"],
            {
                "scalar_cartesian": True,
                "triple_identity": True,
                "quadrature_refinement": True,
                "evenness": True,
                "thin_limit_exact_b0": True,
                "remainder_bound_diagnostic": True,
            },
        )


if __name__ == "__main__":
    unittest.main()
