"""Independent numerical regressions for the RC4 T012 Hopf Gauss-map benchmarks.

These are resolution-limited numerical checks. They are not a proof of the global
degree identity or of nontrivial GaussDegreeData existence.
"""

from __future__ import annotations

import math
import unittest

import numpy as np

TWO_PI = 2.0 * math.pi


def hopf_pos(s, t):
    th = TWO_PI * s
    ph = TWO_PI * t
    C = np.stack([np.cos(th), np.sin(th), np.zeros_like(th)], axis=-1)
    D = np.stack([1.0 + np.cos(ph), np.zeros_like(ph), np.sin(ph)], axis=-1)
    return C, D


def hopf_tang(s, t):
    th = TWO_PI * s
    ph = TWO_PI * t
    Cp = TWO_PI * np.stack([-np.sin(th), np.cos(th), np.zeros_like(th)], axis=-1)
    Dp = TWO_PI * np.stack([-np.sin(ph), np.zeros_like(ph), np.cos(ph)], axis=-1)
    return Cp, Dp


def hopf_T(s, t):
    th = TWO_PI * s
    ph = TWO_PI * t
    return np.cos(ph) - np.cos(th) * (1.0 + np.cos(ph))


def hopf_P(s, t):
    th = TWO_PI * s
    ph = TWO_PI * t
    return (1.0 - np.cos(th)) * (1.0 + np.cos(ph))


def radial_derivative(d, w):
    n = np.linalg.norm(d, axis=-1, keepdims=True)
    return (w / n) - (np.sum(d * w, axis=-1, keepdims=True) / n**3) * d


def jacobian_radial(s, t):
    """Jacobian via the actual SST radial-derivative definition (d = D - C)."""
    C, D = hopf_pos(s, t)
    Cp, Dp = hopf_tang(s, t)
    d = D - C
    g = d / np.linalg.norm(d, axis=-1, keepdims=True)
    return np.sum(g * np.cross(radial_derivative(d, -Cp), radial_derivative(d, Dp)), axis=-1)


def jacobian_closed(s, t):
    C, D = hopf_pos(s, t)
    d = D - C
    n = np.linalg.norm(d, axis=-1)
    return 4.0 * math.pi**2 * hopf_T(s, t) / n**3


def jacobian_P(s, t):
    P = hopf_P(s, t)
    return 4.0 * math.pi**2 * (P - 1.0) / (1.0 + 2.0 * P) ** 1.5


class HopfGaussMapTests(unittest.TestCase):
    def test_exact_squared_distance_formula(self):
        rng = np.random.default_rng(0)
        s = rng.random(200)
        t = rng.random(200)
        C, D = hopf_pos(s, t)
        n2 = np.sum((D - C) ** 2, axis=-1)
        expected = 1.0 + 2.0 * hopf_P(s, t)
        expected_T = 3.0 + 2.0 * hopf_T(s, t)
        np.testing.assert_allclose(n2, expected, rtol=1e-12, atol=1e-12)
        np.testing.assert_allclose(n2, expected_T, rtol=1e-12, atol=1e-12)
        np.testing.assert_allclose(hopf_T(s, t), hopf_P(s, t) - 1.0, rtol=1e-12, atol=1e-12)

    def test_radial_jacobian_matches_closed_forms(self):
        s = (np.arange(80) + 0.5) / 80.0
        t = (np.arange(80) + 0.5) / 80.0
        S, T = np.meshgrid(s, t, indexing="ij")
        Jr = jacobian_radial(S, T)
        Jc = jacobian_closed(S, T)
        Jp = jacobian_P(S, T)
        np.testing.assert_allclose(Jr, Jc, rtol=1e-10, atol=1e-10)
        np.testing.assert_allclose(Jr, Jp, rtol=1e-10, atol=1e-10)

    def test_positive_and_negative_jacobian_contributions(self):
        N = 1200
        s = (np.arange(N) + 0.5) / N
        S, T = np.meshgrid(s, s, indexing="ij")
        Jv = jacobian_radial(S, T)
        pos = (Jv * (Jv > 0)).mean() / (4.0 * math.pi)
        neg = (-Jv * (Jv < 0)).mean() / (4.0 * math.pi)
        total = Jv.mean() / (4.0 * math.pi)
        self.assertAlmostEqual(pos, 0.0944747045454, places=3)
        self.assertAlmostEqual(neg, 1.0944747045454, places=3)
        self.assertAlmostEqual(total, -1.0, places=2)

    def test_exact_regular_fiber_benchmarks(self):
        # Unshifted: (0, 1/2) → y_minus, J = -4π²
        self.assertAlmostEqual(float(jacobian_radial(0.0, 0.5)), -4.0 * math.pi**2, places=10)
        # Unshifted y_plus fibers
        self.assertAlmostEqual(float(jacobian_radial(0.0, 0.0)), -4.0 * math.pi**2, places=10)
        self.assertAlmostEqual(float(jacobian_radial(0.5, 0.0)), 4.0 * math.pi**2 / 9.0, places=10)
        self.assertAlmostEqual(float(jacobian_radial(0.5, 0.5)), -4.0 * math.pi**2, places=10)
        # Shifted cores C(s+1/4), D(t+1/4): Jacobian at parameter (s,t) equals
        # the unshifted Jacobian at (s+1/4, t+1/4).
        self.assertAlmostEqual(
            float(jacobian_radial(np.mod(0.75 + 0.25, 1.0), np.mod(0.25 + 0.25, 1.0))),
            -4.0 * math.pi**2,
            places=10,
        )
        self.assertAlmostEqual(
            float(jacobian_radial(np.mod(0.75 + 0.25, 1.0), np.mod(0.75 + 0.25, 1.0))),
            -4.0 * math.pi**2,
            places=10,
        )
        self.assertAlmostEqual(
            float(jacobian_radial(np.mod(0.25 + 0.25, 1.0), np.mod(0.75 + 0.25, 1.0))),
            4.0 * math.pi**2 / 9.0,
            places=10,
        )
        self.assertAlmostEqual(
            float(jacobian_radial(np.mod(0.25 + 0.25, 1.0), np.mod(0.25 + 0.25, 1.0))),
            -4.0 * math.pi**2,
            places=10,
        )

    def test_orientation_reversal(self):
        """Reversing the orientation of C (reparametrization s ↦ 1−s with negated tangent) flips J.

        Domain reindexing alone leaves J invariant (Lean ``hopf_jacobian_reflect_s``);
        the orientation-reversed core is a different map and flips the sign.
        """
        s = (np.arange(100) + 0.5) / 100.0
        S, T = np.meshgrid(s, s, indexing="ij")
        J = jacobian_radial(S, T)
        # Positions of reversed C equal C(1−s); its parameter derivative is −C'(1−s).
        C, D = hopf_pos(1.0 - S, T)
        Cp, Dp = hopf_tang(1.0 - S, T)
        d = D - C
        g = d / np.linalg.norm(d, axis=-1, keepdims=True)
        # SST radial formula uses −C.tangent; with C.tangent = −Cp this becomes +Cp.
        J_rev = np.sum(
            g * np.cross(radial_derivative(d, Cp), radial_derivative(d, Dp)), axis=-1
        )
        np.testing.assert_allclose(J_rev, -J, rtol=1e-9, atol=1e-9)
        # Sanity: mere domain reflection does not flip the sign.
        np.testing.assert_allclose(jacobian_radial(1.0 - S, T), J, rtol=1e-9, atol=1e-9)

    def test_phase_shift_invariance(self):
        s = (np.arange(60) + 0.5) / 60.0
        S, T = np.meshgrid(s, s, indexing="ij")
        J0 = jacobian_radial(S, T)
        J1 = jacobian_radial(np.mod(S + 0.25, 1.0), np.mod(T + 0.25, 1.0))
        self.assertAlmostEqual(float(J0.mean()), float(J1.mean()), places=6)

    def test_coplanar_unlink_near_zero(self):
        """Two coplanar circles (centers 0 and 3) have vanishing Jacobian."""
        N = 64
        s = (np.arange(N) + 0.5) / N
        S, T = np.meshgrid(s, s, indexing="ij")
        th = TWO_PI * S
        ph = TWO_PI * T
        C = np.stack([np.cos(th), np.sin(th), np.zeros_like(th)], axis=-1)
        D = np.stack([3.0 + np.cos(ph), np.sin(ph), np.zeros_like(ph)], axis=-1)
        Cp = TWO_PI * np.stack([-np.sin(th), np.cos(th), np.zeros_like(th)], axis=-1)
        Dp = TWO_PI * np.stack([-np.sin(ph), np.cos(ph), np.zeros_like(ph)], axis=-1)
        d = D - C
        g = d / np.linalg.norm(d, axis=-1, keepdims=True)
        J = np.sum(g * np.cross(radial_derivative(d, -Cp), radial_derivative(d, Dp)), axis=-1)
        self.assertLess(float(np.max(np.abs(J))), 1e-10)

    def test_resolution_refinement_integral(self):
        totals = []
        for N in (200, 400, 800):
            s = (np.arange(N) + 0.5) / N
            S, T = np.meshgrid(s, s, indexing="ij")
            totals.append(float(jacobian_radial(S, T).mean() / (4.0 * math.pi)))
        self.assertLess(abs(totals[-1] + 1.0), abs(totals[0] + 1.0) + 1e-3)
        self.assertAlmostEqual(totals[-1], -1.0, places=2)

    def test_sampled_multiplicities_are_numerical_evidence_only(self):
        """Reproduce Claude's triangulation multiplicity probe at reduced resolution."""
        M = 200
        a = np.arange(M + 1) / M
        S2, T2 = np.meshgrid(a, a, indexing="ij")
        C, D = hopf_pos(S2, T2)
        d = D - C
        G = d / np.linalg.norm(d, axis=-1, keepdims=True)

        def tri(i0, j0, i1, j1, i2, j2):
            return (
                G[i0 : i0 + M, j0 : j0 + M].reshape(-1, 3),
                G[i1 : i1 + M, j1 : j1 + M].reshape(-1, 3),
                G[i2 : i2 + M, j2 : j2 + M].reshape(-1, 3),
            )

        tris = [tri(0, 0, 1, 0, 1, 1), tri(0, 0, 1, 1, 0, 1)]
        A = np.concatenate([t[0] for t in tris])
        B = np.concatenate([t[1] for t in tris])
        Cc = np.concatenate([t[2] for t in tris])
        orient = np.sign(np.einsum("ij,ij->i", A, np.cross(B, Cc)))
        ctr = A + B + Cc
        rng = np.random.default_rng(1)
        Y = rng.normal(size=(300, 3))
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        signed = []
        unsigned = []
        for y in Y:
            d1 = np.einsum("ij,j->i", np.cross(A, B), y) * orient > 0
            d2 = np.einsum("ij,j->i", np.cross(B, Cc), y) * orient > 0
            d3 = np.einsum("ij,j->i", np.cross(Cc, A), y) * orient > 0
            ins = d1 & d2 & d3 & (ctr @ y > 0)
            signed.append(int(orient[ins].sum()))
            unsigned.append(int(ins.sum()))
        signed = np.asarray(signed)
        unsigned = np.asarray(unsigned)
        # Reference qualitative pattern from Claude's N=500 / 300-sample run.
        self.assertTrue(np.all(signed == -1) or (signed == -1).mean() > 0.9)
        self.assertIn(1, unsigned)
        self.assertIn(3, unsigned)


if __name__ == "__main__":
    unittest.main()
