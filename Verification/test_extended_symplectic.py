"""FP64 numerical verification checks for Story 01 (SST_T082-T083 Symplectic Structure)."""

from __future__ import annotations

import math
import unittest


def action_phase_hamiltonian(c: float, p: float, e0: float) -> float:
    return math.sqrt(p * p * c * c + e0 * e0)


def kirchhoff_energy(gammas: list[float], xs: list[float], ys: list[float]) -> float:
    total = 0.0
    n = len(gammas)
    for i in range(n):
        for j in range(n):
            if i != j:
                r2 = (xs[i] - xs[j]) ** 2 + (ys[i] - ys[j]) ** 2
                total += gammas[i] * gammas[j] * math.log(r2)
    return -total / (8.0 * math.pi)


def kirchhoff_rhs(gammas: list[float], xs: list[float], ys: list[float]) -> tuple[list[float], list[float]]:
    n = len(gammas)
    dx = [0.0] * n
    dy = [0.0] * n
    for i in range(n):
        vx, vy = 0.0, 0.0
        for j in range(n):
            if i != j:
                rx = xs[i] - xs[j]
                ry = ys[i] - ys[j]
                r2 = rx * rx + ry * ry
                vx += -gammas[j] * ry / (2.0 * math.pi * r2)
                vy += gammas[j] * rx / (2.0 * math.pi * r2)
        dx[i], dy[i] = vx, vy
    return dx, dy


class ExtendedSymplecticTests(unittest.TestCase):
    def test_sp2n_inverse_and_det(self) -> None:
        # 2x2 symplectic shear M = [[1, s], [0, 1]] and squeeze diag(a, 1/a)
        a, s = 1.7, -0.6
        m = [[a, a * s], [0.0, 1.0 / a]]
        j = [[0.0, 1.0], [-1.0, 0.0]]
        # Check M^T J M = J
        mt = [[m[0][0], m[1][0]], [m[0][1], m[1][1]]]
        mtj = [[sum(mt[r][k] * j[k][c] for k in range(2)) for c in range(2)] for r in range(2)]
        res = [[sum(mtj[r][k] * m[k][c] for k in range(2)) for c in range(2)] for r in range(2)]
        for r in range(2):
            for c in range(2):
                self.assertAlmostEqual(res[r][c], j[r][c], places=12)
        det = m[0][0] * m[1][1] - m[0][1] * m[1][0]
        self.assertAlmostEqual(det * det, 1.0, places=12)

    def test_action_phase_mass_shell_fixed_p_vs_fixed_v_guard(self) -> None:
        c = 2.99792458e8
        e0 = 8.1871057769e-14
        omega0 = 7.76344066e20
        p = 0.75 * e0 / c
        h = action_phase_hamiltonian(c, p, e0)
        v = p * c * c / h
        swirl_clock = math.sqrt(1.0 - (v / c) ** 2)
        gamma = 1.0 / swirl_clock
        self.assertAlmostEqual(swirl_clock, e0 / h, places=12)
        # Finite-difference check of fixed-P derivative dH/dI = omega0 / gamma
        eps = 1e-6 * e0 / omega0
        dH_dI_num = (
            action_phase_hamiltonian(c, p, e0 + omega0 * eps)
            - action_phase_hamiltonian(c, p, e0 - omega0 * eps)
        ) / (2.0 * eps)
        fixed_p_rate = omega0 / gamma
        fixed_v_rate = gamma * omega0
        self.assertAlmostEqual(dH_dI_num / fixed_p_rate, 1.0, places=9)
        self.assertGreater(abs(fixed_v_rate - fixed_p_rate) / fixed_p_rate, 0.5)

    def test_kirchhoff_point_vortex_e2_invariants_and_rk4_conservation(self) -> None:
        gammas = [1.2, -0.7, 0.9]
        xs = [0.0, 1.5, -0.8]
        ys = [0.4, -0.3, 1.1]

        def invariants(x: list[float], y: list[float]) -> tuple[float, float, float, float]:
            H = kirchhoff_energy(gammas, x, y)
            Q = sum(g * xi for g, xi in zip(gammas, x))
            P = sum(g * yi for g, yi in zip(gammas, y))
            L = sum(g * (xi * xi + yi * yi) for g, xi, yi in zip(gammas, x, y))
            return H, Q, P, L

        H0, Q0, P0, L0 = invariants(xs, ys)
        # Translation and rotation invariance of Kirchhoff Hamiltonian
        theta = 0.63
        ct, st = math.cos(theta), math.sin(theta)
        self.assertAlmostEqual(
            kirchhoff_energy(gammas, [xi + 2.3 for xi in xs], [yi - 1.7 for yi in ys]),
            H0,
            places=12,
        )
        self.assertAlmostEqual(
            kirchhoff_energy(
                gammas,
                [ct * xi - st * yi for xi, yi in zip(xs, ys)],
                [st * xi + ct * yi for xi, yi in zip(xs, ys)],
            ),
            H0,
            places=12,
        )
        # RK4 integration conserving H, Q, P, L
        dt = 0.005
        x, y = list(xs), list(ys)
        for _ in range(200):
            k1x, k1y = kirchhoff_rhs(gammas, x, y)
            k2x, k2y = kirchhoff_rhs(
                gammas,
                [xi + 0.5 * dt * kx for xi, kx in zip(x, k1x)],
                [yi + 0.5 * dt * ky for yi, ky in zip(y, k1y)],
            )
            k3x, k3y = kirchhoff_rhs(
                gammas,
                [xi + 0.5 * dt * kx for xi, kx in zip(x, k2x)],
                [yi + 0.5 * dt * ky for yi, ky in zip(y, k2y)],
            )
            k4x, k4y = kirchhoff_rhs(
                gammas,
                [xi + dt * kx for xi, kx in zip(x, k3x)],
                [yi + dt * ky for yi, ky in zip(y, k3y)],
            )
            x = [xi + (dt / 6.0) * (a + 2 * b + 2 * c + d) for xi, a, b, c, d in zip(x, k1x, k2x, k3x, k4x)]
            y = [yi + (dt / 6.0) * (a + 2 * b + 2 * c + d) for yi, a, b, c, d in zip(y, k1y, k2y, k3y, k4y)]
        H1, Q1, P1, L1 = invariants(x, y)
        self.assertAlmostEqual(H1, H0, places=9)
        self.assertAlmostEqual(Q1, Q0, places=11)
        self.assertAlmostEqual(P1, P0, places=11)
        self.assertAlmostEqual(L1, L0, places=10)

    def test_chronos_kelvin_scaling_invariance(self) -> None:
        r0, v0, lam = 1.40897017e-15, 1.09384563e6, 2.5
        gamma0 = 2.0 * math.pi * r0 * v0
        gamma_scaled = 2.0 * math.pi * (lam * r0) * (v0 / lam)
        self.assertAlmostEqual(gamma_scaled, gamma0, places=18)


if __name__ == "__main__":
    unittest.main()
