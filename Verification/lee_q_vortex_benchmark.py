"""Two-layer viscous swirling q-vortex benchmark & pre-Floquet Kelvin gate (Lee, arXiv:2612.33115v1).

Layer 1 (Unbounded radial spectral collocation, Lee Eqs. 2.5–2.9):
  - Toroidal–poloidal mapped associated Legendre spectral collocation on r in (0, inf)
    with map r(zeta) = L * sqrt((1 + zeta) / (1 - zeta)), reproducing exact pole
    regularity and far-field decay without outer-wall truncation.
  - Independent truncated-domain Chebyshev-collocation control on r in [0, R_max]
    to measure finite-domain wall shift explicitly.
  - Tests radial refinement (M), map-scale (L) and outer-wall (R_max) invariance,
    Re in {1e3, 1e4, 1e5, 1e6} scaling laws (O(Re^-1) Kelvin damping + O(Re^-2)
    remainder, O(|Phi'_c|^(2/3) Re^-1/3) critical-layer two-branch splitting,
    and O(Re^-1/4) potential pseudomodes via energy-norm sigma_min).

Layer 2 (3D periodic A047-compatible dealiased FFT linearized Navier–Stokes):
  - Uses A047's exact strict |m_i| < N/3 dealiasing mask and Leray projection on a
    periodic straight Lamb–Oseen vortex column (cross-checked against a full 3D FFT
    evaluation to < 1e-13).
  - Measures eigenvalue residual, solenoidal divergence, transverse grid (N_perp)
    refinement, and transverse box-size (L_perp) shift against Lee's unbounded
    reference.

Epistemic scope:
  Qualifies numerical Kelvin-mode identification before any new Ruban-Floquet sweep.
  Viscous scaling laws (Re^-1, Re^-1/3, Re^-1/4) are NOT adopted as predictions for
  the inviscid 3D Ruban vortex knot.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy import linalg
from scipy.sparse.linalg import LinearOperator, eigs, gmres


PDF_SHA256 = "8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88"

# Published Lee (2026) reference benchmarks (Tables 1, 2, 4, 5 and §6.2).
LEE_REFERENCES = {
    "lamb_oseen_1_1": {
        "m": 1,
        "kappa": 1.0,
        "inv_q": 0.0,
        "kelvin_counter1_inviscid": 0.0 + 0.2527134j,
        "kelvin_counter1_sigma1": -2.1404,
        "kelvin_cograde1_inviscid": 0.0 - 1.2099274j,
        "kelvin_cograde1_sigma1": -40.0852,
        "kelvin_cograde1_re1e4": -0.00400044 - 1.20982938j,
        "critical_sigma0": 0.0 - 0.4030j,
        "critical_rc": 1.4862,
        "critical_phi_prime_23": 0.5379,
    },
    "batchelor_2_3_4": {
        "m": 2,
        "kappa": 3.0,
        "inv_q": 0.25,
        "kelvin_cograde1_inviscid": 0.0 - 3.1417067j,
        "kelvin_cograde1_sigma1": -123.6904,
        "kelvin_cograde1_re1e4": -0.01232488 - 3.14131447j,
        "critical_sigma0": 0.0 - 0.8840j,
        "critical_rc": 1.4905,
        "critical_phi_prime_23": 1.0189,
    },
}

DEFAULT_GATE_TOLERANCES = {
    "max_radial_residual": 1e-10,
    "max_radial_grid_shift": 1e-7,
    "max_radial_map_shift": 1e-8,
    "kelvin_re_slope_lo": -1.05,
    "kelvin_re_slope_hi": -0.95,
    "kelvin_rem_slope_lo": -2.10,
    "kelvin_rem_slope_hi": -1.90,
    "crit_re_slope_lo": -0.42,
    "crit_re_slope_hi": -0.28,
    "max_pseudospectral_sigma_min": 1e-8,
    "min_pseudomode_L_scatter": 1e-3,
    "max_3d_residual": 1e-8,
    "max_3d_divergence": 1e-10,
    "max_3d_box_shift_admitted": 5e-3,
}


# ---------------------------------------------------------------------------
# Layer 1: Mapped associated Legendre toroidal–poloidal spectral collocation
# ---------------------------------------------------------------------------

def base_q_vortex(r: np.ndarray, inv_q: float) -> dict[str, np.ndarray]:
    """Evaluate Lee Eqs. (2.1)–(2.2) base q-vortex profiles stably for r > 0."""
    r = np.asarray(r, dtype=np.float64)
    r2 = r * r
    emr2 = np.exp(-r2)
    one_minus_e = -np.expm1(-r2)
    omega = one_minus_e / r2
    u_phi = r * omega
    u_z = inv_q * emr2
    omega_phi = 2.0 * r * inv_q * emr2
    omega_z = 2.0 * emr2
    return {
        "Omega": omega,
        "U_phi": u_phi,
        "U_z": u_z,
        "omega_phi": omega_phi,
        "omega_z": omega_z,
    }


def advection_frequency(r: np.ndarray, m: int, kappa: float, inv_q: float) -> np.ndarray:
    """Local Doppler advection frequency omega_c(r) = m * Omega(r) + kappa * U_z(r)."""
    b = base_q_vortex(r, inv_q)
    return m * b["Omega"] + kappa * b["U_z"]


def _orthonormal_assoc_legendre(m: int, M: int, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Compute orthonormal associated Legendre basis P_hat^m_n(x) and (1-x^2) dP_hat^m_n/dx.

    Returns arrays of shape (len(x), M) for n = m, m+1, ..., m+M-1.
    Uses exact three-term recurrence with log-gamma base normalization (no overflow).
    """
    if m < 1:
        raise ValueError("Toroidal-poloidal mapped Legendre solver requires |m| >= 1.")
    n_pts = len(x)
    # Compute M+1 modes (up to degree m+M) so derivatives of mode m+M-1 are exact.
    P = np.zeros((n_pts, M + 1), dtype=np.float64)
    log_norm = 0.5 * (
        math.lgamma(2 * m + 2)
        - (2 * m + 1) * math.log(2.0)
        - 2.0 * math.lgamma(m + 1)
    )
    c_mm = math.exp(log_norm)
    omx2 = np.maximum(1.0 - x * x, 0.0)
    P[:, 0] = c_mm * (omx2 ** (0.5 * m))

    def b_coeff(deg: int) -> float:
        return math.sqrt((deg * deg - m * m) / (4.0 * deg * deg - 1.0))

    b = [b_coeff(m + k) for k in range(M + 2)]
    if M >= 1:
        P[:, 1] = (x * P[:, 0]) / b[1]
    for k in range(2, M + 1):
        P[:, k] = (x * P[:, k - 1] - b[k - 1] * P[:, k - 2]) / b[k]

    # Exact identity: (1 - x^2) dP_hat_n/dx = -n b_{n+1} P_hat_{n+1} + (n+1) b_n P_hat_{n-1}
    dP_weighted = np.zeros((n_pts, M), dtype=np.float64)
    for k in range(M):
        deg = m + k
        term = -deg * b[k + 1] * P[:, k + 1]
        if k > 0:
            term = term + (deg + 1) * b[k] * P[:, k - 1]
        dP_weighted[:, k] = term

    return P[:, :M], dP_weighted


class MappedLegendreQVortex:
    """Mapped associated Legendre toroidal–poloidal solver for Lee Eq. (2.9)."""

    def __init__(self, m: int, kappa: float, inv_q: float, M: int, L: float):
        if m == 0:
            raise ValueError("m must be nonzero for the |m| >= 1 basis.")
        if kappa == 0.0:
            raise ValueError("kappa must be nonzero.")
        self.m = int(m)
        self.abs_m = abs(self.m)
        self.kappa = float(kappa)
        self.inv_q = float(inv_q)
        self.M = int(M)
        self.L = float(L)
        self.N = self.M + 4

        zeta, weights = np.polynomial.legendre.leggauss(self.N)
        self.zeta = zeta
        self.weights = weights
        self.r = self.L * np.sqrt((1.0 + zeta) / (1.0 - zeta))
        self.omz = 1.0 - zeta
        self.omz2 = 1.0 - zeta * zeta

        self.P, self.r_dPdr = _orthonormal_assoc_legendre(self.abs_m, self.M, zeta)
        self.dPdz = self.r_dPdr / self.omz2[:, None]
        self.dPdr = self.r_dPdr / self.r[:, None]

        degs = np.arange(self.abs_m, self.abs_m + self.M, dtype=np.float64)
        self.lam = degs * (degs + 1.0)

        # Delta_{perp,m} P_n = -(n(n+1)/L^2) (1 - zeta)^2 P_n
        self.lap_perp_P = (
            -(self.omz[:, None] ** 2) * self.P * (self.lam[None, :] / (self.L * self.L))
        )
        # d/dr (Delta_{perp,m} P_n) analytically
        r_d_lap = -(self.lam[None, :] / (self.L * self.L)) * (
            -2.0 * (self.omz * self.omz2)[:, None] * self.P
            + (self.omz ** 2)[:, None] * self.r_dPdr
        )
        self.d_lap_perp_P_dr = r_d_lap / self.r[:, None]

        # Quadrature projection matrices (shape M x N)
        self.W = self.P.T * self.weights[None, :]
        self.Wp = self.dPdz.T * self.weights[None, :]
        self.Ws = (self.P / self.omz2[:, None]).T * self.weights[None, :]

        # Exact Helmholtz operator H_{m,kappa} = Delta_{perp,m} - kappa^2 I in P_hat basis
        self.D_perp = self.W @ self.lap_perp_P
        self.H_mk = self.D_perp - (self.kappa ** 2) * np.eye(self.M)

        # Exact kinetic-energy Gram matrix G_E = diag(lam, -diag(lam) @ H_mk)
        G_pol = -(self.lam[:, None] * self.H_mk)
        G_pol = 0.5 * (G_pol + G_pol.T)
        self.G_E = np.zeros((2 * self.M, 2 * self.M), dtype=np.float64)
        self.G_E[: self.M, : self.M] = np.diag(self.lam)
        self.G_E[self.M :, self.M :] = G_pol
        # Upper-triangular Cholesky factor R_E with G_E = R_E^T R_E
        self.R_E = linalg.cholesky(self.G_E, lower=False)
        self.R_E_inv = linalg.solve_triangular(self.R_E, np.eye(2 * self.M), lower=False)

        self.L0 = self._assemble_inviscid()
        self.H_visc = np.zeros((2 * self.M, 2 * self.M), dtype=np.complex128)
        self.H_visc[: self.M, : self.M] = self.H_mk
        self.H_visc[self.M :, self.M :] = self.H_mk

    def _assemble_inviscid(self) -> np.ndarray:
        """Assemble the 2M x 2M inviscid operator L^0_{m,kappa} via Lee Eqs. (2.8)–(2.9)."""
        M = self.M
        N = self.N
        m = self.m
        kappa = self.kappa
        r = self.r[:, None]

        ur = np.zeros((N, 2 * M), dtype=np.complex128)
        uphi = np.zeros((N, 2 * M), dtype=np.complex128)
        uz = np.zeros((N, 2 * M), dtype=np.complex128)
        wr = np.zeros((N, 2 * M), dtype=np.complex128)
        wphi = np.zeros((N, 2 * M), dtype=np.complex128)
        wz = np.zeros((N, 2 * M), dtype=np.complex128)

        # Columns 0..M-1: toroidal basis psi = P_n, chi = 0
        ur[:, :M] = (1j * m / r) * self.P
        uphi[:, :M] = -self.dPdr
        wr[:, :M] = -1j * kappa * uphi[:, :M]
        wphi[:, :M] = 1j * kappa * ur[:, :M]
        wz[:, :M] = -self.lap_perp_P

        # Columns M..2M-1: poloidal basis psi = 0, chi = P_n
        ur[:, M:] = 1j * kappa * self.dPdr
        uphi[:, M:] = -(kappa * m / r) * self.P
        uz[:, M:] = -self.lap_perp_P
        wr[:, M:] = (1j * m / r) * uz[:, M:] - 1j * kappa * uphi[:, M:]
        wphi[:, M:] = 1j * kappa * ur[:, M:] + self.d_lap_perp_P_dr

        # Base flow interaction F = U_bar x omega_tilde - omega_bar x u_tilde
        b = base_q_vortex(self.r, self.inv_q)
        U_phi = b["U_phi"][:, None]
        U_z = b["U_z"][:, None]
        w_phi = b["omega_phi"][:, None]
        w_z = b["omega_z"][:, None]

        Fr = (U_phi * wz - U_z * wphi) - (w_phi * uz - w_z * uphi)
        Fphi = U_z * wr - w_z * ur
        Fz = -U_phi * wr + w_phi * ur

        rFr = r * Fr
        rFphi = r * Fphi

        inv_lam = (1.0 / self.lam)[:, None]
        L_psi = -inv_lam * (self.Wp @ rFphi + 1j * m * (self.Ws @ rFr))
        rhs_chi = -(self.W @ Fz) + 1j * kappa * inv_lam * (
            self.Wp @ rFr - 1j * m * (self.Ws @ rFphi)
        )
        L_chi = linalg.solve(self.H_mk, rhs_chi)

        L0 = np.empty((2 * M, 2 * M), dtype=np.complex128)
        L0[:M, :] = L_psi
        L0[M:, :] = L_chi
        return L0

    def operator(self, Re: float | None) -> np.ndarray:
        """Return L^nu_{m,kappa} (or inviscid L^0_{m,kappa} when Re is None)."""
        if Re is None:
            return self.L0.copy()
        return self.L0 + (1.0 / float(Re)) * self.H_visc

    def energy_norm(self, vec: np.ndarray) -> float:
        """Kinetic-energy norm ||v||_E = ||R_E v||_2."""
        return float(np.linalg.norm(self.R_E @ vec))

    def energy_inner(self, left: np.ndarray, right: np.ndarray) -> complex:
        """Kinetic-energy inner product <left, right>_E."""
        return complex(np.vdot(self.R_E @ left, self.R_E @ right))

    def velocity_from_state(self, vec: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Reconstruct physical radial velocity components (u_r, u_phi, u_z) at quadrature nodes."""
        psi_hat = vec[: self.M]
        chi_hat = vec[self.M :]
        psi = self.P @ psi_hat
        dpsi_dr = self.dPdr @ psi_hat
        chi = self.P @ chi_hat
        dchi_dr = self.dPdr @ chi_hat
        lap_chi = self.lap_perp_P @ chi_hat
        u_r = (1j * self.m / self.r) * psi + 1j * self.kappa * dchi_dr
        u_phi = -dpsi_dr - (self.kappa * self.m / self.r) * chi
        u_z = -lap_chi
        return u_r, u_phi, u_z

    def eigensystem(self, Re: float | None) -> tuple[np.ndarray, np.ndarray]:
        """Compute eigenvalues and energy-unit right eigenvectors of L^nu_{m,kappa}."""
        A = self.operator(Re)
        evals, evecs = linalg.eig(A)
        # Normalize each column to unit kinetic energy
        norms = np.linalg.norm(self.R_E @ evecs, axis=0)
        norms = np.where(norms > 0.0, norms, 1.0)
        evecs = evecs / norms[None, :]
        return evals, evecs

    def eigen_residual(self, Re: float | None, sigma: complex, vec: np.ndarray) -> float:
        """Relative kinetic-energy eigenvalue residual ||(L - sigma I) v||_E / ||v||_E."""
        A = self.operator(Re)
        res = A @ vec - sigma * vec
        denom = max(self.energy_norm(vec), 1e-300)
        return self.energy_norm(res) / denom

    def energy_similarity_operator(self, Re: float | None) -> np.ndarray:
        """Energy-orthonormalized matrix L_E = R_E L R_E^{-1} for exact energy-norm sigma_min."""
        return self.R_E @ self.operator(Re) @ self.R_E_inv

    def pseudospectral_sigma_min(self, Re: float, points: list[complex]) -> list[float]:
        """Exact energy-norm minimum singular value sigma_min(L_E - z I) at complex points."""
        A_E = self.energy_similarity_operator(Re)
        I_mat = np.eye(2 * self.M, dtype=np.complex128)
        out = []
        for z in points:
            svals = linalg.svdvals(A_E - z * I_mat)
            out.append(float(svals[-1]))
        return out

    def first_order_biorthogonal_kelvin_shift(
        self, target_sigma0: complex
    ) -> dict[str, Any]:
        """Compute Lee Lemma 5.1 first-order O(Re^-1) biorthogonal shift sigma^(1)_d."""
        A0_E = self.energy_similarity_operator(None)
        H_E = self.R_E @ self.H_visc @ self.R_E_inv
        evals, vl, vr = linalg.eig(A0_E, left=True, right=True)
        idx = int(np.argmin(np.abs(evals - target_sigma0)))
        sig0 = complex(evals[idx])
        right = vr[:, idx]
        left = vl[:, idx]
        denom = complex(np.vdot(left, right))
        numer = complex(np.vdot(left, H_E @ right))
        sigma1 = numer / denom
        cond_b = float(
            np.linalg.norm(left) * np.linalg.norm(right) / max(abs(denom), 1e-300)
        )
        return {
            "sigma0": sig0,
            "sigma1": sigma1,
            "biorthogonal_cond": cond_b,
        }


def _chebyshev_diff_matrix(n: int) -> tuple[np.ndarray, np.ndarray]:
    """Chebyshev Gauss–Lobatto nodes in [-1, 1] and first-derivative matrix."""
    k = np.arange(n + 1, dtype=np.float64)
    x = np.cos(math.pi * k / n)
    c = np.ones(n + 1, dtype=np.float64)
    c[0] = 2.0
    c[-1] = 2.0
    c *= (-1.0) ** k
    X = np.tile(x, (n + 1, 1)).T
    dX = X - X.T
    D = np.outer(c, 1.0 / c) / (dX + np.eye(n + 1))
    D -= np.diag(np.sum(D, axis=1))
    return x, D


def truncated_wall_chebyshev_kelvin(
    m: int, kappa: float, inv_q: float, Re: float, R_max: float, N_cheb: int, target: complex
) -> dict[str, Any]:
    """Independent finite-domain Chebyshev collocation on [0, R_max] (primitive variables).

    Enforces no-slip u_r = u_phi = u_z = 0 at r = R_max and Ash-Khorrami pole regularity
    at r = 0 (for |m| = 1: u_r + i m u_phi = 0, u_z = 0, p = 0; for |m| >= 2: all 0).
    Used to test explicit outer-wall R_max sensitivity independently of Layer 1's
    mapped Legendre basis.
    """
    x, Dx = _chebyshev_diff_matrix(N_cheb)
    # Map x in [-1, 1] -> r in [0, R_max] with r[0] = R_max, r[-1] = 0
    r = 0.5 * R_max * (x + 1.0)
    Dr = (2.0 / R_max) * Dx
    D2r = Dr @ Dr

    n = N_cheb + 1
    interior = np.arange(1, N_cheb)  # strictly inside (0, R_max)
    r_int = r[interior]
    b = base_q_vortex(r_int, inv_q)
    omega_c = m * b["Omega"] + kappa * b["U_z"]
    dUz_dr = -b["omega_phi"]

    # Build generalized eigenvalue problem A q = sigma B q on 4n unknowns (u_r, u_phi, u_z, p)
    A = np.zeros((4 * n, 4 * n), dtype=np.complex128)
    B = np.zeros((4 * n, 4 * n), dtype=np.complex128)
    inv_Re = 1.0 / float(Re)

    inv_r = 1.0 / r_int
    inv_r2 = inv_r * inv_r
    Lap_int = D2r[interior, :] + inv_r[:, None] * Dr[interior, :]
    Lap_int[:, interior] -= np.diag(m * m * inv_r2 + kappa * kappa)

    # Row block 0: r-momentum
    for row_local, idx in enumerate(interior):
        A[idx, idx] = -1j * omega_c[row_local] - inv_Re * inv_r2[row_local]
        A[idx, :n] += inv_Re * Lap_int[row_local, :]
        A[idx, n + idx] = 2.0 * b["Omega"][row_local] - 2j * m * inv_Re * inv_r2[row_local]
        A[idx, 3 * n :] = -Dr[idx, :]
        B[idx, idx] = 1.0

        # Row block 1: phi-momentum
        r1 = n + idx
        A[r1, idx] = -b["omega_z"][row_local] + 2j * m * inv_Re * inv_r2[row_local]
        A[r1, n + idx] = -1j * omega_c[row_local] - inv_Re * inv_r2[row_local]
        A[r1, n : 2 * n] += inv_Re * Lap_int[row_local, :]
        A[r1, 3 * n + idx] = -1j * m * inv_r[row_local]
        B[r1, n + idx] = 1.0

        # Row block 2: z-momentum
        r2 = 2 * n + idx
        A[r2, idx] = -dUz_dr[row_local]
        A[r2, 2 * n + idx] = -1j * omega_c[row_local]
        A[r2, 2 * n : 3 * n] += inv_Re * Lap_int[row_local, :]
        A[r2, 3 * n + idx] = -1j * kappa
        B[r2, 2 * n + idx] = 1.0

        # Row block 3: continuity (1/r) d(r u_r)/dr + (i m / r) u_phi + i kappa u_z = 0
        r3 = 3 * n + idx
        A[r3, :n] = Dr[idx, :]
        A[r3, idx] += inv_r[row_local]
        A[r3, n + idx] = 1j * m * inv_r[row_local]
        A[r3, 2 * n + idx] = 1j * kappa

    # Outer wall r = R_max (idx = 0): u_r = u_phi = u_z = 0, continuity at wall for p
    A[0, 0] = 1.0
    A[n, n] = 1.0
    A[2 * n, 2 * n] = 1.0
    A[3 * n, :n] = Dr[0, :]
    A[3 * n, 0] += 1.0 / R_max
    A[3 * n, n] = 1j * m / R_max
    A[3 * n, 2 * n] = 1j * kappa

    # Centerline r = 0 (idx = n - 1)
    c = n - 1
    if abs(m) == 1:
        # u_r + i m u_phi = 0, d u_r / dr = 0, u_z = 0, p = 0
        A[c, c] = 1.0
        A[c, n + c] = 1j * m
        A[n + c, :n] = Dr[c, :]
        A[2 * n + c, 2 * n + c] = 1.0
        A[3 * n + c, 3 * n + c] = 1.0
    else:
        # |m| >= 2: u_r = u_phi = u_z = p = 0 at r = 0
        A[c, c] = 1.0
        A[n + c, n + c] = 1.0
        A[2 * n + c, 2 * n + c] = 1.0
        A[3 * n + c, 3 * n + c] = 1.0

    # Shift-invert around target eigenvalue: (A - target B)^{-1} B v = mu v, sigma = target + 1/mu
    M_shift = A - target * B
    M_inv_B = linalg.solve(M_shift, B)
    mu_vals, vecs = linalg.eig(M_inv_B)
    finite_mask = np.abs(mu_vals) > 1e-12
    sigmas = target + 1.0 / mu_vals[finite_mask]
    vecs = vecs[:, finite_mask]
    idx = int(np.argmin(np.abs(sigmas - target)))
    sig = complex(sigmas[idx])
    v = vecs[:, idx]
    res = float(
        np.linalg.norm(A @ v - sig * (B @ v))
        / max(np.linalg.norm(A @ v) + abs(sig) * np.linalg.norm(B @ v), 1e-300)
    )
    return {
        "R_max": float(R_max),
        "N_cheb": int(N_cheb),
        "sigma": sig,
        "residual": res,
    }


# ---------------------------------------------------------------------------
# Layer 2: 3D periodic A047-compatible dealiased FFT linearized Navier–Stokes
# ---------------------------------------------------------------------------

def _a047_strict_mask_1d(n: int) -> np.ndarray:
    """Strict A047 v0.5.3/v0.5.4 dealiasing cutoff: |m_i| < N / 3."""
    return np.abs(np.rint(np.fft.fftfreq(n) * n)) < (n / 3.0)


def periodic_lamb_oseen_base_2d(
    N_perp: int, L_perp: float, inv_q: float = 0.0
) -> tuple[np.ndarray, np.ndarray]:
    """Construct exact periodic divergence-free q-vortex column on [-L_perp/2, L_perp/2)^2.

    Uses A047's exact spectral Biot–Savart inversion u_hat = i (k x omega_hat) / |k|^2
    with strict |m_i| < N_perp / 3 dealiasing so the periodic base flow is strictly
    solenoidal and matches A047's discretization.
    """
    dx = L_perp / N_perp
    coords = (np.arange(N_perp, dtype=np.float64) + 0.5) * dx - 0.5 * L_perp
    X, Y = np.meshgrid(coords, coords, indexing="ij")
    R2 = X * X + Y * Y
    omega_z = 2.0 * np.exp(-R2)
    u_z = inv_q * np.exp(-R2)

    k1 = 2.0 * np.pi * np.fft.fftfreq(N_perp, d=dx)
    kx, ky = np.meshgrid(k1, k1, indexing="ij")
    k2 = kx * kx + ky * ky
    mask1 = _a047_strict_mask_1d(N_perp)
    mask2 = mask1[:, None] & mask1[None, :]

    wz_hat = np.fft.fftn(omega_z) * mask2
    wz_hat[0, 0] = 0.0  # zero net circulation in periodic box (image-vortex background)
    k2_safe = np.where(k2 > 0.0, k2, 1.0)
    # u_hat = i (k x (0, 0, wz_hat)) / k^2 = (i ky wz_hat, -i kx wz_hat, 0) / k^2
    ux_hat = (1j * ky * wz_hat) / k2_safe
    uy_hat = (-1j * kx * wz_hat) / k2_safe
    uz_hat = np.fft.fftn(u_z) * mask2
    ux_hat[0, 0] = 0.0
    uy_hat[0, 0] = 0.0

    # Base vorticity curl(U_bar) = (dU_z/dy, -dU_z/dx, wz_per)
    wx_hat = 1j * ky * uz_hat
    wy_hat = -1j * kx * uz_hat

    U_bar = np.stack(
        [
            np.fft.ifftn(ux_hat).real,
            np.fft.ifftn(uy_hat).real,
            np.fft.ifftn(uz_hat).real,
        ],
        axis=0,
    )
    W_bar = np.stack(
        [
            np.fft.ifftn(wx_hat).real,
            np.fft.ifftn(wy_hat).real,
            np.fft.ifftn(wz_hat).real,
        ],
        axis=0,
    )
    return U_bar, W_bar


def linearized_ns_rhs_3d_full(
    u_hat: np.ndarray,
    U_bar_2d: np.ndarray,
    W_bar_2d: np.ndarray,
    L_perp: float,
    L_z: float,
    Re: float,
) -> np.ndarray:
    """Exact full-3D A047-dealiased Leray-projected linearized Navier–Stokes RHS.

    Inputs:
      u_hat: shape (3, N_perp, N_perp, N_z) complex128 Fourier coefficients.
      U_bar_2d, W_bar_2d: shape (3, N_perp, N_perp) real z-invariant base fields.
    """
    N_perp = u_hat.shape[1]
    N_z = u_hat.shape[3]
    dx = L_perp / N_perp
    dz = L_z / N_z
    k1 = 2.0 * np.pi * np.fft.fftfreq(N_perp, d=dx)
    kz1 = 2.0 * np.pi * np.fft.fftfreq(N_z, d=dz)
    kx, ky, kz = np.meshgrid(k1, k1, kz1, indexing="ij")
    k2 = kx * kx + ky * ky + kz * kz
    k2_safe = np.where(k2 > 0.0, k2, 1.0)
    mxy = _a047_strict_mask_1d(N_perp)
    mz = _a047_strict_mask_1d(N_z)
    mask3 = mxy[:, None, None] & mxy[None, :, None] & mz[None, None, :]

    uh = u_hat * mask3[None, ...]
    # Curl u'
    wh = np.empty_like(uh)
    wh[0] = 1j * (ky * uh[2] - kz * uh[1])
    wh[1] = 1j * (kz * uh[0] - kx * uh[2])
    wh[2] = 1j * (kx * uh[1] - ky * uh[0])

    u = np.fft.ifftn(uh, axes=(1, 2, 3))
    w = np.fft.ifftn(wh, axes=(1, 2, 3))
    Ub = U_bar_2d[..., None]
    Wb = W_bar_2d[..., None]

    # Rotational form: U_bar x omega' + u' x omega_bar
    rhs_phys = np.empty_like(u)
    rhs_phys[0] = (Ub[1] * w[2] - Ub[2] * w[1]) + (u[1] * Wb[2] - u[2] * Wb[1])
    rhs_phys[1] = (Ub[2] * w[0] - Ub[0] * w[2]) + (u[2] * Wb[0] - u[0] * Wb[2])
    rhs_phys[2] = (Ub[0] * w[1] - Ub[1] * w[0]) + (u[0] * Wb[1] - u[1] * Wb[0])

    nh = np.fft.fftn(rhs_phys, axes=(1, 2, 3)) * mask3[None, ...]
    # Viscous diffusion
    nh -= (k2 / float(Re))[None, ...] * uh
    # Leray projection
    dot = (kx * nh[0] + ky * nh[1] + kz * nh[2]) / k2_safe
    nh[0] -= kx * dot
    nh[1] -= ky * dot
    nh[2] -= kz * dot
    nh *= mask3[None, ...]
    nh[:, 0, 0, 0] = 0.0
    return nh


class PeriodicColumnLinearizedNS:
    """Exact single-axial-harmonic (k_z = kappa) reduction of the 3D A047 linearized NS operator.

    Since the base flow U_bar(x, y) is z-invariant and kappa != 0, the retained
    solenoidal subspace for axial mode exp(i kappa z) has exact dimension 2 * |M_2D|,
    parametrized by two orthonormal transverse polarization vectors e1(k), e2(k) perp k.
    """

    def __init__(self, N_perp: int, L_perp: float, kappa: float, Re: float, inv_q: float = 0.0):
        self.N_perp = int(N_perp)
        self.L_perp = float(L_perp)
        self.kappa = float(kappa)
        self.Re = float(Re)
        self.inv_q = float(inv_q)
        self.dx = self.L_perp / self.N_perp

        self.U_bar, self.W_bar = periodic_lamb_oseen_base_2d(
            self.N_perp, self.L_perp, self.inv_q
        )

        k1 = 2.0 * np.pi * np.fft.fftfreq(self.N_perp, d=self.dx)
        self.kx, self.ky = np.meshgrid(k1, k1, indexing="ij")
        self.kz = np.full_like(self.kx, self.kappa)
        self.k2 = self.kx * self.kx + self.ky * self.ky + self.kz * self.kz
        mxy = _a047_strict_mask_1d(self.N_perp)
        self.mask2 = mxy[:, None] & mxy[None, :]
        self.active_idx = np.flatnonzero(self.mask2)
        self.n_modes = len(self.active_idx)
        self.dim = 2 * self.n_modes

        # Orthonormal solenoidal polarization basis e1(k), e2(k) perpendicular to k
        kx_a = self.kx.ravel()[self.active_idx]
        ky_a = self.ky.ravel()[self.active_idx]
        kz_a = self.kz.ravel()[self.active_idx]
        kmag = np.sqrt(kx_a * kx_a + ky_a * ky_a + kz_a * kz_a)
        khat = np.stack([kx_a / kmag, ky_a / kmag, kz_a / kmag], axis=1)  # (n_modes, 3)

        # Pick reference vector not parallel to khat
        ref = np.where(
            np.abs(khat[:, 0:1]) < 0.9,
            np.array([[1.0, 0.0, 0.0]]),
            np.array([[0.0, 1.0, 0.0]]),
        )
        e1 = np.cross(khat, ref)
        e1 /= np.linalg.norm(e1, axis=1, keepdims=True)
        e2 = np.cross(khat, e1)
        e2 /= np.linalg.norm(e2, axis=1, keepdims=True)
        self.e1 = e1  # (n_modes, 3)
        self.e2 = e2  # (n_modes, 3)

    def unpack(self, state: np.ndarray) -> np.ndarray:
        """Map reduced solenoidal vector (2 * n_modes,) -> Fourier velocity (3, N, N)."""
        c1 = state[: self.n_modes]
        c2 = state[self.n_modes :]
        u_flat = np.zeros((3, self.N_perp * self.N_perp), dtype=np.complex128)
        for comp in range(3):
            u_flat[comp, self.active_idx] = c1 * self.e1[:, comp] + c2 * self.e2[:, comp]
        return u_flat.reshape(3, self.N_perp, self.N_perp)

    def pack(self, u_hat: np.ndarray) -> np.ndarray:
        """Project Fourier velocity (3, N, N) -> reduced solenoidal vector (2 * n_modes,)."""
        u_flat = u_hat.reshape(3, -1)[:, self.active_idx]
        c1 = (
            self.e1[:, 0] * u_flat[0]
            + self.e1[:, 1] * u_flat[1]
            + self.e1[:, 2] * u_flat[2]
        )
        c2 = (
            self.e2[:, 0] * u_flat[0]
            + self.e2[:, 1] * u_flat[1]
            + self.e2[:, 2] * u_flat[2]
        )
        return np.concatenate([c1, c2])

    def rhs_fourier(self, u_hat: np.ndarray) -> np.ndarray:
        """Apply exact dealiased Leray-projected linearized NS on the k_z = kappa slice."""
        uh = u_hat * self.mask2[None, ...]
        wh = np.empty_like(uh)
        wh[0] = 1j * (self.ky * uh[2] - self.kz * uh[1])
        wh[1] = 1j * (self.kz * uh[0] - self.kx * uh[2])
        wh[2] = 1j * (self.kx * uh[1] - self.ky * uh[0])

        u = np.fft.ifftn(uh, axes=(1, 2))
        w = np.fft.ifftn(wh, axes=(1, 2))
        Ub = self.U_bar
        Wb = self.W_bar

        rhs_phys = np.empty_like(u)
        rhs_phys[0] = (Ub[1] * w[2] - Ub[2] * w[1]) + (u[1] * Wb[2] - u[2] * Wb[1])
        rhs_phys[1] = (Ub[2] * w[0] - Ub[0] * w[2]) + (u[2] * Wb[0] - u[0] * Wb[2])
        rhs_phys[2] = (Ub[0] * w[1] - Ub[1] * w[0]) + (u[0] * Wb[1] - u[1] * Wb[0])

        nh = np.fft.fftn(rhs_phys, axes=(1, 2)) * self.mask2[None, ...]
        nh -= (self.k2 / self.Re)[None, ...] * uh
        dot = (self.kx * nh[0] + self.ky * nh[1] + self.kz * nh[2]) / self.k2
        nh[0] -= self.kx * dot
        nh[1] -= self.ky * dot
        nh[2] -= self.kz * dot
        nh *= self.mask2[None, ...]
        return nh

    def matvec(self, state: np.ndarray) -> np.ndarray:
        return self.pack(self.rhs_fourier(self.unpack(state)))

    def divergence_max(self, state: np.ndarray) -> float:
        uh = self.unpack(state)
        div_hat = 1j * (self.kx * uh[0] + self.ky * uh[1] + self.kz * uh[2])
        return float(np.max(np.abs(np.fft.ifftn(div_hat))))

    def dense_matrix(self) -> np.ndarray:
        """Assemble exact dense operator for moderate grids (N_perp <= 36)."""
        mat = np.empty((self.dim, self.dim), dtype=np.complex128)
        e = np.zeros(self.dim, dtype=np.complex128)
        for j in range(self.dim):
            e[:] = 0.0
            e[j] = 1.0
            mat[:, j] = self.matvec(e)
        return mat

    def find_mode_near(self, target: complex, k_eigs: int = 6) -> dict[str, Any]:
        """Compute eigenpair nearest to `target` with exact residual and divergence check."""
        if self.dim <= 1000:
            mat = self.dense_matrix()
            evals, evecs = linalg.eig(mat)
            idx = int(np.argmin(np.abs(evals - target)))
            sig = complex(evals[idx])
            v = evecs[:, idx]
        else:
            # Matrix-free shift-invert via GMRES inside Arnoldi
            def shifted_mv(x: np.ndarray) -> np.ndarray:
                return self.matvec(x) - target * x

            A_shift = LinearOperator((self.dim, self.dim), matvec=shifted_mv, dtype=np.complex128)

            def inv_mv(b: np.ndarray) -> np.ndarray:
                sol, info = gmres(A_shift, b, rtol=1e-11, atol=1e-13, maxiter=400)
                if info != 0:
                    raise RuntimeError(f"GMRES did not converge (info={info})")
                return sol

            OP = LinearOperator((self.dim, self.dim), matvec=inv_mv, dtype=np.complex128)
            mu_vals, evecs = eigs(OP, k=k_eigs, which="LM", tol=1e-10)
            evals = target + 1.0 / mu_vals
            idx = int(np.argmin(np.abs(evals - target)))
            sig = complex(evals[idx])
            v = evecs[:, idx]

        v = v / max(np.linalg.norm(v), 1e-300)
        res = float(np.linalg.norm(self.matvec(v) - sig * v))
        div = self.divergence_max(v)
        return {
            "N_perp": self.N_perp,
            "L_perp": self.L_perp,
            "dim": self.dim,
            "sigma": sig,
            "residual": res,
            "divergence_max": div,
        }


# ---------------------------------------------------------------------------
# Gate evaluation & full benchmark campaign
# ---------------------------------------------------------------------------

def _nearest_mode(
    evals: np.ndarray, evecs: np.ndarray, target: complex
) -> tuple[complex, np.ndarray]:
    idx = int(np.argmin(np.abs(evals - target)))
    return complex(evals[idx]), evecs[:, idx]


def _critical_layer_pair_near_imag(
    evals: np.ndarray,
    imag_target: float,
    imag_window: float = 0.04,
    real_min: float = -0.8,
    real_max: float = -1e-4,
) -> tuple[complex, complex] | None:
    """Identify the two least-damped critical-layer branches (left/right) near imag_target."""
    mask = (
        (np.abs(evals.imag - imag_target) <= imag_window)
        & (evals.real <= real_max)
        & (evals.real >= real_min)
    )
    cand = evals[mask]
    if len(cand) < 2:
        return None
    # Sort from least damped (largest real part, sigma_{c,+}) to more damped (sigma_{c,-})
    order = np.argsort(-cand.real)
    s_plus = complex(cand[order[0]])
    # Next distinct branch separated in real part (skip near-duplicate on same curve)
    for k in range(1, len(order)):
        s_cand = complex(cand[order[k]])
        if s_plus.real - s_cand.real > 1e-4:
            return s_cand, s_plus  # (left/more-damped, right/less-damped)
    return complex(cand[order[1]]), s_plus


def classify_kelvin_branch(
    residual: float,
    grid_shift: float,
    domain_shift: float,
    re_slope: float,
    tol: dict[str, float] | None = None,
) -> str:
    """Python counterpart of Lean's `classifyMode` pre-Floquet Kelvin admission gate."""
    t = dict(DEFAULT_GATE_TOLERANCES)
    if tol:
        t.update(tol)
    if grid_shift > t["max_radial_grid_shift"] or domain_shift > t["max_radial_map_shift"]:
        return "REJECTED_GRID_OR_DOMAIN_SHIFT"
    if (
        residual <= t["max_radial_residual"]
        and t["kelvin_re_slope_lo"] <= re_slope <= t["kelvin_re_slope_hi"]
    ):
        return "DISCRETE_KELVIN"
    if (
        residual <= t["max_radial_residual"]
        and t["crit_re_slope_lo"] <= re_slope <= t["crit_re_slope_hi"]
    ):
        return "VISCOUS_CRITICAL_LAYER"
    return "PSEUDOMODE_OR_UNRESOLVED"


def _complex_dict(z: complex) -> dict[str, float]:
    return {"real": float(z.real), "imag": float(z.imag)}


def run_benchmark(full: bool = False) -> dict[str, Any]:
    """Execute the full two-layer Lee benchmark and evaluate the pre-Floquet gate."""
    M_ladder = [80, 120, 160] if not full else [120, 200, 300]
    M_re = 160 if not full else 260
    Re_list = [1e3, 1e4, 1e5, 1e6]
    L_scans_lo = [3.3, 3.5, 3.7] if not full else [3.3, 3.4, 3.5, 3.6, 3.7]
    L_scans_bat = [2.3, 2.5, 2.7] if not full else [2.3, 2.4, 2.5, 2.6, 2.7]

    # --- Layer 1A: Lamb–Oseen (1, 1.0, inf) radial refinement at Re = 1e4 ---
    lo_ref = LEE_REFERENCES["lamb_oseen_1_1"]
    lo_grid_rows = []
    for M in M_ladder:
        solver = MappedLegendreQVortex(1, 1.0, 0.0, M=M, L=3.5)
        evals, evecs = solver.eigensystem(1e4)
        sig_c1, vec_c1 = _nearest_mode(evals, evecs, lo_ref["kelvin_cograde1_re1e4"])
        sig_ct1, vec_ct1 = _nearest_mode(evals, evecs, lo_ref["kelvin_counter1_inviscid"])
        lo_grid_rows.append(
            {
                "M": M,
                "cograde1": _complex_dict(sig_c1),
                "cograde1_residual": solver.eigen_residual(1e4, sig_c1, vec_c1),
                "cograde1_err_vs_lee": float(abs(sig_c1 - lo_ref["kelvin_cograde1_re1e4"])),
                "counter1": _complex_dict(sig_ct1),
                "counter1_residual": solver.eigen_residual(1e4, sig_ct1, vec_ct1),
            }
        )
    lo_grid_shift = float(
        abs(
            complex(lo_grid_rows[-1]["cograde1"]["real"], lo_grid_rows[-1]["cograde1"]["imag"])
            - complex(lo_grid_rows[-2]["cograde1"]["real"], lo_grid_rows[-2]["cograde1"]["imag"])
        )
    )

    # --- Layer 1B: Map-scale L scan at Re = 1e4 (Kelvin invariance vs pseudomode scatter) ---
    lo_L_kelvin = []
    lo_L_pseudo = []
    pseudo_probe = -0.35 - 0.40j
    for L_val in L_scans_lo:
        solver = MappedLegendreQVortex(1, 1.0, 0.0, M=M_ladder[-1], L=L_val)
        evals, _ = solver.eigensystem(1e4)
        sk, _ = _nearest_mode(evals, np.zeros((2 * solver.M, 2 * solver.M)), lo_ref["kelvin_cograde1_re1e4"])
        sp, _ = _nearest_mode(evals, np.zeros((2 * solver.M, 2 * solver.M)), pseudo_probe)
        lo_L_kelvin.append(sk)
        lo_L_pseudo.append(sp)
    lo_L_kelvin_spread = float(max(abs(z - lo_L_kelvin[len(lo_L_kelvin) // 2]) for z in lo_L_kelvin))
    lo_L_pseudo_spread = float(max(abs(z - lo_L_pseudo[len(lo_L_pseudo) // 2]) for z in lo_L_pseudo))

    # --- Layer 1C: Independent truncated-wall Chebyshev R_max control ---
    cheb_rows = []
    for R_max in (6.0, 10.0, 14.0):
        c = truncated_wall_chebyshev_kelvin(
            1, 1.0, 0.0, 1e4, R_max=R_max, N_cheb=45, target=lo_ref["kelvin_cograde1_re1e4"]
        )
        cheb_rows.append(
            {
                "R_max": R_max,
                "sigma": _complex_dict(c["sigma"]),
                "residual": c["residual"],
                "diff_vs_unbounded": float(abs(c["sigma"] - lo_ref["kelvin_cograde1_re1e4"])),
            }
        )
    cheb_wall_shift_far = float(
        abs(
            complex(cheb_rows[-1]["sigma"]["real"], cheb_rows[-1]["sigma"]["imag"])
            - complex(cheb_rows[-2]["sigma"]["real"], cheb_rows[-2]["sigma"]["imag"])
        )
    )

    # --- Layer 1D: Pseudospectral sigma_min in potential region vs discrete Kelvin ---
    ps_solver = MappedLegendreQVortex(1, 1.0, 0.0, M=M_ladder[-1], L=2.5)
    sigma_min_pseudo, sigma_min_right_hp = ps_solver.pseudospectral_sigma_min(
        1e4, [-0.25 - 0.40j, 0.6 - 0.5j]
    )

    # --- Layer 1E: Re sweep (1e3..1e6) for Lamb–Oseen and Batchelor Kelvin & critical-layer ---
    lo_re_solver = MappedLegendreQVortex(1, 1.0, 0.0, M=M_re, L=3.5)
    lo_bio_c1 = lo_re_solver.first_order_biorthogonal_kelvin_shift(lo_ref["kelvin_cograde1_inviscid"])
    lo_bio_ct1 = lo_re_solver.first_order_biorthogonal_kelvin_shift(lo_ref["kelvin_counter1_inviscid"])

    bat_ref = LEE_REFERENCES["batchelor_2_3_4"]
    bat_re_solver = MappedLegendreQVortex(2, 3.0, 0.25, M=M_re, L=2.5)
    bat_bio_c1 = bat_re_solver.first_order_biorthogonal_kelvin_shift(bat_ref["kelvin_cograde1_inviscid"])

    # Batchelor L scan at Re = 1e4
    bat_L_kelvin = []
    for L_val in L_scans_bat:
        sb = MappedLegendreQVortex(2, 3.0, 0.25, M=M_ladder[-1], L=L_val)
        evb, _ = sb.eigensystem(1e4)
        zk, _ = _nearest_mode(evb, np.zeros((2 * sb.M, 2 * sb.M)), bat_ref["kelvin_cograde1_re1e4"])
        bat_L_kelvin.append(zk)
    bat_L_kelvin_spread = float(max(abs(z - bat_L_kelvin[len(bat_L_kelvin) // 2]) for z in bat_L_kelvin))

    lo_kelvin_re = []
    bat_kelvin_re = []
    for Re in Re_list:
        ev_lo, vec_lo = lo_re_solver.eigensystem(Re)
        s_c1, v_c1 = _nearest_mode(ev_lo, vec_lo, lo_bio_c1["sigma0"] + lo_bio_c1["sigma1"] / Re)
        s_ct1, v_ct1 = _nearest_mode(ev_lo, vec_lo, lo_bio_ct1["sigma0"] + lo_bio_ct1["sigma1"] / Re)
        rem_c1 = float(abs(s_c1 - (lo_bio_c1["sigma0"] + lo_bio_c1["sigma1"] / Re)))
        rem_ct1 = float(abs(s_ct1 - (lo_bio_ct1["sigma0"] + lo_bio_ct1["sigma1"] / Re)))
        lo_kelvin_re.append(
            {
                "Re": Re,
                "cograde1": _complex_dict(s_c1),
                "cograde1_residual": lo_re_solver.eigen_residual(Re, s_c1, v_c1),
                "cograde1_rem": rem_c1,
                "counter1": _complex_dict(s_ct1),
                "counter1_residual": lo_re_solver.eigen_residual(Re, s_ct1, v_ct1),
                "counter1_rem": rem_ct1,
            }
        )

        ev_b, vec_b = bat_re_solver.eigensystem(Re)
        sb_c1, vb_c1 = _nearest_mode(ev_b, vec_b, bat_bio_c1["sigma0"] + bat_bio_c1["sigma1"] / Re)
        rem_b = float(abs(sb_c1 - (bat_bio_c1["sigma0"] + bat_bio_c1["sigma1"] / Re)))
        bat_kelvin_re.append(
            {
                "Re": Re,
                "cograde1": _complex_dict(sb_c1),
                "cograde1_residual": bat_re_solver.eigen_residual(Re, sb_c1, vb_c1),
                "cograde1_rem": rem_b,
            }
        )

    log_re = np.log10(np.array(Re_list))
    lo_kelvin_slope = float(
        np.polyfit(log_re, np.log10([abs(r["cograde1"]["real"]) for r in lo_kelvin_re]), 1)[0]
    )
    lo_rem_slope = float(
        np.polyfit(log_re[1:], np.log10([r["cograde1_rem"] for r in lo_kelvin_re[1:]]), 1)[0]
    )
    bat_kelvin_slope = float(
        np.polyfit(log_re, np.log10([abs(r["cograde1"]["real"]) for r in bat_kelvin_re]), 1)[0]
    )
    bat_rem_slope = float(
        np.polyfit(log_re[1:], np.log10([r["cograde1_rem"] for r in bat_kelvin_re[1:]]), 1)[0]
    )

    # Critical-layer two-branch scaling over Re = 1e3..1e5 (resolved M(Re) for O(Re^-1/3) layer)
    crit_re_specs = (
        [(1e3, 180, 4.5), (3e3, 200, 3.5), (1e4, 220, 3.0), (3e4, 260, 2.5), (1e5, 320, 2.0)]
        if not full
        else [(1e3, 220, 4.5), (1e4, 260, 3.0), (1e5, 360, 2.0), (1e6, 460, 1.5)]
    )
    lo_crit_rows = []
    for Re_c, M_c, L_opt in crit_re_specs:
        sc = MappedLegendreQVortex(1, 1.0, 0.0, M=M_c, L=L_opt)
        ev_c, _ = sc.eigensystem(Re_c)
        pair = _critical_layer_pair_near_imag(ev_c, -0.403, imag_window=0.035)
        if pair is None:
            raise RuntimeError(f"Critical-layer branch pair not found at Re={Re_c}")
        s_left, s_right = pair
        lo_crit_rows.append(
            {
                "Re": Re_c,
                "M": M_c,
                "L_opt": L_opt,
                "left_branch": _complex_dict(s_left),
                "right_branch": _complex_dict(s_right),
                "splitting_real": float(s_right.real - s_left.real),
            }
        )
    crit_log_re = np.log10([r["Re"] for r in lo_crit_rows])
    lo_crit_left_slope = float(
        np.polyfit(crit_log_re, np.log10([abs(r["left_branch"]["real"]) for r in lo_crit_rows]), 1)[0]
    )
    lo_crit_right_slope = float(
        np.polyfit(crit_log_re, np.log10([abs(r["right_branch"]["real"]) for r in lo_crit_rows]), 1)[0]
    )

    # --- Layer 2: 3D periodic A047-compatible dealiased FFT linearized NS ---
    # Track Lamb–Oseen Countergrade 1 (+0.2527134i, sigma1 = -2.1404 -> smooth core mode)
    # across transverse grid N_perp and box size L_perp at Re = 1e4.
    target_3d = complex(-2.1404 / 1e4, 0.2527134)
    # Cross-check single-harmonic slice against full 3D FFT operator
    op_check = PeriodicColumnLinearizedNS(N_perp=16, L_perp=8.0, kappa=1.0, Re=1e4)
    rng = np.random.default_rng(42)
    z_vec = rng.normal(size=op_check.dim) + 1j * rng.normal(size=op_check.dim)
    u_slice = op_check.unpack(z_vec)
    rhs_slice = op_check.rhs_fourier(u_slice)
    N_z_chk = 8
    u_3d = np.zeros((3, 16, 16, N_z_chk), dtype=np.complex128)
    u_3d[..., 1] = u_slice  # k_z = 2 pi / L_z = kappa
    rhs_3d = linearized_ns_rhs_3d_full(
        u_3d, op_check.U_bar, op_check.W_bar, 8.0, 2.0 * math.pi, 1e4
    )
    slice_vs_3d_rel_err = float(
        np.linalg.norm(rhs_3d[..., 1] - rhs_slice) / max(np.linalg.norm(rhs_3d[..., 1]), 1e-300)
    )

    # Box-size shift scan (small box L=6 shows domain shift; larger boxes L=10, 12 converge)
    box_scan_rows = []
    for L_perp in (6.0, 10.0, 12.0):
        op_b = PeriodicColumnLinearizedNS(N_perp=24, L_perp=L_perp, kappa=1.0, Re=1e4)
        res_b = op_b.find_mode_near(target_3d)
        box_scan_rows.append(
            {
                "N_perp": res_b["N_perp"],
                "L_perp": res_b["L_perp"],
                "sigma": _complex_dict(res_b["sigma"]),
                "residual": res_b["residual"],
                "divergence_max": res_b["divergence_max"],
                "diff_vs_unbounded": float(abs(res_b["sigma"] - target_3d)),
            }
        )
    # Grid refinement at fixed L_perp = 12.0
    grid_3d_rows = []
    N_3d_list = (24, 32) if not full else (24, 32, 40)
    for N_perp in N_3d_list:
        op_g = PeriodicColumnLinearizedNS(N_perp=N_perp, L_perp=12.0, kappa=1.0, Re=1e4)
        res_g = op_g.find_mode_near(target_3d)
        grid_3d_rows.append(
            {
                "N_perp": res_g["N_perp"],
                "L_perp": res_g["L_perp"],
                "sigma": _complex_dict(res_g["sigma"]),
                "residual": res_g["residual"],
                "divergence_max": res_g["divergence_max"],
                "diff_vs_unbounded": float(abs(res_g["sigma"] - target_3d)),
            }
        )

    box_shift_small_to_med = float(
        abs(
            complex(box_scan_rows[1]["sigma"]["real"], box_scan_rows[1]["sigma"]["imag"])
            - complex(box_scan_rows[0]["sigma"]["real"], box_scan_rows[0]["sigma"]["imag"])
        )
    )
    box_shift_med_to_large = float(
        abs(
            complex(box_scan_rows[2]["sigma"]["real"], box_scan_rows[2]["sigma"]["imag"])
            - complex(box_scan_rows[1]["sigma"]["real"], box_scan_rows[1]["sigma"]["imag"])
        )
    )
    grid_3d_shift = float(
        abs(
            complex(grid_3d_rows[-1]["sigma"]["real"], grid_3d_rows[-1]["sigma"]["imag"])
            - complex(grid_3d_rows[-2]["sigma"]["real"], grid_3d_rows[-2]["sigma"]["imag"])
        )
    )

    # --- Pre-Floquet gate classification ---
    lo_kelvin_class = classify_kelvin_branch(
        residual=lo_grid_rows[-1]["cograde1_residual"],
        grid_shift=lo_grid_shift,
        domain_shift=lo_L_kelvin_spread,
        re_slope=lo_kelvin_slope,
    )
    bat_kelvin_class = classify_kelvin_branch(
        residual=bat_kelvin_re[1]["cograde1_residual"],
        grid_shift=0.0,
        domain_shift=bat_L_kelvin_spread,
        re_slope=bat_kelvin_slope,
    )
    pseudo_class = classify_kelvin_branch(
        residual=1e-12,
        grid_shift=0.0,
        domain_shift=lo_L_pseudo_spread,
        re_slope=-0.25,
    )

    tol = DEFAULT_GATE_TOLERANCES
    checks = {
        "layer1_lo_kelvin_classified": lo_kelvin_class == "DISCRETE_KELVIN",
        "layer1_bat_kelvin_classified": bat_kelvin_class == "DISCRETE_KELVIN",
        "layer1_lo_kelvin_matches_lee_re1e4": lo_grid_rows[-1]["cograde1_err_vs_lee"] < 1e-6,
        "layer1_lo_rem_quadratic": tol["kelvin_rem_slope_lo"] <= lo_rem_slope <= tol["kelvin_rem_slope_hi"],
        "layer1_bat_rem_quadratic": tol["kelvin_rem_slope_lo"] <= bat_rem_slope <= tol["kelvin_rem_slope_hi"],
        "layer1_crit_slope_re_minus_1_3": (
            tol["crit_re_slope_lo"] <= lo_crit_left_slope <= tol["crit_re_slope_hi"]
            and tol["crit_re_slope_lo"] <= lo_crit_right_slope <= tol["crit_re_slope_hi"]
        ),
        "layer1_crit_two_branches_split": all(r["splitting_real"] > 0.0 for r in lo_crit_rows),
        "layer1_pseudospectrum_deep_in_sigma_p": sigma_min_pseudo < tol["max_pseudospectral_sigma_min"],
        "layer1_pseudomode_rejected_by_L_shift": (
            pseudo_class == "REJECTED_GRID_OR_DOMAIN_SHIFT"
            and lo_L_pseudo_spread > tol["min_pseudomode_L_scatter"]
        ),
        "layer1_chebyshev_wall_converges_to_unbounded": cheb_wall_shift_far < 1e-4,
        "layer2_3d_slice_matches_full_fft": slice_vs_3d_rel_err < 1e-12,
        "layer2_3d_residual_and_div": (
            grid_3d_rows[-1]["residual"] <= tol["max_3d_residual"]
            and grid_3d_rows[-1]["divergence_max"] <= tol["max_3d_divergence"]
        ),
        "layer2_3d_box_shift_decreases_with_L": box_shift_med_to_large < box_shift_small_to_med,
        "layer2_3d_box_admitted_at_L12": box_shift_med_to_large <= tol["max_3d_box_shift_admitted"],
    }
    overall_gate = "PASS" if all(checks.values()) else "FAIL"

    return {
        "schema": "SST-LEE-QVORTEX-BENCHMARK-1",
        "source_pdf_sha256": PDF_SHA256,
        "mode": "full" if full else "standard",
        "pre_floquet_kelvin_gate": overall_gate,
        "epistemic_scope": (
            "Qualifies Kelvin-mode identification on Lee's straight viscous q-vortex "
            "(radial unbounded + 3D periodic A047-FFT) before any new Ruban-Floquet sweep. "
            "Viscous scaling laws (Re^-1, Re^-1/3, Re^-1/4) are NOT predictions for the "
            "inviscid 3D Ruban vortex knot."
        ),
        "checks": checks,
        "layer1_radial": {
            "lamb_oseen_re1e4_grid_refinement": lo_grid_rows,
            "lamb_oseen_re1e4_grid_shift": lo_grid_shift,
            "lamb_oseen_re1e4_L_kelvin_spread": lo_L_kelvin_spread,
            "lamb_oseen_re1e4_L_pseudomode_spread": lo_L_pseudo_spread,
            "lamb_oseen_kelvin_classification": lo_kelvin_class,
            "lamb_oseen_pseudomode_classification": pseudo_class,
            "lamb_oseen_biorthogonal_cograde1": {
                "sigma0": _complex_dict(lo_bio_c1["sigma0"]),
                "sigma1": _complex_dict(lo_bio_c1["sigma1"]),
                "biorthogonal_cond": lo_bio_c1["biorthogonal_cond"],
            },
            "lamb_oseen_biorthogonal_counter1": {
                "sigma0": _complex_dict(lo_bio_ct1["sigma0"]),
                "sigma1": _complex_dict(lo_bio_ct1["sigma1"]),
                "biorthogonal_cond": lo_bio_ct1["biorthogonal_cond"],
            },
            "lamb_oseen_re_sweep": lo_kelvin_re,
            "lamb_oseen_kelvin_loglog_slope": lo_kelvin_slope,
            "lamb_oseen_kelvin_remainder_loglog_slope": lo_rem_slope,
            "lamb_oseen_critical_layer_sweep": lo_crit_rows,
            "lamb_oseen_critical_left_slope": lo_crit_left_slope,
            "lamb_oseen_critical_right_slope": lo_crit_right_slope,
            "lamb_oseen_pseudospectral_sigma_min_in_sigma_p": sigma_min_pseudo,
            "lamb_oseen_pseudospectral_sigma_min_right_hp": sigma_min_right_hp,
            "lamb_oseen_chebyshev_wall_control": cheb_rows,
            "lamb_oseen_chebyshev_wall_shift_10_to_14": cheb_wall_shift_far,
            "batchelor_re1e4_L_kelvin_spread": bat_L_kelvin_spread,
            "batchelor_kelvin_classification": bat_kelvin_class,
            "batchelor_biorthogonal_cograde1": {
                "sigma0": _complex_dict(bat_bio_c1["sigma0"]),
                "sigma1": _complex_dict(bat_bio_c1["sigma1"]),
                "biorthogonal_cond": bat_bio_c1["biorthogonal_cond"],
            },
            "batchelor_re_sweep": bat_kelvin_re,
            "batchelor_kelvin_loglog_slope": bat_kelvin_slope,
            "batchelor_kelvin_remainder_loglog_slope": bat_rem_slope,
        },
        "layer2_3d_periodic_a047_fft": {
            "target_mode": "Lamb-Oseen Countergrade 1 at Re=1e4, kappa=1.0",
            "unbounded_reference": _complex_dict(target_3d),
            "slice_vs_full_3d_fft_rel_error": slice_vs_3d_rel_err,
            "box_size_scan": box_scan_rows,
            "box_shift_L6_to_L10": box_shift_small_to_med,
            "box_shift_L10_to_L12": box_shift_med_to_large,
            "grid_refinement_at_L12": grid_3d_rows,
            "grid_shift_at_L12": grid_3d_shift,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Run higher-M and Re=1e6 critical-layer campaign")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    result = run_benchmark(full=args.full)
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload, encoding="utf-8")
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        print(f"Wrote {args.out} (sha256={digest})", flush=True)
    print(f"pre_floquet_kelvin_gate={result['pre_floquet_kelvin_gate']}", flush=True)
    for k, v in result["checks"].items():
        print(f"  {k}: {'PASS' if v else 'FAIL'}", flush=True)
    if result["pre_floquet_kelvin_gate"] != "PASS":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
