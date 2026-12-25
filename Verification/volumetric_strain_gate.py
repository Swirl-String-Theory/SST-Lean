"""Story 04 (Yang, arXiv:2612.32830v1): Volumetric maximum-strain resolution gate.

Implements:
1. A047-compatible half-spectrum rFFT 3D incompressible Euler solver with strict
   2/3 dealiasing and classical RK4 time integration.
2. Low-memory slab-wise exact 3x3 symmetric rate-of-strain spectral norm
   evaluator ||(grad u + grad u^T)/2||_inf using vectorized Cardano eigenvalues
   (never allocating an (N, N, N, 3, 3) tensor).
3. Analytic Taylor-Green vortex verification control (exact ||omega||_inf = 2,
   ||S||_{inf,op} = 1, ||S||_{inf,F} = sqrt(2), Cardano vs eigvalsh < 1e-13).
4. Yang-inspired axisymmetric swirl-free odd-in-z vortex-ring dipole control
   showing zero vorticity at the origin (omega(0) = 0), purely symmetric diagonal
   origin gradient diag(lambda, lambda, -2 lambda), and strain amplification
   across concentric scale shells at fixed ||omega||_inf = 1.
5. Three-grid spatial resolution gate returning RESOLVED_WITHIN_HORIZON,
   UNDECIDED_UNCONVERGED_STRAIN, UNDECIDED_UNCONVERGED_VORTICITY, or
   UNDECIDED_UNCONVERGED_BOTH, strictly enforcing that unconverged strain is a
   resolution gate and NEVER a proof of a trefoil singularity.
6. Volumetric Ruban T(2,3) 3-grid ladders (N in {16, 24, 32}) initialized from
   the pinned equal-arclength Ruban trefoil centerline fixture via exact periodic
   Fourier Gaussian-core deposition, comparing a smooth diffused core against an
   embedded-scale thin core.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from typing import Any

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
PINNED_RUBAN_T23_XYZ = (
    ROOT / "Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"
)
EXPECTED_RUBAN_T23_SHA256 = (
    "127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89"
)
SOURCE_PDF_SHA256 = (
    "07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038"
)


def symmetric_3x3_abs_eigenvalues_cardano(
    s00: np.ndarray,
    s11: np.ndarray,
    s22: np.ndarray,
    s01: np.ndarray,
    s02: np.ndarray,
    s12: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact closed-form eigenvalues of real symmetric 3x3 fields via Cardano's
    trigonometric formula (Smith 1961 / Kopp 2008), vectorized over arbitrary
    array shapes without forming (..., 3, 3) tensors."""
    m = (s00 + s11 + s22) / 3.0
    a00 = s00 - m
    a11 = s11 - m
    a22 = s22 - m

    p2 = a00 * a00 + a11 * a11 + a22 * a22 + 2.0 * (s01 * s01 + s02 * s02 + s12 * s12)
    p = np.sqrt(np.maximum(p2, 0.0) / 6.0)
    nonzero = p > 0.0
    safe_p = np.where(nonzero, p, 1.0)

    b00 = a00 / safe_p
    b11 = a11 / safe_p
    b22 = a22 / safe_p
    b01 = s01 / safe_p
    b02 = s02 / safe_p
    b12 = s12 / safe_p

    det_b = (
        b00 * (b11 * b22 - b12 * b12)
        - b01 * (b01 * b22 - b12 * b02)
        + b02 * (b01 * b12 - b11 * b02)
    )
    r = np.clip(0.5 * det_b, -1.0, 1.0)
    phi = np.arccos(r) / 3.0

    eig1 = np.where(nonzero, m + 2.0 * p * np.cos(phi), m)
    eig3 = np.where(nonzero, m + 2.0 * p * np.cos(phi + (2.0 * math.pi / 3.0)), m)
    eig2 = 3.0 * m - eig1 - eig3
    return eig1, eig2, eig3


class RFFTPeriodicEuler3D:
    """A047-compatible half-spectrum rFFT 3D periodic incompressible Euler grid
    with strict 2/3 cubic dealiasing and exact slab-wise strain diagnostics."""

    def __init__(self, N: int, L: float) -> None:
        self.N = int(N)
        self.L = float(L)
        self.dx = self.L / self.N
        self.dV = self.dx ** 3

        freq_full = np.fft.fftfreq(self.N, d=self.L / self.N) * (2.0 * math.pi)
        freq_half = np.fft.rfftfreq(self.N, d=self.L / self.N) * (2.0 * math.pi)
        self.kx = freq_full[:, None, None]
        self.ky = freq_full[None, :, None]
        self.kz = freq_half[None, None, :]
        self.k2 = self.kx * self.kx + self.ky * self.ky + self.kz * self.kz
        self.inv_k2 = np.where(self.k2 > 0.0, 1.0 / np.where(self.k2 > 0.0, self.k2, 1.0), 0.0)

        idx_full = np.fft.fftfreq(self.N) * self.N
        idx_half = np.fft.rfftfreq(self.N) * self.N
        cutoff = self.N / 3.0
        self.dealias_mask = (
            (np.abs(idx_full)[:, None, None] < cutoff)
            & (np.abs(idx_full)[None, :, None] < cutoff)
            & (np.abs(idx_half)[None, None, :] < cutoff)
        )

    def rfftn(self, f: np.ndarray) -> np.ndarray:
        return np.fft.rfftn(f, s=(self.N, self.N, self.N), axes=(0, 1, 2))

    def irfftn(self, f_hat: np.ndarray) -> np.ndarray:
        return np.fft.irfftn(f_hat, s=(self.N, self.N, self.N), axes=(0, 1, 2))

    def project_leray(
        self, u_hat: tuple[np.ndarray, np.ndarray, np.ndarray]
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        ux, uy, uz = u_hat
        k_dot_u = self.kx * ux + self.ky * uy + self.kz * uz
        px = (ux - self.kx * k_dot_u * self.inv_k2) * self.dealias_mask
        py = (uy - self.ky * k_dot_u * self.inv_k2) * self.dealias_mask
        pz = (uz - self.kz * k_dot_u * self.inv_k2) * self.dealias_mask
        px[0, 0, 0] = 0.0
        py[0, 0, 0] = 0.0
        pz[0, 0, 0] = 0.0
        return px, py, pz

    def vorticity_hat(
        self, u_hat: tuple[np.ndarray, np.ndarray, np.ndarray]
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        ux, uy, uz = u_hat
        wx = 1j * (self.ky * uz - self.kz * uy)
        wy = 1j * (self.kz * ux - self.kx * uz)
        wz = 1j * (self.kx * uy - self.ky * ux)
        return wx, wy, wz

    def velocity_hat_from_vorticity_hat(
        self, w_hat: tuple[np.ndarray, np.ndarray, np.ndarray]
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        wx, wy, wz = w_hat
        ux = 1j * (self.ky * wz - self.kz * wy) * self.inv_k2
        uy = 1j * (self.kz * wx - self.kx * wz) * self.inv_k2
        uz = 1j * (self.kx * wy - self.ky * wx) * self.inv_k2
        return self.project_leray((ux, uy, uz))

    def rhs(
        self, u_hat: tuple[np.ndarray, np.ndarray, np.ndarray]
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        wx_hat, wy_hat, wz_hat = self.vorticity_hat(u_hat)
        ux = self.irfftn(u_hat[0])
        uy = self.irfftn(u_hat[1])
        uz = self.irfftn(u_hat[2])
        wx = self.irfftn(wx_hat)
        wy = self.irfftn(wy_hat)
        wz = self.irfftn(wz_hat)

        # Rotational form: du/dt = P(u x omega)
        cx = uy * wz - uz * wy
        cy = uz * wx - ux * wz
        cz = ux * wy - uy * wx
        return self.project_leray((self.rfftn(cx), self.rfftn(cy), self.rfftn(cz)))

    def rk4_step(
        self, u_hat: tuple[np.ndarray, np.ndarray, np.ndarray], dt: float
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        k1 = self.rhs(u_hat)
        u2 = tuple(u_hat[i] + 0.5 * dt * k1[i] for i in range(3))
        k2 = self.rhs(u2)
        u3 = tuple(u_hat[i] + 0.5 * dt * k2[i] for i in range(3))
        k3 = self.rhs(u3)
        u4 = tuple(u_hat[i] + dt * k3[i] for i in range(3))
        k4 = self.rhs(u4)
        out = tuple(
            u_hat[i] + (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i])
            for i in range(3)
        )
        return self.project_leray(out)

    def evaluate_diagnostics(
        self,
        u_hat: tuple[np.ndarray, np.ndarray, np.ndarray],
        slab_size: int = 8,
    ) -> dict[str, float]:
        """Evaluate volumetric peak vorticity, exact slab-wise symmetric strain
        operator & Frobenius norms, trace/divergence residuals, energy, and helicity."""
        ux_hat, uy_hat, uz_hat = u_hat
        wx_hat, wy_hat, wz_hat = self.vorticity_hat(u_hat)

        ux = self.irfftn(ux_hat)
        uy = self.irfftn(uy_hat)
        uz = self.irfftn(uz_hat)
        wx = self.irfftn(wx_hat)
        wy = self.irfftn(wy_hat)
        wz = self.irfftn(wz_hat)

        energy = 0.5 * float(np.sum(ux * ux + uy * uy + uz * uz)) * self.dV
        helicity = float(np.sum(ux * wx + uy * wy + uz * wz)) * self.dV
        omega_max = float(np.sqrt(np.max(wx * wx + wy * wy + wz * wz)))
        u_max = float(np.sqrt(np.max(ux * ux + uy * uy + uz * uz)))

        div_hat = 1j * (self.kx * ux_hat + self.ky * uy_hat + self.kz * uz_hat)
        div_max = float(np.max(np.abs(self.irfftn(div_hat))))

        # 6 independent symmetric strain components (no 9-component tensor allocated)
        s00 = self.irfftn(1j * self.kx * ux_hat)
        s11 = self.irfftn(1j * self.ky * uy_hat)
        s22 = self.irfftn(1j * self.kz * uz_hat)
        s01 = self.irfftn(0.5j * (self.ky * ux_hat + self.kx * uy_hat))
        s02 = self.irfftn(0.5j * (self.kz * ux_hat + self.kx * uz_hat))
        s12 = self.irfftn(0.5j * (self.kz * uy_hat + self.ky * uz_hat))

        strain_op_max = 0.0
        strain_frob_max = 0.0
        strain_trace_max = 0.0
        step = max(1, int(slab_size))
        for i0 in range(0, self.N, step):
            sl = slice(i0, min(self.N, i0 + step))
            a00, a11, a22 = s00[sl], s11[sl], s22[sl]
            a01, a02, a12 = s01[sl], s02[sl], s12[sl]
            e1, e2, e3 = symmetric_3x3_abs_eigenvalues_cardano(
                a00, a11, a22, a01, a02, a12
            )
            op_sl = float(np.max(np.maximum(np.abs(e1), np.maximum(np.abs(e2), np.abs(e3)))))
            frob_sl = float(
                np.sqrt(
                    np.max(
                        a00 * a00 + a11 * a11 + a22 * a22
                        + 2.0 * (a01 * a01 + a02 * a02 + a12 * a12)
                    )
                )
            )
            tr_sl = float(np.max(np.abs(a00 + a11 + a22)))
            if op_sl > strain_op_max:
                strain_op_max = op_sl
            if frob_sl > strain_frob_max:
                strain_frob_max = frob_sl
            if tr_sl > strain_trace_max:
                strain_trace_max = tr_sl

        return {
            "energy": energy,
            "helicity": helicity,
            "u_max": u_max,
            "omega_max": omega_max,
            "strain_op_max": strain_op_max,
            "strain_frob_max": strain_frob_max,
            "strain_trace_max": strain_trace_max,
            "div_max": div_max,
        }


def load_pinned_ruban_t23_xyz(path: Path = PINNED_RUBAN_T23_XYZ) -> tuple[np.ndarray, str]:
    """Load and SHA-256 verify the pinned equal-arclength Ruban T(2,3) centerline."""
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    pts = []
    for line in raw.decode("utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        pts.append([float(parts[0]), float(parts[1]), float(parts[2])])
    return np.asarray(pts, dtype=np.float64), digest


def deposit_periodic_gaussian_filament_vorticity_hat(
    grid: RFFTPeriodicEuler3D,
    points: np.ndarray,
    sigma: float,
    gamma: float = 1.0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact periodic Fourier deposition of a closed Gaussian-core vortex tube
    centered at (0,0,0) on [-L/2, L/2)^3 shifted to [0, L)^3 grid coordinates.

    omega_hat(k) = (gamma / L^3) * exp(-0.5 * sigma^2 * |k|^2) * sum_j exp(-i k . x_j) dX_j
    followed by exact solenoidal projection in Fourier space.
    """
    pts = np.asarray(points, dtype=np.float64)
    # Closed-loop central tangent segments and midpoints shifted into [0, L)^3
    next_pts = np.roll(pts, -1, axis=0)
    dX = next_pts - pts
    mid = 0.5 * (pts + next_pts) + 0.5 * grid.L

    shape = (grid.N, grid.N, grid.N // 2 + 1)
    wx_hat = np.zeros(shape, dtype=np.complex128)
    wy_hat = np.zeros(shape, dtype=np.complex128)
    wz_hat = np.zeros(shape, dtype=np.complex128)

    # Only evaluate active modes inside the strict 2/3 dealiasing mask with
    # non-negligible Gaussian envelope exp(-0.5 * sigma^2 * k^2) > 1e-18.
    gauss = np.exp(-0.5 * (sigma ** 2) * grid.k2)
    active = grid.dealias_mask & (gauss > 1e-18)
    idx = np.argwhere(active)
    if len(idx) == 0:
        return wx_hat, wy_hat, wz_hat

    kx_1d = grid.kx[:, 0, 0][idx[:, 0]]
    ky_1d = grid.ky[0, :, 0][idx[:, 1]]
    kz_1d = grid.kz[0, 0, :][idx[:, 2]]
    k_vec = np.stack([kx_1d, ky_1d, kz_1d], axis=1)  # (M_k, 3)
    g_1d = gauss[active]

    # Exact discrete Fourier transform factor: rfftn uses unnormalized sum over N^3
    # grid points, so continuum omega_hat(k) * (N^3 / L^3) maps to rfftn units.
    scale = (gamma * (grid.N ** 3) / (grid.L ** 3)) * g_1d

    # Process in chunks to keep memory tiny even for large N
    acc = np.zeros((len(idx), 3), dtype=np.complex128)
    chunk = 512
    for j0 in range(0, len(mid), chunk):
        m_chunk = mid[j0 : j0 + chunk]
        d_chunk = dX[j0 : j0 + chunk]
        phase = np.exp(-1j * (k_vec @ m_chunk.T))  # (M_k, chunk)
        acc += phase @ d_chunk

    acc *= scale[:, None]
    wx_hat[active] = acc[:, 0]
    wy_hat[active] = acc[:, 1]
    wz_hat[active] = acc[:, 2]

    # Exact solenoidal projection of vorticity (removes O(ds^2) discretization div)
    return grid.project_leray((wx_hat, wy_hat, wz_hat))


def run_ruban_volumetric_euler(
    points: np.ndarray,
    N: int,
    L: float,
    sigma: float,
    T: float,
    dt: float,
    gamma: float = 1.0,
) -> dict[str, Any]:
    """Run a short-horizon 3D incompressible Euler evolution of a periodic Ruban
    vortex tube and return peak vorticity, BKM integral, peak symmetric strain,
    and time-integrated strain."""
    grid = RFFTPeriodicEuler3D(N=N, L=L)
    w0_hat = deposit_periodic_gaussian_filament_vorticity_hat(grid, points, sigma=sigma, gamma=gamma)
    u_hat = grid.velocity_hat_from_vorticity_hat(w0_hat)

    n_steps = max(1, int(round(T / dt)))
    dt_eff = T / n_steps

    d0 = grid.evaluate_diagnostics(u_hat)
    omega_hist = [d0["omega_max"]]
    strain_hist = [d0["strain_op_max"]]
    strain_frob_hist = [d0["strain_frob_max"]]
    energy_hist = [d0["energy"]]
    helicity_hist = [d0["helicity"]]
    div_max_all = d0["div_max"]
    trace_max_all = d0["strain_trace_max"]
    cfl_max = d0["u_max"] * dt_eff / grid.dx

    for _ in range(n_steps):
        u_hat = grid.rk4_step(u_hat, dt_eff)
        d = grid.evaluate_diagnostics(u_hat)
        omega_hist.append(d["omega_max"])
        strain_hist.append(d["strain_op_max"])
        strain_frob_hist.append(d["strain_frob_max"])
        energy_hist.append(d["energy"])
        helicity_hist.append(d["helicity"])
        div_max_all = max(div_max_all, d["div_max"])
        trace_max_all = max(trace_max_all, d["strain_trace_max"])
        cfl_max = max(cfl_max, d["u_max"] * dt_eff / grid.dx)

    times = np.linspace(0.0, T, n_steps + 1)
    bkm_integral = float(np.trapezoid(omega_hist, times))
    strain_integral = float(np.trapezoid(strain_hist, times))
    e0 = energy_hist[0]
    energy_rel_drift = (
        float(max(abs(e - e0) for e in energy_hist) / max(abs(e0), 1e-15))
    )

    return {
        "N": int(N),
        "L": float(L),
        "dx": float(grid.dx),
        "sigma": float(sigma),
        "cells_per_sigma": float(sigma / grid.dx),
        "T": float(T),
        "dt": float(dt_eff),
        "steps": int(n_steps),
        "omega_max_initial": float(omega_hist[0]),
        "omega_max_final": float(omega_hist[-1]),
        "omega_max": float(max(omega_hist)),
        "bkm_integral": bkm_integral,
        "strain_op_max_initial": float(strain_hist[0]),
        "strain_op_max_final": float(strain_hist[-1]),
        "strain_op_max": float(max(strain_hist)),
        "strain_frob_max": float(max(strain_frob_hist)),
        "strain_integral": strain_integral,
        "energy_initial": float(e0),
        "energy_rel_drift": energy_rel_drift,
        "helicity_initial": float(helicity_hist[0]),
        "helicity_final": float(helicity_hist[-1]),
        "div_max": float(div_max_all),
        "strain_trace_max": float(trace_max_all),
        "cfl_max": float(cfl_max),
    }


def _check_three_grid_observable(
    values: list[float],
    rel_tol: float = 0.02,
    floor_tol: float = 1e-4,
    contraction_max: float = 0.9,
) -> dict[str, Any]:
    if len(values) != 3:
        raise ValueError("Expected exactly 3 grid levels (coarse, medium, fine)")
    v1, v2, v3 = float(values[0]), float(values[1]), float(values[2])
    denom = max(abs(v3), 1e-12)
    rel_12 = abs(v2 - v1) / denom
    rel_23 = abs(v3 - v2) / denom
    contraction_ratio = (rel_23 / rel_12) if rel_12 > 1e-15 else 0.0
    contracted_or_floor = (rel_23 <= contraction_max * rel_12) or (rel_23 <= floor_tol)
    converged = (rel_23 <= rel_tol) and contracted_or_floor
    return {
        "values": [v1, v2, v3],
        "rel_diff_12": float(rel_12),
        "rel_diff_23": float(rel_23),
        "contraction_ratio": float(contraction_ratio),
        "rel_tol": float(rel_tol),
        "converged": bool(converged),
    }


def evaluate_spatial_strain_gate(
    runs: list[dict[str, Any]],
    rel_tol: float = 0.02,
    floor_tol: float = 1e-4,
) -> dict[str, Any]:
    """Three-grid spatial convergence gate requiring BOTH vorticity and symmetric
    strain convergence before admitting core stability as resolved within horizon."""
    ordered = sorted(runs, key=lambda r: int(r["N"]))
    if len(ordered) != 3:
        raise ValueError("Spatial strain gate requires exactly 3 grid levels")

    omega_chk = _check_three_grid_observable(
        [r["omega_max"] for r in ordered], rel_tol=rel_tol, floor_tol=floor_tol
    )
    bkm_chk = _check_three_grid_observable(
        [r["bkm_integral"] for r in ordered], rel_tol=rel_tol, floor_tol=floor_tol
    )
    strain_op_chk = _check_three_grid_observable(
        [r["strain_op_max"] for r in ordered], rel_tol=rel_tol, floor_tol=floor_tol
    )
    strain_int_chk = _check_three_grid_observable(
        [r["strain_integral"] for r in ordered], rel_tol=rel_tol, floor_tol=floor_tol
    )

    vorticity_converged = omega_chk["converged"] and bkm_chk["converged"]
    strain_converged = strain_op_chk["converged"] and strain_int_chk["converged"]

    if vorticity_converged and strain_converged:
        verdict = "RESOLVED_WITHIN_HORIZON"
    elif vorticity_converged and not strain_converged:
        verdict = "UNDECIDED_UNCONVERGED_STRAIN"
    elif not vorticity_converged and strain_converged:
        verdict = "UNDECIDED_UNCONVERGED_VORTICITY"
    else:
        verdict = "UNDECIDED_UNCONVERGED_BOTH"

    return {
        "grid_levels": [int(r["N"]) for r in ordered],
        "vorticity_converged": bool(vorticity_converged),
        "strain_converged": bool(strain_converged),
        "verdict": verdict,
        "core_stability_decided": bool(verdict == "RESOLVED_WITHIN_HORIZON"),
        "proves_trefoil_singularity": False,
        "observables": {
            "omega_max": omega_chk,
            "bkm_integral": bkm_chk,
            "strain_op_max": strain_op_chk,
            "strain_integral": strain_int_chk,
        },
    }


def run_taylor_green_analytic_control(N: int = 32) -> dict[str, Any]:
    """Analytic 3D Taylor-Green vortex on [0, 2 pi)^3:
    u = (sin x cos y cos z, -cos x sin y cos z, 0).
    Exact peak values: ||omega||_inf = 2, ||S||_{inf,op} = 1, ||S||_{inf,F} = sqrt(2).
    Also cross-checks slab-wise Cardano eigenvalues against numpy.linalg.eigvalsh."""
    L = 2.0 * math.pi
    grid = RFFTPeriodicEuler3D(N=N, L=L)
    x = np.linspace(0.0, L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")
    ux = np.sin(X) * np.cos(Y) * np.cos(Z)
    uy = -np.cos(X) * np.sin(Y) * np.cos(Z)
    uz = np.zeros_like(ux)
    u_hat = grid.project_leray((grid.rfftn(ux), grid.rfftn(uy), grid.rfftn(uz)))
    diag = grid.evaluate_diagnostics(u_hat, slab_size=8)

    # Cross-check Cardano formula against np.linalg.eigvalsh on a full N^3 slice
    s00 = grid.irfftn(1j * grid.kx * u_hat[0])
    s11 = grid.irfftn(1j * grid.ky * u_hat[1])
    s22 = grid.irfftn(1j * grid.kz * u_hat[2])
    s01 = grid.irfftn(0.5j * (grid.ky * u_hat[0] + grid.kx * u_hat[1]))
    s02 = grid.irfftn(0.5j * (grid.kz * u_hat[0] + grid.kx * u_hat[2]))
    s12 = grid.irfftn(0.5j * (grid.kz * u_hat[1] + grid.ky * u_hat[2]))
    e1, e2, e3 = symmetric_3x3_abs_eigenvalues_cardano(s00, s11, s22, s01, s02, s12)
    op_cardano = np.maximum(np.abs(e1), np.maximum(np.abs(e2), np.abs(e3)))

    # Reference eigvalsh on slice x=0..3
    k_sl = min(4, N)
    mat = np.zeros((k_sl, N, N, 3, 3), dtype=np.float64)
    mat[..., 0, 0] = s00[:k_sl]
    mat[..., 1, 1] = s11[:k_sl]
    mat[..., 2, 2] = s22[:k_sl]
    mat[..., 0, 1] = mat[..., 1, 0] = s01[:k_sl]
    mat[..., 0, 2] = mat[..., 2, 0] = s02[:k_sl]
    mat[..., 1, 2] = mat[..., 2, 1] = s12[:k_sl]
    eig_ref = np.linalg.eigvalsh(mat)
    op_ref = np.max(np.abs(eig_ref), axis=-1)
    cardano_vs_eigvalsh_max_err = float(np.max(np.abs(op_cardano[:k_sl] - op_ref)))

    return {
        "N": int(N),
        "exact_omega_max": 2.0,
        "computed_omega_max": diag["omega_max"],
        "omega_abs_err": abs(diag["omega_max"] - 2.0),
        "exact_strain_op_max": 1.0,
        "computed_strain_op_max": diag["strain_op_max"],
        "strain_op_abs_err": abs(diag["strain_op_max"] - 1.0),
        "exact_strain_frob_max": math.sqrt(2.0),
        "computed_strain_frob_max": diag["strain_frob_max"],
        "strain_frob_abs_err": abs(diag["strain_frob_max"] - math.sqrt(2.0)),
        "strain_trace_max": diag["strain_trace_max"],
        "div_max": diag["div_max"],
        "cardano_vs_eigvalsh_max_err": cardano_vs_eigvalsh_max_err,
        "pass": bool(
            abs(diag["omega_max"] - 2.0) < 1e-12
            and abs(diag["strain_op_max"] - 1.0) < 1e-12
            and abs(diag["strain_frob_max"] - math.sqrt(2.0)) < 1e-12
            and diag["strain_trace_max"] < 1e-12
            and cardano_vs_eigvalsh_max_err < 1e-13
        ),
    }


def run_yang_zero_vorticity_origin_strain_control(N: int = 32, L: float = 6.0) -> dict[str, Any]:
    """Axisymmetric swirl-free odd-in-z coaxial vortex-ring dipole shells
    inspired by Yang (Eq. 2.1, Eq. 3.6, Thm 3.1).

    For each shell k, places a pair of disjoint coaxial Gaussian vortex rings at
    (r = a_k, z = +b_k) with negative azimuthal vorticity and at (r = a_k, z = -b_k)
    with positive azimuthal vorticity (odd reflection symmetry in z).
    By symmetry:
      - omega(0) = 0 to machine precision,
      - DU(0) = lambda diag(1, 1, -2) is purely symmetric (zero skew part),
      - Adding disjoint shells with uniform peak vorticity ||omega||_inf = 1
        monotonically amplifies ||S(0)||_op while keeping ||omega||_inf bounded.
    """
    grid = RFFTPeriodicEuler3D(N=N, L=L)
    x = np.linspace(-0.5 * L, 0.5 * L, N, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")
    R = np.sqrt(X * X + Y * Y)
    safe_R = np.where(R > 1e-15, R, 1.0)
    ex_theta = np.where(R > 1e-15, -Y / safe_R, 0.0)
    ey_theta = np.where(R > 1e-15, X / safe_R, 0.0)

    # Origin index on [-L/2, L/2)^3 with even N is (N/2, N/2, N/2)
    i0 = N // 2
    assert abs(x[i0]) < 1e-15

    # Three disjoint coaxial ring-pair shells at shrinking scales
    shells = [
        {"a": 1.60, "b": 1.45, "width": 0.24},
        {"a": 1.00, "b": 0.90, "width": 0.20},
        {"a": 0.55, "b": 0.48, "width": 0.16},
    ]

    omega_theta_total = np.zeros_like(X)
    shell_records = []
    for count, sh in enumerate(shells, start=1):
        a_k, b_k, w_k = sh["a"], sh["b"], sh["width"]
        # Smoothly zero on the axis via R factor normalized to peak 1 per shell
        env_pos = (R / a_k) * np.exp(-((R - a_k) ** 2 + (Z - b_k) ** 2) / (2.0 * w_k ** 2))
        env_neg = (R / a_k) * np.exp(-((R - a_k) ** 2 + (Z + b_k) ** 2) / (2.0 * w_k ** 2))
        shell_field = env_neg - env_pos  # odd in z; negative for z > 0 (Yang convention)
        shell_field /= float(np.max(np.abs(shell_field)))
        omega_theta_total = omega_theta_total + shell_field

        # Normalize global peak vorticity to exactly 1.0 across shells
        norm_field = omega_theta_total / float(np.max(np.abs(omega_theta_total)))
        wx = norm_field * ex_theta
        wy = norm_field * ey_theta
        wz = np.zeros_like(wx)

        w_hat = grid.project_leray((grid.rfftn(wx), grid.rfftn(wy), grid.rfftn(wz)))
        u_hat = grid.velocity_hat_from_vorticity_hat(w_hat)

        # Re-normalize velocity so discrete projected ||omega||_inf == 1.0 exactly
        wx_p = grid.irfftn(grid.vorticity_hat(u_hat)[0])
        wy_p = grid.irfftn(grid.vorticity_hat(u_hat)[1])
        wz_p = grid.irfftn(grid.vorticity_hat(u_hat)[2])
        w_mag = np.sqrt(wx_p * wx_p + wy_p * wy_p + wz_p * wz_p)
        w_peak = float(np.max(w_mag))
        u_hat = tuple(c / w_peak for c in u_hat)

        wx_n = wx_p / w_peak
        wy_n = wy_p / w_peak
        wz_n = wz_p / w_peak
        omega_origin = float(
            math.sqrt(wx_n[i0, i0, i0] ** 2 + wy_n[i0, i0, i0] ** 2 + wz_n[i0, i0, i0] ** 2)
        )

        # Evaluate full 3x3 velocity gradient DU at the origin (i0, i0, i0)
        du_origin = np.zeros((3, 3), dtype=np.float64)
        ks = (grid.kx, grid.ky, grid.kz)
        for a_idx in range(3):
            for b_idx in range(3):
                comp = grid.irfftn(1j * ks[b_idx] * u_hat[a_idx])
                du_origin[a_idx, b_idx] = float(comp[i0, i0, i0])

        sym_origin = 0.5 * (du_origin + du_origin.T)
        skew_origin = 0.5 * (du_origin - du_origin.T)
        eigs = np.linalg.eigvalsh(sym_origin)
        strain_origin_op = float(np.max(np.abs(eigs)))
        skew_origin_norm = float(np.linalg.norm(skew_origin, ord="fro"))
        diag_ratio_z_over_x = (
            float(du_origin[2, 2] / du_origin[0, 0]) if abs(du_origin[0, 0]) > 1e-12 else 0.0
        )

        shell_records.append(
            {
                "shell_count": count,
                "omega_inf_normalized": 1.0,
                "omega_at_origin": omega_origin,
                "du_origin_diag": [
                    float(du_origin[0, 0]),
                    float(du_origin[1, 1]),
                    float(du_origin[2, 2]),
                ],
                "diag_ratio_z_over_x": diag_ratio_z_over_x,
                "skew_origin_frob_norm": skew_origin_norm,
                "strain_origin_op_norm": strain_origin_op,
            }
        )

    origin_strains = [r["strain_origin_op_norm"] for r in shell_records]
    strictly_amplifies = origin_strains[0] < origin_strains[1] < origin_strains[2]
    all_zero_origin_vorticity = all(r["omega_at_origin"] < 1e-12 for r in shell_records)
    all_zero_origin_skew = all(r["skew_origin_frob_norm"] < 1e-12 for r in shell_records)
    all_diag_ratio_minus_2 = all(
        abs(r["diag_ratio_z_over_x"] - (-2.0)) < 1e-10 for r in shell_records
    )

    return {
        "N": int(N),
        "L": float(L),
        "shells": shell_records,
        "strictly_amplifies_strain_at_fixed_omega_inf": bool(strictly_amplifies),
        "all_zero_origin_vorticity": bool(all_zero_origin_vorticity),
        "all_zero_origin_skew": bool(all_zero_origin_skew),
        "all_diag_ratio_minus_2": bool(all_diag_ratio_minus_2),
        "pass": bool(
            strictly_amplifies
            and all_zero_origin_vorticity
            and all_zero_origin_skew
            and all_diag_ratio_minus_2
        ),
    }


def run_volumetric_strain_suite(out_path: Path | None = None) -> dict[str, Any]:
    """Execute the full Story 04 volumetric strain qualification & Ruban ladder suite."""
    tg = run_taylor_green_analytic_control(N=32)
    yang_ctrl = run_yang_zero_vorticity_origin_strain_control(N=32, L=6.0)

    # Synthetic gate control: vorticity converges tightly, strain diverges -> UNDECIDED_UNCONVERGED_STRAIN
    synth_runs = [
        {"N": 64, "omega_max": 10.00, "bkm_integral": 0.1000, "strain_op_max": 4.00, "strain_integral": 0.040},
        {"N": 96, "omega_max": 10.05, "bkm_integral": 0.1005, "strain_op_max": 5.60, "strain_integral": 0.056},
        {"N": 128, "omega_max": 10.06, "bkm_integral": 0.1006, "strain_op_max": 8.40, "strain_integral": 0.084},
    ]
    synth_gate = evaluate_spatial_strain_gate(synth_runs, rel_tol=0.02)

    # Pinned Ruban T(2,3) volumetric 3-grid ladders (N in {16, 24, 32})
    pts, fixture_sha256 = load_pinned_ruban_t23_xyz()
    fixture_sha_ok = fixture_sha256 == EXPECTED_RUBAN_T23_SHA256

    L_box = 6.0
    T_horizon = 0.002
    dt_step = 0.0005
    grid_Ns = [16, 24, 32]

    # Case A: Smooth diffused core (sigma = 0.55) -> spatially resolved on N={16,24,32},
    # explicitly NOT an embedded Ruban vortex tube since sigma = 0.55 > b = 0.154 (Story 02).
    smooth_runs = [
        run_ruban_volumetric_euler(pts, N=n, L=L_box, sigma=0.55, T=T_horizon, dt=dt_step)
        for n in grid_Ns
    ]
    smooth_gate = evaluate_spatial_strain_gate(smooth_runs, rel_tol=0.02)
    smooth_gate["core_sigma"] = 0.55
    smooth_gate["embedded_tube_admitted_by_story02"] = False
    smooth_gate["note"] = (
        "Smooth diffused Gaussian core (sigma=0.55 > b=0.154): spatially resolved "
        "on N={16,24,32} for solver qualification only; NOT an embedded Ruban vortex tube."
    )

    # Case B: Embedded-scale slender core (sigma = 0.14 <= 0.140385 Story 02 reach) on the
    # same coarse N={16,24,32} ladder -> strain fails convergence -> UNDECIDED (resolution gate).
    slender_runs = [
        run_ruban_volumetric_euler(pts, N=n, L=L_box, sigma=0.14, T=T_horizon, dt=dt_step)
        for n in grid_Ns
    ]
    slender_gate = evaluate_spatial_strain_gate(slender_runs, rel_tol=0.02)
    slender_gate["core_sigma"] = 0.14
    slender_gate["embedded_tube_admitted_by_story02"] = True
    slender_gate["note"] = (
        "Embedded-scale Ruban core (sigma=0.14 inside Story 02 reach 0.140385): "
        "under-resolved on N={16,24,32} (cells_per_sigma=0.37..0.75); gate honestly "
        "marks core stability UNDECIDED, NOT a singularity proof."
    )

    checks = {
        "taylor_green_analytic_and_cardano_pass": tg["pass"],
        "yang_zero_vorticity_origin_strain_pass": yang_ctrl["pass"],
        "synthetic_unconverged_strain_triggers_undecided": (
            synth_gate["verdict"] == "UNDECIDED_UNCONVERGED_STRAIN"
            and synth_gate["proves_trefoil_singularity"] is False
        ),
        "pinned_ruban_fixture_sha256_match": fixture_sha_ok,
        "ruban_smooth_core_resolved_within_horizon": (
            smooth_gate["verdict"] == "RESOLVED_WITHIN_HORIZON"
            and all(r["div_max"] < 1e-13 and r["strain_trace_max"] < 1e-13 for r in smooth_runs)
        ),
        "ruban_underresolved_slender_core_flagged_undecided": (
            slender_gate["verdict"] != "RESOLVED_WITHIN_HORIZON"
            and slender_gate["strain_converged"] is False
            and slender_gate["proves_trefoil_singularity"] is False
        ),
    }

    report: dict[str, Any] = {
        "schema": "SST-VOLUMETRIC-STRAIN-GATE-1",
        "source_pdf_sha256": SOURCE_PDF_SHA256,
        "lean_module": "Verification/StrainResolutionGate.lean",
        "contract": "Verification/YangStrainResolutionContract.md",
        "pinned_ruban_fixture": {
            "path": "Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz",
            "sha256": fixture_sha256,
            "sha256_match": fixture_sha_ok,
            "points": int(len(pts)),
        },
        "epistemic_scope": (
            "Volumetric maximum symmetric strain ||(grad u + grad u^T)/2||_inf "
            "resolution gate paired with peak vorticity ||omega||_inf. Unconverged "
            "strain under grid refinement leaves Ruban core stability UNDECIDED and "
            "is strictly a resolution control, NEVER a proof of a singularity in the "
            "trefoil. Yang's construction is axisymmetric swirl-free with initial data "
            "continuous and smooth away from the origin (not globally smooth)."
        ),
        "controls": {
            "taylor_green_analytic": tg,
            "yang_zero_vorticity_origin_strain": yang_ctrl,
            "synthetic_unconverged_strain_gate": synth_gate,
        },
        "ruban_t23_volumetric_ladders": {
            "smooth_diffused_core_sigma_0p55": {
                "runs": smooth_runs,
                "gate": smooth_gate,
            },
            "embedded_scale_core_sigma_0p14_coarse_grid": {
                "runs": slender_runs,
                "gate": slender_gate,
            },
        },
        "checks": checks,
        "strain_resolution_gate_qualification": (
            "PASS" if all(checks.values()) else "FAIL"
        ),
    }

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run Story 04 volumetric maximum-strain resolution gate suite."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=ROOT / "Integration/VolumetricRubanStrainGate_Evidence.json",
        help="Output JSON evidence path.",
    )
    args = parser.parse_args()
    report = run_volumetric_strain_suite(out_path=args.out)
    passed = sum(1 for v in report["checks"].values() if v)
    total = len(report["checks"])
    print(
        f"Volumetric strain gate qualification: "
        f"{report['strain_resolution_gate_qualification']} ({passed}/{total} checks)"
    )
    print(f"Evidence JSON: {args.out}")
    return 0 if report["strain_resolution_gate_qualification"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
