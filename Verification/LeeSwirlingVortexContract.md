# Viscous swirling $q$-vortex Kelvin-mode benchmark · v1 (Lee, arXiv:2612.33115v1)

This contract pins the straight, viscous swirling $q$-vortex reference benchmark
from Sangjoon Lee, *Existence and degenerate-perturbation bifurcation of viscous
critical-layer eigenmodes in swirling vortices* ([arXiv:2612.33115v1](https://arxiv.org/abs/2612.33115),
20 December 2026), together with the pre-Floquet Kelvin-mode admission gate
required before executing any new Ruban-Floquet sweep in SST.

- **Pinned PDF SHA-256:** `8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88`
- **Lean verification module:** [LeeSwirlingVortexBenchmark.lean](LeeSwirlingVortexBenchmark.lean)
- **Two-layer FP64 Python runner:** [lee_q_vortex_benchmark.py](lee_q_vortex_benchmark.py)
- **G6 regression suite:** [test_lee_q_vortex_benchmark.py](test_lee_q_vortex_benchmark.py)
- **Read-only Workbench references:** `A047 v0.5.4` (`sst_cc/memory_euler.py`,
  `sst_bkm/spectral.py`, `FALSIFIER_SPEC.md`), `A075 v0.2.11–v0.2.15.2`, `A085 v0.2.1`.

## Governing model and conventions (Lee §§2–5)

In nondimensional cylindrical coordinates $(r, \phi, z)$ with core scale $R_0$,
velocity scale $U_0 = \Gamma / (2\pi R_0)$, and Reynolds number
$\mathrm{Re} = U_0 R_0 / \nu \in (0, \infty)$, the quasi-steady base $q$-vortex
profile (Eqs. 2.1–2.2) is:

$$\bar{U}_\phi(r) = \frac{1 - e^{-r^2}}{r}, \qquad
\Omega(r) = \frac{1 - e^{-r^2}}{r^2}, \qquad
\bar{U}_z(r) = \frac{1}{q} e^{-r^2}, \qquad
\bar{\omega}_z(r) = 2 e^{-r^2}.$$

The pure-swirl limit $1/q \to 0$ ($q = \infty$) is the Lamb–Oseen vortex.
Infinitesimal helical perturbations
$\mathbf{u}'(r,\phi,z,t) = \tilde{\mathbf{u}}(r) e^{i(m\phi + \kappa z) + \sigma t}$
with azimuthal wavenumber $m \in \mathbb{Z}$, axial wavenumber $\kappa \in \mathbb{R}\setminus\{0\}$,
local advection frequency $\omega_c(r) = m\Omega(r) + \kappa \bar{U}_z(r)$,
and finite kinetic energy $E(\tilde{\mathbf{u}}) = \int_0^\infty |\tilde{\mathbf{u}}(r)|^2 r\,dr < \infty$
obey the toroidal–poloidal eigenvalue problem (Eqs. 2.8–2.9):

$$(\mathcal{L}^\nu_{m\kappa} - \sigma)\tilde{\wp} = 0, \qquad
\mathcal{L}^\nu_{m\kappa} = \mathcal{L}^0_{m\kappa} + \frac{1}{\mathrm{Re}}\nabla^2_{m\kappa}.$$

### Three distinct spectral regimes

1. **Discrete Kelvin waves ($\sigma^\nu_d \in \Sigma^\nu_{\mathrm{pt}} \cap \Omega_\nu$, Lemma 5.1):**
   Isolated zeros of the analytic $6\times 6$ boundary-matching Wronskian outside
   the free-stream cut $\sigma^\nu_f = (-\infty, -\kappa^2/\mathrm{Re}]$, excluded
   from $\operatorname{Re}(\sigma) > M_{\mathrm{strain}} - \kappa^2/\mathrm{Re}$ by
   the Reynolds–Orr energy balance (Eq. 3.1). Smooth across $[0,\infty)$, invariant
   under radial map scale $L$ and domain truncation as $R_{\max} \to \infty$, with
   regular $O(\mathrm{Re}^{-1})$ damping and $O(\mathrm{Re}^{-2})$ remainder:
   $$\sigma^\nu_d(\mathrm{Re}) = \sigma^{(0)}_d + \mathrm{Re}^{-1}\sigma^{(1)}_d + O(\mathrm{Re}^{-2}).$$
2. **Viscous critical-layer double branches ($\sigma^\nu_{c,\pm}$, Theorems 4.2 & 5.2):**
   Lift the two-fold inviscid Frobenius degeneracy across each simple resonant
   shell $r_c > 0$ ($\Phi'_c = \omega'_c(r_c) \ne 0$) via an $O(\mathrm{Re}^{-1/3})$
   diffusive layer of thickness $\delta = (|\Phi'_c|\mathrm{Re})^{-1/3}$ and a
   regularized $2\times 2$ biorthogonal secular matrix $\widehat{\mathbf{W}}(r_c)$:
   $$\sigma^\nu_{c,\pm}(r_c;\mathrm{Re}) = -i\omega_c(r_c) + |\Phi'_c(r_c)|^{2/3}\mathrm{Re}^{-1/3}\Lambda_\pm(r_c) + O(\mathrm{Re}^{-2/3}).$$
3. **Potential wavepacket pseudomodes ($\sigma^\nu_p$, Theorem 3.1):**
   Contain **no** two-dimensional area of exact eigenvalues. Instead they are
   localized $O(\mathrm{Re}^{-1/4})$ WKBJ wavepackets with strictly positive but
   exponentially small resolvent norm
   $0 < \|R(\sigma;\mathcal{L}^\nu_{m\kappa})\|^{-1} \le C e^{-c\mathrm{Re}^{1/2}}$
   that fall below double-precision roundoff ($\approx 2.22\times 10^{-16}$) and
   scatter erratically whenever the radial grid, map scale $L$, or outer domain
   boundary changes.

## Frozen published reference figures (Lee Tables 1–5)

### Representative discrete Kelvin modes (Tables 2 & 5, §6.2)

| Configuration $(m, \kappa, q)$ | Mode | $\sigma^{(0)}_d$ | $\sigma^{(1)}_d$ | $\mathrm{Re} = 10^4$ (§6.2) | $|\Delta\sigma_{\mathrm{err}}|_{10^6}$ | $R_{10^4:10^6}$ |
|---|---|---|---|---|---|---|
| Lamb–Oseen $(1, 1.0, \infty)$ | Counter. 1 | $+0.2527134i$ | $-2.1404$ | — | $4.14\times 10^{-12}$ | $1.00\times 10^4$ |
| Lamb–Oseen $(1, 1.0, \infty)$ | Cograde 1 | $-1.2099274i$ | $-40.0852$ | $-0.00400044 - 1.20982938i$ | $9.91\times 10^{-9}$ | $0.99\times 10^4$ |
| Batchelor $(2, 3.0, 4.0)$ | Cograde 1 | $-3.1417067i$ | $-123.6904$ | $-0.01232488 - 3.14131447i$ | $4.00\times 10^{-8}$ | $0.99\times 10^4$ |

### Critical-layer two-branch scaling near $r_c \approx 1.49$ (Tables 1, 3, 4)

| Quantity | Lamb–Oseen $(1,1.0,\infty)$ | Batchelor $(2,3.0,4.0)$ | Ratio (Bat./LO) |
|---|---|---|---|
| $\sigma^{(0)}_c$ | $-0.4030i$ ($r_c = 1.4862$) | $-0.8840i$ ($r_c = 1.4905$) | $2.194$ |
| $k_{\mathrm{eff}}^2(r_c)$ | $1.4527$ | $10.8006$ | $7.435$ |
| $|\Phi'_c(r_c)|^{2/3}$ | $0.5379$ | $1.0189$ | $1.894$ |
| Midpoint $|\bar\sigma^\nu_{r,c}|$ ($\mathrm{Re}=10^5$) | $0.08912$ | $0.16359$ | $1.836$ |
| $\sigma^\nu_{c,\pm}$ ($\mathrm{Re}=10^4$, $M=750$) | $(-0.21174, -0.18718)$ | $(-0.40138, -0.36213)$ | — |
| Unreg. $2\times 2$ midpoint ($\mathrm{Re}=10^4$) | $-5.383$ | $-8.253$ | $1.533$ |
| Log–log slopes ($\mathrm{Re} = 10^3\text{–}10^6$) | $(-0.356, -0.323)$ | $(-0.370, -0.352)$ | — |

## Two-layer benchmark and pre-Floquet admission gate

Before executing any new Ruban-Floquet sweep, a candidate linearization must pass:

1. **Layer 1 — Unbounded radial spectral collocation (Lee Eq. 2.9):**
   - **Radial refinement at fixed $\mathrm{Re} = 10^4$:** track discrete Kelvin
     modes across at least three radial orders $M_1 < M_2 < M_3$; require
     eigenvalue residual $\|(\mathcal{L}^\nu_{m\kappa}-\sigma I)v\|_E/\|v\|_E \le 10^{-10}$
     and finest-pair shift $|\sigma(M_3) - \sigma(M_2)| \le 10^{-8}$.
   - **Map-scale $L$ and outer-domain $R_{\max}$ invariance:** vary $L$ across
     $[L_0 - 0.2, L_0 + 0.2]$ (and separately check truncated outer wall $R_{\max}$).
     Require discrete Kelvin spread $\max_L |\sigma(L) - \sigma(L_0)| \le 10^{-8}$.
     Any purported Kelvin branch that shifts beyond tolerance with grid resolution
     or map/domain size is strictly classified `REJECTED_GRID_OR_DOMAIN_SHIFT` and
     blocks downstream Floquet claims.
   - **$\mathrm{Re}$ scaling discrimination ($\mathrm{Re} \in \{10^3, 10^4, 10^5, 10^6\}$):**
     verify Kelvin damping slope in $[-1.05, -0.95]$ with quadratic remainder
     decay ($\approx \mathrm{Re}^{-2}$), verify critical-layer branches follow
     $|\operatorname{Re}\sigma^\nu_{c,\pm}| \propto \mathrm{Re}^{-1/3}$ (fitted
     slope in $[-0.42, -0.28]$) with nonzero two-branch splitting, and verify
     $\sigma_{\min}(\mathcal{L}^\nu_{m\kappa} - \sigma I)$ drops to $\ll 10^{-8}$
     inside $\sigma^\nu_p$ while eigenvalues inside $\sigma^\nu_p$ shift under $L$-variation.
2. **Layer 2 — 3D periodic A047-compatible linearized Navier–Stokes test:**
   - Apply the exact A047 dealiased rFFT/FFT Leray-projected linearized operator
     $\mathcal{L}_{\mathrm{3D}} u' = \mathcal{P}(\bar{\mathbf{U}}\times(\nabla\times u') + u'\times\bar{\boldsymbol\omega}) + \mathrm{Re}^{-1}\Delta u'$
     to a straight Lamb–Oseen column in a periodic transverse box $L_\perp \times L_\perp \times (2\pi/\kappa)$.
   - Verify matrix-free 3D residual $\le 10^{-8}$, solenoidal projection
     $\|\nabla\cdot v\|_\infty \le 10^{-10}$, and measure explicit shift of the
     tracked Kelvin mode as $N_\perp$ and $L_\perp$ vary. If a periodic box is too
     small ($L_\perp$ shift exceeds tolerance), the gate flags the box truncation
     explicitly rather than misidentifying the shifted mode as converged.

## Epistemic non-transfer boundary

The viscous scaling laws ($\mathrm{Re}^{-1}$, $|\Phi'_c|^{2/3}\mathrm{Re}^{-1/3}$,
$\mathrm{Re}^{-1/4}$) and the unbounded axisymmetric base-flow spectrum belong to
the viscous straight $q$-vortex benchmark. They are **not** adopted as physical
predictions for the inviscid curved 3D Ruban vortex knot ($\nu = 0$). Passing this
benchmark qualifies the numerical mode-identification discipline only.
