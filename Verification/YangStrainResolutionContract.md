# Volumetric maximum-strain resolution gate & `T065` sharpening · v1 (Yang, arXiv:2612.32830v1)

This contract specifies the volumetric rate-of-strain resolution gate and the
`T065` symmetric-strain sharpening informed by Cheng Yang, *Finite-Time Blow-Up
with Bounded Vorticity for the Three-Dimensional Incompressible Euler Equations*
([arXiv:2612.32830v1](https://arxiv.org/abs/2612.32830), 20 December 2026).

- **Pinned PDF SHA-256:** `07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038`
- **Lean verification module:** [StrainResolutionGate.lean](StrainResolutionGate.lean)
- **Volumetric strain monitor & gate runner:** [volumetric_strain_gate.py](volumetric_strain_gate.py)
- **G6 regression suite:** [test_volumetric_strain_gate.py](test_volumetric_strain_gate.py)
- **Evidence JSON:** `Integration/VolumetricRubanStrainGate_Evidence.json`
- **Pinned Ruban `T(2,3)` fixture:** `Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz` (SHA-256 `127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89`)
- **SST-Lean anchors:** `SST/Vorticity/EulerEnergy.lean`, `SST/FiniteCore/VortexStability.lean` (`T065`), `Integration/T065_VORTEX_STABILITY.md`, `Integration/T080_FALSIFIABLE_PREDICTIONS.md`.
- **Read-only Workbench / Canon references:** `A047 v0.5.4` (`RESOLUTION_STRATEGY.json`, `RUBAN_CORE_AUDIT.json`), `SST_CANON-v0.8.36-research-track.tex` (`app:reconnection_decay_falsifier`, `eq:rt_qss_linearized_euler`).

## Mathematical scope of Yang (arXiv:2612.32830v1)

1. **Theorem 3.1 (axisymmetric swirl-free breakdown with bounded vorticity):**
   Constructs a divergence-free, axisymmetric, swirl-free initial velocity
   $U_0 \in B^{5/4}_{12,1}(\mathbb{R}^3) \cap L^2(\mathbb{R}^3) \subset C^1_b(\mathbb{R}^3)$
   whose vorticity $\Omega_0 \in C_c(\mathbb{R}^3) \cap C^\infty(\mathbb{R}^3 \setminus \{0\})$
   is continuous, compactly supported, and smooth away from the origin, with odd
   reflection symmetry across $z = 0$. The unique classical solution has finite
   maximal lifespan $0 < T_* < 1$, conserves kinetic energy, and obeys:
   $$\sup_{0 \le t < T_*} \|\Omega(t)\|_\infty < \infty, \qquad
   \partial_r U^r(t, 0, 0) \asymp \|DU(t)\|_\infty \asymp (T_* - t)^{-1} \quad (t \uparrow T_*).$$
2. **Purely symmetric origin strain with zero vorticity (Eq. 3.6 & §4.3):**
   At the origin, $\Omega(t, 0) = 0$ for all $t < T_*$, so the skew-symmetric
   (vorticity) part of $DU(t, 0)$ vanishes identically and the entire velocity
   gradient is the traceless symmetric rate-of-strain tensor
   $$DU(t, 0) = S(t, 0) = \lambda(t)\,\operatorname{diag}(1, 1, -2), \qquad
   \|S(t, 0)\|_{\mathrm{op}} = 2|\lambda(t)|.$$
   The scale-interaction quantity $Z(t) \asymp \lambda(t)$ obeys the off-diagonal
   Riccati growth law $Z'(t) \asymp Z(t)^2$ (Eq. 4.7), yielding finite-time
   blow-up at rate $(T_* - t)^{-1}$.
3. **Critical Besov scope (Corollary 5.1 & Proposition 5.1):**
   Rules out extending the classical Beale–Kato–Majda $L^1_t L^\infty_x$ vorticity
   continuation criterion to critical Besov velocity spaces $B^{1+3/p}_{p,1}$
   ($3 < p < \infty$), and shows $q = 1$ in $\int_0^{T_*} \|\Omega(t)\|_{\dot B^0_{\infty,q}}\,dt$
   is sharp. **Crucial regularity boundary:** $U_0$ fails every positive Hölder
   exponent at the origin and lies outside $H^s(\mathbb{R}^3)$ for every
   $s > 5/2$. This is **not** a blow-up result for globally smooth initial data,
   and does not contradict classical BKM in $H^s$ ($s > 5/2$).

## `T065` symmetric-strain sharpening

In `SST/Vorticity/EulerEnergy.lean` and `SST/FiniteCore/VortexStability.lean`
(`T065`), the relative kinetic energy balance between two classical Euler
solutions $u, v$ with difference $w = u - v$ is driven by
$-\operatorname{relativeProduction}(u, v) = -\langle w, D_x v\, w \rangle$.
Decomposing $D = S + A$ into its self-adjoint symmetric rate-of-strain part
$S = \tfrac{1}{2}(D + D^\dagger)$ and skew-symmetric vorticity part
$A = \tfrac{1}{2}(D - D^\dagger)$ satisfies $\langle w, A w \rangle = 0$ and
$\|S\|_{\mathrm{op}} \le \|D\|_{\mathrm{op}}$. Therefore the Grönwall growth
rate in `T065` sharpens strictly from the full gradient bound $K \ge \|D_x v\|$
to the symmetric strain bound $K_S \ge \|(\nabla v + \nabla v^\top)/2\|$
(`relativeEnergy_le_exp_of_strain` in `StrainResolutionGate.lean`), while
bounded vorticity ($\|A\|$) alone provides **no** upper bound on $\|S\|$.

## Volumetric Ruban resolution gate

Read-only inspection of `A047 v0.5.4` (`RESOLUTION_STRATEGY.json`,
`QUALIFICATION_N240/N288/N336`) confirmed that the existing volumetric Ruban
campaign tracked peak vorticity (`omega_growth`) and the BKM integral
(`bkm_integral`) along with centerline Lagrangian gradients, but did **not**
monitor the full-domain maximum symmetric rate of strain $\|S\|_\infty$.

Every volumetric Ruban Euler run evaluated under this contract MUST record,
at every sampled time step, using slab-wise exact $3 \times 3$ symmetric
eigenvalues on the full periodic volume (avoiding a full 9-component
$(N,N,N,3,3)$ array):

- `strain_op_max` $= \max_{\mathbf{x}} \|S(\mathbf{x})\|_{\mathrm{op}} = \max_{\mathbf{x}, i} |\lambda_i(S(\mathbf{x}))|$,
- `strain_frob_max` $= \max_{\mathbf{x}} \|S(\mathbf{x})\|_F$,
- `strain_integral` $= \int_0^T \|S(t)\|_{\infty,\mathrm{op}}\,dt$,
- `strain_trace_max` $= \max_{\mathbf{x}} |\operatorname{tr} S(\mathbf{x})|$ (incompressibility check),
- alongside `omega_max` $= \|\omega\|_\infty$ and `bkm_integral` $= \int_0^T \|\omega(t)\|_\infty\,dt$.

### Three-grid convergence rule (`N₁ < N₂ < N₃`)

For a spatial refinement ladder at fixed box size $L$, core scale $\sigma$,
time step $\Delta t$, and horizon $T$, define for each scalar observable $q$:

$$\delta_{12}(q) = \frac{|q(N_2) - q(N_1)|}{\max(|q(N_3)|, 10^{-12})}, \qquad
\delta_{23}(q) = \frac{|q(N_3) - q(N_2)|}{\max(|q(N_3)|, 10^{-12})}.$$

An observable passes spatial convergence iff $\delta_{23}(q) \le \varepsilon_{\mathrm{rel}}$
(default $2 \times 10^{-2}$) **and** either $\delta_{23}(q) \le 0.9\,\delta_{12}(q)$
(monotone contraction) or $\delta_{23}(q) \le 10^{-4}$ (already at numerical floor).

| Vorticity (`omega_max`, `bkm_integral`) | Strain (`strain_op_max`, `strain_integral`) | Verdict |
|---|---|---|
| PASS | PASS | `RESOLVED_WITHIN_HORIZON` |
| PASS | FAIL | `UNDECIDED_UNCONVERGED_STRAIN` |
| FAIL | PASS | `UNDECIDED_UNCONVERGED_VORTICITY` |
| FAIL | FAIL | `UNDECIDED_UNCONVERGED_BOTH` |

## Epistemic boundary (resolution check $\ne$ singularity proof)

- Any `UNDECIDED_UNCONVERGED_*` verdict leaves Ruban core stability strictly
  **undecided** due to insufficient numerical resolution.
- Failure of $\|S\|_\infty$ to converge under grid refinement is **never** a
  proof of a finite-time Euler singularity in the Ruban trefoil
  (`unconvergedStrain_not_singularity_proof` in `StrainResolutionGate.lean`).
- Conversely, a smooth diffused-core run ($\sigma > b = 0.154$) that passes
  spatial convergence is explicitly flagged as non-embedded per Story 02
  (`RubanCinquefoilTubularCertificate.lean`) and does not certify thin-core
  Ruban stability.
