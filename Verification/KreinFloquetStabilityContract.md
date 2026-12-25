# Conditional Hamiltonian Krein-signature & Floquet stability contract · v1 (Araya Day & Beenakker, arXiv:2612.36945v1)

This contract specifies the conditional Hamiltonian Krein-signature and Floquet
multiplier stability gate for reduced Ruban vortex-knot dynamics, informed by
Isidora Araya Day & C. W. J. Beenakker, *Random-matrix theory of vortex
stability in a chaotic Bose–Einstein condensate*
([arXiv:2612.36945v1](https://arxiv.org/abs/2612.36945), 22 December 2026), and
linked directly to `Verification/EulerImpulseReduction.lean` (reduced KKS
symplectic 2-form) and `SST_CANON-v0.8.36-research-track.tex`
(`subsec:rt_kam_floquet_normal_form`, Eqs. `eq:rt_kam_reduced_floquet_multipliers`–`eq:rt_kam_floquet_residual`).

- **Pinned PDF SHA-256:** `48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5`
- **Lean verification module:** [HamiltonianKreinStability.lean](HamiltonianKreinStability.lean)
- **Python Krein-Floquet tracker:** [krein_floquet_tracker.py](krein_floquet_tracker.py)
- **G6 regression suite:** [test_krein_floquet_tracker.py](test_krein_floquet_tracker.py)
- **Evidence JSON:** `Integration/KreinFloquetTracker_Evidence.json`

## Mandatory upstream & structural gates

1. **Upstream Kelvin-mode qualification (Story 01 — Lee):**
   No Ruban-Floquet sweep verdict may be emitted unless Story 01's evidence
   (`Integration/LeeQ_Vortex_Benchmark_Evidence.json`) records
   `pre_floquet_kelvin_gate == "PASS"`. Otherwise the tracker MUST return
   `BLOCKED_UPSTREAM_LEE_GATE`.
2. **Upstream geometric tube admission (Story 02 — Uyar):**
   Any seed/core-radius sweep point rejected by Story 02 (`REJECTED_OVERLAP`)
   is excluded from embedded-vortex-tube stability claims.
3. **Demonstrated Hamiltonian / symplectic structure:**
   In reduced incompressible Euler dynamics, `Verification/EulerImpulseReduction.lean`
   establishes skew-symmetry (`kksQuotientForm_skew`), non-degeneracy
   (`kksQuotientForm_nondegenerate`), and Cartan closedness (`kksForm_closed_cartan`)
   of the reduced KKS 2-form on `SolenoidalVariation ⧸ tangentKernel ω`.
   For any discrete reduced monodromy matrix $M \in \mathbb{R}^{2d \times 2d}$
   with canonical skew matrix $J$ ($J^\top = -J$, $J^2 = -I$), the tracker MUST
   first verify the relative symplectic defect:
   $$\delta_{\mathrm{symp}}(M, J) := \frac{\|M^\top J M - J\|_F}{\|J\|_F} \le \varepsilon_{\mathrm{symp}} \quad (\text{default } 10^{-8}).$$
   (Or in continuous time for pseudo-Hermitian $H$ and Hermitian metric $\eta$:
   $\delta_{\mathrm{pH}}(H, \eta) := \|H^\dagger \eta - \eta H\|_F / \|\eta H\|_F \le 10^{-8}$.)
   If the defect exceeds tolerance, Krein classification is unconditionally
   blocked with verdict `NOT_HAMILTONIAN_KREIN_BLOCKED`.

## Krein-signature tracking & linear-stability refutation protocol

Given a validated symplectic monodromy operator $M$ (with trivial translation,
rotation, arclength-reparametrization, and time-shift modes projected out):

1. Define the Hermitian Krein metric $G := -i J$ ($G^\dagger = G$, $M^\dagger G M = G$).
2. Every unit-circle eigenpair $M v = \mu v$ ($|\mu| = 1$) with non-zero Krein
   norm has a well-defined Krein signature:
   $$\kappa(\mu) := \operatorname{sgn}\!\big(\operatorname{Re}(v^\dagger (-i J) v)\big) \in \{+1, -1\}.$$
   Every eigenpair off the unit circle ($|\mu| \ne 1$) necessarily satisfies
   $v^\dagger (-i J) v = 0$ (`symplectic_off_unit_circle_zero_krein_norm`).
3. Across a sweep in core radius $a$ or twist $\tau$:
   - Track approaching unit-circle eigenmodes and flag opposite-signature
     approaches ($\kappa_1 \kappa_2 = -1$) as Krein-collision candidates.
   - Same-signature approaches ($\kappa_1 \kappa_2 = +1$) undergo avoided
     crossings and cannot leave $S^1$ via a generic Krein collision.
4. **Refutation rule (`LINEAR_STABILITY_REFUTED_FOR_ORBIT`):**
   If a reproducible off-unit-circle pair / reciprocal quartet with
   $|\mu| > 1 + \delta_{\mathrm{Fl}}$ (default $\delta_{\mathrm{Fl}} = 10^{-5}$)
   is confirmed across **two independent numerical tolerance / discretization
   levels** (agreement $|\mu_{\mathrm{coarse}} - \mu_{\mathrm{fine}}| \le 10^{-3} (|\mu| - 1)$
   and reciprocal partner $1/|\mu|$ present), linear stability of **that
   specific periodic orbit** is formally refuted (`floquet_multiplier_outside_unit_circle_refutes_stability`).
   This refutes linear stability only for that specific orbit and parameter
   point; it does not rule out stability elsewhere in parameter space.

## Epistemic non-transfer boundary (BEC $\not\to$ incompressible Euler)

The physical instability mechanism in Araya Day & Beenakker (coupling of a
vortex core-precession anomalous mode to chaotic Bogoliubov phonon modes in a
compressible Bose–Einstein condensate), their Wigner–Dyson random-matrix
ensembles (GOE/GUE), and their instability probability formula
$P_{\mathrm{unstable}} = \operatorname{erf}(\xi)$ (Eqs. 3.3–3.6, B12) do
**not** transfer to incompressible 3D Euler vortex-knot dynamics:

- Incompressible Euler ($\nabla \cdot u = 0$, $c_s = \infty$) has no acoustic
  phonon continuum;
- A Ruban vortex knot has structured Kelvin/curvature/twist wave spectra rather
  than chaotic billiard RMT statistics.

Any numeric check of Eqs. (3.6) or (B12) in `krein_floquet_tracker.py` is
strictly tagged as a `BEC_MODEL_REFERENCE_NON_TRANSFERABLE` self-check of the
2×2 / $(N+1)\times(N+1)$ Krein algebra, never as an Euler instability forecast.
