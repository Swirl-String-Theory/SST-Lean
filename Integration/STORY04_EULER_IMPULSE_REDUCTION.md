# Story 04 · Whole-Space Euler Impulse Conservation, KKS Symplectic Reduction, and Action–Inertia Readiness

- **Story plan:** [✅story04_euler_impulsen_en_reductie.plan.md](../.cursor/plans/✅done/✅epic_archiefopvolging/✅story04_euler_impulsen_en_reductie.plan.md)
- **Lean research module:** [Verification/EulerImpulseReduction.lean](../Verification/EulerImpulseReduction.lean) (2,336 lines; LF/raw SHA-256 `7b8d312f04f708a83588d06ca56e645f59edea80659b87d70d07e2ae6d27d11a`)
- **Prerequisite modules:** [Verification/MaterialEnergyPressure.lean](../Verification/MaterialEnergyPressure.lean), [Verification/IsovorticalImpulse.lean](../Verification/IsovorticalImpulse.lean)
- **Registry policy:** Focused verification module under `Verification/`; no new `SST_T…` theorem ID is allocated in `THEOREM_REGISTRY.json`.

---

## 1. Summary of Proved Claims Across All Three Story 04 Obligations

All **42** audited public definitions and theorems in `SST.Verification.EulerImpulseReduction` compile cleanly under `lean -DwarningAsError=true` (zero errors, zero warnings, zero `sorry`), pass standalone kernel replay (`leanchecker Verification.EulerImpulseReduction --verbose`), and depend solely on `[propext, Classical.choice, Quot.sound]` (41 declarations) or `∅` (`story04_preserves_spinHalf_boundary`).

### 1.1 Part 1 — Whole-Space Euler Impulse Conservation and Decay Barrier (`impulse-conservation`)

1. **Whole-space Euler vorticity class (`WholeSpaceEulerVorticityClass`):**
   Explicitly fixes `(u, p)` solving `IncompressibleEulerOn u p univ univ` (`C²`), vorticity `omega : ℝ → E → E` (`C²` jointly in `(t, x)`, `C^∞` in space at each `t`), `div ω = 0`, **uniform compact spatial support in `closedBall 0 R`** (eliminating spatial boundary terms at `‖x‖ = R` with zero hidden assumptions), and whole-space Biot–Savart reconstruction `u(t, x) = biotSavartVelocity (omega t) x`.
2. **Exact Euclidean symmetries and Noether Lamb cancellations:**
   - Exact translation and `SO(3)` axis-rotation (`rotAxis k s`) equivariance of Biot–Savart velocity and invariance of kinetic energy (`biotSavartVelocity_translate`, `kineticEnergy_translate`, `biotSavartVelocity_rotAxis`, `kineticEnergy_rotAxis`).
   - Using compact solenoidal cutoffs (`translationCutoffVariation`, `rotationCutoffVariation`) paired with Story 02's `kineticEnergy_hasDerivAt_of_uniformTangent`, proves the two exact Lamb cancellation identities for every compactly supported solenoidal `ω ∈ C^∞_c(ℝ³)`:
     - `biotSavart_integral_cross_eq_zero`: `∫ (biotSavartVelocity ω x × ω x) dx = 0`,
     - `biotSavart_integral_cross_moment_eq_zero`: `∫ x × (biotSavartVelocity ω x × ω x) dx = 0`.
3. **Helmholtz vorticity transport and exact conservation of `P_hd` and `J_hd`:**
   - `WholeSpaceEulerVorticityClass.helmholtz_vorticity_eq`: derives `∂_t ω(t, x) = curl(u(t, ·) × ω(t, ·))(x)` directly from `IncompressibleEulerOn` (via the Lamb identity, `curl(∇Φ) = 0`, and Schwarz symmetry of `D²u`).
   - `WholeSpaceEulerVorticityClass.hydrodynamicImpulse_hasDerivAt_zero` and `hydrodynamicImpulse_conserved`: proves `d/dt P_hd(ω(t)) = 0` and `P_hd(ω(t)) = P_hd(ω(0))` for all `t ∈ ℝ`.
   - `WholeSpaceEulerVorticityClass.hydrodynamicAngularImpulse_hasDerivAt_zero` and `hydrodynamicAngularImpulse_conserved`: proves `d/dt J_hd(ω(t)) = 0` and `J_hd(ω(t)) = J_hd(ω(0))` for all `t ∈ ℝ`.
4. **Decay barrier before absolute velocity moments:**
   - `not_integrable_inv_one_add_norm_cube`: proves `¬ Integrable (fun x : E => ((1 + ‖x‖) ^ 3)⁻¹) volume` via pairwise disjoint dyadic cubes `[2^n, 2^(n+1)) × [0, 2^n)²`.
   - Combined with the proven `O(‖x‖⁻³)` Biot–Savart dipole decay (`norm_biotSavartVelocity_le_cube`), this formally demonstrates why vorticity-moment impulses `P_hd` and `J_hd` are well-defined and conserved on `WholeSpaceEulerVorticityClass`, whereas absolute velocity moments (`∫ v`, `∫ x × v`) require strictly stronger decay (`O(‖x‖⁻⁴)` and `O(‖x‖⁻⁵)`, e.g. vanishing dipole/quadrupole moments) and cannot be substituted unconditionally.

### 1.2 Part 2 — Full Kernel, Quotient Descent, Non-Degeneracy, and Closedness of the KKS 2-Form (`kks-reduction`)

1. **Lie algebra structure on `SolenoidalVariation`:**
   - Equips `SolenoidalVariation` with `AddCommGroup` and `Module ℝ` instances, closed Lie bracket `kksBracket η₁ η₂ = curl(η₁ × η₂) = isovorticalVariation η₂ η₁` (`kksBracket_eta_eq_isovortical`), and proves the pointwise Jacobi identity `kksBracket_jacobi`.
2. **Exact four-way characterization of the full tangent kernel (`tangentKernel ω`):**
   - `tangentAction ω : SolenoidalVariation →ₗ[ℝ] (E → E)` and `tangentKernel ω := LinearMap.ker (tangentAction ω)`.
   - `mem_tangentKernel_iff`: for every `ω ∈ C^∞_c(ℝ³)` with `div ω = 0`,
     `η ∈ tangentKernel ω` ⇔ `curl(η × ω) = 0` everywhere ⇔ `∃ Φ ∈ C^∞(ℝ³), ∇Φ = η × ω` ⇔ `∀ ζ : SolenoidalVariation, kksForm ω η ζ = 0`.
   - `lineRelabeling_strictly_contained_in_tangentKernel`: proves that P5 vortex-line relabelings `η = f • ω` lie inside `tangentKernel ω` **strictly**, exhibiting an explicit nonzero `curlBumpVariation` supported outside `supp(ω)` that belongs to `tangentKernel ω` yet cannot be written as `f • ω`.
3. **Quotient descent, exact non-degeneracy, and Cartan closedness:**
   - `ReducedIsovorticalTangent ω := SolenoidalVariation ⧸ tangentKernel ω`.
   - `kksQuotientForm` descends `kksForm ω` uniquely to a skew-symmetric bilinear form (`kksQuotientForm_mk`, `kksQuotientForm_skew`).
   - `kksQuotientForm_nondegenerate`: proves `(∀ w, kksQuotientForm hω hdiv v w = 0) ↔ v = 0` on `ReducedIsovorticalTangent ω` (weak symplectic non-degeneracy on the exact reduced tangent space, under `ω ∈ C^∞_c(ℝ³)` and `div ω = 0`).
   - `kksForm_directional_deriv` and `kksForm_closed_cartan`: proves both the cyclic Jacobi cocycle (`Σ_cyc Ω_ω([η₁, η₂], η₃) = 0`) and the full Cartan exterior derivative identity `dΩ_ω(η₁, η₂, η₃) = Σ_cyc δ_{η₁} Ω_ω(η₂, η₃) + Σ_cyc Ω_ω([η₁, η₂], η₃) = 0` under `ω ∈ C^∞_c(ℝ³)`, `HasCompactSupport ω`, and `div ω = 0`.

### 1.3 Part 3 — Dynamic Application to Story 02's Class and Physical Action–Inertia Readiness (`physical-action-readiness`)

1. **Exact parallel-axis shift law (`hydroAngularImpulse_translate_eq`):**
   For compactly supported `C¹` solenoidal `ω`, translating by `x₀` leaves `P_hd` invariant and shifts `J_hd` by `+x₀ × P_hd(ω)` (pinning why spatial origin choice must be fixed before reading angular impulse or action).
2. **Dynamic KKS Hamiltonian characterization of Story 02's `EulerRigidMotion` class:**
   - `relativeEquilibrium_iff_kks_hamiltonian`: bridges Story 02's weak-pressure converse (`eulerPressure_iff_variational_stationarity`) directly to the KKS Hamiltonian condition `dE_{ω₀}(δ_η ω₀) = Ω_{ω₀}(d + Ω × ·, η)`.
   - `translatingEquilibrium_drift_parallel_impulse`: any pure translating equilibrium `ω(t, y) = ω₀(y - t • d)` in `WholeSpaceEulerVorticityClass` must satisfy `d × P_hd(ω₀) = 0`.
   - `rotatingEquilibrium_spin_parallel_impulse`: any axis-rotating equilibrium `ω(t, y) = rotAxis k (ω_rot * t) (ω₀ (rotAxis k (-(ω_rot * t)) y))` in `WholeSpaceEulerVorticityClass` must satisfy `(ω_rot • e3 k) × P_hd(ω₀) = 0`.
   - `groupVelocity_energy_impulse_identity`: along any `UniformTangentPath` starting at a Story 02 relative equilibrium `(ω₀, M, Ω)` with isovortical tangent `δ_η ω₀`, proves `dE/ds = ⟪M.drift, dP_hd/ds⟫ + ⟪Ω, dJ_hd/ds⟫`.
3. **Explicit physical readiness contract (`ActionInertiaReadiness`):**
   - Pins origin `x₀`, actuation `(d, Ω)` (`d ≠ 0`), collinearity `d × P_hd(ω₀) = 0`, and independently sourced mass density `ρ > 0` (distinct from target-calibrated `T007`).
   - `ActionInertiaReadiness.effectiveMass` (`m_eff = ρ · ⟪P_hd, d⟫ / ‖d‖²`) and `ActionInertiaReadiness.physicalImpulse_eq_mass_smul_drift` (`ρ • P_hd(ω₀) = m_eff • d`).
   - `story04_preserves_spinHalf_boundary`: explicitly preserves `¬ ClassicalImpulseImpliesQuantumSpinHalf`.

---

## 2. Explicit Scope Boundaries and Remaining Open Items

- **Closed in Story 04:** whole-space conservation of `P_hd` and `J_hd` with explicit compact-support boundary control (`WholeSpaceEulerVorticityClass`), formal proof of the `‖x‖⁻³` decay barrier against absolute velocity moments, full kernel characterization (`tangentKernel ω`), quotient descent, non-degeneracy and Cartan closedness of the KKS 2-form, dynamic KKS/collinearity/group-velocity laws on Story 02's solution class, and the explicit `ActionInertiaReadiness` contract.
- **Explicitly remaining `OPEN` / `UNRESOLVED` (not claimed here):**
  1. Existence of a concrete nonzero pressure-admissible relative-equilibrium vorticity state in Story 02's class (remains `OPEN` after Story 02).
  2. Independent physical normalization of fluid mass density `ρ` and independent electron inertial mass `m_e` (distinct from target-calibrated `T007`; remains `UNRESOLVED`).
  3. Quantum action normalization (`ħ`), `SU(2)` spin-½, and same-state electromagnetic anomaly closure (`Story 05`; `ClassicalImpulseImpliesQuantumSpinHalf = False`).

---

## 3. Verification Commands and Audit Summary

- **Focused module compile (`-DwarningAsError=true`):** `PASS` (`Verification/EulerImpulseReduction.lean`, exit `0`, 0 warnings, 0 errors, 0 `sorry`).
- **Focused kernel replay:** `leanchecker Verification.EulerImpulseReduction --verbose` → `PASS` (exit `0`).
- **Axiom audit (`#print axioms` on all 42 public declarations):** 41 declarations depend solely on `[propext, Classical.choice, Quot.sound]`, 1 (`story04_preserves_spinHalf_boundary`) depends on `∅`; zero `sorryAx`, zero custom axioms.
- **Historical archives untouched:** `git diff --stat -- Releases/` → empty.
- **Standard library certification (`G0–G6`):** recorded in [VALIDATION.md](../VALIDATION.md).
- **Unexecuted gates:** `G7–G9`, Linux certification, and optional `EulerBridge` checks remain `NOT_RUN`.
