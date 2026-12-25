import Verification.EulerImpulseReduction
import Verification.IsovorticalEnergyPairing
import SST.ElectronClosure.IndependentMassScale
import SST.FiniteCore.RouteB.IndependentFineStructureClosure

/-!
# Story 05 · Same-State Current Coupling, Physical Rotation Action / Spinor Obligations, and Independent Anomaly Testing

Closes the formal mathematical obligations of Story 05
(`story05_onafhankelijke_stroom_spin_anomalie.plan.md`) while keeping every open
physical dependency (`OPEN` equilibrium existence, `UNRESOLVED` independent `ρ`/`m_e`/`Q`/`α`/`ħ`,
and `NOT_RUN` joint physical `a_e` comparison) strictly explicit:

1. **Part 1 (`same-state-current`) — Independent Mechanical–Hydrodynamic Moment Coupling & Full T058 Vector Test:**
   - Proves the exact whole-space Lamb–Saffman moment identifications from `curl v = ω` under the
     sharp `BiotSavartMoments` decay thresholds, with explicit vanishing boundary cutoffs:
     - `linearMomentum_eq_rho_hydrodynamicImpulse_of_decay`:
       `‖v x‖ ≤ C (1 + ‖x‖)⁻⁴` ⇒ `∫ (ρ • v) = ρ • P_hd(ω)`.
     - `momentumAngularMoment_eq_rho_hydrodynamicAngularImpulse_of_decay`:
       `‖v x‖ ≤ C (1 + ‖x‖)⁻⁵` ⇒ `L = ∫ x × (ρ • v) = ρ • J_hd(ω)`.
   - Proves `not_integrable_norm_mul_inv_one_add_norm_pow_four`: the `O((1 + ‖x‖)⁻⁴)` threshold
     alone fails integrability for `x × v`, certifying `O((1 + ‖x‖)⁻⁵)` as the sharp integer exponent.
   - Couples Story 02's `EulerRigidMotion` pressure class, Story 04's `tangentKernel` / parallel-axis
     shift law, and P6's constitutive current `j = (Q / M) • (ρ • v) + κ δ_η ω₀` on ONE state
     (`SameStateEmSystem`):
     - `sameState_totalCurrent_div_free` (stationary continuity `div j = 0`),
     - `sameState_t058_full_vector_criterion` (full vector T058 equality directly in terms of `J_hd(ω₀)`),
     - `sameState_t058_g_eq_one_of_tangentKernel` (every generator in Story 04's full kernel `tangentKernel ω₀`
       forces `g = 1`),
     - `sameState_biotSavart_drift_projection_law` & `sameState_pure_translation_g_factor_formula`,
     - `sameState_parallel_axis_origin_constraint` (origin invariance of the full T058 vector law for
       `g ≠ 1` requires `x₀ × P_hd(ω₀) = 0`).

2. **Part 2 (`spin-action`) — Physical Rotation Action from Story 04's KKS Reduction, Independent Quantization, and Separate Spinor/Exchange Obligations:**
   - Constructs compactly supported rotational generators (`axisRotationCutoff`) and proves
     `kksQuotient_rotation_hamiltonian_identity`: `ρ • ⟪Ω, J_hd⟫` is the exact Hamiltonian moment map
     of the `SO(3)` rotation action on Story 04's reduced quotient `(ReducedIsovorticalTangent ω₀, ρ • Ω̄)`.
   - Defines `physicalRotationAction ρ ω₀ k = 2π ρ ⟪e3 k, J_hd(ω₀)⟫`, proves exact time conservation
     on `WholeSpaceEulerVorticityClass` (`physicalRotationAction_conserved`), exact origin shift
     (`physicalRotationAction_origin_shift`), and independent half-quantum equivalence
     (`IndependentActionQuantization`, `halfIntegerAction_iff_spinMagnitude`).
   - Proves `rotAxis_two_pi` and `classicalVorticityRotation_not_spinorial` (classical `SO(3)` vorticity
     rotation has strict period `2π` and never flips sign on `ω ≠ 0`), then formalizes the two separate
     obligations `SpinorialLiftObligation` (`U(2π) = -Id`, `U(4π) = +Id`) and
     `ExchangeStatisticsObligation` (`fermionic_exchange_implies_pauli_exclusion`).

3. **Part 3 (`anomalous-coefficient`) — Pre-Pinned General `(p, q)` Geometric Expansion, Universal `T(p, 2)` QED-Window Exclusion, and Pre-Registered Uncertainty-Budget Gate:**
   - Derives the general `(p, q)` scalar geometric anomaly expansion (`torusGeometricAnomaly`,
     `torusAnomalyQuadCoeff`, `torusAnomalyQuartCoeff`) directly from T055 with zero `α` input
     (`torusGeometricAnomaly_general_fourthOrder_remainder`).
   - Proves `torus23_geometricAnomaly_neg_of_small`: the native P1/P4/P5 `T(2, 3)` topology has
     strictly negative scalar anomaly for all `0 < |b| ≤ 1/20` (wrong leading sign vs `+x/2`).
   - Proves `torus_q2_no_pure_quadratic_qed_match`: **for EVERY integer `p : ℕ`**, no `T(p, 2)` knot
     under pure quadratic scaling `b² = a₁ x` can simultaneously match `+x/2` and land its scale-free
     second-order invariant `C₂_geom(p, 2)` inside the registered QED window `[-0.328479, -0.328478]`.
   - Proves `torus32_general_expansion_leading_and_window`: `a₁ = 9/5` is uniquely forced by algebraic
     inversion of `c₂(3, 2) = 5/18` (not hydrodynamically derived), and re-links the `a₂` window.
   - Formalizes the Fan et al. (2023) `3σ` acceptance interval, `UncertaintyBudget`, `ComparisonVerdict`
     trichotomy (`comparisonVerdict_trichotomy`), concrete `rejected` (`b = 1/10`) vs `inconclusive`
     (`b = 77/500`) Taylor diagnostics, and `JointSameStateClosureContract` /
     `jointClosure_blocked_by_current_unresolved_gates`.

Focused research verification module under `Verification/`; no new `SST_T…` ID is allocated here.
-/

namespace SST.Verification.SameStateEmSpinAnomaly

open SST SST.FiniteCore SST.FiniteCore.RouteB MeasureTheory Filter Set
open SST.Verification.VariationalEulerBridge
open SST.Verification.ImpulseActionSpin
open SST.Verification.WindingEnergyBridge
open SST.Verification.MaterialEnergyPressure
open SST.Verification.EulerImpulseReduction
open SST.Verification.EmIndependenceAudit
open scoped ContDiff Topology InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3
local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem spatialCurl_coords (q : E → E) (x : E) :
    spatialCurl q x 0 = fderiv ℝ q x (e3 1) 2 - fderiv ℝ q x (e3 2) 1 ∧
    spatialCurl q x 1 = fderiv ℝ q x (e3 2) 0 - fderiv ℝ q x (e3 0) 2 ∧
    spatialCurl q x 2 = fderiv ℝ q x (e3 0) 1 - fderiv ℝ q x (e3 1) 0 := by
  simp only [EuclideanSpace.basisFun_apply]
  exact ⟨rfl, rfl, rfl⟩

/-! ### 1. Exact Whole-Space Moment Identifications (`L = ρ J_hd` and `P = ρ P_hd`) with Vanishing Boundary Cutoffs -/

/-- Coordinate gradient vector `∇φ(x) ∈ ℝ³` of a scalar field `φ : E → ℝ`. -/
private def gradVec (φ : E → ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ φ x (e3 i))

private theorem spatialCurl_smul {φ : E → ℝ} {v : E → E}
    (hφ : ContDiff ℝ 1 φ) (hv : ContDiff ℝ 1 v) (x : E) :
    spatialCurl (fun y => φ y • v y) x =
      φ x • spatialCurl v x + ThinTube.cross (gradVec φ x) (v x) := by
  have hfd (w : E) : fderiv ℝ (fun y => φ y • v y) x w =
      (fderiv ℝ φ x w) • v x + φ x • fderiv ℝ v x w := by
    have h : HasFDerivAt (fun y => φ y • v y)
        (φ x • fderiv ℝ v x + (fderiv ℝ φ x).smulRight (v x)) x :=
      (hφ.differentiable one_ne_zero x).hasFDerivAt.smul
        (hv.differentiable one_ne_zero x).hasFDerivAt
    rw [h.fderiv]
    simp [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, add_comm]
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp only [(spatialCurl_coords _ x).1, (spatialCurl_coords _ x).2.1,
      (spatialCurl_coords _ x).2.2, hfd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      cross_apply_zero, cross_apply_one, cross_apply_two, gradVec] <;> ring

private theorem norm_gradVec_le {φ : E → ℝ} {x : E} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i : Fin 3, |fderiv ℝ φ x (e3 i)| ≤ M) :
    ‖gradVec φ x‖ ≤ 2 * M := by
  have hsq : ‖gradVec φ x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, gradVec, WithLp.ofLp_toLp]
    have h0 : |fderiv ℝ φ x (e3 0)| ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound 0) 2
    have h1 : |fderiv ℝ φ x (e3 1)| ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound 1) 2
    have h2 : |fderiv ℝ φ x (e3 2)| ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound 2) 2
    nlinarith
  nlinarith [norm_nonneg (gradVec φ x)]

private theorem integrable_inv_one_add_norm_four :
    Integrable (fun x : E => ((1 + ‖x‖) ^ 4)⁻¹) volume := by
  have h : Integrable (fun x : EulerSpace3 => (1 + ‖x‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (μ := volume) (r := (4 : ℝ)) (by simp; norm_num)
  have hpow (x : E) : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  simpa only [hpow] using h

/-- Standard unit radial bump `φ ∈ C^∞_c(ℝ³)` with `φ = 1` on `B̄(0, 1)` and `supp φ ⊆ B̄(0, 2)`. -/
private def unitBump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private theorem unitBump_fderiv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, ‖fderiv ℝ (unitBump : E → ℝ) y‖ ≤ M := by
  have hcont : Continuous (fun y : E => ‖fderiv ℝ (unitBump : E → ℝ) y‖) :=
    ((unitBump.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : E) 2
  · have h := hM y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left M 0)
  · have hopen : (Metric.closedBall (0 : E) 2)ᶜ ∈ 𝓝 y :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy
    have hev : (unitBump : E → ℝ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen] with z hz
      by_contra hnz
      have hmem : z ∈ Function.support (unitBump : E → ℝ) := hnz
      rw [unitBump.support_eq] at hmem
      exact hz (Metric.ball_subset_closedBall hmem)
    rw [hev.fderiv_eq, show fderiv ℝ (0 : E → ℝ) y = 0 from fderiv_const_apply (0 : ℝ), norm_zero]
    exact le_max_right M 0

private def scaledBump (n : ℕ) (x : E) : ℝ :=
  (unitBump : E → ℝ) (((n + 1 : ℝ)⁻¹) • x)

private theorem scaledBump_contDiff (n : ℕ) : ContDiff ℝ ∞ (scaledBump n) :=
  unitBump.contDiff.comp (contDiff_id.const_smul ((n + 1 : ℝ)⁻¹))

private theorem scaledBump_hasCompactSupport (n : ℕ) : HasCompactSupport (scaledBump n) := by
  have hR : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * (n + 1)))
    fun x hx => ?_
  have hmem : ((n + 1 : ℝ)⁻¹ • x) ∈ Function.support (unitBump : E → ℝ) := hx
  rw [unitBump.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  have hmul : (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹ * ‖x‖) < (n + 1 : ℝ) * 2 :=
    mul_lt_mul_of_pos_left hmem hR
  rw [mul_inv_cancel_left₀ hR.ne'] at hmul
  linarith

private theorem scaledBump_one_of_norm_le (n : ℕ) {x : E} (hx : ‖x‖ ≤ (n + 1 : ℝ)) :
    scaledBump n x = 1 := by
  have hR : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  apply unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  change (n + 1 : ℝ)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]
  exact hx

private theorem scaledBump_bounds (n : ℕ) (x : E) : 0 ≤ scaledBump n x ∧ scaledBump n x ≤ 1 :=
  ⟨unitBump.nonneg, unitBump.le_one⟩

private theorem gradVec_scaledBump_zero_of_lt (n : ℕ) {x : E} (hx : ‖x‖ < (n + 1 : ℝ)) :
    gradVec (scaledBump n) x = 0 := by
  have hball : Metric.ball (0 : E) (n + 1 : ℝ) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hev : scaledBump n =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hball] with y hy
    exact scaledBump_one_of_norm_le n (Metric.mem_ball.mp hy |> fun h => by
      rw [dist_zero_right] at h; exact h.le)
  ext i
  simp [gradVec, hev.fderiv_eq, fderiv_const_apply]

private theorem gradVec_scaledBump_zero_of_gt (n : ℕ) {x : E} (hx : 2 * (n + 1 : ℝ) < ‖x‖) :
    gradVec (scaledBump n) x = 0 := by
  have hR : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hopen : (Metric.closedBall (0 : E) (2 * (n + 1 : ℝ)))ᶜ ∈ 𝓝 x :=
    Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  have hev : scaledBump n =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen] with y hy
    by_contra hnz
    have hmem : ((n + 1 : ℝ)⁻¹ • y) ∈ Function.support (unitBump : E → ℝ) := hnz
    rw [unitBump.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at hmem
    change (n + 1 : ℝ)⁻¹ * ‖y‖ < 2 at hmem
    have hlt : ‖y‖ < 2 * (n + 1 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hmem hR
      rw [mul_inv_cancel_left₀ hR.ne'] at hmul; linarith
    exact hy (by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le)
  ext i
  simp [gradVec, hev.fderiv_eq]

private theorem norm_gradVec_scaledBump_le (n : ℕ) (x : E) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y : E, ‖fderiv ℝ (unitBump : E → ℝ) y‖ ≤ M) :
    ‖gradVec (scaledBump n) x‖ ≤ 2 * (n + 1 : ℝ)⁻¹ * M := by
  have hR : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hder (w : E) : fderiv ℝ (scaledBump n) x w =
      (n + 1 : ℝ)⁻¹ * fderiv ℝ (unitBump : E → ℝ) ((n + 1 : ℝ)⁻¹ • x) w := by
    have hlin : HasFDerivAt (fun y : E => (n + 1 : ℝ)⁻¹ • y)
        ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul ((n + 1 : ℝ)⁻¹)
    have hcomp := ((unitBump.contDiff (n := 1)).differentiable one_ne_zero
      ((n + 1 : ℝ)⁻¹ • x)).hasFDerivAt.comp x hlin
    change fderiv ℝ ((unitBump : E → ℝ) ∘ fun y : E => (n + 1 : ℝ)⁻¹ • y) x w = _
    rw [hcomp.fderiv]
    simp [smul_eq_mul]
  have hcoord (i : Fin 3) : |fderiv ℝ (scaledBump n) x (e3 i)| ≤ (n + 1 : ℝ)⁻¹ * M := by
    rw [hder, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    gcongr
    calc |fderiv ℝ (unitBump : E → ℝ) ((n + 1 : ℝ)⁻¹ • x) (e3 i)|
        = ‖fderiv ℝ (unitBump : E → ℝ) ((n + 1 : ℝ)⁻¹ • x) (e3 i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (unitBump : E → ℝ) ((n + 1 : ℝ)⁻¹ • x)‖ * ‖e3 i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * 1 := by
          have he : ‖e3 i‖ = 1 := by
            rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single, norm_one]
          rw [he]; exact mul_le_mul_of_nonneg_right (hM _) zero_le_one
      _ = M := mul_one M
  have h := norm_gradVec_le (mul_nonneg (inv_nonneg.mpr hR.le) hM0) hcoord
  linarith

/-- **Whole-space Lamb–Saffman linear momentum identification (`P = ρ P_hd`):**
If `v ∈ C¹(ℝ³)` has compactly supported curl `ω = spatialCurl v` and inverse-fourth decay
`‖v x‖ ≤ C (1 + ‖x‖)⁻⁴`, then the explicit cutoff boundary term vanishes at infinity and
`∫ x, ρ • v x = ρ • hydrodynamicImpulse ω` identically. -/
theorem linearMomentum_eq_rho_hydrodynamicImpulse_of_decay {v : E → E}
    (hv : ContDiff ℝ 1 v) (hcω : HasCompactSupport (spatialCurl v))
    {C : ℝ} (hdecay : ∀ x : E, ‖v x‖ ≤ C * ((1 + ‖x‖) ^ 4)⁻¹) (ρ : ℝ) :
    (∫ x, ρ • v x) = ρ • hydrodynamicImpulse (spatialCurl v) := by
  have hC : 0 ≤ C := by
    have h0 := hdecay 0
    simp only [norm_zero, add_zero, one_pow, inv_one, mul_one] at h0
    exact (norm_nonneg _).trans h0
  rw [integral_smul]
  congr 1
  have hv_int : Integrable v := integrable_linearVelocity_of_decay hv.continuous C hdecay
  have hω_cont : Continuous (spatialCurl v) := by
    have hfd := hv.continuous_fderiv one_ne_zero
    have hpi : Continuous (fun x : E => (spatialCurl v x).ofLp) :=
      continuous_pi fun i => by
        rcases finThree i with rfl | rfl | rfl <;>
        exact (((EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp (hfd.clm_apply continuous_const)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp (hfd.clm_apply continuous_const)))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
  have hmom_int := integrable_hydrodynamicImpulseDensity hω_cont hcω
  obtain ⟨R₀, hR₀⟩ := hcω.isBounded.subset_closedBall (0 : E)
  obtain ⟨M, hM0, hM⟩ := unitBump_fderiv_bound
  ext k
  let A : E → E := fun x => (1 / 2 : ℝ) • ThinTube.cross (e3 k) x
  have hA : ContDiff ℝ 1 A := (crossCLM (e3 k)).contDiff.const_smul (1 / 2 : ℝ)
  have hcurlA : ∀ x, spatialCurl A x = e3 k := by
    intro x
    have hfd (w : E) : fderiv ℝ A x w = (1 / 2 : ℝ) • ThinTube.cross (e3 k) w := by
      have h : HasFDerivAt A ((1 / 2 : ℝ) • crossCLM (e3 k)) x :=
        ((1 / 2 : ℝ) • crossCLM (e3 k)).hasFDerivAt
      rw [h.fderiv]; rfl
    ext i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
      simp only [(spatialCurl_coords A x).1, (spatialCurl_coords A x).2.1,
        (spatialCurl_coords A x).2.2, hfd, PiLp.smul_apply, smul_eq_mul,
        cross_apply_zero, cross_apply_one, cross_apply_two, EuclideanSpace.basisFun_apply] <;>
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  -- Exact finite-cutoff identity for every `n : ℕ`
  have hcut (n : ℕ) :
      (∫ x, ⟪e3 k, scaledBump n x • v x⟫_ℝ) =
        (∫ x, ⟪A x, scaledBump n x • spatialCurl v x⟫_ℝ) +
          (∫ x, ⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ) := by
    have hvn : ContDiff ℝ 1 (fun x => scaledBump n x • v x) :=
      ((scaledBump_contDiff n).of_le (by simp)).smul hv
    have hvn_c : HasCompactSupport (fun x => scaledBump n x • v x) :=
      (scaledBump_hasCompactSupport n).smul_right
    have hibp := integral_inner_spatialCurl_eq hA hvn hvn_c
    simp_rw [hcurlA, spatialCurl_smul ((scaledBump_contDiff n).of_le (by simp)) hv,
      inner_add_right] at hibp
    have h1 : Integrable (fun x => ⟪A x, scaledBump n x • spatialCurl v x⟫_ℝ) :=
      (hA.continuous.inner ((scaledBump_contDiff n).continuous.smul hω_cont))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hcω fun x hx =>
            subset_tsupport (spatialCurl v) fun h0 => hx (by simp [h0]))
    have hgrad_c : Continuous (gradVec (scaledBump n)) := by
      have hpi : Continuous (fun x : E => (gradVec (scaledBump n) x).ofLp) :=
        continuous_pi fun i =>
          (((scaledBump_contDiff n).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
    have hgrad_cs : HasCompactSupport (gradVec (scaledBump n)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * (n + 1 : ℝ)))
        fun x hx => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          exact hx (gradVec_scaledBump_zero_of_gt n (lt_of_not_ge hgt))
    have h2 : Integrable (fun x => ⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ) :=
      (hA.continuous.inner ((crossCLM.continuous.comp hgrad_c).clm_apply hv.continuous))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hgrad_cs fun x hx =>
            subset_tsupport (gradVec (scaledBump n)) fun h0 =>
              hx (by change ⟪A x, crossCLM _ _⟫_ℝ = 0; rw [h0, map_zero, zero_apply, inner_zero_right]))
    rw [hibp, integral_add h1 h2]
  -- Limit 1 (LHS): `∫ ⟪e3 k, φ_n • v⟫ → (∫ v) k`
  have hLHS : Tendsto (fun n : ℕ => ∫ x, ⟪e3 k, scaledBump n x • v x⟫_ℝ) atTop
      (𝓝 ((∫ x, v x) k)) := by
    have htarget : (∫ x, ⟪e3 k, v x⟫_ℝ) = (∫ x, v x) k := by
      change (∫ x, (innerSL ℝ (e3 k)) (v x)) = _
      rw [(innerSL ℝ (e3 k)).integral_comp_comm hv_int]
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    rw [← htarget]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖)
      (fun n => (continuous_const.inner ((scaledBump_contDiff n).continuous.smul hv.continuous)).aestronglyMeasurable)
      hv_int.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, real_inner_smul_right, abs_mul, abs_of_nonneg (scaledBump_bounds n x).1]
      have hcs : |⟪e3 k, v x⟫_ℝ| ≤ ‖v x‖ := by
        calc |⟪e3 k, v x⟫_ℝ| ≤ ‖e3 k‖ * ‖v x‖ := abs_real_inner_le_norm _ _
          _ = ‖v x‖ := by
              rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single,
                norm_one, one_mul]
      exact (mul_le_mul_of_nonneg_right (scaledBump_bounds n x).2 (abs_nonneg _)).trans
        (by simpa using hcs)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hle : ‖x‖ ≤ (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [scaledBump_one_of_norm_le n hle]
  -- Limit 2 (RHS main term): eventually constant equal to `(hydrodynamicImpulse (spatialCurl v)) k`
  have hMain : Tendsto (fun n : ℕ => ∫ x, ⟪A x, scaledBump n x • spatialCurl v x⟫_ℝ) atTop
      (𝓝 (hydrodynamicImpulse (spatialCurl v) k)) := by
    have htarget : (∫ x, ⟪A x, spatialCurl v x⟫_ℝ) = hydrodynamicImpulse (spatialCurl v) k := by
      have hpt : (fun x => ⟪A x, spatialCurl v x⟫_ℝ) =
          fun x => (1 / 2 : ℝ) * ⟪e3 k, ThinTube.cross x (spatialCurl v x)⟫_ℝ := by
        funext x
        change ⟪(1 / 2 : ℝ) • ThinTube.cross (e3 k) x, spatialCurl v x⟫_ℝ = _
        rw [real_inner_smul_left]
        congr 1
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
        ring
      rw [hpt, integral_const_mul]
      change (1 / 2 : ℝ) * (∫ x, (innerSL ℝ (e3 k)) (ThinTube.cross x (spatialCurl v x))) = _
      rw [(innerSL ℝ (e3 k)).integral_comp_comm hmom_int]
      simp [hydrodynamicImpulse, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    rw [← htarget]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt R₀
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hω0 : spatialCurl v x = 0
    · simp [hω0]
    · have hmem : x ∈ Metric.closedBall (0 : E) R₀ := hR₀ (subset_tsupport (spatialCurl v) hω0)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hle : ‖x‖ ≤ (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [scaledBump_one_of_norm_le n hle]
  -- Limit 3 (RHS boundary term): dominated by `B * ((1 + ‖x‖)^4)⁻¹` and eventually 0 pointwise
  have hBdry : Tendsto (fun n : ℕ => ∫ x, ⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ)
      atTop (𝓝 0) := by
    let B : ℝ := 2 * ‖crossCLM‖ ^ 2 * M * C
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x => B * ((1 + ‖x‖) ^ 4)⁻¹)
      (fun n => ?_) (integrable_inv_one_add_norm_four.const_mul B)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have hgrad_c : Continuous (gradVec (scaledBump n)) := by
        have hpi : Continuous (fun x : E => (gradVec (scaledBump n) x).ofLp) :=
          continuous_pi fun i =>
            (((scaledBump_contDiff n).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
      exact (hA.continuous.inner ((crossCLM.continuous.comp hgrad_c).clm_apply hv.continuous)).aestronglyMeasurable
    · by_cases hlt : ‖x‖ < (n + 1 : ℝ)
      · rw [gradVec_scaledBump_zero_of_lt n hlt, show ThinTube.cross (0 : E) (v x) = 0 from by
          change crossCLM 0 (v x) = 0; simp, inner_zero_right, norm_zero]
        have : 0 ≤ B := by positivity
        positivity
      · by_cases hgt : 2 * (n + 1 : ℝ) < ‖x‖
        · rw [gradVec_scaledBump_zero_of_gt n hgt, show ThinTube.cross (0 : E) (v x) = 0 from by
            change crossCLM 0 (v x) = 0; simp, inner_zero_right, norm_zero]
          have : 0 ≤ B := by positivity
          positivity
        · have hle2 : ‖x‖ ≤ 2 * (n + 1 : ℝ) := not_lt.mp hgt
          have hR : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          have hxr : ‖x‖ * (n + 1 : ℝ)⁻¹ ≤ 2 := by
            rw [mul_inv_le_iff₀ hR]; exact hle2
          have hA_norm : ‖A x‖ ≤ (1 / 2 : ℝ) * ‖crossCLM‖ * ‖x‖ := by
            change ‖(1 / 2 : ℝ) • crossCLM (e3 k) x‖ ≤ _
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            have he : ‖e3 k‖ = 1 := by
              rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single, norm_one]
            calc (1 / 2 : ℝ) * ‖crossCLM (e3 k) x‖
                ≤ (1 / 2 : ℝ) * (‖crossCLM‖ * ‖e3 k‖ * ‖x‖) :=
                  mul_le_mul_of_nonneg_left (crossCLM.le_opNorm₂ (e3 k) x) (by positivity)
              _ = (1 / 2 : ℝ) * ‖crossCLM‖ * ‖x‖ := by rw [he]; ring
          have hcr_norm : ‖ThinTube.cross (gradVec (scaledBump n) x) (v x)‖ ≤
              ‖crossCLM‖ * (2 * (n + 1 : ℝ)⁻¹ * M) * (C * ((1 + ‖x‖) ^ 4)⁻¹) := by
            change ‖crossCLM (gradVec (scaledBump n) x) (v x)‖ ≤ _
            calc ‖crossCLM (gradVec (scaledBump n) x) (v x)‖
                ≤ ‖crossCLM‖ * ‖gradVec (scaledBump n) x‖ * ‖v x‖ := crossCLM.le_opNorm₂ _ _
              _ ≤ ‖crossCLM‖ * (2 * (n + 1 : ℝ)⁻¹ * M) * (C * ((1 + ‖x‖) ^ 4)⁻¹) := by
                  gcongr
                  · exact norm_gradVec_scaledBump_le n x hM0 hM
                  · exact hdecay x
          rw [Real.norm_eq_abs]
          calc |⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ|
              ≤ ‖A x‖ * ‖ThinTube.cross (gradVec (scaledBump n) x) (v x)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ((1 / 2 : ℝ) * ‖crossCLM‖ * ‖x‖) *
                (‖crossCLM‖ * (2 * (n + 1 : ℝ)⁻¹ * M) * (C * ((1 + ‖x‖) ^ 4)⁻¹)) := by
                  gcongr
            _ = (‖crossCLM‖ ^ 2 * M * C) * (‖x‖ * (n + 1 : ℝ)⁻¹) * ((1 + ‖x‖) ^ 4)⁻¹ := by ring
            _ ≤ (‖crossCLM‖ ^ 2 * M * C) * 2 * ((1 + ‖x‖) ^ 4)⁻¹ := by gcongr
            _ = B * ((1 + ‖x‖) ^ 4)⁻¹ := by simp only [B]; ring
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hlt : ‖x‖ < (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [gradVec_scaledBump_zero_of_lt n hlt, show ThinTube.cross (0 : E) (v x) = 0 from by
        change crossCLM 0 (v x) = 0; simp, inner_zero_right]
  have hRHS : Tendsto (fun n : ℕ => ∫ x, ⟪e3 k, scaledBump n x • v x⟫_ℝ) atTop
      (𝓝 (hydrodynamicImpulse (spatialCurl v) k)) := by
    simp_rw [hcut]
    simpa only [add_zero] using hMain.add hBdry
  exact tendsto_nhds_unique hLHS hRHS

/-- **Story 05 Part 1a — Whole-space mechanical–hydrodynamic angular-momentum identification (`L = ρ J_hd`):**
If `v ∈ C¹(ℝ³)` has compactly supported curl `ω = spatialCurl v` and inverse-fifth decay
`‖v x‖ ≤ C (1 + ‖x‖)⁻⁵` (the exact `BiotSavartMoments` angular threshold), then the cutoff boundary
term vanishes identically at infinity and `momentumAngularMoment volume (fun x => ρ • v x) =
ρ • hydrodynamicAngularImpulse ω`. -/
theorem momentumAngularMoment_eq_rho_hydrodynamicAngularImpulse_of_decay {v : E → E}
    (hv : ContDiff ℝ 1 v) (hcω : HasCompactSupport (spatialCurl v))
    {C : ℝ} (hdecay : ∀ x : E, ‖v x‖ ≤ C * ((1 + ‖x‖) ^ 5)⁻¹) (ρ : ℝ) :
    momentumAngularMoment volume (fun x => ρ • v x) =
      ρ • VariationalEulerBridge.hydrodynamicAngularImpulse (spatialCurl v) := by
  have hC : 0 ≤ C := by
    have h0 := hdecay 0
    simp only [norm_zero, add_zero, one_pow, inv_one, mul_one] at h0
    exact (norm_nonneg _).trans h0
  unfold momentumAngularMoment currentCrossMoment
  simp_rw [euclidCross_smul_right]
  rw [integral_smul]
  congr 1
  have hxv_int : Integrable (fun x => ThinTube.cross x (v x)) :=
    integrable_angularVelocity_of_decay hv.continuous C hdecay
  have hω_cont : Continuous (spatialCurl v) := by
    have hfd := hv.continuous_fderiv one_ne_zero
    have hpi : Continuous (fun x : E => (spatialCurl v x).ofLp) :=
      continuous_pi fun i => by
        rcases finThree i with rfl | rfl | rfl <;>
        exact (((EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp (hfd.clm_apply continuous_const)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp (hfd.clm_apply continuous_const)))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
  have hJ_int := integrable_hydrodynamicAngularImpulseDensity hω_cont hcω
  obtain ⟨R₀, hR₀⟩ := hcω.isBounded.subset_closedBall (0 : E)
  obtain ⟨M, hM0, hM⟩ := unitBump_fderiv_bound
  ext k
  let A : E → E := fun x => (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • e3 k
  have hA : ContDiff ℝ 1 A := by
    have hn : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := by
      rw [show (fun x : E => ‖x‖ ^ 2) = fun x => ⟪x, x⟫_ℝ from
        funext fun x => (real_inner_self_eq_norm_sq x).symm]
      exact contDiff_id.inner ℝ contDiff_id
    exact (contDiff_const.mul hn).smul contDiff_const
  have hcurlA : ∀ x, spatialCurl A x = ThinTube.cross (e3 k) x := by
    intro x
    have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      rw [show (fun z : E => ‖z‖ ^ 2) = fun z => ⟪z, z⟫_ℝ from
        funext fun z => (real_inner_self_eq_norm_sq z).symm]
      refine h.congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
        smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm w x]
      ring
    have hfd (w : E) : fderiv ℝ A x w = (-⟪x, w⟫_ℝ) • e3 k := by
      rw [((hn.const_mul (-(1 / 2 : ℝ))).smul_const (e3 k)).fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      congr 1; ring
    ext i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
      simp only [(spatialCurl_coords A x).1, (spatialCurl_coords A x).2.1,
        (spatialCurl_coords A x).2.2, hfd, PiLp.smul_apply, smul_eq_mul,
        cross_apply_zero, cross_apply_one, cross_apply_two, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right] <;>
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hcut (n : ℕ) :
      (∫ x, ⟪ThinTube.cross (e3 k) x, scaledBump n x • v x⟫_ℝ) =
        (∫ x, ⟪A x, scaledBump n x • spatialCurl v x⟫_ℝ) +
          (∫ x, ⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ) := by
    have hvn : ContDiff ℝ 1 (fun x => scaledBump n x • v x) :=
      ((scaledBump_contDiff n).of_le (by simp)).smul hv
    have hvn_c : HasCompactSupport (fun x => scaledBump n x • v x) :=
      (scaledBump_hasCompactSupport n).smul_right
    have hibp := integral_inner_spatialCurl_eq hA hvn hvn_c
    simp_rw [hcurlA, spatialCurl_smul ((scaledBump_contDiff n).of_le (by simp)) hv,
      inner_add_right] at hibp
    have h1 : Integrable (fun x => ⟪A x, scaledBump n x • spatialCurl v x⟫_ℝ) :=
      (hA.continuous.inner ((scaledBump_contDiff n).continuous.smul hω_cont))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hcω fun x hx =>
            subset_tsupport (spatialCurl v) fun h0 => hx (by simp [h0]))
    have hgrad_c : Continuous (gradVec (scaledBump n)) := by
      have hpi : Continuous (fun x : E => (gradVec (scaledBump n) x).ofLp) :=
        continuous_pi fun i =>
          (((scaledBump_contDiff n).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
    have hgrad_cs : HasCompactSupport (gradVec (scaledBump n)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * (n + 1 : ℝ)))
        fun x hx => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          exact hx (gradVec_scaledBump_zero_of_gt n (lt_of_not_ge hgt))
    have h2 : Integrable (fun x => ⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ) :=
      (hA.continuous.inner ((crossCLM.continuous.comp hgrad_c).clm_apply hv.continuous))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hgrad_cs fun x hx =>
            subset_tsupport (gradVec (scaledBump n)) fun h0 =>
              hx (by change ⟪A x, crossCLM _ _⟫_ℝ = 0; rw [h0, map_zero, zero_apply, inner_zero_right]))
    rw [hibp, integral_add h1 h2]
  have hLHS : Tendsto (fun n : ℕ => ∫ x, ⟪ThinTube.cross (e3 k) x, scaledBump n x • v x⟫_ℝ) atTop
      (𝓝 ((∫ x, ThinTube.cross x (v x)) k)) := by
    have hpt_id (x : E) : ⟪ThinTube.cross (e3 k) x, v x⟫_ℝ = ⟪e3 k, ThinTube.cross x (v x)⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
      ring
    have htarget : (∫ x, ⟪ThinTube.cross (e3 k) x, v x⟫_ℝ) = (∫ x, ThinTube.cross x (v x)) k := by
      simp_rw [hpt_id]
      change (∫ x, (innerSL ℝ (e3 k)) (ThinTube.cross x (v x))) = _
      rw [(innerSL ℝ (e3 k)).integral_comp_comm hxv_int]
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    rw [← htarget]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ThinTube.cross x (v x)‖)
      (fun n => ((crossCLM (e3 k)).continuous.inner
        ((scaledBump_contDiff n).continuous.smul hv.continuous)).aestronglyMeasurable)
      hxv_int.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, real_inner_smul_right, hpt_id, abs_mul,
        abs_of_nonneg (scaledBump_bounds n x).1]
      have hcs : |⟪e3 k, ThinTube.cross x (v x)⟫_ℝ| ≤ ‖ThinTube.cross x (v x)‖ := by
        calc |⟪e3 k, ThinTube.cross x (v x)⟫_ℝ| ≤ ‖e3 k‖ * ‖ThinTube.cross x (v x)‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖ThinTube.cross x (v x)‖ := by
              rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single,
                norm_one, one_mul]
      exact (mul_le_mul_of_nonneg_right (scaledBump_bounds n x).2 (abs_nonneg _)).trans
        (by simpa using hcs)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hle : ‖x‖ ≤ (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [scaledBump_one_of_norm_le n hle]
  have hMain : Tendsto (fun n : ℕ => ∫ x, ⟪A x, scaledBump n x • spatialCurl v x⟫_ℝ) atTop
      (𝓝 (VariationalEulerBridge.hydrodynamicAngularImpulse (spatialCurl v) k)) := by
    have htarget : (∫ x, ⟪A x, spatialCurl v x⟫_ℝ) =
        VariationalEulerBridge.hydrodynamicAngularImpulse (spatialCurl v) k := by
      have hpt : (fun x => ⟪A x, spatialCurl v x⟫_ℝ) =
          fun x => (-(1 / 2 : ℝ)) * ⟪e3 k, ‖x‖ ^ 2 • spatialCurl v x⟫_ℝ := by
        funext x
        change ⟪(-(1 / 2 : ℝ) * ‖x‖ ^ 2) • e3 k, spatialCurl v x⟫_ℝ = _
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [hpt, integral_const_mul]
      change (-(1 / 2 : ℝ)) * (∫ x, (innerSL ℝ (e3 k)) (‖x‖ ^ 2 • spatialCurl v x)) = _
      rw [(innerSL ℝ (e3 k)).integral_comp_comm hJ_int]
      simp [VariationalEulerBridge.hydrodynamicAngularImpulse, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
    rw [← htarget]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt R₀
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hω0 : spatialCurl v x = 0
    · simp [hω0]
    · have hmem : x ∈ Metric.closedBall (0 : E) R₀ := hR₀ (subset_tsupport (spatialCurl v) hω0)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hle : ‖x‖ ≤ (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [scaledBump_one_of_norm_le n hle]
  have hBdry : Tendsto (fun n : ℕ => ∫ x, ⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ)
      atTop (𝓝 0) := by
    let B : ℝ := 2 * ‖crossCLM‖ * M * C
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x => B * ((1 + ‖x‖) ^ 4)⁻¹)
      (fun n => ?_) (integrable_inv_one_add_norm_four.const_mul B)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have hgrad_c : Continuous (gradVec (scaledBump n)) := by
        have hpi : Continuous (fun x : E => (gradVec (scaledBump n) x).ofLp) :=
          continuous_pi fun i =>
            (((scaledBump_contDiff n).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
      exact (hA.continuous.inner ((crossCLM.continuous.comp hgrad_c).clm_apply hv.continuous)).aestronglyMeasurable
    · by_cases hlt : ‖x‖ < (n + 1 : ℝ)
      · rw [gradVec_scaledBump_zero_of_lt n hlt, show ThinTube.cross (0 : E) (v x) = 0 from by
          change crossCLM 0 (v x) = 0; simp, inner_zero_right, norm_zero]
        have : 0 ≤ B := by positivity
        positivity
      · by_cases hgt : 2 * (n + 1 : ℝ) < ‖x‖
        · rw [gradVec_scaledBump_zero_of_gt n hgt, show ThinTube.cross (0 : E) (v x) = 0 from by
            change crossCLM 0 (v x) = 0; simp, inner_zero_right, norm_zero]
          have : 0 ≤ B := by positivity
          positivity
        · have hle2 : ‖x‖ ≤ 2 * (n + 1 : ℝ) := not_lt.mp hgt
          have hR : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          have hxr : ‖x‖ * (n + 1 : ℝ)⁻¹ ≤ 2 := by
            rw [mul_inv_le_iff₀ hR]; exact hle2
          have hA_norm : ‖A x‖ = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
            change ‖(-(1 / 2 : ℝ) * ‖x‖ ^ 2) • e3 k‖ = _
            have he : ‖e3 k‖ = 1 := by
              rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single, norm_one]
            rw [norm_smul, he, mul_one, Real.norm_eq_abs, neg_mul, abs_neg,
              abs_of_nonneg (by positivity)]
          have hcr_norm : ‖ThinTube.cross (gradVec (scaledBump n) x) (v x)‖ ≤
              ‖crossCLM‖ * (2 * (n + 1 : ℝ)⁻¹ * M) * (C * ((1 + ‖x‖) ^ 5)⁻¹) := by
            change ‖crossCLM (gradVec (scaledBump n) x) (v x)‖ ≤ _
            calc ‖crossCLM (gradVec (scaledBump n) x) (v x)‖
                ≤ ‖crossCLM‖ * ‖gradVec (scaledBump n) x‖ * ‖v x‖ := crossCLM.le_opNorm₂ _ _
              _ ≤ ‖crossCLM‖ * (2 * (n + 1 : ℝ)⁻¹ * M) * (C * ((1 + ‖x‖) ^ 5)⁻¹) := by
                  gcongr
                  · exact norm_gradVec_scaledBump_le n x hM0 hM
                  · exact hdecay x
          have hpow4 : ‖x‖ * ((1 + ‖x‖) ^ 5)⁻¹ ≤ ((1 + ‖x‖) ^ 4)⁻¹ := by
            have hp : 0 < 1 + ‖x‖ := by positivity
            calc ‖x‖ * ((1 + ‖x‖) ^ 5)⁻¹ ≤ (1 + ‖x‖) * ((1 + ‖x‖) ^ 5)⁻¹ := by
                  gcongr; linarith
              _ = ((1 + ‖x‖) ^ 4)⁻¹ := by field_simp [hp.ne']
          rw [Real.norm_eq_abs]
          calc |⟪A x, ThinTube.cross (gradVec (scaledBump n) x) (v x)⟫_ℝ|
              ≤ ‖A x‖ * ‖ThinTube.cross (gradVec (scaledBump n) x) (v x)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ((1 / 2 : ℝ) * ‖x‖ ^ 2) *
                (‖crossCLM‖ * (2 * (n + 1 : ℝ)⁻¹ * M) * (C * ((1 + ‖x‖) ^ 5)⁻¹)) := by
                  rw [hA_norm]; gcongr
            _ = (‖crossCLM‖ * M * C) * (‖x‖ * (n + 1 : ℝ)⁻¹) * (‖x‖ * ((1 + ‖x‖) ^ 5)⁻¹) := by ring
            _ ≤ (‖crossCLM‖ * M * C) * 2 * ((1 + ‖x‖) ^ 4)⁻¹ := by gcongr
            _ = B * ((1 + ‖x‖) ^ 4)⁻¹ := by simp only [B]; ring
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hlt : ‖x‖ < (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [gradVec_scaledBump_zero_of_lt n hlt, show ThinTube.cross (0 : E) (v x) = 0 from by
        change crossCLM 0 (v x) = 0; simp, inner_zero_right]
  have hRHS : Tendsto (fun n : ℕ => ∫ x, ⟪ThinTube.cross (e3 k) x, scaledBump n x • v x⟫_ℝ) atTop
      (𝓝 (VariationalEulerBridge.hydrodynamicAngularImpulse (spatialCurl v) k)) := by
    simp_rw [hcut]
    simpa only [add_zero] using hMain.add hBdry
  exact tendsto_nhds_unique hLHS hRHS

/-- **Sharpness of the `O((1 + ‖x‖)⁻⁵)` angular decay exponent:**
`‖x‖ * ((1 + ‖x‖) ^ 4)⁻¹` is not integrable on `ℝ³`, proving that the linear-momentum decay
`O((1 + ‖x‖)⁻⁴)` is strictly insufficient for absolute integrability of `x × v`. -/
theorem not_integrable_norm_mul_inv_one_add_norm_pow_four :
    ¬ Integrable (fun x : E => ‖x‖ * ((1 + ‖x‖) ^ 4)⁻¹) volume := by
  intro hint
  apply not_integrable_inv_one_add_norm_cube
  have hsum : Integrable (fun x : E => ‖x‖ * ((1 + ‖x‖) ^ 4)⁻¹ + ((1 + ‖x‖) ^ 4)⁻¹) volume :=
    hint.add integrable_inv_one_add_norm_four
  refine hsum.congr (ae_of_all _ fun x => ?_)
  have hp : 0 < 1 + ‖x‖ := by positivity
  field_simp [hp.ne']
  ring

/-! ### 2. Same-State Constitutive Current, Full T058 Vector Criterion & Biot–Savart Drift Projection -/

/-- Same-state electromagnetic–hydrodynamic carrier coupling Story 02 (`EulerRigidMotion` pressure),
Story 04 (`WholeSpaceEulerVorticityClass` impulses & KKS reduction), and P6 (`T058` current).
All physical normalizations (`rho`, `M_phys`, `Q`, `η`, `κ`) are explicit, un-fitted hypotheses. -/
structure SameStateEmSystem where
  omega₀ : E → E
  omega_smooth : ContDiff ℝ ∞ omega₀
  omega_compact : HasCompactSupport omega₀
  omega_div_free : ∀ x, rubanFiniteCore_div_x omega₀ x = 0
  motion : EulerRigidMotion
  spinVec : E
  hspin : ∀ x, motion.spin x = ThinTube.cross spinVec x
  euler_pressure : ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
    IncompressibleEulerOn (motion.velocity (biotSavartVelocity omega₀)) p univ univ
  decayConst : ℝ
  velocity_decay : ∀ x, ‖biotSavartVelocity omega₀ x‖ ≤ decayConst * ((1 + ‖x‖) ^ 5)⁻¹
  rho : ℝ
  h_rho_pos : 0 < rho
  M_phys : ℝ
  h_M_pos : 0 < M_phys
  Q : ℝ
  h_Q_ne : Q ≠ 0
  h_J_ne : VariationalEulerBridge.hydrodynamicAngularImpulse omega₀ ≠ 0
  generator : SolenoidalVariation
  amplitude : ℝ

/-- Mechanical momentum density `p(x) = ρ • biotSavartVelocity ω₀ x` on the same carrier. -/
def SameStateEmSystem.momentumDensity (S : SameStateEmSystem) : E → E :=
  fun x => S.rho • biotSavartVelocity S.omega₀ x

/-- Constitutive total charge current `j(x) = (Q / M) • p(x) + κ δ_η ω₀(x)` on the same carrier. -/
def SameStateEmSystem.totalCurrent (S : SameStateEmSystem) : E → E :=
  fun x => (S.Q / S.M_phys) • S.momentumDensity x +
    isovorticalCurrentCorrection S.omega₀ S.generator S.amplitude x

theorem SameStateEmSystem.spatialCurl_velocity (S : SameStateEmSystem) :
    spatialCurl (biotSavartVelocity S.omega₀) = S.omega₀ := by
  funext x
  obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords (S.omega_smooth.of_le (by simp))
    S.omega_compact (fun y => fderiv_trace_coords_of_div_x
      (S.omega_smooth.differentiable (by simp) y) (S.omega_div_free y)) x
  ext i
  rcases finThree i with rfl | rfl | rfl
  · rw [(spatialCurl_coords _ x).1]; exact h0
  · rw [(spatialCurl_coords _ x).2.1]; exact h1
  · rw [(spatialCurl_coords _ x).2.2]; exact h2

/-- Derived same-state angular momentum identity `L = ρ • J_hd(ω₀)` (not postulated). -/
theorem SameStateEmSystem.momentumAngularMoment_eq_rho_J (S : SameStateEmSystem) :
    momentumAngularMoment volume S.momentumDensity =
      S.rho • VariationalEulerBridge.hydrodynamicAngularImpulse S.omega₀ := by
  have hv : ContDiff ℝ 1 (biotSavartVelocity S.omega₀) :=
    (biotSavartVelocity_contDiff S.omega_smooth S.omega_compact).of_le (by simp)
  have hcω : HasCompactSupport (spatialCurl (biotSavartVelocity S.omega₀)) := by
    rw [S.spatialCurl_velocity]; exact S.omega_compact
  have h := momentumAngularMoment_eq_rho_hydrodynamicAngularImpulse_of_decay hv hcω
    S.velocity_decay S.rho
  rwa [S.spatialCurl_velocity] at h

/-- **Stationary continuity equation (`div j = 0`) on `SameStateEmSystem`:**
Because `biotSavartVelocity ω₀` is divergence-free and `isovorticalCurrentCorrection` is a curl,
the total constitutive current is everywhere source-free. -/
theorem SameStateEmSystem.totalCurrent_div_free (S : SameStateEmSystem) (x : E) :
    rubanFiniteCore_div_x S.totalCurrent x = 0 := by
  have hv : ContDiff ℝ 1 (biotSavartVelocity S.omega₀) :=
    (biotSavartVelocity_contDiff S.omega_smooth S.omega_compact).of_le (by simp)
  have hp_diff : DifferentiableAt ℝ S.momentumDensity x :=
    (hv.differentiable one_ne_zero x).const_smul S.rho
  have hp_div : rubanFiniteCore_div_x S.momentumDensity x = 0 := by
    unfold SameStateEmSystem.momentumDensity rubanFiniteCore_div_x
    rw [fderiv_fun_const_smul (hv.differentiable one_ne_zero x) S.rho,
      ContinuousLinearMap.toLinearMap_smul, map_smul]
    have htr := biotSavartVelocity_div_coords (S.omega_smooth.of_le (by simp)) S.omega_compact x
    have hdiv0 : rubanFiniteCore_div_x (biotSavartVelocity S.omega₀) x = 0 := by
      unfold rubanFiniteCore_div_x
      rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.trace, Fin.sum_univ_three]
      simpa only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr] using htr
    change S.rho • rubanFiniteCore_div_x (biotSavartVelocity S.omega₀) x = 0
    rw [hdiv0, smul_zero]
  exact isovorticalTotalCurrent_div_eq_zero S.omega_smooth S.omega_compact S.omega_div_free
    S.generator S.amplitude (S.Q / S.M_phys) x hp_diff hp_div

/-- **Story 05 Part 1b — Full vector T058 criterion directly on the same carrier `ω₀`:**
With `L = ρ • J_hd(ω₀)` derived from `O((1 + ‖x‖)⁻⁵)` decay, the signed T058 magnetic-moment law
holds if and only if `(2 κ) • ∫ (η × ω₀) = ((Q / M) (g - 1) ρ) • J_hd(ω₀)` as a full vector equality. -/
theorem SameStateEmSystem.t058_full_vector_criterion (S : SameStateEmSystem) (g : ℝ) :
    magneticCurrentMoment volume S.totalCurrent =
        (g * S.Q / (2 * S.M_phys)) • momentumAngularMoment volume S.momentumDensity ↔
      (2 * S.amplitude) • (∫ x, ThinTube.cross (S.generator.eta x) (S.omega₀ x)) =
        ((S.Q / S.M_phys) * (g - 1) * S.rho) •
          VariationalEulerBridge.hydrodynamicAngularImpulse S.omega₀ := by
  have hp_int : Integrable (fun x => euclidCross x (S.momentumDensity x)) := by
    simp_rw [SameStateEmSystem.momentumDensity, euclidCross_smul_right]
    exact (integrable_angularVelocity_of_decay
      (biotSavartVelocity_continuous S.omega_smooth.continuous S.omega_compact)
      S.decayConst S.velocity_decay).smul S.rho
  have h := isovorticalCurrentCorrection_criterion S.omega_smooth S.omega_compact
    S.omega_div_free S.generator S.amplitude S.h_M_pos hp_int (Q := S.Q) (g := g)
  change magneticCurrentMoment volume S.totalCurrent = _ ↔ _ at h
  rw [h, S.momentumAngularMoment_eq_rho_J, smul_smul]

/-- **Full-kernel `g = 1` control (strengthening P6's line-relabeling test via Story 04):**
Any generator `η ∈ tangentKernel ω₀` (including exterior solenoidal bumps not of the form `f • ω₀`)
forces `j_corr = 0` and therefore `g = 1` on `SameStateEmSystem`. -/
theorem SameStateEmSystem.g_eq_one_of_mem_tangentKernel (S : SameStateEmSystem) {g : ℝ}
    (hker : S.generator ∈ tangentKernel S.omega₀)
    (hRel : magneticCurrentMoment volume S.totalCurrent =
      (g * S.Q / (2 * S.M_phys)) • momentumAngularMoment volume S.momentumDensity) :
    g = 1 := by
  have hδ0 : isovorticalVariation S.omega₀ S.generator.eta = 0 := hker
  have hp_int : Integrable (fun x => euclidCross x (S.momentumDensity x)) := by
    simp_rw [SameStateEmSystem.momentumDensity, euclidCross_smul_right]
    exact (integrable_angularVelocity_of_decay
      (biotSavartVelocity_continuous S.omega_smooth.continuous S.omega_compact)
      S.decayConst S.velocity_decay).smul S.rho
  have hL_ne : momentumAngularMoment volume S.momentumDensity ≠ 0 := by
    rw [S.momentumAngularMoment_eq_rho_J]
    exact smul_ne_zero S.h_rho_pos.ne' S.h_J_ne
  have hzero : S.amplitude • hydrodynamicImpulse (isovorticalVariation S.omega₀ S.generator.eta) = 0 := by
    rw [hδ0]
    unfold hydrodynamicImpulse
    simp [show ∀ x : E, ThinTube.cross x (0 : E) = 0 from fun x => (crossCLM x).map_zero]
  exact g_eq_one_of_zero_isovortical_current_moment S.omega_smooth S.omega_compact
    S.omega_div_free S.generator S.amplitude S.h_M_pos S.h_Q_ne hL_ne hp_int hzero hRel

/-- **Story 05 Part 1c — Biot–Savart drift-projection law on a Story 02 pressure-admissible state:**
Combines Story 02's weak-pressure converse with T058 and P6's Biot–Savart pairing:
1. `⟪d, μ_corr⟫ = κ (E_×(ω₀, δ_η ω₀) - ⟪Ω, J_hd(δ_η ω₀)⟫)` unconditionally from `euler_pressure`;
2. Whenever the full T058 vector law holds, the drift projection fixes
   `(Q / (2 M)) (g - 1) ρ ⟪d, J_hd(ω₀)⟫ = κ (E_×(ω₀, δ_η ω₀) - ⟪Ω, J_hd(δ_η ω₀)⟫)`. -/
theorem SameStateEmSystem.biotSavart_drift_projection_law (S : SameStateEmSystem) :
    ⟪S.motion.drift,
      magneticCurrentMoment volume
        (isovorticalCurrentCorrection S.omega₀ S.generator S.amplitude)⟫_ℝ =
      S.amplitude * (biotSavartCrossEnergy S.omega₀
        (isovorticalVariation S.omega₀ S.generator.eta) -
        ⟪S.spinVec, VariationalEulerBridge.hydrodynamicAngularImpulse
          (isovorticalVariation S.omega₀ S.generator.eta)⟫_ℝ) := by
  have hstat := (eulerPressure_iff_variational_stationarity S.omega_smooth S.omega_compact
    S.omega_div_free S.motion S.spinVec S.hspin).mp S.euler_pressure S.generator
  have hlin := constrainedEnergyImpulse_isovortical_hasDerivAt_zero S.omega_smooth S.omega_compact
    S.generator S.motion.drift S.spinVec
  have h0 := hlin.unique hstat
  rw [isovorticalCurrentCorrection_magneticMoment, real_inner_smul_right]
  change _ - _ - _ = 0 at h0
  linear_combination -S.amplitude * h0

theorem SameStateEmSystem.t058_drift_projection_balance (S : SameStateEmSystem) {g : ℝ}
    (hRel : magneticCurrentMoment volume S.totalCurrent =
      (g * S.Q / (2 * S.M_phys)) • momentumAngularMoment volume S.momentumDensity) :
    (S.Q / (2 * S.M_phys)) * (g - 1) * S.rho *
      ⟪S.motion.drift, VariationalEulerBridge.hydrodynamicAngularImpulse S.omega₀⟫_ℝ =
      S.amplitude * (biotSavartCrossEnergy S.omega₀
        (isovorticalVariation S.omega₀ S.generator.eta) -
        ⟪S.spinVec, VariationalEulerBridge.hydrodynamicAngularImpulse
          (isovorticalVariation S.omega₀ S.generator.eta)⟫_ℝ) := by
  have hvec := (S.t058_full_vector_criterion g).mp hRel
  have hμ : magneticCurrentMoment volume
      (isovorticalCurrentCorrection S.omega₀ S.generator S.amplitude) =
      ((S.Q / (2 * S.M_phys)) * (g - 1) * S.rho) •
        VariationalEulerBridge.hydrodynamicAngularImpulse S.omega₀ := by
    rw [isovorticalCurrentCorrection_magneticMoment,
      (isovorticalImpulse_pairings S.omega_smooth S.omega_compact S.omega_div_free S.generator).1]
    have hhalf := congrArg ((1 / 2 : ℝ) • ·) hvec
    simp only [smul_smul] at hhalf
    convert hhalf using 2 <;> ring
  have hproj := S.biotSavart_drift_projection_law
  rw [hμ, real_inner_smul_right] at hproj
  exact hproj

/-- **Exact pure-translation `g - 1` formula from drift-projected Biot–Savart cross-energy:**
When `Ω = 0` and `⟪d, J_hd(ω₀)⟫ ≠ 0`, `g - 1` is uniquely fixed by the drift-projected cross-energy. -/
theorem SameStateEmSystem.pure_translation_g_factor_formula (S : SameStateEmSystem) {g : ℝ}
    (hΩ : S.spinVec = 0)
    (hdJ : ⟪S.motion.drift, VariationalEulerBridge.hydrodynamicAngularImpulse S.omega₀⟫_ℝ ≠ 0)
    (hRel : magneticCurrentMoment volume S.totalCurrent =
      (g * S.Q / (2 * S.M_phys)) • momentumAngularMoment volume S.momentumDensity) :
    g - 1 = (2 * S.M_phys * S.amplitude *
      biotSavartCrossEnergy S.omega₀ (isovorticalVariation S.omega₀ S.generator.eta)) /
      (S.Q * S.rho *
        ⟪S.motion.drift, VariationalEulerBridge.hydrodynamicAngularImpulse S.omega₀⟫_ℝ) := by
  have hbal := S.t058_drift_projection_balance hRel
  rw [hΩ, inner_zero_left, sub_zero] at hbal
  have hM : S.M_phys ≠ 0 := S.h_M_pos.ne'
  have hρ : S.rho ≠ 0 := S.h_rho_pos.ne'
  have hQ : S.Q ≠ 0 := S.h_Q_ne
  field_simp [hM] at hbal
  field_simp [hM, hρ, hQ, hdJ]
  linarith

/-- **Origin-shift constraint on the full T058 vector equation:**
Under spatial translation by `x₀`, the correction current's magnetic moment `κ P_hd(δ_η ω₀)` is
strictly origin-invariant, whereas `J_hd(ω₀)` shifts by `+x₀ × P_hd(ω₀)`. Hence the T058 vector
equation for `g ≠ 1` is invariant under origin shift `x₀` iff `x₀ × P_hd(ω₀) = 0`. -/
theorem SameStateEmSystem.parallel_axis_origin_constraint (S : SameStateEmSystem) {g : ℝ}
    (hg : g ≠ 1) (x₀ : E) :
    (((S.Q / S.M_phys) * (g - 1) * S.rho) •
        VariationalEulerBridge.hydrodynamicAngularImpulse (fun y => S.omega₀ (y - x₀)) =
      ((S.Q / S.M_phys) * (g - 1) * S.rho) •
        VariationalEulerBridge.hydrodynamicAngularImpulse S.omega₀) ↔
      ThinTube.cross x₀ (hydrodynamicImpulse S.omega₀) = 0 := by
  have hcoef : (S.Q / S.M_phys) * (g - 1) * S.rho ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero S.h_Q_ne S.h_M_pos.ne') (sub_ne_zero.mpr hg))
      S.h_rho_pos.ne'
  rw [(hydroAngularImpulse_translate_eq (S.omega_smooth.of_le (by simp))
    S.omega_compact S.omega_div_free x₀).2, smul_right_inj hcoef]
  simp

/-! ### 3. Story 05 Part 2 (`spin-action`): Physical KKS Rotation Action, Independent Quantization, and Spinor/Exchange Obligations -/

/-- Constructive compactly supported solenoidal vector field equal to `Ω × x` on `ball 0 (R + 1)`. -/
def axisRotationCutoff (Ω : E) {R : ℝ} (hR : 0 < R) : SolenoidalVariation :=
  let φ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let A : E → E := fun x => (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • Ω
  let q : E → E := fun x => (φ : E → ℝ) x • A x
  have hnorm_cd : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := by
    rw [show (fun x : E => ‖x‖ ^ 2) = fun x => ⟪x, x⟫_ℝ from
      funext fun x => (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hq : ContDiff ℝ ∞ q :=
    φ.contDiff.smul ((contDiff_const.mul hnorm_cd).smul contDiff_const)
  have hcq : HasCompactSupport q := φ.hasCompactSupport.smul_right
  have hdiv : ∀ x, rubanFiniteCore_div_x (spatialCurl q) x = 0 := by
    intro x
    have hcomp : Helicity.components (rubanFiniteCoreTimeIndependentLift (spatialCurl q)) =
        Helicity.curl (Helicity.components (rubanFiniteCoreTimeIndependentLift q)) := by
      funext i tx
      obtain ⟨t, y⟩ := tx
      have hd := hq.differentiable (by simp) y
      rcases finThree i with rfl | rfl | rfl <;>
        simp [Helicity.components, rubanFiniteCoreTimeIndependentLift, Helicity.curl,
          spatialCurl, Helicity.fromCoordinates, spacePartial_timeIndependentLift t hd,
          EuclideanSpace.basisFun_apply] <;> rfl
    have hs : ∀ i, ContDiffAt ℝ 2
        (Helicity.components (rubanFiniteCoreTimeIndependentLift q) i) (0, x) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ((hq.of_le (by simp)).comp contDiff_snd)).contDiffAt
    have hcurl_d : ContDiff ℝ ∞ (spatialCurl q) := by
      have hfd := hq.fderiv_right (m := ∞) (by simp)
      have hpi : ContDiff ℝ ∞ (fun y : E => (spatialCurl q y).ofLp) :=
        contDiff_pi.mpr fun i => by
          rcases finThree i with rfl | rfl | rfl <;>
          exact (((EuclideanSpace.proj (𝕜 := ℝ) _).contDiff.comp (hfd.clm_apply contDiff_const)).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) _).contDiff.comp (hfd.clm_apply contDiff_const)))
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hpi
    rw [← helicity_div_eq_rubanFiniteCore_div_x (t := 0) (hcurl_d.differentiable (by simp) x), hcomp]
    exact Helicity.div_curl hs
  { eta := spatialCurl q
    smooth := by
      have hfd := hq.fderiv_right (m := ∞) (by simp)
      have hpi : ContDiff ℝ ∞ (fun y : E => (spatialCurl q y).ofLp) :=
        contDiff_pi.mpr fun i => by
          rcases finThree i with rfl | rfl | rfl <;>
          exact (((EuclideanSpace.proj (𝕜 := ℝ) _).contDiff.comp (hfd.clm_apply contDiff_const)).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) _).contDiff.comp (hfd.clm_apply contDiff_const)))
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hpi
    compactSupport := by
      refine HasCompactSupport.of_support_subset_isCompact hcq fun x hx => ?_
      by_contra hnot
      have hopen : (tsupport q)ᶜ ∈ 𝓝 x := isClosed_tsupport q |>.isOpen_compl.mem_nhds hnot
      have hq0 : q =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd0 : fderiv ℝ q x = 0 := by rw [hq0.fderiv_eq]; exact fderiv_const_apply (0 : E)
      apply hx
      ext i
      rcases finThree i with rfl | rfl | rfl <;>
        simp [spatialCurl, Helicity.fromCoordinates, hfd0]
    div_free := hdiv }

theorem axisRotationCutoff_eq_cross (Ω : E) {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R + 1) :
    (axisRotationCutoff Ω hR).eta x = ThinTube.cross Ω x := by
  let φ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let A : E → E := fun y => (-(1 / 2 : ℝ) * ‖y‖ ^ 2) • Ω
  have hball : Metric.ball (0 : E) (R + 1) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hq_ev : (fun z => (φ : E → ℝ) z • A z) =ᶠ[𝓝 x] A := by
    filter_upwards [hball] with z hz
    have h1 : (φ : E → ℝ) z = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [h1]
  have hfd_eq : fderiv ℝ (fun z => (φ : E → ℝ) z • A z) x = fderiv ℝ A x := hq_ev.fderiv_eq
  have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    rw [show (fun z : E => ‖z‖ ^ 2) = fun z => ⟪z, z⟫_ℝ from
      funext fun z => (real_inner_self_eq_norm_sq z).symm]
    refine h.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
      smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm w x]
    ring
  have hfdA (w : E) : fderiv ℝ A x w = (-⟪x, w⟫_ℝ) • Ω := by
    rw [((hn.const_mul (-(1 / 2 : ℝ))).smul_const Ω).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; ring
  change spatialCurl (fun z => (φ : E → ℝ) z • A z) x = ThinTube.cross Ω x
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp only [(spatialCurl_coords _ x).1, (spatialCurl_coords _ x).2.1,
      (spatialCurl_coords _ x).2.2, hfd_eq, hfdA, PiLp.smul_apply, smul_eq_mul,
      cross_apply_zero, cross_apply_one, cross_apply_two, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_right, conj_trivial] <;> ring

/-- **Story 05 Part 2a — Physical `SO(3)` rotation Hamiltonian moment map on Story 04's reduced KKS quotient:**
On `(ReducedIsovorticalTangent ω₀, ρ • Ω̄_ω₀)`, the physical rotational generator `[axisRotationCutoff Ω hR]`
contracts against every reduced tangent class `[ζ]` to give the exact angular-impulse variation
`ρ • ⟪Ω, J_hd(δ_ζ ω₀)⟫`. -/
theorem kksQuotient_rotation_hamiltonian_identity {omega₀ : E → E}
    (hω : ContDiff ℝ ∞ omega₀) (hc : HasCompactSupport omega₀)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega₀ x = 0)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x, R < ‖x‖ → omega₀ x = 0)
    (Ω : E) (ρ : ℝ) (ζ : SolenoidalVariation) :
    ρ * kksQuotientForm hω hdiv
        (Submodule.Quotient.mk (axisRotationCutoff Ω hR)) (Submodule.Quotient.mk ζ) =
      ρ * ⟪Ω, VariationalEulerBridge.hydrodynamicAngularImpulse
        (isovorticalVariation omega₀ ζ.eta)⟫_ℝ := by
  congr 1
  rw [kksQuotientForm_mk, (isovorticalImpulse_pairings hω hc hdiv ζ).2]
  have hq_cont : Continuous (fun x => ThinTube.cross (ζ.eta x) (omega₀ x)) :=
    (crossCLM.continuous.comp ζ.smooth.continuous).clm_apply hω.continuous
  have hq_cs : HasCompactSupport (fun x => ThinTube.cross (ζ.eta x) (omega₀ x)) :=
    HasCompactSupport.of_support_subset_isCompact hc fun x hx =>
      subset_tsupport omega₀ fun h0 => hx (by change crossCLM _ _ = 0; rw [h0, map_zero])
  have hmom := integrable_hydrodynamicImpulseDensity hq_cont hq_cs
  change (∫ x, ⟪omega₀ x, ThinTube.cross ((axisRotationCutoff Ω hR).eta x) (ζ.eta x)⟫_ℝ) =
    (innerSL ℝ Ω) (∫ x, ThinTube.cross x (ThinTube.cross (ζ.eta x) (omega₀ x)))
  rw [← (innerSL ℝ Ω).integral_comp_comm hmom]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : ‖x‖ < R + 1
  · rw [axisRotationCutoff_eq_cross Ω hR hx]
    change ⟪omega₀ x, ThinTube.cross (ThinTube.cross Ω x) (ζ.eta x)⟫_ℝ =
      ⟪Ω, ThinTube.cross x (ThinTube.cross (ζ.eta x) (omega₀ x))⟫_ℝ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  · have hω0 : omega₀ x = 0 := hsupp x (by linarith [not_lt.mp hx])
    change ⟪omega₀ x, _⟫_ℝ = ⟪Ω, ThinTube.cross x (ThinTube.cross (ζ.eta x) (omega₀ x))⟫_ℝ
    simp [hω0, show ThinTube.cross (ζ.eta x) (0 : E) = 0 from (crossCLM (ζ.eta x)).map_zero,
      show ThinTube.cross x (0 : E) = 0 from (crossCLM x).map_zero]

/-- Physical `2π`-rotation action `∮ J_k dφ = 2π ρ ⟪e3 k, J_hd(ω₀)⟫` about axis `e3 k`. -/
def physicalRotationAction (ρ : ℝ) (omega₀ : E → E) (k : Fin 3) : ℝ :=
  2 * Real.pi * ρ * ⟪e3 k, VariationalEulerBridge.hydrodynamicAngularImpulse omega₀⟫_ℝ

/-- Exact conservation of `physicalRotationAction` along any `WholeSpaceEulerVorticityClass` flow. -/
theorem physicalRotationAction_conserved (S : WholeSpaceEulerVorticityClass)
    (ρ : ℝ) (k : Fin 3) (t : ℝ) :
    physicalRotationAction ρ (S.omega t) k = physicalRotationAction ρ (S.omega 0) k := by
  unfold physicalRotationAction
  rw [S.hydrodynamicAngularImpulse_conserved t]

/-- Exact parallel-axis origin shift of `physicalRotationAction`. -/
theorem physicalRotationAction_origin_shift {omega₀ : E → E}
    (hω : ContDiff ℝ 1 omega₀) (hc : HasCompactSupport omega₀)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega₀ x = 0) (ρ : ℝ) (k : Fin 3) (x₀ : E) :
    physicalRotationAction ρ (fun y => omega₀ (y - x₀)) k =
      physicalRotationAction ρ omega₀ k +
        2 * Real.pi * ρ * ⟪e3 k, ThinTube.cross x₀ (hydrodynamicImpulse omega₀)⟫_ℝ := by
  unfold physicalRotationAction
  rw [(hydroAngularImpulse_translate_eq hω hc hdiv x₀).2, inner_add_right]
  ring

/-- Independent action-quantization specification tying `physicalRotationAction` to an independently
sourced action scale `hbar > 0` (explicitly forbidding `targetCalibrated` provenance). -/
structure IndependentActionQuantization where
  omega₀ : E → E
  axis : Fin 3
  rho : ℝ
  h_rho_pos : 0 < rho
  rhoProvenance : InputProvenance
  h_rho_not_target : rhoProvenance ≠ .targetCalibrated
  hbar : ℝ
  h_hbar_pos : 0 < hbar
  hbarProvenance : InputProvenance
  h_hbar_not_target : hbarProvenance ≠ .targetCalibrated

/-- Half-quantum Bohr–Sommerfeld action `|∮ J_k dφ| = π ħ` is equivalent to `ρ |J_k| = ħ / 2`.
This fixes the magnitude only; it does NOT supply a spinorial `2π` sign flip or exchange law. -/
theorem halfIntegerAction_iff_spinMagnitude (Q : IndependentActionQuantization) :
    |physicalRotationAction Q.rho Q.omega₀ Q.axis| = Real.pi * Q.hbar ↔
      Q.rho * |⟪e3 Q.axis, VariationalEulerBridge.hydrodynamicAngularImpulse Q.omega₀⟫_ℝ| =
        Q.hbar / 2 := by
  unfold physicalRotationAction
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrho : 0 < Q.rho := Q.h_rho_pos
  have h2piρ : 0 < 2 * Real.pi * Q.rho := by positivity
  rw [abs_mul, abs_of_pos h2piρ]
  constructor <;> intro h
  · have hmul : 2 * Real.pi * (Q.rho *
        |⟪e3 Q.axis, VariationalEulerBridge.hydrodynamicAngularImpulse Q.omega₀⟫_ℝ|) =
        2 * Real.pi * (Q.hbar / 2) := by linarith
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
  · calc 2 * Real.pi * Q.rho *
        |⟪e3 Q.axis, VariationalEulerBridge.hydrodynamicAngularImpulse Q.omega₀⟫_ℝ|
        = 2 * Real.pi * (Q.rho *
          |⟪e3 Q.axis, VariationalEulerBridge.hydrodynamicAngularImpulse Q.omega₀⟫_ℝ|) := by ring
      _ = 2 * Real.pi * (Q.hbar / 2) := by rw [h]
      _ = Real.pi * Q.hbar := by ring

/-- Exact `2π`-periodicity of the classical `SO(3)` spatial rotation `rotAxis k (2π) = Id`. -/
theorem rotAxis_two_pi (k : Fin 3) (v : E) : rotAxis k (2 * Real.pi) v = v := by
  apply WithLp.ofLp_injective 2; funext i
  rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
    simp [rotAxis, rotAxisMap, Real.cos_two_pi, Real.sin_two_pi]

/-- **Classical `SO(3)` vorticity rotation cannot produce a spinorial `2π` sign flip:**
For any nonzero vorticity field `ω ≠ 0`, rotating by `2π` returns `+ω ≠ -ω`. -/
theorem classicalVorticityRotation_not_spinorial (k : Fin 3) {omega : E → E} (hω : omega ≠ 0) :
    (fun y => rotAxis k (2 * Real.pi) (omega (rotAxis k (-(2 * Real.pi)) y))) = omega ∧
      (fun y => rotAxis k (2 * Real.pi) (omega (rotAxis k (-(2 * Real.pi)) y))) ≠ -omega := by
  have hneg : ∀ y : E, rotAxis k (-(2 * Real.pi)) y = y := fun y => by
    have h := congrArg (rotAxis k (2 * Real.pi)).symm (rotAxis_two_pi k y)
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h.symm
  have hid : (fun y => rotAxis k (2 * Real.pi) (omega (rotAxis k (-(2 * Real.pi)) y))) = omega :=
    funext fun y => by rw [hneg y, rotAxis_two_pi k]
  refine ⟨hid, ?_⟩
  rw [hid]
  intro hflip
  apply hω
  funext y
  have hy := congrFun hflip y
  have h2 : (2 : ℝ) • omega y = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hy
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Separate Proof Obligation A — Spinorial `2π`-antiperiodic / `4π`-periodic lift:**
Formalizes the exact algebraic transformation law required beyond classical `SO(3)` vorticity
rotations (`U(2π) = -Id`, `U(4π) = +Id`). Remains `UNRESOLVED` for physical SST states. -/
structure SpinorialLiftObligation (H : Type*) [AddCommGroup H] [Module ℝ H] where
  rotRep : ℝ → (H →ₗ[ℝ] H)
  rep_zero : rotRep 0 = LinearMap.id
  rep_add : ∀ θ₁ θ₂ : ℝ, rotRep (θ₁ + θ₂) = (rotRep θ₁).comp (rotRep θ₂)
  rep_two_pi_neg : rotRep (2 * Real.pi) = -LinearMap.id

theorem SpinorialLiftObligation.rep_four_pi_id {H : Type*} [AddCommGroup H] [Module ℝ H]
    (S : SpinorialLiftObligation H) : S.rotRep (4 * Real.pi) = LinearMap.id := by
  rw [show (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi by ring, S.rep_add, S.rep_two_pi_neg]
  ext ψ; simp

theorem SpinorialLiftObligation.not_two_pi_periodic {H : Type*} [AddCommGroup H] [Module ℝ H]
    (S : SpinorialLiftObligation H) {ψ : H} (hψ : ψ ≠ 0) :
    S.rotRep (2 * Real.pi) ψ ≠ ψ := by
  rw [S.rep_two_pi_neg, LinearMap.neg_apply, LinearMap.id_apply]
  intro heq
  apply hψ
  have h2 : (2 : ℝ) • ψ = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr heq
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Separate Proof Obligation B — Multi-object fermionic exchange statistics:**
Formalizes an involutive two-body exchange operator `P₁₂` with antisymmetric fermionic sector.
Remains `UNRESOLVED` for physical SST states. -/
structure ExchangeStatisticsObligation (H₂ : Type*) [AddCommGroup H₂] [Module ℝ H₂] where
  exchange : H₂ →ₗ[ℝ] H₂
  exchange_involutive : exchange.comp exchange = LinearMap.id
  fermionic_antisymm : ∀ Ψ : H₂, exchange Ψ = -Ψ

theorem ExchangeStatisticsObligation.fermionic_exchange_implies_pauli_exclusion
    {H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂]
    (E₂ : ExchangeStatisticsObligation H₂) {Ψ : H₂} (hsym : E₂.exchange Ψ = Ψ) :
    Ψ = 0 := by
  have h := hsym.symm.trans (E₂.fermionic_antisymm Ψ)
  have h2 : (2 : ℝ) • Ψ = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### 4. Story 05 Part 3 (`anomalous-coefficient`): General `(p, q)` Expansion, Universal `T(p, 2)` Exclusion & Joint Physical Gate -/

/-- General scalar geometric twist anomaly `(|Tw(p, q, b)| - q) / 2` (equals `torus32GeometricAnomaly`
at `(p, q) = (3, 2)`), defined solely from pre-pinned geometric parameters `(p, q, b)` with zero `α` input. -/
def torusGeometricAnomaly (p : ℝ) (q : ℕ) (b : ℝ) : ℝ :=
  (|torusNativeTwistIntegral p q b| - (q : ℝ)) / 2

/-- Pre-pinned leading quadratic coefficient `c₂(p, q) = q (1 - (q/p)²) / 4` of `torusGeometricAnomaly`. -/
def torusAnomalyQuadCoeff (p : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) * (1 - ((q : ℝ) / p) ^ 2) / 4

/-- Pre-pinned quartic coefficient `c₄(p, q) = 3 q (1 - 4(q/p)² + (q/p)⁴) / 16` of `torusGeometricAnomaly`. -/
def torusAnomalyQuartCoeff (p : ℝ) (q : ℕ) : ℝ :=
  3 * (q : ℝ) * (1 - 4 * ((q : ℝ) / p) ^ 2 + ((q : ℝ) / p) ^ 4) / 16

/-- Scale-free second-order geometric invariant `C₂_geom(p, q) = c₄(p, q) / (4 c₂(p, q)²)`,
independent of `b` and `α` whenever `c₂(p, q) ≠ 0`. -/
def torusAnomalyScaleFreeC2 (p : ℝ) (q : ℕ) : ℝ :=
  torusAnomalyQuartCoeff p q / (4 * torusAnomalyQuadCoeff p q ^ 2)

private theorem scalarTwist_nonpos_general {p b : ℝ} (hp : 0 < p) (hb : |b| < 1)
    {q : ℕ} (hq : q ≠ 0) : torusNativeTwistIntegral p q b ≤ 0 := by
  rw [torusNativeTwistIntegral_eq_angularMean hp hb hq]
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg q)) (by positivity)
  · apply intervalIntegral.integral_nonneg (by positivity)
    intro t _
    unfold torusTwistIntegrand
    positivity

/-- **Story 05 Part 3a — General `(p, q)` fourth-order expansion directly from T055 (zero `α` input):** -/
theorem torusGeometricAnomaly_general_fourthOrder_remainder {p β b : ℝ} (hp : 0 < p)
    (hβ : β < 1) (hb : |b| ≤ β) {q : ℕ} (hq : q ≠ 0) :
    |torusGeometricAnomaly p q b -
      (torusAnomalyQuadCoeff p q * b ^ 2 + torusAnomalyQuartCoeff p q * b ^ 4)| ≤
      ((q : ℝ) / 2) * torusTwistRemainderConstant ((q : ℝ) / p) β * |b| ^ 6 := by
  have h := torusNativeTwistIntegral_fourthOrder_remainder hp hβ hb hq
  have hTw := scalarTwist_nonpos_general hp (hb.trans_lt hβ) hq
  unfold torusGeometricAnomaly torusAnomalyQuadCoeff torusAnomalyQuartCoeff
  rw [abs_of_nonpos hTw]
  have hEq : (-torusNativeTwistIntegral p q b - (q : ℝ)) / 2 -
      ((q : ℝ) * (1 - ((q : ℝ) / p) ^ 2) / 4 * b ^ 2 +
        3 * (q : ℝ) * (1 - 4 * ((q : ℝ) / p) ^ 2 + ((q : ℝ) / p) ^ 4) / 16 * b ^ 4) =
      -(torusNativeTwistIntegral p q b + (q : ℝ) * torusTwistAverageFour ((q : ℝ) / p) b) / 2 := by
    unfold torusTwistAverageFour; ring
  rw [hEq, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linarith

theorem torusGeometricAnomaly_32_eq (b : ℝ) :
    torusGeometricAnomaly 3 2 b = torus32GeometricAnomaly b := rfl

theorem torusAnomalyCoeffs_32_and_23 :
    torusAnomalyQuadCoeff 3 2 = 5 / 18 ∧
    torusAnomalyQuartCoeff 3 2 = -(47 / 216) ∧
    torusAnomalyScaleFreeC2 3 2 = -(141 / 200) ∧
    torusAnomalyQuadCoeff 2 3 = -(15 / 16) ∧
    torusAnomalyQuartCoeff 2 3 = -(423 / 256) := by
  unfold torusAnomalyScaleFreeC2 torusAnomalyQuadCoeff torusAnomalyQuartCoeff
  norm_num

/-- **Same-state sign obstruction on the native P1/P4/P5 `T(2, 3)` topology:**
For every `0 < |b| ≤ 1/20`, the native `T(2, 3)` scalar twist anomaly is strictly negative
(opposite sign to the positive Schwinger term `+x/2`), ruling out a naive same-state scalar
identification on `T(2, 3)`. -/
theorem torus23_geometricAnomaly_neg_of_small {b : ℝ} (hb0 : b ≠ 0) (hb : |b| ≤ 1 / 20) :
    torusGeometricAnomaly 2 3 b < 0 := by
  have h := torusGeometricAnomaly_general_fourthOrder_remainder (p := 2) (q := 3) (β := 1 / 20)
    (by norm_num) (by norm_num) hb (by decide)
  have hrem_const : (3 / 2 : ℝ) * torusTwistRemainderConstant ((3 : ℝ) / 2) (1 / 20) < 100000 := by
    unfold torusTwistRemainderConstant
    norm_num
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
  have habs_b2 : |b| ^ 2 = b ^ 2 := sq_abs b
  have hb2_le : b ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    rw [← habs_b2]; exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hb4_le : |b| ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg b) hb 4
  have hb6 : |b| ^ 6 = b ^ 2 * |b| ^ 4 := by
    rw [← habs_b2]; ring
  have hrem_le : ((3 : ℝ) / 2) * torusTwistRemainderConstant ((3 : ℝ) / 2) (1 / 20) * |b| ^ 6 ≤
      (100000 * (1 / 20 : ℝ) ^ 4) * b ^ 2 := by
    rw [hb6]
    have hnonneg : 0 ≤ torusTwistRemainderConstant ((3 : ℝ) / 2) (1 / 20) :=
      torusTwistRemainderConstant_nonneg (by norm_num) (by norm_num)
    calc ((3 : ℝ) / 2) * torusTwistRemainderConstant ((3 : ℝ) / 2) (1 / 20) * (b ^ 2 * |b| ^ 4)
        = (((3 : ℝ) / 2) * torusTwistRemainderConstant ((3 : ℝ) / 2) (1 / 20) * |b| ^ 4) * b ^ 2 := by ring
      _ ≤ (100000 * (1 / 20 : ℝ) ^ 4) * b ^ 2 := by gcongr
  have hup := (abs_sub_le_iff.mp h).1
  have hcoeff := torusAnomalyCoeffs_32_and_23
  rw [hcoeff.2.2.2.1, hcoeff.2.2.2.2] at hup
  have h4nonneg : 0 ≤ b ^ 4 := by positivity
  have hbound : torusGeometricAnomaly 2 3 b ≤ (-(15 / 16 : ℝ) + 100000 * (1 / 20 : ℝ) ^ 4) * b ^ 2 := by
    norm_num at hup hrem_le ⊢
    nlinarith
  have hcoef_neg : (-(15 / 16 : ℝ) + 100000 * (1 / 20 : ℝ) ^ 4) < 0 := by norm_num
  nlinarith

/-- Registered outward-rounded QED second-order coefficient window from Aoyama, Kinoshita & Nio. -/
def qedSecondOrderWindow : Set ℝ :=
  Set.Icc (-(328479 / 1000000) : ℝ) (-(328478 / 1000000))

/-- **Story 05 Part 3b — Universal exclusion of pure quadratic `T(p, 2)` models from the QED window:**
For **every** natural number `p : ℕ`, it is impossible for `T(p, 2)` to have both positive leading
coefficient `c₂(p, 2) > 0` and scale-free second-order invariant `C₂_geom(p, 2)` inside
`qedSecondOrderWindow`:
- `p ≤ 2` ⇒ `c₂(p, 2) ≤ 0` (wrong leading sign or degenerate);
- `p = 3` ⇒ `C₂_geom(3, 2) = -141/200 < -0.328479`;
- `p ≥ 4` ⇒ `k = 2/p ≤ 1/2` ⇒ `1 - 4 k² + k⁴ ≥ k⁴ > 0` ⇒ `C₂_geom(p, 2) > 0 > -0.328478`. -/
theorem torus_q2_no_pure_quadratic_qed_match (p : ℕ) (hp : 0 < p) :
    ¬ (0 < torusAnomalyQuadCoeff (p : ℝ) 2 ∧
        torusAnomalyScaleFreeC2 (p : ℝ) 2 ∈ qedSecondOrderWindow) := by
  rintro ⟨hpos, hmem⟩
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  by_cases hp3 : p ≤ 2
  · have hp_le : (p : ℝ) ≤ 2 := by exact_mod_cast hp3
    have hk : (1 : ℝ) ≤ 2 / (p : ℝ) := (one_le_div hp_r).mpr hp_le
    have hk2 : (1 : ℝ) ≤ (2 / (p : ℝ)) ^ 2 := by nlinarith
    unfold torusAnomalyQuadCoeff at hpos
    simp only [Nat.cast_ofNat] at hpos
    nlinarith
  · by_cases hpeq3 : p = 3
    · subst hpeq3
      have h32 : torusAnomalyScaleFreeC2 ((3 : ℕ) : ℝ) 2 = -(141 / 200) := by
        simpa using torusAnomalyCoeffs_32_and_23.2.2.1
      rw [h32] at hmem
      norm_num [qedSecondOrderWindow, Set.mem_Icc] at hmem
    · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have : 4 ≤ p := by omega
        exact_mod_cast this
      set k : ℝ := (2 : ℝ) / (p : ℝ)
      have hk_pos : 0 < k := by positivity
      have hk_le : k ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_r (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hpoly_pos : 0 < 1 - 4 * k ^ 2 + k ^ 4 := by
        have hk2 : 4 * k ^ 2 ≤ 1 := by nlinarith
        have hk4 : 0 < k ^ 4 := by positivity
        linarith
      have hc4_pos : 0 < torusAnomalyQuartCoeff (p : ℝ) 2 := by
        unfold torusAnomalyQuartCoeff
        change 0 < 3 * (2 : ℝ) * (1 - 4 * k ^ 2 + k ^ 4) / 16
        positivity
      have hC2_pos : 0 < torusAnomalyScaleFreeC2 (p : ℝ) 2 := by
        unfold torusAnomalyScaleFreeC2
        exact div_pos hc4_pos (by positivity)
      simp only [qedSecondOrderWindow, Set.mem_Icc] at hmem
      linarith

/-- **Pre-declared `T(3, 2)` expansion theorem (no hidden `9/5` assumption):**
For any pre-declared quadratic relation `b² = a₁ x + a₂ x²` on `T(3, 2)`:
1. Matching the leading Schwinger term `x / 2` uniquely forces `a₁ = 9 / 5`;
2. Under `a₁ = 9 / 5`, landing the `x²` coefficient in `qedSecondOrderWindow` is equivalent to
   `a₂ ∈ [13554756 / 10000000, 13554792 / 10000000]`. -/
theorem torus32_general_expansion_leading_and_window (a₁ a₂ : ℝ) :
    (torusAnomalyQuadCoeff 3 2 * a₁ = 1 / 2 ↔ a₁ = 9 / 5) ∧
      (a₁ = 9 / 5 →
        ((torusAnomalyQuadCoeff 3 2 * a₂ + torusAnomalyQuartCoeff 3 2 * a₁ ^ 2) ∈
          qedSecondOrderWindow ↔
            a₂ ∈ Set.Icc (13554756 / 10000000 : ℝ) (13554792 / 10000000))) := by
  have h := torusAnomalyCoeffs_32_and_23
  refine ⟨?_, ?_⟩
  · rw [h.1]; constructor <;> intro heq <;> linarith
  · rintro rfl
    rw [h.1, h.2.1]
    have hsim : (5 / 18 : ℝ) * a₂ + -(47 / 216) * (9 / 5) ^ 2 = 5 / 18 * a₂ - 141 / 200 := by ring
    rw [hsim]
    exact t059_geometry_correction_window_iff a₂

/-- Frozen Fan et al. (2023) experimental `a_e = g/2 - 1` central value (`0.00115965218059`). -/
def fan2023AeCentral : ℝ := 115965218059 / 100000000000000

/-- Frozen Fan et al. (2023) experimental `1σ` uncertainty (`1.3 × 10⁻¹³`). -/
def fan2023AeSigma : ℝ := 13 / 100000000000000

/-- Pre-registered `3σ` experimental acceptance interval `a_e ± 3 σ`. -/
def fan2023AcceptanceInterval : Set ℝ :=
  Set.Icc (fan2023AeCentral - 3 * fan2023AeSigma) (fan2023AeCentral + 3 * fan2023AeSigma)

/-- Pre-declared conservative uncertainty budget for a physical model comparison on one state. -/
structure UncertaintyBudget where
  stateConstruction : ℝ
  numericalTruncation : ℝ
  normalization : ℝ
  provenanceAudit : ℝ
  additional : ℝ
  h_state : 0 ≤ stateConstruction
  h_trunc : 0 ≤ numericalTruncation
  h_norm : 0 ≤ normalization
  h_prov : 0 ≤ provenanceAudit
  h_add : 0 ≤ additional

def UncertaintyBudget.total (U : UncertaintyBudget) : ℝ :=
  U.stateConstruction + U.numericalTruncation + U.normalization + U.provenanceAudit + U.additional

theorem UncertaintyBudget.total_nonneg (U : UncertaintyBudget) : 0 ≤ U.total := by
  unfold UncertaintyBudget.total
  linarith [U.h_state, U.h_trunc, U.h_norm, U.h_prov, U.h_add]

def modelInterval (prediction : ℝ) (U : UncertaintyBudget) : Set ℝ :=
  Set.Icc (prediction - U.total) (prediction + U.total)

/-- Pre-registered interval comparison verdict (P6 protocol §6.3). -/
inductive ComparisonVerdict
  | accepted
  | rejected
  | inconclusive
  deriving DecidableEq, Repr

/-- Evaluate the interval verdict of a conservative model interval `[mLo, mHi]` against an
acceptance interval `[eLo, eHi]`:
- `accepted` iff `[mLo, mHi] ⊆ [eLo, eHi]`,
- `rejected` iff `[mLo, mHi]` and `[eLo, eHi]` are disjoint,
- `inconclusive` iff they overlap without containment. -/
def evaluateIntervalVerdict (mLo mHi eLo eHi : ℝ) : ComparisonVerdict :=
  if eLo ≤ mLo ∧ mHi ≤ eHi then .accepted
  else if mHi < eLo ∨ eHi < mLo then .rejected
  else .inconclusive

theorem evaluateIntervalVerdict_spec {mLo mHi eLo eHi : ℝ}
    (hm : mLo ≤ mHi) (he : eLo ≤ eHi) :
    (evaluateIntervalVerdict mLo mHi eLo eHi = .accepted ↔ Set.Icc mLo mHi ⊆ Set.Icc eLo eHi) ∧
    (evaluateIntervalVerdict mLo mHi eLo eHi = .rejected ↔ Disjoint (Set.Icc mLo mHi) (Set.Icc eLo eHi)) := by
  constructor
  · unfold evaluateIntervalVerdict
    split_ifs with h1 h2
    · simp only [true_iff]
      intro x hx; exact ⟨h1.1.trans hx.1, hx.2.trans h1.2⟩
    · simp only [false_iff]
      intro hsub
      exact h1 ⟨(hsub ⟨le_rfl, hm⟩).1, (hsub ⟨hm, le_rfl⟩).2⟩
    · simp only [false_iff]
      intro hsub
      exact h1 ⟨(hsub ⟨le_rfl, hm⟩).1, (hsub ⟨hm, le_rfl⟩).2⟩
  · unfold evaluateIntervalVerdict
    split_ifs with h1 h2
    · simp only [false_iff]
      rw [Set.not_disjoint_iff]
      exact ⟨mLo, ⟨le_rfl, hm⟩, ⟨h1.1, hm.trans h1.2⟩⟩
    · simp only [true_iff]
      rw [Set.disjoint_left]
      intro x hxm hxe
      rcases h2 with hlt | hgt <;> linarith [hxm.1, hxm.2, hxe.1, hxe.2]
    · simp only [false_iff]
      have h2' : eLo ≤ mHi ∧ mLo ≤ eHi := by
        obtain ⟨hn1, hn2⟩ := not_or.mp h2
        exact ⟨not_lt.mp hn1, not_lt.mp hn2⟩
      rw [Set.not_disjoint_iff]
      exact ⟨max mLo eLo, ⟨le_max_left _ _, max_le hm h2'.1⟩, ⟨le_max_right _ _, max_le h2'.2 he⟩⟩

/-- **Concrete pre-pinned `T(3, 2)` Taylor interval diagnostics against Fan et al. (2023):**
1. At `b = 1/10`, the conservative T055 6th-order remainder yields a certified lower bound
   `> 0.0024 > a_e + 3σ`, producing `ComparisonVerdict.rejected`;
2. At the frozen Story 03 radius `b = 77/500`, the conservative T055 6th-order remainder
   (`> 0.012`) exceeds the quartic polynomial (`≈ 0.00647`), producing `ComparisonVerdict.inconclusive`
   under the conservative Taylor error budget. -/
theorem torus32_taylor_diagnostics_against_fan2023 :
    let poly (b : ℝ) := torusAnomalyQuadCoeff 3 2 * b ^ 2 + torusAnomalyQuartCoeff 3 2 * b ^ 4
    let rem (b : ℝ) := torusTwistRemainderConstant ((2 : ℝ) / 3) b * |b| ^ 6
    let eLo := fan2023AeCentral - 3 * fan2023AeSigma
    let eHi := fan2023AeCentral + 3 * fan2023AeSigma
    (evaluateIntervalVerdict (poly (1 / 10) - rem (1 / 10)) (poly (1 / 10) + rem (1 / 10)) eLo eHi =
      .rejected) ∧
    (evaluateIntervalVerdict (poly (77 / 500) - rem (77 / 500)) (poly (77 / 500) + rem (77 / 500)) eLo eHi =
      .inconclusive) := by
  dsimp only
  have h1_gt : fan2023AeCentral + 3 * fan2023AeSigma <
      (torusAnomalyQuadCoeff 3 2 * (1 / 10 : ℝ) ^ 2 + torusAnomalyQuartCoeff 3 2 * (1 / 10 : ℝ) ^ 4) -
        torusTwistRemainderConstant ((2 : ℝ) / 3) (1 / 10) * |(1 / 10 : ℝ)| ^ 6 := by
    unfold fan2023AeCentral fan2023AeSigma torusAnomalyQuadCoeff torusAnomalyQuartCoeff
      torusTwistRemainderConstant
    norm_num
  have h1_lo_le_hi :
      (torusAnomalyQuadCoeff 3 2 * (1 / 10 : ℝ) ^ 2 + torusAnomalyQuartCoeff 3 2 * (1 / 10 : ℝ) ^ 4) -
        torusTwistRemainderConstant ((2 : ℝ) / 3) (1 / 10) * |(1 / 10 : ℝ)| ^ 6 ≤
      (torusAnomalyQuadCoeff 3 2 * (1 / 10 : ℝ) ^ 2 + torusAnomalyQuartCoeff 3 2 * (1 / 10 : ℝ) ^ 4) +
        torusTwistRemainderConstant ((2 : ℝ) / 3) (1 / 10) * |(1 / 10 : ℝ)| ^ 6 := by
    have hr : 0 ≤ torusTwistRemainderConstant ((2 : ℝ) / 3) (1 / 10) :=
      torusTwistRemainderConstant_nonneg (by norm_num) (by norm_num)
    have : 0 ≤ torusTwistRemainderConstant ((2 : ℝ) / 3) (1 / 10) * |(1 / 10 : ℝ)| ^ 6 := by positivity
    linarith
  have h2_lo :
      (torusAnomalyQuadCoeff 3 2 * (77 / 500 : ℝ) ^ 2 + torusAnomalyQuartCoeff 3 2 * (77 / 500 : ℝ) ^ 4) -
        torusTwistRemainderConstant ((2 : ℝ) / 3) (77 / 500) * |(77 / 500 : ℝ)| ^ 6 <
      fan2023AeCentral - 3 * fan2023AeSigma := by
    unfold fan2023AeCentral fan2023AeSigma torusAnomalyQuadCoeff torusAnomalyQuartCoeff
      torusTwistRemainderConstant
    norm_num
  have h2_hi :
      fan2023AeCentral + 3 * fan2023AeSigma <
      (torusAnomalyQuadCoeff 3 2 * (77 / 500 : ℝ) ^ 2 + torusAnomalyQuartCoeff 3 2 * (77 / 500 : ℝ) ^ 4) +
        torusTwistRemainderConstant ((2 : ℝ) / 3) (77 / 500) * |(77 / 500 : ℝ)| ^ 6 := by
    unfold fan2023AeCentral fan2023AeSigma torusAnomalyQuadCoeff torusAnomalyQuartCoeff
      torusTwistRemainderConstant
    norm_num
  have he : fan2023AeCentral - 3 * fan2023AeSigma < fan2023AeCentral + 3 * fan2023AeSigma := by
    unfold fan2023AeSigma; linarith
  constructor
  · unfold evaluateIntervalVerdict
    split_ifs with h1 h2
    · exfalso; linarith [h1.2]
    · rfl
    · exfalso; exact h2 (Or.inr h1_gt)
  · unfold evaluateIntervalVerdict
    split_ifs with h1 h2
    · exfalso; linarith [h1.1]
    · exfalso; rcases h2 with hlt | hgt <;> linarith
    · rfl

/-- **Joint Same-State Physical Closure Contract (P6 protocol §6.4, currently `NOT_RUN`):**
Bundles all independent prerequisites required before any joint physical electron-closure verdict
may be executed on one common state `ω₀` and one origin. -/
structure JointSameStateClosureContract (H H₂ : Type*)
    [AddCommGroup H] [Module ℝ H] [AddCommGroup H₂] [Module ℝ H₂] where
  emSystem : SameStateEmSystem
  massInputs : IndependentMassInputs
  massProvenance : MassProvenanceStatus
  h_mass_indep : massProvenance = .independentProvenanceVerified
  alphaContracts : IndependentFineStructureContracts
  h_alpha_promoted : alphaContracts.geometric.promoted = true ∧
    alphaContracts.relativeRT.promoted = true ∧
    alphaContracts.b001.promoted = true
  actionQuant : IndependentActionQuantization
  h_same_carrier : actionQuant.omega₀ = emSystem.omega₀ ∧ actionQuant.rho = emSystem.rho
  spinorLift : SpinorialLiftObligation H
  exchangeLaw : ExchangeStatisticsObligation H₂
  predictedAe : ℝ
  budget : UncertaintyBudget
  h_t058_holds :
    magneticCurrentMoment volume emSystem.totalCurrent =
      ((2 + 2 * predictedAe) * emSystem.Q / (2 * emSystem.M_phys)) •
        momentumAngularMoment volume emSystem.momentumDensity
  h_ae_accepted :
    evaluateIntervalVerdict (predictedAe - budget.total) (predictedAe + budget.total)
      (fan2023AeCentral - 3 * fan2023AeSigma) (fan2023AeCentral + 3 * fan2023AeSigma) = .accepted

/-- **Explicit gate certifying why joint physical electron closure remains `NOT_RUN` / `UNRESOLVED`:**
Links the four current upstream blockers in the certified repository:
1. T033 independent mass provenance is `unresolved` (distinct from `independentProvenanceVerified`),
2. T045 Route-B fine-structure contracts are unpromoted by default (`no_automatic_merge`),
3. T059's leading identification `b² = (9/5)(α/π)` is `targetDependent`,
4. Classical hydrodynamic impulses do not imply quantum spin-½ (`story04_preserves_spinHalf_boundary`). -/
theorem jointClosure_blocked_by_current_unresolved_gates (c : ℝ) :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    ((unpromotedGeometric c).promoted = false ∧
      (unpromotedRelativeRT 0 1).promoted = false ∧
      (unpromotedB001 0).promoted = false ∧
      (unpromotedTwist 0).promoted = false) ∧
    t059ClosureStatus = .targetDependent ∧
    ¬ ClassicalImpulseImpliesQuantumSpinHalf :=
  ⟨independent_provenance_not_verified_while_unresolved,
    no_automatic_merge c,
    rfl,
    story04_preserves_spinHalf_boundary⟩

end

end SST.Verification.SameStateEmSpinAnomaly
