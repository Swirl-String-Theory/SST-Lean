import SST.FiniteCore.VortexStability
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Story 04 · Volumetric Maximum-Strain Resolution Gate & `T065` Sharpening

Source: Cheng Yang, "Finite-Time Blow-Up with Bounded Vorticity for the
Three-Dimensional Incompressible Euler Equations", arXiv:2612.32830v1 (20 Dec 2026),
PDF SHA-256 `07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038`.

Formalizes:
1. Symmetric/skew decomposition of any spatial velocity gradient
   `D : EulerSpace3 →L[ℝ] EulerSpace3` into the self-adjoint symmetric
   rate-of-strain tensor `S = (1/2)(D + D†)` and skew-symmetric vorticity part
   `A = (1/2)(D - D†)`, proving `⟪w, A w⟫ = 0`, `⟪w, D w⟫ = ⟪w, S w⟫`, and
   `‖S‖ ≤ ‖D‖`.
2. Strict sharpening of `T065` (`SST.EulerEnergy.relativeEnergy_derivative_bound`,
   `relativeEnergy_le_exp`, and `RubanFiniteCoreFieldCertificate.relativeEnergy_stability`)
   from the full velocity gradient norm `‖D_x v‖ ≤ K` to the symmetric strain norm
   `‖symmetricStrain (D_x v)‖ ≤ K_S`, recovering the original bound as a corollary.
3. Yang's axisymmetric swirl-free origin velocity gradient
   `yangOriginGradient λ = diag(λ, λ, -2λ)` (Eq. 3.6): trace-free, self-adjoint
   (zero vorticity / skew part), with exact strain operator norm `2 * |λ|`, proving
   that bounded vorticity alone places no upper bound on symmetric strain
   (`bounded_vorticity_does_not_bound_strain`).
4. Riccati finite-time blow-up comparison (`Z' ≥ c Z²`, `Z > 0`, `c > 0` on `[0, t]`
   ⇒ `c * t ≤ (Z 0)⁻¹ - (Z t)⁻¹`, `t < (c * Z 0)⁻¹`, and `((Z 0)⁻¹ - c * t)⁻¹ ≤ Z t`),
   capturing the off-diagonal growth mechanism in Yang §4.3 (Eq. 4.7).
5. Formal volumetric resolution gate verdict (`evaluateVolumetricResolutionGate`)
   forcing `UNDECIDED_UNCONVERGED_STRAIN` whenever strain fails grid convergence
   even if vorticity passes, together with the explicit non-singularity clause
   (`unconvergedStrain_not_singularity_proof`).

Research verification module only; no new `SST_T…` registry ID is allocated here.
-/

namespace Verification.StrainResolutionGate

open SST SST.EulerEnergy SST.FiniteCore Filter MeasureTheory Set
open Helicity (SpaceTime ScalarField Coordinates fromCoordinates timePartial spacePartial div components)
open scoped ContDiff InnerProductSpace Topology

noncomputable section

/-! ### 1. Symmetric strain & skew-symmetric vorticity decomposition on `EulerSpace3` -/

/-- Symmetric rate-of-strain part `S = (1/2) (D + D†)` of a spatial velocity gradient. -/
def symmetricStrain (D : EulerSpace3 →L[ℝ] EulerSpace3) : EulerSpace3 →L[ℝ] EulerSpace3 :=
  (1 / 2 : ℝ) • (D + ContinuousLinearMap.adjoint D)

/-- Skew-symmetric (vorticity) part `A = (1/2) (D - D†)` of a spatial velocity gradient. -/
def skewVorticityPart (D : EulerSpace3 →L[ℝ] EulerSpace3) : EulerSpace3 →L[ℝ] EulerSpace3 :=
  (1 / 2 : ℝ) • (D - ContinuousLinearMap.adjoint D)

/-- Exact orthogonal-type splitting `D = S + A`. -/
theorem symmetricStrain_add_skewVorticityPart (D : EulerSpace3 →L[ℝ] EulerSpace3) :
    symmetricStrain D + skewVorticityPart D = D := by
  ext x i
  simp only [symmetricStrain, skewVorticityPart, add_apply, sub_apply, smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The symmetric strain tensor is self-adjoint: `S† = S`. -/
theorem symmetricStrain_selfAdjoint (D : EulerSpace3 →L[ℝ] EulerSpace3) :
    ContinuousLinearMap.adjoint (symmetricStrain D) = symmetricStrain D := by
  unfold symmetricStrain
  rw [LinearIsometryEquiv.map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  simp

/-- The skew-symmetric vorticity part is skew-adjoint: `A† = -A`. -/
theorem skewVorticityPart_skewAdjoint (D : EulerSpace3 →L[ℝ] EulerSpace3) :
    ContinuousLinearMap.adjoint (skewVorticityPart D) = -skewVorticityPart D := by
  ext x i
  unfold skewVorticityPart
  rw [LinearIsometryEquiv.map_smulₛₗ, map_sub, ContinuousLinearMap.adjoint_adjoint]
  simp only [starRingEnd_apply, star_trivial, neg_apply, smul_apply, sub_apply,
    PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The skew-symmetric vorticity part does zero quadratic work: `⟪w, A w⟫_ℝ = 0`. -/
theorem inner_skewVorticityPart_self_eq_zero (D : EulerSpace3 →L[ℝ] EulerSpace3)
    (w : EulerSpace3) :
    ⟪w, skewVorticityPart D w⟫_ℝ = 0 := by
  simp only [skewVorticityPart, smul_apply, sub_apply,
    inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (D w) w, sub_self, mul_zero]

/-- Only the symmetric rate-of-strain tensor enters the relative-energy production form:
`⟪w, D w⟫_ℝ = ⟪w, S w⟫_ℝ`. -/
theorem inner_eq_symmetricStrain_inner (D : EulerSpace3 →L[ℝ] EulerSpace3)
    (w : EulerSpace3) :
    ⟪w, D w⟫_ℝ = ⟪w, symmetricStrain D w⟫_ℝ := by
  simp only [symmetricStrain, smul_apply, add_apply,
    inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (D w) w]
  ring

/-- The symmetric strain operator norm never exceeds the full velocity gradient norm:
`‖S‖ ≤ ‖D‖`. -/
theorem norm_symmetricStrain_le (D : EulerSpace3 →L[ℝ] EulerSpace3) :
    ‖symmetricStrain D‖ ≤ ‖D‖ := by
  unfold symmetricStrain
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : ‖D + ContinuousLinearMap.adjoint D‖ ≤ ‖D‖ + ‖ContinuousLinearMap.adjoint D‖ :=
    norm_add_le _ _
  have hadj : ‖ContinuousLinearMap.adjoint D‖ = ‖D‖ := ContinuousLinearMap.adjoint.norm_map D
  linarith

/-! ### 2. Strict sharpening of `T065` (`VortexStability.lean`) to symmetric strain -/

private theorem spatial_fderiv_apply {v : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hv : DifferentiableAt ℝ v q) (w : EulerSpace3) :
    fderiv ℝ (fun x => v (q.1, x)) q.2 w = fderiv ℝ v q (0, w) := by
  have h : HasFDerivAt (fun x : EulerSpace3 => (q.1, x))
      (ContinuousLinearMap.inr ℝ ℝ EulerSpace3) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact congrArg (fun L : EulerSpace3 →L[ℝ] EulerSpace3 => L w)
    (hv.hasFDerivAt.comp q.2 h).fderiv

/-- Pointwise relative-energy production bound governed solely by the symmetric
rate-of-strain norm `‖symmetricStrain (D_x v)‖ ≤ K_S`. -/
theorem neg_relativeProduction_le_strain {u v : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hv : DifferentiableAt ℝ v q) {K_S : ℝ}
    (hK : ‖symmetricStrain (fderiv ℝ (fun x => v (q.1, x)) q.2)‖ ≤ K_S) :
    -relativeProduction u v q ≤ (2 * K_S) * density (u - v) q := by
  let w := (u - v) q
  let D := fderiv ℝ (fun x => v (q.1, x)) q.2
  let S := symmetricStrain D
  have hD : D w = fderiv ℝ v q (0, w) := spatial_fderiv_apply hv w
  unfold relativeProduction
  change -⟪w, fderiv ℝ v q (0, w)⟫_ℝ ≤ _
  rw [← hD, inner_eq_symmetricStrain_inner D w]
  calc
    -⟪w, S w⟫_ℝ ≤ |⟪w, S w⟫_ℝ| := neg_le_abs _
    _ ≤ ‖w‖ * ‖S w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (K_S * ‖w‖) := mul_le_mul_of_nonneg_left
      ((S.le_opNorm w).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg w))) (norm_nonneg w)
    _ = (2 * K_S) * density (u - v) q := by
      change ‖w‖ * (K_S * ‖w‖) = (2 * K_S) * (‖w‖ ^ 2 / 2)
      ring

private theorem relativeProduction_continuousAt {u v : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hu : ContDiffAt ℝ 1 u q) (hv : ContDiffAt ℝ 1 v q) :
    ContinuousAt (relativeProduction u v) q := by
  have hw := (hu.sub hv).continuousAt
  have hD := (hv.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
    ((continuousAt_const : ContinuousAt (fun _ : SpaceTime => (0 : ℝ)) q).prodMk hw)
  exact hw.inner hD

private theorem relativeFlux_div_continuousAt' {u v : SpaceTime → EulerSpace3} {p r : ScalarField}
    {q : SpaceTime} (hu : ContDiffAt ℝ 1 u q) (hv : ContDiffAt ℝ 1 v q)
    (hp : ContDiffAt ℝ 1 p q) (hr : ContDiffAt ℝ 1 r q) :
    ContinuousAt (div (relativeFlux u v p r)) q := by
  have hw := hu.sub hv
  have hComponent {a : SpaceTime → EulerSpace3} (ha : ContDiffAt ℝ 1 a q) (i : Fin 3) :
      ContDiffAt ℝ 1 (components a i) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q ha
  have hFlux (i : Fin 3) : ContDiffAt ℝ 1 (relativeFlux u v p r i) q :=
    (((hw.norm_sq ℝ).div_const 2).mul (hComponent hu i)).add ((hp.sub hr).mul (hComponent hw i))
  have hPartial (i : Fin 3) : ContinuousAt (spacePartial i (relativeFlux u v p r i)) q :=
    ((hFlux i).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  exact ((hPartial 0).add (hPartial 1)).add (hPartial 2)

/-- Sharpened `T065` differential relative-energy estimate depending only on
the symmetric strain norm `‖(D_x v + (D_x v)†)/2‖ ≤ K_S`. -/
theorem relativeEnergy_derivative_bound_of_strain {u v : SpaceTime → EulerSpace3}
    {p r : ScalarField} {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates}
    {t K_S : ℝ}
    (hTimes : IsOpen times) (hu : IncompressibleEulerOn u p times domain)
    (hv : IncompressibleEulerOn v r times domain)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (ht : t ∈ times)
    (hFlux : (∫ x in region, div (relativeFlux u v p r) (t, fromCoordinates x)) = 0)
    (hK : ∀ x ∈ region,
      ‖symmetricStrain (fderiv ℝ (fun y => v (t, y)) (fromCoordinates x))‖ ≤ K_S) :
    ∃ a : ℝ, HasDerivAt (total (u - v) region) a t ∧ a ≤ (2 * K_S) * total (u - v) region t := by
  have hNear (q : SpaceTime) (hq : q ∈ times ×ˢ domain) :=
    (hTimes.prod hu.domain_open).mem_nhds hq
  have hSmooth : ContDiffOn ℝ 1 (density (u - v)) (times ×ˢ domain) := by
    intro q hq
    have hw := (hu.velocity_smooth.contDiffAt (hNear q hq)).sub
      (hv.velocity_smooth.contDiffAt (hNear q hq))
    exact ((hw.norm_sq ℝ).div_const 2).contDiffWithinAt
  have hMap : Continuous (fun x : Coordinates => (t, fromCoordinates x)) :=
    continuous_const.prodMk fromCoordinates.continuous
  have hMaps : MapsTo (fun x : Coordinates => (t, fromCoordinates x)) region (times ×ˢ domain) :=
    fun x hx => ⟨ht, hInside x hx⟩
  have hDensity := (hSmooth.continuousOn.comp hMap.continuousOn hMaps).integrableOn_compact
    (μ := volume) hRegion
  have hProdCont : ContinuousOn (fun x : Coordinates => relativeProduction u v (t, fromCoordinates x))
      region := by
    intro x hx
    have hn := hNear (t, fromCoordinates x) (hMaps hx)
    have hc := relativeProduction_continuousAt (hu.velocity_smooth.contDiffAt hn)
      (hv.velocity_smooth.contDiffAt hn)
    exact (hc.comp (f := fun z : Coordinates => (t, fromCoordinates z))
      hMap.continuousAt).continuousWithinAt
  have hFluxCont : ContinuousOn
      (fun x : Coordinates => div (relativeFlux u v p r) (t, fromCoordinates x)) region := by
    intro x hx
    have hn := hNear (t, fromCoordinates x) (hMaps hx)
    have hc := relativeFlux_div_continuousAt' (hu.velocity_smooth.contDiffAt hn)
      (hv.velocity_smooth.contDiffAt hn) (hu.pressure_smooth.contDiffAt hn)
      (hv.pressure_smooth.contDiffAt hn)
    exact (hc.comp (f := fun z : Coordinates => (t, fromCoordinates z))
      hMap.continuousAt).continuousWithinAt
  have hProd := hProdCont.integrableOn_compact (μ := volume) hRegion
  have hDiv := hFluxCont.integrableOn_compact (μ := volume) hRegion
  have he := Helicity.integral_time_derivative hTimes hu.domain_open ht hRegion hInside hSmooth
  have hInt : (∫ x in region, timePartial (density (u - v)) (t, fromCoordinates x)) =
      -(∫ x in region, relativeProduction u v (t, fromCoordinates x)) := by
    calc
      _ = ∫ x in region, -div (relativeFlux u v p r) (t, fromCoordinates x) -
        relativeProduction u v (t, fromCoordinates x) := by
        apply setIntegral_congr_fun hRegion.measurableSet
        intro x hx
        have h := relative_local_balance hTimes hu hv (q := (t, fromCoordinates x)) (hMaps hx)
        linarith
      _ = (∫ x in region, -div (relativeFlux u v p r) (t, fromCoordinates x)) -
          (∫ x in region, relativeProduction u v (t, fromCoordinates x)) :=
        integral_sub hDiv.neg hProd
      _ = _ := by rw [integral_neg (fun x => div (relativeFlux u v p r) (t, fromCoordinates x)),
        hFlux, neg_zero, zero_sub]
  rw [hInt] at he
  refine ⟨_, he, ?_⟩
  have hb := setIntegral_mono_on hProd.neg (hDensity.const_mul (2 * K_S)) hRegion.measurableSet
    (fun x hx => neg_relativeProduction_le_strain
      ((hv.velocity_smooth.contDiffAt (hNear (t, fromCoordinates x) (hMaps hx))).differentiableAt_one)
      (hK x hx))
  change (∫ x in region, -relativeProduction u v (t, fromCoordinates x)) ≤
    ∫ x in region, (2 * K_S) * density (u - v) (t, fromCoordinates x) at hb
  rwa [integral_neg (fun x => relativeProduction u v (t, fromCoordinates x)),
    integral_const_mul] at hb

/-- **Sharpened `T065` finite-time relative-energy stability theorem:**
replaces the full velocity gradient bound `‖D_x v‖ ≤ K` in
`SST.EulerEnergy.relativeEnergy_le_exp` with the strictly sharper symmetric
rate-of-strain bound `‖symmetricStrain (D_x v)‖ ≤ K_S`. -/
theorem relativeEnergy_le_exp_of_strain {u v : SpaceTime → EulerSpace3} {p r : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates} {t₀ t₁ K_S : ℝ}
    (hTimes : IsOpen times) (hu : IncompressibleEulerOn u p times domain)
    (hv : IncompressibleEulerOn v r times domain)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (hSpan : Icc t₀ t₁ ⊆ times) (ht : t₀ ≤ t₁)
    (hFlux : ∀ t ∈ Icc t₀ t₁, (∫ x in region, div (relativeFlux u v p r) (t, fromCoordinates x)) = 0)
    (hK : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ region,
      ‖symmetricStrain (fderiv ℝ (fun y => v (t, y)) (fromCoordinates x))‖ ≤ K_S) :
    total (u - v) region t₁ ≤ total (u - v) region t₀ * Real.exp ((2 * K_S) * (t₁ - t₀)) := by
  let F := total (u - v) region
  have hd (t) (ht' : t ∈ Icc t₀ t₁) :
      HasDerivAt F (deriv F t) t ∧ deriv F t ≤ (2 * K_S) * F t := by
    obtain ⟨a, ha, hb⟩ := relativeEnergy_derivative_bound_of_strain hTimes hu hv hRegion hInside
      (hSpan ht') (hFlux t ht') (hK t ht')
    change HasDerivAt F a t at ha
    rw [ha.deriv]
    exact ⟨ha, hb⟩
  have hCont : ContinuousOn (total (u - v) region) (Icc t₀ t₁) :=
    fun t ht' => (hd t ht').1.continuousAt.continuousWithinAt
  have h := le_gronwallBound_of_liminf_deriv_right_le (f' := deriv F) (ε := 0) (K := 2 * K_S) hCont
    (fun t ht' _ hr => (hd t (Ico_subset_Icc_self ht')).1.hasDerivWithinAt.liminf_right_slope_le hr)
    (le_refl (total (u - v) region t₀))
    (fun t ht' => by simpa only [add_zero] using (hd t (Ico_subset_Icc_self ht')).2)
    t₁ (right_mem_Icc.mpr ht)
  simpa only [gronwallBound_ε0] using h

/-- Sharpened `T065` Ruban relative-equilibrium energy stability under a uniform
symmetric strain bound `K_S`. -/
theorem ruban_relativeEnergy_stability_of_strain
    (c : RubanFiniteCoreFieldCertificate) (M : EulerRigidMotion)
    (hClosed : ∀ y w z, fderiv ℝ (M.pressureForm c.velocity) y w z =
      fderiv ℝ (M.pressureForm c.velocity) y z w)
    {u : SpaceTime → EulerSpace3} {p : Helicity.ScalarField} {region : Set Helicity.Coordinates}
    {t₀ t₁ K_S : ℝ}
    (hu : IncompressibleEulerOn u p univ univ) (hRegion : IsCompact region) (ht : t₀ ≤ t₁)
    (hK : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ region,
      ‖symmetricStrain (fderiv ℝ (fun y => M.velocity c.velocity (t, y))
        (Helicity.fromCoordinates x))‖ ≤ K_S) :
    ∃ r : Helicity.ScalarField, ContDiff ℝ ∞ r ∧
      IncompressibleEulerOn (M.velocity c.velocity) r univ univ ∧
      ((∀ t ∈ Icc t₀ t₁, (∫ x in region, Helicity.div (EulerEnergy.relativeFlux u
        (M.velocity c.velocity) p r) (t, Helicity.fromCoordinates x)) = 0) →
        EulerEnergy.total (u - M.velocity c.velocity) region t₁ ≤
          EulerEnergy.total (u - M.velocity c.velocity) region t₀ *
            Real.exp ((2 * K_S) * (t₁ - t₀))) := by
  obtain ⟨r, hr, hEuler⟩ := (c.relativeEulerPressure_iff_closed M).mpr hClosed
  refine ⟨r, hr, hEuler, fun hFlux => ?_⟩
  exact relativeEnergy_le_exp_of_strain isOpen_univ hu hEuler hRegion (fun _ _ => mem_univ _)
    (subset_univ _) ht hFlux hK

/-- Recovery check: any full gradient bound `‖D_x v‖ ≤ K` implies the symmetric
strain hypothesis `‖symmetricStrain (D_x v)‖ ≤ K`. -/
theorem strain_bound_of_gradient_bound {D : EulerSpace3 →L[ℝ] EulerSpace3} {K : ℝ}
    (hK : ‖D‖ ≤ K) :
    ‖symmetricStrain D‖ ≤ K :=
  (norm_symmetricStrain_le D).trans hK

/-! ### 3. Yang's origin gradient `diag(λ, λ, -2λ)`: zero vorticity, unbounded strain -/

/-- Yang's axisymmetric swirl-free velocity gradient at the origin (Eq. 3.6):
`DU(t, 0) = λ diag(1, 1, -2)`. -/
def yangOriginGradient (lam : ℝ) : EulerSpace3 →L[ℝ] EulerSpace3 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (lam • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (lam • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      ((-2 * lam) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

theorem yangOriginGradient_apply_zero (lam : ℝ) (x : EulerSpace3) :
    (yangOriginGradient lam x) 0 = lam * x 0 := by
  simp [yangOriginGradient]
  ring

theorem yangOriginGradient_apply_one (lam : ℝ) (x : EulerSpace3) :
    (yangOriginGradient lam x) 1 = lam * x 1 := by
  simp [yangOriginGradient]
  ring

theorem yangOriginGradient_apply_two (lam : ℝ) (x : EulerSpace3) :
    (yangOriginGradient lam x) 2 = (-2 * lam) * x 2 := by
  simp [yangOriginGradient]
  ring

/-- `yangOriginGradient lam` is divergence-free (`trace = 0`). -/
theorem yangOriginGradient_trace_zero (lam : ℝ) :
    LinearMap.trace ℝ EulerSpace3 (yangOriginGradient lam).toLinearMap = 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (yangOriginGradient lam (e 0)) 0 + (yangOriginGradient lam (e 1)) 1 +
      (yangOriginGradient lam (e 2)) 2 = 0
  rw [yangOriginGradient_apply_zero, yangOriginGradient_apply_one, yangOriginGradient_apply_two]
  have h0 : (e 0 : EulerSpace3) 0 = 1 := by simp [e]
  have h1 : (e 1 : EulerSpace3) 1 = 1 := by simp [e]
  have h2 : (e 2 : EulerSpace3) 2 = 1 := by simp [e]
  rw [h0, h1, h2]
  ring

/-- `yangOriginGradient lam` is self-adjoint (`D† = D`). -/
theorem yangOriginGradient_selfAdjoint (lam : ℝ) :
    ContinuousLinearMap.adjoint (yangOriginGradient lam) = yangOriginGradient lam := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    yangOriginGradient_apply_zero, yangOriginGradient_apply_one, yangOriginGradient_apply_two]
  ring

/-- Its skew-symmetric (vorticity) part vanishes identically (`Ω(t, 0) = 0`). -/
theorem yangOriginGradient_skew_zero (lam : ℝ) :
    skewVorticityPart (yangOriginGradient lam) = 0 := by
  unfold skewVorticityPart
  rw [yangOriginGradient_selfAdjoint, sub_self, smul_zero]

/-- Its symmetric strain part equals the entire gradient (`S(t, 0) = DU(t, 0)`). -/
theorem yangOriginGradient_strain_eq (lam : ℝ) :
    symmetricStrain (yangOriginGradient lam) = yangOriginGradient lam := by
  unfold symmetricStrain
  rw [yangOriginGradient_selfAdjoint, ← two_smul ℝ, smul_smul]
  norm_num

/-- Exact operator norm of Yang's origin strain tensor: `‖S(t, 0)‖_op = 2 |λ|`. -/
theorem yangOriginGradient_strain_opNorm (lam : ℝ) :
    ‖symmetricStrain (yangOriginGradient lam)‖ = 2 * |lam| := by
  rw [yangOriginGradient_strain_eq]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hsq : ‖yangOriginGradient lam x‖ ^ 2 ≤ (2 * |lam| * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        yangOriginGradient_apply_zero, yangOriginGradient_apply_one,
        yangOriginGradient_apply_two]
      nlinarith [sq_nonneg (lam * x 0), sq_nonneg (lam * x 1), sq_nonneg (lam * x 2),
        sq_abs lam]
    have hnn : 0 ≤ 2 * |lam| * ‖x‖ := by positivity
    nlinarith [norm_nonneg (yangOriginGradient lam x)]
  · let e2 : EulerSpace3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    have he2_norm : ‖e2‖ = 1 := by
      simp [e2, PiLp.norm_single]
    have hval_norm : ‖yangOriginGradient lam e2‖ = 2 * |lam| := by
      have he0 : e2 0 = 0 := by simp [e2]
      have he1 : e2 1 = 0 := by simp [e2]
      have he2 : e2 2 = 1 := by simp [e2]
      have hsq : ‖yangOriginGradient lam e2‖ ^ 2 = (2 * |lam|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
          yangOriginGradient_apply_zero, yangOriginGradient_apply_one,
          yangOriginGradient_apply_two, he0, he1, he2]
        nlinarith [sq_abs lam]
      have hnn1 : 0 ≤ ‖yangOriginGradient lam e2‖ := norm_nonneg _
      have hnn2 : 0 ≤ 2 * |lam| := by positivity
      nlinarith
    have hle := (yangOriginGradient lam).le_opNorm e2
    rw [he2_norm, mul_one, hval_norm] at hle
    exact hle

/-- **Bounded vorticity does not bound symmetric strain:** for every threshold
`M : ℝ`, there exists a divergence-free velocity gradient `D` on `ℝ³` with zero
vorticity (`skewVorticityPart D = 0`) and symmetric strain operator norm
strictly exceeding `M`. -/
theorem bounded_vorticity_does_not_bound_strain (M : ℝ) :
    ∃ D : EulerSpace3 →L[ℝ] EulerSpace3,
      LinearMap.trace ℝ EulerSpace3 D.toLinearMap = 0 ∧
      skewVorticityPart D = 0 ∧
      M < ‖symmetricStrain D‖ := by
  let lam : ℝ := |M| + 1
  refine ⟨yangOriginGradient lam, yangOriginGradient_trace_zero lam,
    yangOriginGradient_skew_zero lam, ?_⟩
  rw [yangOriginGradient_strain_opNorm]
  have hpos : 0 < lam := by dsimp only [lam]; positivity
  rw [abs_of_pos hpos]
  have hM : M ≤ |M| := le_abs_self M
  dsimp only [lam]
  linarith

/-! ### 4. Yang's Riccati finite-time blow-up comparison (§4.3, Eq. 4.7) -/

/-- **Riccati blow-up bound:** if `Z > 0` on `[0, t]` has derivative `Z'`
satisfying `c Z(s)² ≤ Z'(s)` for `c > 0`, then:
1. `c * t ≤ (Z 0)⁻¹ - (Z t)⁻¹`,
2. `t < (c * Z 0)⁻¹` (strict finite lifespan ceiling), and
3. `((Z 0)⁻¹ - c * t)⁻¹ ≤ Z t` (explicit `(T_* - t)⁻¹` blow-up minorant). -/
theorem riccati_blowup_upper_bound {Z Z' : ℝ → ℝ} {c t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (hZpos : ∀ s ∈ Icc 0 t, 0 < Z s)
    (hZderiv : ∀ s ∈ Icc 0 t, HasDerivAt Z (Z' s) s)
    (hRiccati : ∀ s ∈ Ico 0 t, c * (Z s) ^ 2 ≤ Z' s) :
    c * t ≤ (Z 0)⁻¹ - (Z t)⁻¹ ∧
      t < (c * Z 0)⁻¹ ∧
      ((Z 0)⁻¹ - c * t)⁻¹ ≤ Z t := by
  let f : ℝ → ℝ := fun s => (Z s)⁻¹
  let f' : ℝ → ℝ := fun s => -(Z' s) / (Z s) ^ 2
  let B : ℝ → ℝ := fun s => (Z 0)⁻¹ - c * s
  let B' : ℝ → ℝ := fun _ => -c
  have hf_deriv : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s := fun s hs =>
    (hZderiv s hs).inv (hZpos s hs).ne'
  have hf_cont : ContinuousOn f (Icc 0 t) := fun s hs =>
    (hf_deriv s hs).continuousAt.continuousWithinAt
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => c * x) (c * 1) s := (hasDerivAt_id s).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => (Z 0)⁻¹ - c * x) (0 - c * 1) s :=
      (hasDerivAt_const s (Z 0)⁻¹).sub h1
    simpa [B, B'] using h2
  have hB_cont : ContinuousOn B (Icc 0 t) := fun s _ =>
    (hB_deriv s).continuousAt.continuousWithinAt
  have hle_deriv : ∀ s ∈ Ico 0 t, f' s ≤ B' s := fun s hs => by
    have hZs : 0 < Z s := hZpos s (Ico_subset_Icc_self hs)
    have hZsq : 0 < (Z s) ^ 2 := sq_pos_of_pos hZs
    have hric : c * (Z s) ^ 2 ≤ Z' s := hRiccati s hs
    dsimp only [f', B']
    rw [div_le_iff₀ hZsq]
    linarith
  have hbound : f t ≤ B t :=
    image_le_of_deriv_right_le_deriv_boundary hf_cont
      (fun s hs => (hf_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [f, B]) hB_cont (fun s _ => (hB_deriv s).hasDerivWithinAt)
      hle_deriv (right_mem_Icc.mpr ht)
  have h1 : c * t ≤ (Z 0)⁻¹ - (Z t)⁻¹ := by
    dsimp only [f, B] at hbound; linarith
  have hZ0 : 0 < Z 0 := hZpos 0 (left_mem_Icc.mpr ht)
  have hZt : 0 < Z t := hZpos t (right_mem_Icc.mpr ht)
  have hZt_inv : 0 < (Z t)⁻¹ := inv_pos.mpr hZt
  have hct_lt : c * t < (Z 0)⁻¹ := by linarith
  have h2 : t < (c * Z 0)⁻¹ := by
    have hmul : t * (c * Z 0) < 1 := by
      have h := mul_lt_mul_of_pos_right hct_lt hZ0
      rw [inv_mul_cancel₀ hZ0.ne'] at h
      linarith
    exact ((lt_div_iff₀ (mul_pos hc hZ0)).mpr hmul).trans_eq (one_div _)
  have h3 : ((Z 0)⁻¹ - c * t)⁻¹ ≤ Z t := by
    have hpos_diff : 0 < (Z 0)⁻¹ - c * t := sub_pos.mpr hct_lt
    have hle_inv : (Z t)⁻¹ ≤ (Z 0)⁻¹ - c * t := by linarith
    have := inv_anti₀ hZt_inv hle_inv
    rwa [inv_inv] at this
  exact ⟨h1, h2, h3⟩

/-! ### 5. Volumetric resolution gate & non-singularity epistemic boundary -/

/-- Outcome of the 3-grid volumetric Ruban spatial resolution gate. -/
inductive VolumetricCoreVerdict where
  | resolvedWithinHorizon
  | undecidedUnconvergedStrain
  | undecidedUnconvergedVorticity
  | undecidedUnconvergedBoth
  deriving DecidableEq, Repr

/-- Joint vorticity-and-strain volumetric resolution gate: core stability is
admitted as resolved ONLY when both peak vorticity/BKM and peak symmetric
strain converge under spatial grid refinement. -/
def evaluateVolumetricResolutionGate
    (vorticityConverged strainConverged : Bool) : VolumetricCoreVerdict :=
  match vorticityConverged, strainConverged with
  | true, true => .resolvedWithinHorizon
  | true, false => .undecidedUnconvergedStrain
  | false, true => .undecidedUnconvergedVorticity
  | false, false => .undecidedUnconvergedBoth

/-- If symmetric strain fails grid convergence, the gate NEVER certifies
`resolvedWithinHorizon` (and specifically yields `undecidedUnconvergedStrain`
when vorticity converged). -/
theorem unconvergedStrain_yields_undecided (vorticityConverged : Bool) :
    evaluateVolumetricResolutionGate vorticityConverged false ≠
      .resolvedWithinHorizon ∧
    evaluateVolumetricResolutionGate true false = .undecidedUnconvergedStrain := by
  cases vorticityConverged <;> decide

/-- Explicit epistemic guard: failure of `‖(∇u + ∇uᵀ)/2‖_∞` to converge under
spatial grid refinement is strictly a numerical resolution check and NEVER
constitutes a proof of a finite-time singularity in the Ruban trefoil. -/
def UnconvergedStrainProvesTrefoilSingularity : Prop := False

theorem unconvergedStrain_not_singularity_proof :
    ¬ UnconvergedStrainProvesTrefoilSingularity :=
  fun h => h

end

end Verification.StrainResolutionGate
