import Verification.ImpulseActionSpin
import Verification.IsovorticalFirstVariation

/-! P5: impulse variations and the generator pairing on the compactly supported
isovortical test class of P4. -/

namespace SST.Verification.ImpulseActionSpin

open FiniteCore MeasureTheory VariationalEulerBridge
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3
local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def coordPartial (q : E → E) (i j : Fin 3) (x : E) : ℝ :=
  fderiv ℝ q x (axis j) i

private theorem curl_coords (q : E → E) (x : E) :
    spatialCurl q x 0 = coordPartial q 2 1 x - coordPartial q 1 2 x ∧
    spatialCurl q x 1 = coordPartial q 0 2 x - coordPartial q 2 0 x ∧
    spatialCurl q x 2 = coordPartial q 1 0 x - coordPartial q 0 1 x := by
  simp only [coordPartial, EuclideanSpace.basisFun_apply]
  exact ⟨rfl, rfl, rfl⟩

private theorem fderiv_coord_cross {a b : E → E} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (w : E) :
    fderiv ℝ (fun y => ThinTube.cross (a y) (b y)) x w =
      ThinTube.cross (fderiv ℝ a x w) (b x) + ThinTube.cross (a x) (fderiv ℝ b x w) := by
  have h := (crossCLM.hasFDerivAt.comp x ha.hasFDerivAt).clm_apply hb.hasFDerivAt
  rw [show (fun y => ThinTube.cross (a y) (b y)) = (fun y => ((⇑crossCLM ∘ a) y) (b y)) from rfl,
    h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, crossCLM_apply, add_comm]

private theorem fderiv_expand (q : E → E) (x v : E) (i : Fin 3) :
    fderiv ℝ q x v i =
      v 0 * coordPartial q i 0 x + v 1 * coordPartial q i 1 x + v 2 * coordPartial q i 2 x := by
  have hv : v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2 = v := by
    simpa only [Fin.sum_univ_three, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  conv_lhs => rw [← hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordPartial]

/-- The material transport tangent is the curl of the compactly supported
generator crossed with vorticity, for two solenoidal fields. -/
theorem isovorticalVariation_eq_curl_cross {omega : E → E}
    (homega : ContDiff ℝ ∞ omega) (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (η : SolenoidalVariation) :
    isovorticalVariation omega η.eta = spatialCurl (fun x => ThinTube.cross (η.eta x) (omega x)) := by
  funext x
  have hω := homega.differentiable (by simp) x
  have hη := η.smooth.differentiable (by simp) x
  have hωdiv := fderiv_trace_coords_of_div_x hω (hdiv x)
  have hηdiv := fderiv_trace_coords_of_div_x hη (η.div_free x)
  change coordPartial omega 0 0 x + coordPartial omega 1 1 x + coordPartial omega 2 2 x = 0 at hωdiv
  change coordPartial η.eta 0 0 x + coordPartial η.eta 1 1 x + coordPartial η.eta 2 2 x = 0 at hηdiv
  have hpartial (i j : Fin 3) :
      coordPartial (fun y => ThinTube.cross (η.eta y) (omega y)) i j x =
        ThinTube.cross (fderiv ℝ η.eta x (axis j)) (omega x) i +
        ThinTube.cross (η.eta x) (fderiv ℝ omega x (axis j)) i := by
    simp only [coordPartial, fderiv_coord_cross hη hω, PiLp.add_apply]
  obtain ⟨h0, h1, h2⟩ := curl_coords (fun y => ThinTube.cross (η.eta y) (omega y)) x
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp only [isovorticalVariation, PiLp.sub_apply, fderiv_expand _ x (omega x),
      fderiv_expand _ x (η.eta x), h0, h1, h2, hpartial,
      cross_apply_zero, cross_apply_one, cross_apply_two] <;>
    simp only [coordPartial] at hηdiv hωdiv ⊢ <;>
    first
    | linear_combination omega x 0 * hηdiv - η.eta x 0 * hωdiv
    | linear_combination omega x 1 * hηdiv - η.eta x 1 * hωdiv
    | linear_combination omega x 2 * hηdiv - η.eta x 2 * hωdiv

private theorem integrable_mul_partial {f : E → ℝ} {q : E → E}
    (hf : Continuous f) (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (i j : Fin 3) :
    Integrable (fun x => f x * coordPartial q i j x) := by
  have hcont : Continuous (coordPartial q i j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hsupp : HasCompactSupport (coordPartial q i j) :=
    (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E => L (axis j) i) (by simp)
  exact (hf.mul hcont).integrable_of_hasCompactSupport hsupp.mul_left

private theorem integral_mul_partial {f : E → ℝ} {q : E → E}
    (hf : ContDiff ℝ 1 f) (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (i j : Fin 3) :
    (∫ x, f x * coordPartial q i j x) = -(∫ x, fderiv ℝ f x (axis j) * q x i) := by
  let g (x : E) := q x i
  have hg : ContDiff ℝ 1 g := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hq
  have hgc : HasCompactSupport g := hc.comp_left (g := fun z : E => z i) (by simp)
  have hcoord (x : E) : fderiv ℝ g x (axis j) = coordPartial q i j x := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((hq.differentiable one_ne_zero x).hasFDerivAt)
    change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ q) x (axis j) = _
    rw [h.fderiv]
    rfl
  have hleft : Integrable (fun x => fderiv ℝ f x (axis j) * g x) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous)
      |>.integrable_of_hasCompactSupport hgc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := f) (g := g) (v := axis j)
    hleft
    (by simpa only [hcoord] using integrable_mul_partial hf.continuous hq hc i j)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ => hf.differentiable one_ne_zero x)
    (fun x _ => hg.differentiable one_ne_zero x)
  simpa only [hcoord] using h

private theorem integrable_mul_curl_coord {f : E → ℝ} {q : E → E}
    (hf : Continuous f) (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (i : Fin 3) :
    Integrable (fun x => f x * spatialCurl q x i) := by
  have h0 (x : E) := (curl_coords q x).1
  have h1 (x : E) := (curl_coords q x).2.1
  have h2 (x : E) := (curl_coords q x).2.2
  rcases finThree i with rfl | rfl | rfl
  · simpa only [h0, mul_sub] using!
      (integrable_mul_partial hf hq hc 2 1).sub (integrable_mul_partial hf hq hc 1 2)
  · simpa only [h1, mul_sub] using!
      (integrable_mul_partial hf hq hc 0 2).sub (integrable_mul_partial hf hq hc 2 0)
  · simpa only [h2, mul_sub] using!
      (integrable_mul_partial hf hq hc 1 0).sub (integrable_mul_partial hf hq hc 0 1)

private theorem integral_weighted_curl_coords {f : E → ℝ} {q : E → E}
    (hf : ContDiff ℝ 1 f) (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) :
    (∫ x, f x * spatialCurl q x 0) =
        -(∫ x, fderiv ℝ f x (axis 1) * q x 2) + (∫ x, fderiv ℝ f x (axis 2) * q x 1) ∧
    (∫ x, f x * spatialCurl q x 1) =
        -(∫ x, fderiv ℝ f x (axis 2) * q x 0) + (∫ x, fderiv ℝ f x (axis 0) * q x 2) ∧
    (∫ x, f x * spatialCurl q x 2) =
        -(∫ x, fderiv ℝ f x (axis 0) * q x 1) + (∫ x, fderiv ℝ f x (axis 1) * q x 0) := by
  have h0 (x : E) := (curl_coords q x).1
  have h1 (x : E) := (curl_coords q x).2.1
  have h2 (x : E) := (curl_coords q x).2.2
  have hint := integrable_mul_partial hf.continuous hq hc
  simp_rw [h0, h1, h2, mul_sub, integral_sub (hint _ _) (hint _ _), integral_mul_partial hf hq hc,
    sub_neg_eq_add, and_self]

private theorem integral_coord {F : E → E} (hF : Integrable F) (i : Fin 3) :
    (∫ x, F x) i = ∫ x, F x i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hF).symm

private theorem fderiv_norm_sq (x v : E) :
    fderiv ℝ (fun y : E => ‖y‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  change HasFDerivAt (fun y : E => ⟪y, y⟫_ℝ) _ x at h
  rw [show (fun y : E => ‖y‖ ^ 2) = (fun y : E => ⟪y, y⟫_ℝ) from
    funext fun y => (real_inner_self_eq_norm_sq y).symm, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq, real_inner_comm v x]
  ring

private theorem linearImpulse_curl {q δ : E → E}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q)
    (hδ : Continuous δ) (hcδ : HasCompactSupport δ) (hcurl : δ = spatialCurl q) :
    hydrodynamicImpulse δ = ∫ x, q x := by
  have hcq : Integrable q := hq.continuous.integrable_of_hasCompactSupport hc
  have hmoment := integrable_hydrodynamicImpulseDensity hδ hcδ
  have hcoord (i : Fin 3) : ContDiff ℝ 1 (fun x : E => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hD (x : E) (i j : Fin 3) :
      fderiv ℝ (fun y : E => y i) x (axis j) = if i = j then 1 else 0 := by
    rw [show (fun y : E => y i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) from rfl,
      ContinuousLinearMap.fderiv]
    simp [EuclideanSpace.basisFun_apply]
  have hInt (i j : Fin 3) := integrable_mul_curl_coord (hcoord i).continuous hq hc j
  have h0 (i : Fin 3) := (integral_weighted_curl_coords (hcoord i) hq hc).1
  have h1 (i : Fin 3) := (integral_weighted_curl_coords (hcoord i) hq hc).2.1
  have h2 (i : Fin 3) := (integral_weighted_curl_coords (hcoord i) hq hc).2.2
  ext i
  change (1 / 2 : ℝ) * (∫ x, ThinTube.cross x (δ x)) i = (∫ x, q x) i
  rw [integral_coord hmoment, integral_coord hcq, hcurl]
  rcases finThree i with rfl | rfl | rfl <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two] <;>
    rw [integral_sub (hInt _ _) (hInt _ _)] <;>
    simp only [h0, h1, h2, hD] <;>
    norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> ring

private theorem angularImpulse_curl {q δ : E → E}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q)
    (hδ : Continuous δ) (hcδ : HasCompactSupport δ) (hcurl : δ = spatialCurl q) :
    VariationalEulerBridge.hydrodynamicAngularImpulse δ = ∫ x, ThinTube.cross x (q x) := by
  have hqmoment := integrable_hydrodynamicImpulseDensity hq.continuous hc
  have hδmoment := integrable_hydrodynamicAngularImpulseDensity hδ hcδ
  have hf : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := by
    rw [show (fun x : E => ‖x‖ ^ 2) = (fun x : E => ⟪x, x⟫_ℝ) from
      funext fun x => (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hD (x : E) (j : Fin 3) :
      fderiv ℝ (fun y : E => ‖y‖ ^ 2) x (axis j) = 2 * x j := by
    rw [fderiv_norm_sq, EuclideanSpace.basisFun_apply]
    simp [EuclideanSpace.inner_single_right]
  obtain ⟨h0, h1, h2⟩ := integral_weighted_curl_coords hf hq hc
  have hInt (i j : Fin 3) :
      Integrable (fun x : E => x i * q x j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hq.continuous)).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun z : E => z j) (by simp)).mul_left
  ext i
  change (-(1 / 2) : ℝ) * (∫ x, ‖x‖ ^ 2 • δ x) i = (∫ x, ThinTube.cross x (q x)) i
  rw [integral_coord hδmoment, integral_coord hqmoment, hcurl]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rcases finThree i with rfl | rfl | rfl <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, h0, h1, h2, hD,
      mul_assoc, integral_const_mul, integral_sub (hInt _ _) (hInt _ _)] <;> ring

private theorem crossVariation_hasCompactSupport {omega : E → E} (hc : HasCompactSupport omega)
    (η : SolenoidalVariation) :
    HasCompactSupport (fun x => ThinTube.cross (η.eta x) (omega x)) := by
  refine HasCompactSupport.of_support_subset_isCompact hc (fun x hx => subset_tsupport omega ?_)
  intro hzero
  exact hx (show crossCLM (η.eta x) (omega x) = 0 by rw [hzero, map_zero])

/-- The two impulse pairings in the P4 derivative reduce to integrals of the
same compact test field crossed with vorticity. -/
theorem isovorticalImpulse_pairings {omega : E → E} (homega : ContDiff ℝ ∞ omega)
    (hc : HasCompactSupport omega) (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (η : SolenoidalVariation) :
    let q := fun x => ThinTube.cross (η.eta x) (omega x)
    let δ := isovorticalVariation omega η.eta
    hydrodynamicImpulse δ = (∫ x, q x) ∧
      VariationalEulerBridge.hydrodynamicAngularImpulse δ = ∫ x, ThinTube.cross x (q x) := by
  dsimp only
  have hq : ContDiff ℝ 1 (fun x => ThinTube.cross (η.eta x) (omega x)) :=
    (crossCLM.contDiff.comp (η.smooth.of_le (by simp))).clm_apply (homega.of_le (by simp))
  have hqc := crossVariation_hasCompactSupport hc η
  have hδ := (isovorticalVariation_contDiff homega η).continuous
  have hcδ := isovorticalVariation_hasCompactSupport hc η
  have hcurl := isovorticalVariation_eq_curl_cross homega hdiv η
  exact ⟨linearImpulse_curl hq hqc hδ hcδ hcurl, angularImpulse_curl hq hqc hδ hcδ hcurl⟩

/-- Linear impulse is origin-independent on the smooth compact solenoidal class. -/
theorem linearImpulse_origin_invariant_of_solenoidal {omega : E → E}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (a : E) :
    (1 / 2 : ℝ) • ∫ x, ThinTube.cross (x - a) (omega x) = hydrodynamicImpulse omega :=
  hydroLinearImpulse_origin_invariant_of_zero_mean homega.continuous hc
    (integral_eq_zero_of_div_x_eq_zero homega hc hdiv) a

private theorem inner_cross_cycle (a b c : E) :
    ⟪a, ThinTube.cross b c⟫_ℝ = ⟪b, ThinTube.cross c a⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- Contraction of the KKS pairing with the Euclidean generator
`x ↦ d + Ω × x` gives the two impulse contributions in P4. -/
theorem isovorticalImpulse_eq_kks_rigid {omega : E → E} (homega : ContDiff ℝ ∞ omega)
    (hc : HasCompactSupport omega) (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (η : SolenoidalVariation) (d Ω : E) :
    let δ := isovorticalVariation omega η.eta
    ⟪d, hydrodynamicImpulse δ⟫_ℝ + ⟪Ω, VariationalEulerBridge.hydrodynamicAngularImpulse δ⟫_ℝ =
      kksForm omega (fun x => d + ThinTube.cross Ω x) η.eta := by
  obtain ⟨hp, hj⟩ := isovorticalImpulse_pairings homega hc hdiv η
  let q (x : E) := ThinTube.cross (η.eta x) (omega x)
  have hq : Continuous q := (crossCLM.continuous.comp η.smooth.continuous).clm_apply homega.continuous
  have hqc : HasCompactSupport q := crossVariation_hasCompactSupport hc η
  have hqi : Integrable q := hq.integrable_of_hasCompactSupport hqc
  have hxi := integrable_hydrodynamicImpulseDensity hq hqc
  dsimp only at hp hj ⊢
  rw [hp, hj]
  change (innerSL ℝ d) (∫ x, q x) + (innerSL ℝ Ω) (∫ x, ThinTube.cross x (q x)) = _
  rw [← (innerSL ℝ d).integral_comp_comm hqi,
    ← (innerSL ℝ Ω).integral_comp_comm hxi,
    ← integral_add ((innerSL ℝ d).integrable_comp hqi) ((innerSL ℝ Ω).integrable_comp hxi)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪d, q x⟫_ℝ + ⟪Ω, ThinTube.cross x (q x)⟫_ℝ =
    ⟪omega x, ThinTube.cross (d + ThinTube.cross Ω x) (η.eta x)⟫_ℝ
  rw [inner_cross_cycle (omega x), inner_add_left,
    ← inner_cross_cycle (q x) Ω x, real_inner_comm (q x) (ThinTube.cross Ω x)]

/-- P4 first variation written using the rigid generator in the P5 KKS pairing. -/
theorem constrainedEnergyImpulse_hasDerivAt_zero_kks {omega : E → E}
    (homega : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (η : SolenoidalVariation) (d Ω : E) :
    let δ := isovorticalVariation omega η.eta
    HasDerivAt (fun s : ℝ => constrainedEnergyImpulse (omega + s • δ) d Ω)
      (WindingEnergyBridge.biotSavartCrossEnergy omega δ -
        kksForm omega (fun x => d + ThinTube.cross Ω x) η.eta) 0 := by
  dsimp only
  rw [← isovorticalImpulse_eq_kks_rigid homega hc hdiv η d Ω, sub_add_eq_sub_sub]
  exact constrainedEnergyImpulse_isovortical_hasDerivAt_zero homega hc η d Ω

/-- The weak P4 pressure test is the KKS contraction with the relative velocity. -/
theorem relativeVelocity_kks_eq_zero_of_bodyPressure (M : EulerRigidMotion)
    {v omega : E → E} (hv : ContDiff ℝ ∞ v) (hcurl : ∀ x, spatialCurl v x = omega x)
    (hp : ∃ P : E → ℝ, ContDiff ℝ ∞ P ∧ ∀ x, HasFDerivAt P (M.pressureForm v x) x)
    (η : SolenoidalVariation) :
    kksForm omega (fun x => v x - M.drift - M.spin x) η.eta = 0 := by
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
    (integral_relativeLambVector_eq_zero_of_bodyPressure M hv hcurl hp η)
  change ⟪omega x, ThinTube.cross (v x - M.drift - M.spin x) (η.eta x)⟫_ℝ =
    ⟪ThinTube.cross (omega x) (v x - M.drift - M.spin x), η.eta x⟫_ℝ
  exact (inner_cross_cycle (η.eta x) (omega x) (v x - M.drift - M.spin x)).symm.trans
    (real_inner_comm _ _)

/-- An admissible relabeling along the vortex lines changes neither the
infinitesimal transported vorticity nor the KKS pairing. -/
theorem isovortical_tangent_and_kks_zero_of_line_relabeling {omega : E → E}
    (homega : ContDiff ℝ ∞ omega) (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (η : SolenoidalVariation) (f : E → ℝ) (hη : η.eta = fun x => f x • omega x)
    (ζ : E → E) :
    isovorticalVariation omega η.eta = 0 ∧ kksForm omega η.eta ζ = 0 := by
  refine ⟨?_, ?_⟩
  · have hq : (fun x => ThinTube.cross (η.eta x) (omega x)) = 0 := by
      funext x
      rw [hη]
      change crossCLM (f x • omega x) (omega x) = 0
      rw [map_smul, smul_apply, crossCLM_apply]
      have hself : ThinTube.cross (omega x) (omega x) = 0 := by
        ext i
        rcases finThree i with rfl | rfl | rfl <;>
          simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.zero_apply] <;> ring
      rw [hself, smul_zero]
    rw [isovorticalVariation_eq_curl_cross homega hdiv η, hq]
    funext x
    ext i
    have h := curl_coords (0 : E → E) x
    rcases finThree i with rfl | rfl | rfl <;>
      simp [h.1, h.2.1, h.2.2, coordPartial]
  · rw [hη]
    exact kksForm_degenerate_along_omega omega ζ f

end

end SST.Verification.ImpulseActionSpin
