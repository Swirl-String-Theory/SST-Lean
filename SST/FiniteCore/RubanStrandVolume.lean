import SST.FiniteCore.RubanFiniteCoreFieldCertificate
import SST.FiniteCore.RubanTubularCovariance
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace SST.FiniteCore

open MeasureTheory Set Matrix
open scoped ContDiff InnerProductSpace

noncomputable section

private def chartCoordinates : EulerSpace3 →L[ℝ] (ℝ × ℝ × ℝ) :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

private theorem chartCoordinates_apply (p : EulerSpace3) :
    chartCoordinates p = (p 0, p 1, p 2) := rfl

private theorem chartCoordinates_injective : Function.Injective chartCoordinates := by
  intro p q hpq
  have hh (i : Fin 3) : p i = q i := by
    fin_cases i
    · exact congrArg Prod.fst hpq
    · exact congrArg (Prod.fst ∘ Prod.snd) hpq
    · exact congrArg (Prod.snd ∘ Prod.snd) hpq
  exact WithLp.ofLp_injective 2 (funext hh)

private theorem chartCoordinates_measurePreserving : MeasurePreserving chartCoordinates := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e' : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he' : MeasurePreserving e' := volume_preserving_finTwoArrow ℝ
  have hm := ((MeasurePreserving.id volume).prod he').comp (he.comp (PiLp.volume_preserving_ofLp (Fin 3)))
  exact hm

private theorem chartCoordinates_det (g : RubanFiniteCoreGeometry) (p : EulerSpace3) :
    |((rubanFiniteCoreA g.R0 g.b (chartCoordinates p)).comp chartCoordinates).det| =
      |rubanFiniteCoreJ g.R0 g.b (chartCoordinates p)| := by
  let t := p 0
  let u := p 1
  let v := p 2
  have hb : |g.b| < 1 := by rw [abs_of_nonneg g.hb0]; exact g.hb1
  let e : OrthonormalBasis (Fin 3) ℝ EulerSpace3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let F : OrthonormalBasis (Fin 3) ℝ EulerSpace3 :=
    OrthonormalBasis.mk (v := ![rubanUnitTangent g.R0 g.b t, rubanTorusNormal t,
      rubanBinormal g.R0 g.b t]) (ruban_frame_orthonormalBasis g.hR0 hb)
      (ruban_frame_span_top g.hR0 hb)
  let A := (rubanFiniteCoreA g.R0 g.b (chartCoordinates p)).comp chartCoordinates
  have h0 : F 0 = rubanUnitTangent g.R0 g.b t := by simp [F]
  have h1 : F 1 = rubanTorusNormal t := by simp [F]
  have h2 : F 2 = rubanBinormal g.R0 g.b t := by simp [F]
  have hMat : LinearMap.toMatrix e.toBasis F.toBasis A.toLinearMap =
      rubanTubularMapCLMMatrix g.R0 g.b t u v := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    change ⟪F i, rubanTubularMapCLM g.R0 g.b t u v (chartCoordinates (e j))⟫_ℝ = _
    rw [rubanTubularMapCLM_apply, chartCoordinates_apply]
    fin_cases i <;> fin_cases j <;>
      simp [e, h0, h1, h2, rubanTubularMapCLMMatrix, EuclideanSpace.basisFun_apply,
        Fin.isValue]
  have hChange : LinearMap.toMatrix e.toBasis e.toBasis A.toLinearMap =
      LinearMap.toMatrix F.toBasis e.toBasis (LinearMap.id : EulerSpace3 →ₗ[ℝ] EulerSpace3) *
        LinearMap.toMatrix e.toBasis F.toBasis A.toLinearMap := by
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp]
  have hBasis : |(LinearMap.toMatrix F.toBasis e.toBasis
      (LinearMap.id : EulerSpace3 →ₗ[ℝ] EulerSpace3)).det| = 1 := by
    rw [LinearMap.toMatrix_id_eq_basis_toMatrix, ← Real.norm_eq_abs]
    exact e.det_to_matrix_orthonormalBasis F
  change |LinearMap.det A.toLinearMap| = _
  rw [← LinearMap.det_toMatrix e.toBasis, hChange, Matrix.det_mul, abs_mul, hBasis, one_mul, hMat,
    rubanFiniteCoreJ_eq_fderiv_det g.hR0 g.hb0 g.hb1]
  rfl

/-- One fundamental period on the closed physical support disk. -/
def rubanFiniteCorePeriodDisk (g : RubanFiniteCoreGeometry) : Set (ℝ × ℝ × ℝ) :=
  Ico 0 (2 * Real.pi) ×ˢ closedDisk g.aStar

private theorem chartDomain_mem_disk (g : RubanFiniteCoreGeometry) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ rubanFiniteCorePeriodDisk g) : p.2 ∈ openDisk g.a :=
  lt_of_le_of_lt hp.2 ((sq_lt_sq₀ g.haStar_pos.le g.a_pos.le).2 g.haStar_lt_a)

private theorem chartDomain_image (g : RubanFiniteCoreGeometry) :
    rubanTubularLift g.R0 g.b '' rubanFiniteCorePeriodDisk g = rubanFiniteCoreSupportSet g := by
  ext x
  constructor
  · rintro ⟨⟨t, u, v⟩, hp, rfl⟩
    exact ⟨((t : AddCircle (2 * Real.pi)), u, v), hp.2, rubanTubularMapCircle_coe _ _ _ _ _⟩
  · rintro ⟨⟨θ, u, v⟩, hp, rfl⟩
    let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico θ
    exact ⟨(t, u, v), ⟨ht, hp⟩, (rubanTubularMapCircle_coe _ _ _ _ _).symm⟩

/-- Volume substitution through one half-open period of the certified closed
support tube. The endpoint section has a unique longitudinal representative. -/
theorem rubanFiniteCore_integral_support_eq (g : RubanFiniteCoreGeometry) (f : EulerSpace3 → ℝ) :
    (∫ x in rubanFiniteCoreSupportSet g, f x) =
      ∫ p in rubanFiniteCorePeriodDisk g, rubanFiniteCoreJ g.R0 g.b p * f (rubanTubularLift g.R0 g.b p) := by
  let U := chartCoordinates ⁻¹' rubanFiniteCorePeriodDisk g
  let Φ := rubanTubularLift g.R0 g.b ∘ chartCoordinates
  have hS : MeasurableSet (rubanFiniteCorePeriodDisk g) :=
    measurableSet_Ico.prod (closedDisk_isCompact g.haStar_pos.le).measurableSet
  have hU : MeasurableSet U := chartCoordinates.continuous.measurable hS
  have hDeriv (p : EulerSpace3) :
      HasFDerivAt Φ ((rubanFiniteCoreA g.R0 g.b (chartCoordinates p)).comp chartCoordinates) p :=
    (rubanTubularMap_hasFDerivAt g.hR0 g.hb0 g.hb1 _ _ _).comp p chartCoordinates.hasFDerivAt
  have hInj : InjOn Φ U := by
    intro x hx y hy hxy
    have H := rubanTubularMap_injOn_period_disk g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm
      _ _ _ _ _ _ (show (chartCoordinates x).1 ∈ Ico 0 (2 * Real.pi) from hx.1)
      (show (chartCoordinates y).1 ∈ Ico 0 (2 * Real.pi) from hy.1)
      (chartDomain_mem_disk g hx) (chartDomain_mem_disk g hy) hxy
    exact chartCoordinates_injective (Prod.ext H.1 (Prod.ext H.2.1 H.2.2))
  have hsurj : Function.Surjective chartCoordinates := by
    rintro ⟨t, u, v⟩
    exact ⟨WithLp.toLp 2 ![t, u, v], rfl⟩
  have hImg : Φ '' U = rubanFiniteCoreSupportSet g := by
    rw [← chartDomain_image]
    change (rubanTubularLift g.R0 g.b ∘ chartCoordinates) '' (chartCoordinates ⁻¹' rubanFiniteCorePeriodDisk g) = _
    rw [Set.image_comp, Set.image_preimage_eq _ hsurj]
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun p _ => (hDeriv p).hasFDerivWithinAt) hInj f
  rw [hImg] at hsub
  refine hsub.trans ?_
  calc
    _ = ∫ p in U, rubanFiniteCoreJ g.R0 g.b (chartCoordinates p) * f (Φ p) := by
      apply setIntegral_congr_fun hU
      intro p hp
      dsimp only
      rw [chartCoordinates_det g, smul_eq_mul, abs_of_pos]
      have hd := chartDomain_mem_disk g hp
      have hr : Real.sqrt ((chartCoordinates p).2.1 ^ 2 + (chartCoordinates p).2.2 ^ 2) ≤ g.a :=
        ((Real.sqrt_lt (by positivity) g.a_pos.le).2 hd).le
      exact rubanTubularJacobianAngular_pos g.hR0 g.hb_lo g.hb_hi g.a_pos.le g.a_lt_reach hr
    _ = _ := by
      rw [← integral_indicator hU, ← integral_indicator hS]
      have hEmb := chartCoordinates.continuous.measurableEmbedding chartCoordinates_injective
      have hInt := chartCoordinates_measurePreserving.integral_comp hEmb
        ((rubanFiniteCorePeriodDisk g).indicator (fun p => rubanFiniteCoreJ g.R0 g.b p *
          f (rubanTubularLift g.R0 g.b p)))
      refine Eq.trans ?_ hInt
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      by_cases hp : chartCoordinates p ∈ rubanFiniteCorePeriodDisk g
      · simp [U, Φ, hp]
      · simp [U, hp]

private def chartCoordinatesEquiv : EulerSpace3 ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
  LinearEquiv.ofBijective chartCoordinates.toLinearMap ⟨chartCoordinates_injective, by
    rintro ⟨t, u, v⟩
    exact ⟨WithLp.toLp 2 ![t, u, v], rfl⟩⟩

private def standardTripleBasis : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map chartCoordinatesEquiv

private theorem standardTripleBasis_apply (i : Fin 3) :
    standardTripleBasis i = chartCoordinates (EuclideanSpace.basisFun (Fin 3) ℝ i) := rfl

private theorem rotationCLM_det (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    (rubanCoordRotationCLM χ p.1 p.2.1 p.2.2).det = 1 := by
  let A := rubanCoordRotationCLM χ p.1 p.2.1 p.2.2
  have hm : LinearMap.toMatrix standardTripleBasis standardTripleBasis A.toLinearMap =
      rubanCoordRotationCLMMatrix χ p.1 p.2.1 p.2.2 := by
    have hr (q : EulerSpace3) (i : Fin 3) :
        standardTripleBasis.repr (chartCoordinates q) i = q i := by
      unfold standardTripleBasis
      rw [Module.Basis.map_repr]
      change (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr
        (chartCoordinatesEquiv.symm (chartCoordinatesEquiv q)) i = q i
      rw [LinearEquiv.symm_apply_apply]
      simp
    have hr' (q : ℝ × ℝ × ℝ) :
        standardTripleBasis.repr q = ![q.1, q.2.1, q.2.2] := by
      rcases q with ⟨t, u, v⟩
      funext i
      exact hr (WithLp.toLp 2 ![t, u, v]) i
    ext i j
    rw [LinearMap.toMatrix_apply, hr', standardTripleBasis_apply]
    change ![(A (chartCoordinates (EuclideanSpace.basisFun (Fin 3) ℝ j))).1,
      (A (chartCoordinates (EuclideanSpace.basisFun (Fin 3) ℝ j))).2.1,
      (A (chartCoordinates (EuclideanSpace.basisFun (Fin 3) ℝ j))).2.2] i = _
    dsimp only [A]
    rw [rubanCoordRotationCLM_apply, chartCoordinates_apply]
    fin_cases i <;> fin_cases j <;>
      simp [rubanCoordRotationCLMMatrix, EuclideanSpace.basisFun_apply, Fin.isValue]
  change LinearMap.det A.toLinearMap = 1
  rw [← LinearMap.det_toMatrix standardTripleBasis, hm, rubanCoordRotationCLMMatrix_det]

private theorem rotation_radius_sq (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    (rubanCoordRotation χ p).2.1 ^ 2 + (rubanCoordRotation χ p).2.2 ^ 2 =
      p.2.1 ^ 2 + p.2.2 ^ 2 := by
  dsimp only [rubanCoordRotation, Prod.fst, Prod.snd]
  linear_combination (p.2.1 ^ 2 + p.2.2 ^ 2) * Real.cos_sq_add_sin_sq (χ p.1)

private theorem rotation_mem_periodDisk (g : RubanFiniteCoreGeometry) (χ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rubanCoordRotation χ p ∈ rubanFiniteCorePeriodDisk g ↔ p ∈ rubanFiniteCorePeriodDisk g := by
  change p.1 ∈ Ico 0 (2 * Real.pi) ∧
    (rubanCoordRotation χ p).2.1 ^ 2 + (rubanCoordRotation χ p).2.2 ^ 2 ≤ g.aStar ^ 2 ↔
      p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ g.aStar ^ 2
  rw [rotation_radius_sq]

/-- A smooth active phase change preserves Cartesian volume in the parameter
disk, with determinant one even when the phase varies longitudinally. -/
theorem rubanFiniteCore_integral_rotation_eq (g : RubanFiniteCoreGeometry)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (f : (ℝ × ℝ × ℝ) → ℝ) :
    (∫ p in rubanFiniteCorePeriodDisk g, f p) =
      ∫ p in rubanFiniteCorePeriodDisk g, f (rubanCoordRotation χ p) := by
  have hS : MeasurableSet (rubanFiniteCorePeriodDisk g) :=
    measurableSet_Ico.prod (closedDisk_isCompact g.haStar_pos.le).measurableSet
  have hinj : Function.Injective (rubanCoordRotation χ) :=
    Function.LeftInverse.injective (congrFun (rubanCoordRotation_comp_neg_eq_id χ))
  have hs : Function.Surjective (rubanCoordRotation χ) :=
    Function.RightInverse.surjective (congrFun (rubanCoordRotation_neg_comp_eq_id χ))
  have hImg : rubanCoordRotation χ '' rubanFiniteCorePeriodDisk g = rubanFiniteCorePeriodDisk g := by
    have hpre : rubanCoordRotation χ ⁻¹' rubanFiniteCorePeriodDisk g = rubanFiniteCorePeriodDisk g :=
      Set.ext (rotation_mem_periodDisk g χ)
    exact (congrArg (fun S => rubanCoordRotation χ '' S) hpre.symm).trans
      (Set.image_preimage_eq _ hs)
  let _ : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
    rw [← chartCoordinates_measurePreserving.map_eq]
    exact chartCoordinatesEquiv.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun p _ => (rubanCoordRotation_hasFDerivAt hχ p.1 p.2.1 p.2.2).hasFDerivWithinAt)
    hinj.injOn f
  simpa only [hImg, rotationCLM_det, abs_one, one_smul] using h

end

end SST.FiniteCore

