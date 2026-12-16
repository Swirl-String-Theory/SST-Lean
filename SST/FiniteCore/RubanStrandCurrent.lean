import SST.FiniteCore.RubanCoherentStrands
import SST.FiniteCore.RubanStrandVolume

/-! # Exact current and helicity of the Ruban finite-core field -/

namespace SST.FiniteCore

open MeasureTheory Set ThinTube
open scoped ContDiff InnerProductSpace

noncomputable section

namespace RubanFiniteCoreFieldCertificate

variable (c : RubanFiniteCoreFieldCertificate)

private def activeCoordRotation (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  rubanCoordRotation (fun t => -(c.χ t - c.χ 0)) p

private theorem activeCoordRotation_eq_phasePath (p : ℝ × ℝ × ℝ) :
    let z := rubanFiniteCorePhasePath c.χ 0 ⟨p.2.1, p.2.2⟩ p.1
    c.activeCoordRotation p = (p.1, z.re, z.im) := by
  dsimp only [activeCoordRotation, rubanCoordRotation, rubanFiniteCorePhasePath]
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg, neg_neg]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> ring

private theorem activeCoordRotation_radius_sq (p : ℝ × ℝ × ℝ) :
    (c.activeCoordRotation p).2.1 ^ 2 + (c.activeCoordRotation p).2.2 ^ 2 =
      p.2.1 ^ 2 + p.2.2 ^ 2 := by
  dsimp only [activeCoordRotation, rubanCoordRotation, Prod.fst, Prod.snd]
  linear_combination (p.2.1 ^ 2 + p.2.2 ^ 2) * Real.cos_sq_add_sin_sq (-(c.χ p.1 - c.χ 0))

private def angularSample (g : RubanFiniteCoreGeometry) (p : ℝ × ℝ × ℝ) : Sample :=
  (rubanStrandLabel g p.2, (2 * Real.pi)⁻¹ * p.1)

private theorem activeCoordRotation_position (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) (p : ℝ × ℝ × ℝ) :
    (c.strandTube m hχ).position c.g.aStar (angularSample c.g p) =
      rubanTubularLift c.g.R0 c.g.b (c.activeCoordRotation p) := by
  rw [strandTube_position_eq_phasePath, c.activeCoordRotation_eq_phasePath]
  have hk : 2 * Real.pi ≠ 0 := by positivity
  have ht : 2 * Real.pi * ((2 * Real.pi)⁻¹ * p.1) = p.1 := by field_simp
  have hx : c.g.aStar * (p.2.1 / c.g.aStar) = p.2.1 := by field_simp [c.g.haStar_pos.ne']
  have hy : c.g.aStar * (p.2.2 / c.g.aStar) = p.2.2 := by field_simp [c.g.haStar_pos.ne']
  simp only [angularSample, rubanStrandLabel, ht, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy]
  rfl

private theorem angularSample_mem {g : RubanFiniteCoreGeometry} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ rubanFiniteCorePeriodDisk g) : angularSample g p ∈ sampleSet := by
  have hk : 0 < 2 * Real.pi := by positivity
  have hp₁ : 0 ≤ p.1 ∧ p.1 < 2 * Real.pi := hp.1
  have hp₂ : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ g.aStar ^ 2 := hp.2
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    change ‖rubanStrandLabel g p.2‖ ≤ 1
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
    rw [rubanStrandLabel_norm_sq, one_pow, div_le_iff₀ (sq_pos_of_pos g.haStar_pos), one_mul]
    exact hp₂
  · change 0 ≤ (2 * Real.pi)⁻¹ * p.1 ∧ (2 * Real.pi)⁻¹ * p.1 ≤ 1
    rw [inv_mul_eq_div, div_le_iff₀ hk, one_mul]
    exact ⟨div_nonneg hp₁.1 hk.le, hp₁.2.le⟩

private theorem omega_weighted_eq_tangent (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ rubanFiniteCorePeriodDisk c.g) :
    let p' := c.activeCoordRotation p
    rubanFiniteCoreJ c.g.R0 c.g.b p' • c.omega (rubanTubularLift c.g.R0 c.g.b p') =
      ((2 * Real.pi)⁻¹ * rubanFiniteCoreG_uv c.Γ c.g.aStar p.2.1 p.2.2) •
        (c.strandTube m hχ).tangent c.g.aStar (angularSample c.g p) := by
  let p' := c.activeCoordRotation p
  let q := angularSample c.g p
  let T := c.strandTube m hχ
  change rubanFiniteCoreJ c.g.R0 c.g.b p' • c.omega (rubanTubularLift c.g.R0 c.g.b p') =
    ((2 * Real.pi)⁻¹ * rubanFiniteCoreG_uv c.Γ c.g.aStar p.2.1 p.2.2) • T.tangent c.g.aStar q
  have hk : 2 * Real.pi ≠ 0 := by positivity
  have hp' : p'.2.1 ^ 2 + p'.2.2 ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 := c.activeCoordRotation_radius_sq p
  have hG : rubanFiniteCoreG_uv c.Γ c.g.aStar p'.2.1 p'.2.2 =
      rubanFiniteCoreG_uv c.Γ c.g.aStar p.2.1 p.2.2 := by
    unfold rubanFiniteCoreG_uv rubanFiniteCoreXi
    rw [hp']
  have ha : p'.2 ∈ openDisk c.g.a := by
    change p'.2.1 ^ 2 + p'.2.2 ^ 2 < c.g.a ^ 2
    rw [hp']
    exact (show _ ≤ c.g.aStar ^ 2 from hp.2).trans_lt
      ((sq_lt_sq₀ c.g.haStar_pos.le c.g.a_pos.le).2 c.g.haStar_lt_a)
  have hJ := rubanFiniteCoreJ_ne_zero_of_mem_disk
    c.g.hR0 c.g.hb_lo c.g.hb_hi c.g.hadm ha
  by_cases hin : p.2.1 ^ 2 + p.2.2 ^ 2 < c.g.aStar ^ 2
  · have hx : c.g.aStar * q.1 0 = p.2.1 := by
      change c.g.aStar * (p.2.1 / c.g.aStar) = _
      field_simp [c.g.haStar_pos.ne']
    have hy : c.g.aStar * q.1 1 = p.2.2 := by
      change c.g.aStar * (p.2.2 / c.g.aStar) = _
      field_simp [c.g.haStar_pos.ne']
    have ht : 2 * Real.pi * q.2 = p.1 := by
      change 2 * Real.pi * ((2 * Real.pi)⁻¹ * p.1) = _
      field_simp
    have hz : Complex.normSq ⟨c.g.aStar * q.1 0, c.g.aStar * q.1 1⟩ < c.g.aStar ^ 2 := by
      rw [hx, hy, Complex.normSq_apply]
      simpa only [pow_two] using hin
    have h := c.strandTube_weighted_tangent_eq_omega m hχ (show q ∈ sampleSet from angularSample_mem hp) hz
    let w := rubanFiniteCorePhasePath c.χ 0 ⟨c.g.aStar * q.1 0, c.g.aStar * q.1 1⟩
      (2 * Real.pi * q.2)
    change (rubanFiniteCoreG_uv c.Γ c.g.aStar w.re w.im /
      rubanFiniteCoreJ c.g.R0 c.g.b (2 * Real.pi * q.2, w.re, w.im)) • T.tangent c.g.aStar q =
      (2 * Real.pi) • c.omega (T.position c.g.aStar q) at h
    dsimp only [w] at h
    rw [ht, hx, hy] at h
    have hpos : T.position c.g.aStar q = rubanTubularLift c.g.R0 c.g.b p' :=
      c.activeCoordRotation_position m hχ p
    rw [hpos] at h
    have h' :
        (rubanFiniteCoreG_uv c.Γ c.g.aStar p'.2.1 p'.2.2 / rubanFiniteCoreJ c.g.R0 c.g.b p') •
          T.tangent c.g.aStar q =
          (2 * Real.pi) • c.omega (rubanTubularLift c.g.R0 c.g.b p') := by
      simpa only [p', c.activeCoordRotation_eq_phasePath] using h
    have h'' := congrArg (fun x : EulerSpace3 => (rubanFiniteCoreJ c.g.R0 c.g.b p' / (2 * Real.pi)) • x) h'
    simp only [smul_smul] at h''
    rw [show rubanFiniteCoreJ c.g.R0 c.g.b p' / (2 * Real.pi) * (2 * Real.pi) =
      rubanFiniteCoreJ c.g.R0 c.g.b p' by field_simp, hG] at h''
    rw [show rubanFiniteCoreJ c.g.R0 c.g.b p' / (2 * Real.pi) *
      (rubanFiniteCoreG_uv c.Γ c.g.aStar p.2.1 p.2.2 / rubanFiniteCoreJ c.g.R0 c.g.b p') =
      (2 * Real.pi)⁻¹ * rubanFiniteCoreG_uv c.Γ c.g.aStar p.2.1 p.2.2 by field_simp] at h''
    exact h''.symm
  · have hzero := rubanFiniteCoreG_uv_eq_zero_outside (Γ := c.Γ)
      c.g.haStar_pos (le_of_not_gt hin)
    have hzero' := hG.trans hzero
    have hω : c.omega (rubanTubularLift c.g.R0 c.g.b p') = 0 := by
      unfold RubanFiniteCoreFieldCertificate.omega
      have he := rubanFiniteCoreOmegaGlobal_eq_omegaParam_at_lift c.g (Γ := c.Γ) c.hχ'per
        p'.1 p'.2.1 p'.2.2 ha
      change rubanFiniteCoreOmegaGlobal c.g c.Γ c.χ (rubanTubularLift c.g.R0 c.g.b p') =
        rubanFiniteCoreOmegaParam c.g.R0 c.g.b (rubanFiniteCoreW c.Γ c.g.aStar c.χ) p' at he
      rw [he]
      have hw : rubanFiniteCoreW c.Γ c.g.aStar c.χ p' = 0 := by
        simp [rubanFiniteCoreW, hzero']
      simp [rubanFiniteCoreOmegaParam, hw]
    simp [hzero, hω]

/-- The actual field is the signed vector current of the Ruban strands.
The identity holds for all measurable test fields with Mathlib's Bochner
integral convention. -/
theorem strandTube_current_identity (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (F : EulerSpace3 → EulerSpace3) (hF : Measurable F) :
    (∫ x, ⟪F x, c.omega x⟫_ℝ) = c.Γ *
      ∫ q, ⟪F ((c.strandTube m hχ).position c.g.aStar q),
          (c.strandTube m hχ).tangent c.g.aStar q⟫_ℝ ∂(rubanStrandProfile c.g).samples := by
  let T := c.strandTube m hχ
  let k := 2 * Real.pi
  let f (q : Sample) := ⟪F (T.position c.g.aStar q), T.tangent c.g.aStar q⟫_ℝ
  have hpos : Continuous (T.position c.g.aStar) :=
    (T.core.continuous_position.comp continuous_snd).add (T.continuous_offset.const_smul c.g.aStar)
  have htan : Continuous (T.tangent c.g.aStar) :=
    (T.core.continuous_tangent.comp continuous_snd).add (T.continuous_offsetTangent.const_smul c.g.aStar)
  have htest : Measurable f :=
    continuous_inner.measurable.comp ((hF.comp hpos.measurable).prodMk htan.measurable)
  have hS : MeasurableSet (rubanFiniteCorePeriodDisk c.g) :=
    measurableSet_Ico.prod (closedDisk_isCompact c.g.haStar_pos.le).measurableSet
  change (∫ x, ⟪F x, c.omega x⟫_ℝ) = c.Γ * ∫ q, f q ∂(rubanStrandProfile c.g).samples
  rw [rubanStrandProfile_integral_samples c.g f htest]
  calc
    _ = ∫ x in rubanFiniteCoreSupportSet c.g, ⟪F x, c.omega x⟫_ℝ := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hω := rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_supportSet c.g c.Γ c.χ hx
        change c.omega x = 0 at hω
        rw [hω, inner_zero_right]) |>.symm
    _ = ∫ p in rubanFiniteCorePeriodDisk c.g,
        rubanFiniteCoreJ c.g.R0 c.g.b p *
          ⟪F (rubanTubularLift c.g.R0 c.g.b p), c.omega (rubanTubularLift c.g.R0 c.g.b p)⟫_ℝ :=
      rubanFiniteCore_integral_support_eq c.g _
    _ = ∫ p in rubanFiniteCorePeriodDisk c.g,
        rubanFiniteCoreJ c.g.R0 c.g.b (c.activeCoordRotation p) *
          ⟪F (rubanTubularLift c.g.R0 c.g.b (c.activeCoordRotation p)),
            c.omega (rubanTubularLift c.g.R0 c.g.b (c.activeCoordRotation p))⟫_ℝ :=
      rubanFiniteCore_integral_rotation_eq c.g (c.hχ.sub contDiff_const).neg _
    _ = ∫ p in rubanFiniteCorePeriodDisk c.g,
        (c.Γ * k⁻¹) * (rubanFiniteCoreG_uv 1 c.g.aStar p.2.1 p.2.2 * f (angularSample c.g p)) := by
      apply setIntegral_congr_fun hS
      intro p hp
      dsimp only
      rw [← real_inner_smul_right, c.omega_weighted_eq_tangent m hχ hp, real_inner_smul_right,
        ← c.activeCoordRotation_position m hχ]
      unfold rubanFiniteCoreG_uv rubanFiniteCoreG f k
      ring
    _ = _ := by
      rw [integral_const_mul, mul_assoc]
      rfl

/-- Apply the current identity to the Story 8 velocity using its exact curl. -/
theorem strandTube_representsCurrent (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) (t : ℝ) :
    RepresentsCurrent (rubanFiniteCoreTimeIndependentLift c.velocity) Set.univ t
      (c.strandTube m hχ) (rubanStrandProfile c.g) c.Γ c.g.aStar := by
  intro F hF
  simp only [setIntegral_univ, c.velocity_vorticity_eq_omega]
  have hVol : MeasurePreserving Helicity.fromCoordinates :=
    PiLp.volume_preserving_toLp (Fin 3)
  rw [hVol.integral_comp (Helicity.fromCoordinates.continuous.measurableEmbedding
    Helicity.fromCoordinates.injective)
    (fun x => ⟪F x, c.omega x⟫_ℝ)]
  exact c.strandTube_current_identity m hχ F hF

private theorem angularJacobian_continuous (g : RubanFiniteCoreGeometry) :
    Continuous (rubanFiniteCoreJ g.R0 g.b) := by
  have hD : Continuous (fun p : ℝ × ℝ × ℝ =>
      rubanFiniteCoreA g.R0 g.b p (1, 0, 0)) := by
    simp_rw [rubanFiniteCoreA_eq_fderiv g.hR0 g.hb0 g.hb1]
    exact ((rubanTubularMap_contDiff g.hR0 g.hb0 g.hb1).continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hT := (rubanUnitTangent_contDiff g.hR0 g.hb0 g.hb1).continuous.comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ × ℝ → ℝ))
  have hJ : rubanFiniteCoreJ g.R0 g.b =
      fun p => ⟪rubanUnitTangent g.R0 g.b p.1, rubanFiniteCoreA g.R0 g.b p (1, 0, 0)⟫_ℝ := by
    funext p
    rw [rubanFiniteCoreA, rubanTubularMapCLM_apply]
    simpa [rubanFiniteCoreJ] using
      (inner_unitTangent_tubularLongitudinal_eq_jacobianAngular g.hR0 g.hb0 g.hb1 (t := p.1)
        (u := p.2.1) (v := p.2.2)).symm
  rw [hJ]
  exact hT.inner hD

private theorem angularJacobian_lowerBound (g : RubanFiniteCoreGeometry)
    {p : ℝ × ℝ × ℝ} (hp : p.2 ∈ closedDisk g.aStar) :
    g.R0 * (2 * (1 - g.b)) * (0.6875 : ℝ) ≤ rubanFiniteCoreJ g.R0 g.b p := by
  have hv := rubanSpeedFactor_ge_two_one_sub (t := p.1) g.hb0 g.hb1
  have hr : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ g.aStar :=
    (Real.sqrt_le_iff).2 ⟨g.haStar_pos.le, hp⟩
  have hj := rubanTubularJacobianFactor_gt_amendmentF (t := p.1)
    g.hR0 g.hb_lo g.hb_hi g.haStar_pos.le g.aStar_lt_reach hr
  have hspeed : g.R0 * (2 * (1 - g.b)) ≤ rubanSpeed g.R0 g.b p.1 := by
    rw [rubanSpeed_eq_R0_speedFactor g.hR0.le]
    exact mul_le_mul_of_nonneg_left hv g.hR0.le
  exact mul_le_mul hspeed hj.le (by norm_num) (norm_nonneg _)

/-- The volume substitution gives a bounded spatial density on the
compact physical support of the same Ruban samples. -/
theorem strandTube_spatial_density_bound (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) :
    ∃ (R : ℝ) (K : ENNReal), K ≠ ⊤ ∧
      Measure.map ((c.strandTube m hχ).position c.g.aStar) (rubanStrandProfile c.g).samples ≤
        K • (volume : Measure EulerSpace3).restrict (Metric.closedBall 0 R) := by
  let T := c.strandTube m hχ
  let pos := T.position c.g.aStar
  let μ := (rubanStrandProfile c.g).samples
  let S := rubanFiniteCoreSupportSet c.g
  let D := rubanFiniteCorePeriodDisk c.g
  let B : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ closedDisk c.g.aStar
  let k := 2 * Real.pi
  let j := c.g.R0 * (2 * (1 - c.g.b)) * (0.6875 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  have hj : 0 < j := by dsimp [j]; positivity [c.g.hR0, sub_pos.mpr c.g.hb1]
  have hcompact := rubanFiniteCoreSupportSet_isCompact c.g
  obtain ⟨R, hR⟩ := hcompact.bddAbove_image continuous_norm.continuousOn
  have hBall : S ⊆ Metric.closedBall 0 R := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (mem_image_of_mem norm hx)
  have hDisk := closedDisk_isCompact c.g.haStar_pos.le
  obtain ⟨M, hM⟩ := hDisk.bddAbove_image (rubanStrandPlanarDensity_continuous c.g).continuousOn
  let L : ℝ := max M 0 / (k * j)
  have hL : 0 ≤ L := div_nonneg (le_max_right _ _) (mul_nonneg hk.le hj.le)
  refine ⟨R, ENNReal.ofReal L, ENNReal.ofReal_ne_top, ?_⟩
  have hBound : Measure.map pos μ ≤ ENNReal.ofReal L • (volume : Measure EulerSpace3).restrict S := by
    apply Measure.le_iff.2
    intro A hA
    have hpos : Continuous pos :=
      (T.core.continuous_position.comp continuous_snd).add (T.continuous_offset.const_smul c.g.aStar)
    let H : EulerSpace3 → ℝ := A.indicator (fun _ => 1)
    let Φ := rubanTubularLift c.g.R0 c.g.b ∘ c.activeCoordRotation
    have hRot : Continuous c.activeCoordRotation := continuous_iff_continuousAt.mpr fun p =>
      (rubanCoordRotation_hasFDerivAt (c.hχ.sub contDiff_const).neg
        p.1 p.2.1 p.2.2).continuousAt
    have hΦ : Continuous Φ :=
      (rubanTubularMap_contDiff c.g.hR0 c.g.hb0 c.g.hb1).continuous.comp hRot
    have hG : Measurable H := measurable_const.indicator hA
    have hPre := hΦ.measurable hA
    have hMap : (Measure.map pos μ).real A =
        k⁻¹ * ∫ p in D, rubanStrandPlanarDensity c.g p.2 * H (Φ p) := by
      rw [measureReal_def, Measure.map_apply hpos.measurable hA]
      change μ.real (pos ⁻¹' A) = _
      rw [← integral_indicator_one (hpos.measurable hA)]
      have hF : Measurable (fun q => H (pos q)) := hG.comp hpos.measurable
      change (∫ q, H (pos q) ∂(rubanStrandProfile c.g).samples) = _
      rw [rubanStrandProfile_integral_samples c.g _ hF]
      congr 1
      apply setIntegral_congr_fun (measurableSet_Ico.prod hDisk.measurableSet)
      intro p _
      change rubanFiniteCoreG_uv 1 c.g.aStar p.2.1 p.2.2 * H (pos (angularSample c.g p)) = _
      have he : pos (angularSample c.g p) = Φ p := c.activeCoordRotation_position m hχ p
      rw [he]
      rfl
    have hVol : ((volume : Measure EulerSpace3).restrict S).real A =
        ∫ p in D, rubanFiniteCoreJ c.g.R0 c.g.b (c.activeCoordRotation p) * H (Φ p) := by
      rw [← integral_indicator_one hA, rubanFiniteCore_integral_support_eq c.g]
      exact rubanFiniteCore_integral_rotation_eq c.g (c.hχ.sub contDiff_const).neg _
    have hDB : D ⊆ B := fun _ h => ⟨Ico_subset_Icc_self h.1, h.2⟩
    have hDc : MeasurableSet D := measurableSet_Ico.prod hDisk.measurableSet
    have hBc : IsCompact B := isCompact_Icc.prod hDisk
    have hρ : IntegrableOn (fun p : ℝ × ℝ × ℝ => rubanStrandPlanarDensity c.g p.2) D :=
      ((rubanStrandPlanarDensity_continuous c.g).comp continuous_snd).continuousOn.integrableOn_compact
        hBc |>.mono_set hDB
    have hJ : Continuous (rubanFiniteCoreJ c.g.R0 c.g.b ∘ c.activeCoordRotation) :=
      (angularJacobian_continuous c.g).comp hRot
    have hJi : IntegrableOn (rubanFiniteCoreJ c.g.R0 c.g.b ∘ c.activeCoordRotation) D :=
      hJ.continuousOn.integrableOn_compact hBc |>.mono_set hDB
    have hLe : (Measure.map pos μ).real A ≤ L * ((volume : Measure EulerSpace3).restrict S).real A := by
      rw [hMap, hVol, ← integral_const_mul, ← integral_const_mul]
      have hIρ : IntegrableOn (fun p => k⁻¹ * (rubanStrandPlanarDensity c.g p.2 * H (Φ p))) D := by
        apply ((hρ.indicator hPre).const_mul k⁻¹).congr
        apply Filter.Eventually.of_forall
        intro p
        by_cases hp : Φ p ∈ A <;> simp [H, hp, Set.indicator]
      have hIJ : IntegrableOn (fun p => L * (rubanFiniteCoreJ c.g.R0 c.g.b
          (c.activeCoordRotation p) * H (Φ p))) D := by
        apply ((hJi.indicator hPre).const_mul L).congr
        apply Filter.Eventually.of_forall
        intro p
        by_cases hp : Φ p ∈ A <;> simp [H, hp, Set.indicator]
      apply integral_mono_ae hIρ hIJ
      filter_upwards [ae_restrict_mem hDc] with p hp
      by_cases hpA : Φ p ∈ A
      · simp only [H, indicator_of_mem hpA, mul_one]
        have hρB := hM (mem_image_of_mem (rubanStrandPlanarDensity c.g) hp.2)
        have hJmin : j ≤ rubanFiniteCoreJ c.g.R0 c.g.b (c.activeCoordRotation p) :=
          angularJacobian_lowerBound c.g (by
            change (c.activeCoordRotation p).2.1 ^ 2 + (c.activeCoordRotation p).2.2 ^ 2 ≤ _
            rw [c.activeCoordRotation_radius_sq]
            exact hp.2)
        calc
          _ ≤ k⁻¹ * max M 0 := mul_le_mul_of_nonneg_left (hρB.trans (le_max_left _ _))
            (inv_nonneg.mpr hk.le)
          _ = L * j := by dsimp [L]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hJmin hL
      · simp [H, indicator_of_notMem hpA]
    have hm : (Measure.map pos μ) A ≠ ⊤ := by
      rw [Measure.map_apply hpos.measurable hA]
      exact measure_ne_top μ _
    have hv : ((volume : Measure EulerSpace3).restrict S) A ≠ ⊤ := by
      rw [Measure.restrict_apply hA]
      exact ne_top_of_le_ne_top hcompact.measure_lt_top.ne
        (measure_mono inter_subset_right)
    rw [Measure.smul_apply, smul_eq_mul, ← ENNReal.toReal_le_toReal hm
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv), ENNReal.toReal_mul, ENNReal.toReal_ofReal hL]
    exact hLe
  refine hBound.trans (Measure.le_iff'.2 fun A => ?_)
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr

private theorem inner_cross_cycle (e v k : EulerSpace3) :
    ⟪e, ThinTube.cross v k⟫_ℝ = ⟪ThinTube.cross k e, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The absolutely integrable strand kernel gives the same sampled velocity
as the volume Biot–Savart integral. -/
theorem strandTube_velocity_eq_induced (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (hAbs : Integrable (selfBiotSavartKernel (c.strandTube m hχ) c.g.aStar)
      ((rubanStrandProfile c.g).samples.prod (rubanStrandProfile c.g).samples)) :
    ∀ᵐ b ∂(rubanStrandProfile c.g).samples,
      c.velocity ((c.strandTube m hχ).position c.g.aStar b) =
        inducedVelocity (c.strandTube m hχ) (rubanStrandProfile c.g) c.Γ c.g.aStar
          ((c.strandTube m hχ).position c.g.aStar b) := by
  filter_upwards [hAbs.prod_left_ae] with b hb
  let T := c.strandTube m hχ
  let P := rubanStrandProfile c.g
  let x := T.position c.g.aStar b
  let V (y : EulerSpace3) := biotSavartKernel y (c.omega y) x
  let W (a : Sample) := biotSavartKernel (T.position c.g.aStar a) (T.tangent c.g.aStar a) x
  have hV : Integrable V := by
    apply ((c.velocity_integrand_integrable x).smul (4 * Real.pi)⁻¹).congr
    apply Filter.Eventually.of_forall
    intro y
    simp [V, biotSavartKernel, one_div, smul_smul, mul_assoc]
    congr 1
    ring
  have hW : Integrable W P.samples := hb
  change c.velocity x = c.Γ • ∫ a, W a ∂P.samples
  rw [c.velocity_eq_integral_biotSavartKernel]
  change (∫ y, V y) = c.Γ • ∫ a, W a ∂P.samples
  apply ext_inner_left ℝ
  intro e
  rw [real_inner_smul_right, ← integral_inner hV e, ← integral_inner hW e]
  let F y := ThinTube.cross (newtonKernel (x - y)) e
  have hF : Measurable F :=
    (crossCLM.flip e).continuous.measurable.comp
      (measurable_newtonKernel.comp (measurable_const.sub measurable_id))
  have hVc (y : EulerSpace3) : ⟪e, V y⟫_ℝ = ⟪F y, c.omega y⟫_ℝ := by
    dsimp only [V, F]
    rw [biotSavartKernel_eq_cross_newtonKernel, inner_cross_cycle]
  have hWc (a : Sample) : ⟪e, W a⟫_ℝ = ⟪F (T.position c.g.aStar a), T.tangent c.g.aStar a⟫_ℝ := by
    dsimp only [W, F]
    rw [biotSavartKernel_eq_cross_newtonKernel, inner_cross_cycle]
  simp_rw [hVc, hWc]
  exact c.strandTube_current_identity m hχ F hF

/-- The actual RC7 vorticity and Story 8 velocity meet the full T015
same-tube realization hypotheses for the concrete coherent strands. -/
theorem strandTube_selfRealization (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) (t : ℝ) :
    SelfRealization (rubanFiniteCoreTimeIndependentLift c.velocity) Set.univ t
      (c.strandTube m hχ) (rubanStrandProfile c.g) c.Γ c.g.aStar := by
  obtain ⟨R, K, hK, hD⟩ := c.strandTube_spatial_density_bound m hχ
  have hAbs := integrable_selfBiotSavart_of_spatial_density _ _ _ R hK hD
  exact SelfRealization.of_spatial_density c.velocity_continuous.measurable
    (c.strandTube_representsCurrent m hχ t) (c.strandTube_velocity_eq_induced m hχ hAbs) hK hD

/-- Exact whole-space helicity of the coherent integer-winding RC7 field.
The signed circulation enters twice, including the zero-circulation case. -/
theorem strandTube_total_helicity (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) (t : ℝ) :
    Helicity.total (rubanFiniteCoreTimeIndependentLift c.velocity) Set.univ t =
      c.Γ ^ 2 * ((m : ℝ) - 6) := by
  rw [total_eq_ribbonSelfHelicity (c.strandTube_selfRealization m hχ t)
    (rubanStrandProfile_measure_singleton c.g) (c.strandTube_coherentRibbon m hχ),
    c.strandRibbon_selfLinking_eq_winding_sub_six m hχ]

end RubanFiniteCoreFieldCertificate

/-- Exact helicity for the native RC7 phase. -/
theorem rubanFiniteCore_total_helicity_native (g : RubanFiniteCoreGeometry) (Γ t : ℝ) :
    Helicity.total (rubanFiniteCoreTimeIndependentLift
      (rubanFiniteCoreFieldCertificate_native g Γ).velocity) Set.univ t = Γ ^ 2 * (-6) := by
  simpa [rubanFiniteCoreFieldCertificate_native] using
    (rubanFiniteCoreFieldCertificate_native g Γ).strandTube_total_helicity 0 (by
      intro s
      simp [rubanFiniteCoreFieldCertificate_native]) t

/-- Exact helicity for angular winding m. -/
theorem rubanFiniteCore_total_helicity_angular (g : RubanFiniteCoreGeometry) (Γ t : ℝ) (m : ℤ) :
    Helicity.total (rubanFiniteCoreTimeIndependentLift
      (rubanFiniteCoreFieldCertificate_angular g Γ m).velocity) Set.univ t =
      Γ ^ 2 * ((m : ℝ) - 6) :=
  (rubanFiniteCoreFieldCertificate_angular g Γ m).strandTube_total_helicity m (by
    intro s
    simp only [rubanFiniteCoreFieldCertificate_angular, rubanAngularWindingPhase_eq_mul]
    ring) t

/-- Exact helicity for equal-arclength winding m. -/
theorem rubanFiniteCore_total_helicity_arclength (g : RubanFiniteCoreGeometry) (Γ t : ℝ) (m : ℤ) :
    Helicity.total (rubanFiniteCoreTimeIndependentLift
      (rubanFiniteCoreFieldCertificate_arclength g Γ m).velocity) Set.univ t =
      Γ ^ 2 * ((m : ℝ) - 6) :=
  (rubanFiniteCoreFieldCertificate_arclength g Γ m).strandTube_total_helicity m (by
    intro s
    simp only [rubanFiniteCoreFieldCertificate_arclength, rubanArclengthWindingPhase,
      rubanArclengthPhase_periodic_increment g.hb0 g.hb1]
    ring) t

end

end SST.FiniteCore

