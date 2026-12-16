import SST.FiniteCore.RubanFiniteCoreCirculation
import SST.Vorticity.FilamentLinking
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Measure

/-! # The transverse Ruban probability profile -/

namespace SST.FiniteCore

open MeasureTheory Set ThinTube
open scoped ContDiff InnerProductSpace

noncomputable section

/-- Unit-circulation density on the physical transverse plane. -/
def rubanStrandPlanarDensity (g : RubanFiniteCoreGeometry) (z : ℝ × ℝ) : ℝ :=
  rubanFiniteCoreG 1 g.aStar ((z.1 ^ 2 + z.2 ^ 2) / g.aStar ^ 2)

theorem rubanStrandPlanarDensity_continuous (g : RubanFiniteCoreGeometry) :
    Continuous (rubanStrandPlanarDensity g) :=
  (rubanFiniteCoreG_contDiff_xi 1 g.aStar).continuous.comp (by fun_prop)

private theorem planarDensity_nonneg (g : RubanFiniteCoreGeometry) (z : ℝ × ℝ) :
    0 ≤ rubanStrandPlanarDensity g z := by
  unfold rubanStrandPlanarDensity rubanFiniteCoreG
  exact mul_nonneg (by positivity) (rubanFiniteCoreFderiv_nonneg _)

private theorem planarDensity_eq_zero (g : RubanFiniteCoreGeometry) (z : ℝ × ℝ)
    (hz : g.aStar ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) : rubanStrandPlanarDensity g z = 0 :=
  rubanFiniteCoreG_eq_zero_of_one_le _ _
    ((le_div_iff₀ (by positivity [g.haStar_pos])).2 (by simpa using hz))

private theorem planarDensity_integrable (g : RubanFiniteCoreGeometry) :
    Integrable (rubanStrandPlanarDensity g) := by
  apply (rubanStrandPlanarDensity_continuous g).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc (-g.aStar) g.aStar ×ˢ Icc (-g.aStar) g.aStar)
    (isCompact_Icc.prod isCompact_Icc)
  intro z hz
  apply planarDensity_eq_zero
  by_contra! h
  apply hz
  exact ⟨⟨by nlinarith [g.haStar_pos, sq_nonneg z.2],
    by nlinarith [g.haStar_pos, sq_nonneg z.2]⟩,
    ⟨by nlinarith [g.haStar_pos, sq_nonneg z.1],
    by nlinarith [g.haStar_pos, sq_nonneg z.1]⟩⟩

private theorem planarDensity_integral (g : RubanFiniteCoreGeometry) :
    (∫ z, rubanStrandPlanarDensity g z) = 1 := by
  rw [← integral_comp_polarCoord_symm]
  let radial := fun r : ℝ => rubanFiniteCoreG 1 g.aStar (r ^ 2 / g.aStar ^ 2) * r
  change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 • rubanStrandPlanarDensity g (polarCoord.symm p)) = _
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, radial p.1 * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      change p.1 * rubanFiniteCoreG 1 g.aStar
        (((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) / g.aStar ^ 2) = _
      have h : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc
          _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [h]
      simp [radial, mul_comm]
    _ = (∫ r in Ioi (0 : ℝ), radial r) * (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul radial (fun _ : ℝ => 1) _ _
    _ = 1 := by
      have hr : (∫ r in Ioi (0 : ℝ), radial r) = ∫ r in (0 : ℝ)..g.aStar, radial r := by
        rw [intervalIntegral.integral_of_le g.haStar_pos.le]
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
        intro r hr
        have hle : g.aStar ≤ r := by
          by_contra! h
          exact hr.2 ⟨hr.1, h.le⟩
        have hz : (1 : ℝ) ≤ r ^ 2 / g.aStar ^ 2 :=
          (le_div_iff₀ (by positivity [g.haStar_pos])).2 (by nlinarith [g.haStar_pos])
        simp [radial, rubanFiniteCoreG_eq_zero_of_one_le _ _ hz]
      rw [hr, show (∫ r in (0 : ℝ)..g.aStar, radial r) = 1 / (2 * Real.pi) from
        rubanFiniteCoreG_integral_radial g 1]
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
      field_simp [Real.pi_ne_zero]
      ring

/-- Embed the physical transverse plane as the unit-scaled coordinate plane of labels. -/
def rubanStrandLabel (g : RubanFiniteCoreGeometry) (z : ℝ × ℝ) : EulerSpace3 :=
  WithLp.toLp 2 ![z.1 / g.aStar, z.2 / g.aStar, 0]

private theorem strandLabel_continuous (g : RubanFiniteCoreGeometry) :
    Continuous (rubanStrandLabel g) := by
  unfold rubanStrandLabel
  fun_prop

private theorem strandLabel_injective (g : RubanFiniteCoreGeometry) :
    Function.Injective (rubanStrandLabel g) := by
  intro u v huv
  apply Prod.ext
  · have h := congrArg (fun x : EulerSpace3 => x 0) huv
    exact (div_left_inj' g.haStar_pos.ne').mp h
  · have h := congrArg (fun x : EulerSpace3 => x 1) huv
    exact (div_left_inj' g.haStar_pos.ne').mp h

theorem rubanStrandLabel_norm_sq (g : RubanFiniteCoreGeometry) (z : ℝ × ℝ) :
    ‖rubanStrandLabel g z‖ ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / g.aStar ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [rubanStrandLabel, div_pow, add_div]

private def planarMeasure (g : RubanFiniteCoreGeometry) : Measure (ℝ × ℝ) :=
  volume.withDensity fun z => ENNReal.ofReal (rubanStrandPlanarDensity g z)

/-- The RC7 bump at unit circulation, pushed onto the unit disk of sample labels. -/
def rubanStrandProfile (g : RubanFiniteCoreGeometry) : Profile where
  measure := (planarMeasure g).map (rubanStrandLabel g)
  probability := ⟨by
    rw [Measure.map_apply (strandLabel_continuous g).measurable MeasurableSet.univ,
      preimage_univ, planarMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (planarDensity_integrable g)
        (Filter.Eventually.of_forall (planarDensity_nonneg g)), planarDensity_integral]
    simp⟩
  supported := by
    have H := (Metric.isClosed_closedBall (x := (0 : EulerSpace3)) (ε := 1)).measurableSet
    rw [ae_iff]
    change (planarMeasure g).map (rubanStrandLabel g) (Metric.closedBall 0 1)ᶜ = 0
    rw [Measure.map_apply (strandLabel_continuous g).measurable H.compl,
      planarMeasure, withDensity_apply _ ((strandLabel_continuous g).measurable H.compl)]
    rw [setLIntegral_eq_zero_iff ((strandLabel_continuous g).measurable H.compl)
      ((rubanStrandPlanarDensity_continuous g).measurable.ennreal_ofReal)]
    apply Filter.Eventually.of_forall
    intro z hz
    have hz' : 1 < ‖rubanStrandLabel g z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
    have hsq : 1 ≤ ‖rubanStrandLabel g z‖ ^ 2 := by nlinarith
    rw [rubanStrandLabel_norm_sq] at hsq
    have h := (le_div_iff₀ (by positivity [g.haStar_pos] : (0 : ℝ) < g.aStar ^ 2)).1 hsq
    simp [planarDensity_eq_zero g z (by simpa using h)]

/-- No label has positive mass, including labels outside the embedded plane. -/
theorem rubanStrandProfile_measure_singleton (g : RubanFiniteCoreGeometry) (a : EulerSpace3) :
    (rubanStrandProfile g).measure {a} = 0 := by
  change (planarMeasure g).map (rubanStrandLabel g) {a} = 0
  rw [Measure.map_apply (strandLabel_continuous g).measurable (measurableSet_singleton a)]
  have hsub : ((rubanStrandLabel g) ⁻¹' {a}).Subsingleton := by
    intro x hx y hy
    exact strandLabel_injective g ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)
  rcases hsub.eq_empty_or_singleton with h | ⟨z, h⟩
  · simp [h]
  · rw [h]
    exact (withDensity_absolutelyContinuous _ _) (measure_singleton z)

/-- The probability profile is carried by the transverse coordinate plane. -/
theorem rubanStrandProfile_ae_third_eq_zero (g : RubanFiniteCoreGeometry) :
    ∀ᵐ a ∂(rubanStrandProfile g).measure, a 2 = 0 := by
  change ∀ᵐ a ∂(planarMeasure g).map (rubanStrandLabel g), a 2 = 0
  have h : MeasurableSet {a : EulerSpace3 | a 2 = 0} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable measurable_const
  rw [ae_map_iff (strandLabel_continuous g).measurable.aemeasurable h]
  exact Filter.Eventually.of_forall fun _ => rfl

private abbrev angularPeriod : Set ℝ := Ico 0 (2 * Real.pi)

private theorem parameterMeasure_eq_scaled_angular :
    parameterMeasure = ENNReal.ofReal (2 * Real.pi)⁻¹ •
      (volume.restrict angularPeriod).map (fun t : ℝ => (2 * Real.pi)⁻¹ * t) := by
  let k := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  have hmap : (volume.restrict angularPeriod).map (fun t : ℝ => k⁻¹ * t) =
      ENNReal.ofReal k • volume.restrict (Ico 0 1) := by
    have hpre : (fun t : ℝ => k⁻¹ * t) ⁻¹' Ico 0 1 = angularPeriod := by
      ext t
      change 0 ≤ k⁻¹ * t ∧ k⁻¹ * t < 1 ↔ 0 ≤ t ∧ t < k
      rw [inv_mul_eq_div, div_nonneg_iff, div_lt_iff₀ hk, one_mul]
      simp [hk.le, not_le.mpr hk]
    rw [← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ico,
      Real.map_volume_mul_left (inv_ne_zero hk.ne'), inv_inv, abs_of_pos hk, Measure.restrict_smul]
  change parameterMeasure = ENNReal.ofReal k⁻¹ • _
  rw [hmap, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne',
    ENNReal.ofReal_one, one_smul]
  exact (restrict_Ico_eq_restrict_Icc (μ := volume) (a := 0) (b := 1)).symm

private theorem planarMeasure_eq_restrict_density (g : RubanFiniteCoreGeometry) :
    planarMeasure g = (volume.restrict (closedDisk g.aStar)).withDensity
      (fun z => ENNReal.ofReal (rubanStrandPlanarDensity g z)) := by
  have hD := (closedDisk_isCompact g.haStar_pos.le).measurableSet
  rw [← restrict_withDensity hD]
  apply (Measure.restrict_eq_self_of_ae_mem ?_).symm
  rw [ae_iff]
  change planarMeasure g (closedDisk g.aStar)ᶜ = 0
  rw [planarMeasure, withDensity_apply _ hD.compl,
    setLIntegral_eq_zero_iff hD.compl ((rubanStrandPlanarDensity_continuous g).measurable.ennreal_ofReal)]
  apply Filter.Eventually.of_forall
  intro z hz
  change ¬ z.1 ^ 2 + z.2 ^ 2 ≤ g.aStar ^ 2 at hz
  simp [planarDensity_eq_zero g z (le_of_lt (lt_of_not_ge hz))]

/-- Pull a measurable integral against the strand samples back to physical
transverse coordinates and one angular period. -/
theorem rubanStrandProfile_integral_samples (g : RubanFiniteCoreGeometry)
    (F : Sample → ℝ) (hF : Measurable F) :
    (∫ q, F q ∂(rubanStrandProfile g).samples) =
    (2 * Real.pi)⁻¹ *
      ∫ p in angularPeriod ×ˢ closedDisk g.aStar,
        rubanFiniteCoreG_uv 1 g.aStar p.2.1 p.2.2 * F (rubanStrandLabel g p.2, (2 * Real.pi)⁻¹ * p.1) := by
  let k := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  let μ : Measure ℝ := volume.restrict angularPeriod
  let ν := (planarMeasure g)
  let G (p : ℝ × (ℝ × ℝ)) := (rubanStrandLabel g p.2, k⁻¹ * p.1)
  have hS : SigmaFinite ν := by
    change SigmaFinite (volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (rubanStrandPlanarDensity g z)))
    infer_instance
  have hμ : SigmaFinite μ := inferInstance
  have hμ' : SFinite (ENNReal.ofReal k⁻¹ • μ) := inferInstance
  have hG : Measurable G :=
    ((strandLabel_continuous g).measurable.comp measurable_snd).prodMk (by fun_prop)
  have hMap : (rubanStrandProfile g).samples =
      ((ENNReal.ofReal k⁻¹ • μ).prod ν).map G := by
    rw [Profile.samples]
    change (ν.map (rubanStrandLabel g)).prod parameterMeasure = _
    rw [parameterMeasure_eq_scaled_angular, ← Measure.map_smul]
    rw [Measure.map_prod_map _ _ (strandLabel_continuous g).measurable (by fun_prop)]
    change _ = Measure.map ((Prod.map (rubanStrandLabel g) (fun t : ℝ => k⁻¹ * t)) ∘ Prod.swap) _
    rw [← Measure.map_map ((strandLabel_continuous g).measurable.prodMap (by fun_prop))
      measurable_swap, Measure.prod_swap]
  rw [hMap, integral_map hG.aemeasurable hF.aestronglyMeasurable,
    Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hk.le)]
  simp only [smul_eq_mul]
  congr 1
  change (∫ p, F (G p) ∂μ.prod (planarMeasure g)) = _
  rw [planarMeasure_eq_restrict_density, prod_withDensity_right
    ((rubanStrandPlanarDensity_continuous g).measurable.ennreal_ofReal)]
  change (∫ p, F (G p) ∂((μ.prod (volume.restrict (closedDisk g.aStar))).withDensity
    (fun p => (↑(Real.toNNReal (rubanStrandPlanarDensity g p.2)) : ENNReal)))) = _
  rw [integral_withDensity_eq_integral_smul]
  · simp only [NNReal.smul_def, Real.coe_toNNReal _ (planarDensity_nonneg g _), smul_eq_mul]
    dsimp only [μ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  · exact ((rubanStrandPlanarDensity_continuous g).measurable.comp measurable_snd).real_toNNReal

end

end SST.FiniteCore
