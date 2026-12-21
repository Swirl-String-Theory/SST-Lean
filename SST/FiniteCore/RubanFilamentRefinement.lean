import SST.FiniteCore.RubanStrandCurrent
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! # Finite filament refinement of the Ruban current

The finite currents use the masses of the fibres of a finite nearest-label map.
The map uses the same transverse profile at every resolution and is independent
of the spatial test field.
-/

namespace SST.FiniteCore.RubanFiniteCoreFieldCertificate

open Filter MeasureTheory Set ThinTube
open scoped BigOperators ContDiff InnerProductSpace Interval Topology

noncomputable section

variable (c : RubanFiniteCoreFieldCertificate)

private def transverseDisk : Set Space :=
  Metric.closedBall 0 1 ∩ {a | a 2 = 0}

private theorem transverseDisk_compact : IsCompact transverseDisk :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous continuous_const)

private theorem zero_mem_transverseDisk : 0 ∈ transverseDisk := by
  simp [transverseDisk]

/-- Quantize the transverse plane with finitely many labels of the unit disk.
The cells are the measurable fibres of this simple function. -/
def filamentLabels (n : ℕ) : SimpleFunc Space Space :=
  SimpleFunc.approxOn id measurable_id transverseDisk 0 zero_mem_transverseDisk n

private theorem filamentLabels_mem (n : ℕ) (a : Space) :
    filamentLabels n a ∈ transverseDisk :=
  SimpleFunc.approxOn_mem measurable_id zero_mem_transverseDisk n a

/-- Signed circulation of a rounded label, including the sign of the physical circulation. -/
def filamentWeight (n : ℕ) (a : Space) : ℝ :=
  c.Γ * (rubanStrandProfile c.g).measure.real ((filamentLabels n) ⁻¹' {a})

private theorem integral_quantized (P : Profile) (n : ℕ) (f : Space → ℝ) :
    (∫ a, f (filamentLabels n a) ∂P.measure) =
      ∑ a ∈ (filamentLabels n).range, P.measure.real ((filamentLabels n) ⁻¹' {a}) * f a := by
  classical
  let ψ := filamentLabels n
  let cell (a : Space) := ψ ⁻¹' {a}
  have hcell (a : Space) : MeasurableSet (cell a) := ψ.measurableSet_preimage _
  have hintegrable (a : Space) : Integrable ((cell a).indicator (fun _ => f a)) P.measure :=
    (integrable_const _).indicator (hcell a)
  have hpoint (x : Space) :
      f (ψ x) = ∑ a ∈ ψ.range, (cell a).indicator (fun _ => f a) x := by
    rw [Finset.sum_eq_single (ψ x)]
    · simp [cell]
    · intro a _ ha
      simp [cell, Ne.symm ha]
    · exact fun h => (h (SimpleFunc.mem_range_self ψ x)).elim
  change (∫ x, f (ψ x) ∂P.measure) = _
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun a _ => hintegrable a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (hcell a), setIntegral_const, smul_eq_mul]

/-- The finite filament current preserves the signed total circulation exactly. -/
theorem filamentWeights_sum (n : ℕ) :
    ∑ a ∈ (filamentLabels n).range, c.filamentWeight n a = c.Γ := by
  simp only [filamentWeight, ← Finset.mul_sum]
  have h := integral_quantized (rubanStrandProfile c.g) n (fun _ => 1)
  have hmass : (rubanStrandProfile c.g).measure.real univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  simp only [integral_const, hmass, one_smul, mul_one] at h
  rw [← h, mul_one]

/-- Every retained label gives a closed Ruban filament. -/
theorem filament_closed (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {n : ℕ} {a : Space} (ha : a ∈ (filamentLabels n).range) :
    (c.strandTube m hχ).position c.g.aStar (a, 0) =
      (c.strandTube m hχ).position c.g.aStar (a, 1) := by
  obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp ha
  exact (c.strandTube m hχ).strand_closed _ (filamentLabels_mem n x).1

private def strandTest (T : Tube) (r : ℝ) (F : Space → Space) (q : Sample) : ℝ :=
  ⟪F (T.position r q), T.tangent r q⟫_ℝ

private theorem strandTest_continuous (T : Tube) (r : ℝ) {F : Space → Space}
    (hF : Continuous F) : Continuous (strandTest T r F) := by
  exact (hF.comp ((T.core.continuous_position.comp continuous_snd).add
    (T.continuous_offset.const_smul r))).inner
      ((T.core.continuous_tangent.comp continuous_snd).add
        (T.continuous_offsetTangent.const_smul r))

/-- Sum of oriented filament integrals with the exact profile masses as weights. -/
def finiteFilamentCurrent (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (n : ℕ) (F : Space → Space) : ℝ :=
  ∑ a ∈ (filamentLabels n).range, c.filamentWeight n a *
    ∫ s, strandTest (c.strandTube m hχ) c.g.aStar F (a, s) ∂parameterMeasure

/-- The finite closed-filament currents converge weakly to the actual Ruban vorticity.
Continuity of the spatial test suffices because the label and parameter support is compact. -/
theorem finiteFilamentCurrent_tendsto (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {F : Space → Space} (hF : Continuous F) :
    Tendsto (fun n => c.finiteFilamentCurrent m hχ n F) atTop
      (𝓝 (∫ x, ⟪F x, c.omega x⟫_ℝ)) := by
  let P := rubanStrandProfile c.g
  let f := strandTest (c.strandTube m hχ) c.g.aStar F
  have hf : Continuous f := strandTest_continuous _ _ hF
  let g (a : Space) := ∫ s, f (a, s) ∂parameterMeasure
  have hg : Continuous g := by
    exact continuous_parametric_integral_of_continuous (f := fun a s => f (a, s))
      hf (s := parameterInterval) isCompact_Icc
  have hs : ∀ᵐ a ∂P.measure, a ∈ transverseDisk := by
    filter_upwards [P.supported, rubanStrandProfile_ae_third_eq_zero c.g] with a ha hz
    exact ⟨ha, hz⟩
  obtain ⟨M, hM⟩ := transverseDisk_compact.bddAbove_image hg.norm.continuousOn
  have hlim : Tendsto (fun n => ∫ a, g (filamentLabels n a) ∂P.measure) atTop
      (𝓝 (∫ a, g a ∂P.measure)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · intro n
      exact (hg.measurable.comp (filamentLabels n).measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Filter.Eventually.of_forall fun a => hM (mem_image_of_mem _ (filamentLabels_mem n a))
    · filter_upwards [hs] with a ha
      exact (hg.continuousAt.tendsto).comp
        (SimpleFunc.tendsto_approxOn measurable_id zero_mem_transverseDisk (subset_closure ha))
  have hf_int : Integrable f P.samples := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Space) 1).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image hf.norm.continuousOn
    apply Integrable.of_bound hf.aestronglyMeasurable B
    filter_upwards [P.ae_mem_sampleSet] with q hq
    exact hB (mem_image_of_mem _ hq)
  rw [c.strandTube_current_identity m hχ F hF.measurable]
  change Tendsto (fun n => c.finiteFilamentCurrent m hχ n F) atTop
    (𝓝 (c.Γ * ∫ q, f q ∂P.samples))
  rw [Profile.samples, integral_prod f hf_int]
  have heq (n : ℕ) : c.finiteFilamentCurrent m hχ n F =
      c.Γ * ∫ a, g (filamentLabels n a) ∂P.measure := by
    rw [integral_quantized, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [filamentWeight, mul_assoc]
    rfl
  simpa only [heq] using tendsto_const_nhds.mul hlim

/-- A finite collection of closed filament currents vanishes on gradient tests. -/
theorem finiteFilamentCurrent_gradient_eq_zero (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (n : ℕ) {φ : Space → ℝ} {F : Space → Space} (hF : Continuous F)
    (hφ : ∀ x, HasFDerivAt φ ((innerSL ℝ) (F x)) x) :
    c.finiteFilamentCurrent m hχ n F = 0 := by
  unfold finiteFilamentCurrent
  apply Finset.sum_eq_zero
  intro a ha
  let T := c.strandTube m hχ
  have haBall : a ∈ Metric.closedBall (0 : Space) 1 := by
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp ha
    exact (filamentLabels_mem n x).1
  have hd (s : ℝ) (hs : s ∈ [[(0 : ℝ), 1]]) :
      HasDerivAt (fun t => φ (T.position c.g.aStar (a, t)))
        (strandTest T c.g.aStar F (a, s)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    exact (hφ _).comp_hasDerivAt s (T.strand_hasDerivAt _ ⟨haBall, hs⟩)
  have hc : Continuous (fun s => strandTest T c.g.aStar F (a, s)) :=
    (strandTest_continuous T _ hF).comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [← c.filament_closed m hχ ha, sub_self] at h
  have hclosed : (∫ s, strandTest T c.g.aStar F (a, s) ∂parameterMeasure) = 0 := by
    rw [parameterMeasure, parameterInterval,
      ← restrict_Ioc_eq_restrict_Icc (μ := volume) (a := (0 : ℝ)) (b := 1),
      ← intervalIntegral.integral_of_le zero_le_one]
    exact h
  rw [hclosed, mul_zero]

/-- Weak convergence specializes to every component of convolution with a fixed
continuous kernel. The pairing is pointwise at the specified spatial point. -/
theorem finiteFilamentCurrent_kernel_tendsto (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {K : Space → ℝ} (hK : Continuous K) (x v : Space) :
    Tendsto (fun n => c.finiteFilamentCurrent m hχ n (fun y => K (x - y) • v)) atTop
      (𝓝 (∫ y, K (x - y) * ⟪v, c.omega y⟫_ℝ)) := by
  have htest : Continuous (fun y : Space => K (x - y) • v) :=
    (hK.comp (continuous_const.sub continuous_id)).smul continuous_const
  simpa only [real_inner_smul_left] using c.finiteFilamentCurrent_tendsto m hχ htest

/-- Normal-circle parameterization of an oriented Ruban meridian. -/
def meridian (t r θ : ℝ) : Space :=
  rubanTubularMap c.g.R0 c.g.b t (r * Real.cos θ) (r * Real.sin θ)

private theorem polar_sq (r θ : ℝ) :
    (r * Real.cos θ)^2 + (r * Real.sin θ)^2 = r^2 := by
  linear_combination r^2 * Real.cos_sq_add_sin_sq θ

/-- A strict exterior meridian avoids the entire compact certified support set. -/
theorem meridian_not_mem_support (t r θ : ℝ) (hr : c.g.aStar < r)
    (hra : r < c.g.a) :
    c.meridian t r θ ∉ rubanFiniteCoreSupportSet c.g := by
  rintro ⟨⟨q, u, v⟩, huv, hq⟩
  have hsmall : u^2 + v^2 ≤ c.g.aStar^2 := huv
  have hinner : (u, v) ∈ openDisk c.g.a :=
    hsmall.trans_lt ((sq_lt_sq₀ c.g.haStar_pos.le c.g.a_pos.le).2 c.g.haStar_lt_a)
  have houter : (r * Real.cos θ, r * Real.sin θ) ∈ openDisk c.g.a := by
    change (r * Real.cos θ)^2 + (r * Real.sin θ)^2 < c.g.a^2
    rw [polar_sq]
    exact (sq_lt_sq₀ (c.g.haStar_pos.trans hr).le c.g.a_pos.le).2 hra
  have heq : rubanTubularMapCircle c.g.R0 c.g.b q u v =
      rubanTubularMapCircle c.g.R0 c.g.b (t : AddCircle (2 * Real.pi))
        (r * Real.cos θ) (r * Real.sin θ) := by
    simpa [meridian, rubanTubularMapCircle_coe] using hq
  obtain ⟨_, hu, hv⟩ := rubanTubularMapCircle_injective
    c.g.hR0 c.g.hb0_ne c.g.hb_lo c.g.hb_hi c.g.hadm _ _ _ _ _ _ hinner houter heq
  rw [hu, hv, polar_sq] at hsmall
  exact (not_le_of_gt ((sq_lt_sq₀ c.g.haStar_pos.le (c.g.haStar_pos.trans hr).le).2 hr)) hsmall

/-- Each retained filament meets every complete normal disk once per half-open
longitudinal period. Its tubular longitude is increasing in the strand parameter. -/
theorem filament_crosses_meridionalDisk_once (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {n : ℕ} {a : Space} (ha : a ∈ (filamentLabels n).range)
    {t r : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) (hr : c.g.aStar < r) (hra : r < c.g.a) :
    ∃! s : ℝ, s ∈ Ico 0 1 ∧ ∃ uv ∈ openDisk r,
      (c.strandTube m hχ).position c.g.aStar (a, s) =
        rubanTubularMap c.g.R0 c.g.b t uv.1 uv.2 := by
  let k := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  let z (s : ℝ) := rubanFiniteCorePhasePath c.χ 0
    ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩ (k * s)
  have haBall : ‖a‖ ≤ 1 := by
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp ha
    simpa [Metric.mem_closedBall, dist_zero_right] using (filamentLabels_mem n x).1
  have hz (s : ℝ) : ((z s).re, (z s).im) ∈ openDisk r := by
    have hsq : a 0 ^ 2 + a 1 ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (norm_nonneg a) zero_le_one).2 haBall
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      nlinarith [sq_nonneg (a 2)]
    have hphase : Complex.normSq (Complex.exp
        (((c.χ (k * s) - c.χ 0 : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hrad : Complex.normSq (z s) ≤ c.g.aStar^2 := by
      unfold z rubanFiniteCorePhasePath
      rw [mul_comm Complex.I, Complex.normSq_mul, hphase, mul_one, Complex.normSq_apply]
      calc
        _ = c.g.aStar ^ 2 * (a 0 ^ 2 + a 1 ^ 2) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hsq (sq_nonneg c.g.aStar)
    change (z s).re^2 + (z s).im^2 < r^2
    rw [pow_two, pow_two, ← Complex.normSq_apply]
    exact hrad.trans_lt ((sq_lt_sq₀ c.g.haStar_pos.le (c.g.haStar_pos.trans hr).le).2 hr)
  have hsection (u v : ℝ) (h : (u, v) ∈ openDisk r) : (u, v) ∈ openDisk c.g.a :=
    (show u^2 + v^2 < r^2 from h).trans
      ((sq_lt_sq₀ (c.g.haStar_pos.trans hr).le c.g.a_pos.le).2 hra)
  have hparam {s : ℝ} (hs : s ∈ Ico 0 1) : k * s ∈ Ico 0 k :=
    ⟨mul_nonneg hk.le hs.1, by simpa using mul_lt_mul_of_pos_left hs.2 hk⟩
  refine ⟨t / k, ⟨⟨div_nonneg ht.1 hk.le, (div_lt_one hk).2 ht.2⟩,
    ⟨_, hz (t / k), ?_⟩⟩, ?_⟩
  · rw [c.strandTube_position_eq_phasePath m hχ]
    change rubanTubularMap c.g.R0 c.g.b (k * (t / k)) (z (t / k)).re (z (t / k)).im = _
    rw [mul_div_cancel₀ _ hk.ne']
  · rintro s ⟨hs, ⟨⟨u, v⟩, huv, heq⟩⟩
    rw [c.strandTube_position_eq_phasePath m hχ] at heq
    change rubanTubularMap c.g.R0 c.g.b (k * s) (z s).re (z s).im =
      rubanTubularMap c.g.R0 c.g.b t u v at heq
    have hh := rubanTubularMap_injOn_period_disk c.g.hR0 c.g.hb0_ne c.g.hb_lo c.g.hb_hi c.g.hadm
      _ _ _ _ _ _ (hparam hs) ht (hsection _ _ (hz s)) (hsection _ _ huv) heq
    exact (eq_div_iff hk.ne').2 (by simpa [mul_comm] using hh.1)

private theorem omega_meridian_eq_zero (t r θ : ℝ) (hr : c.g.aStar ≤ r)
    (hra : r < c.g.a) : c.omega (c.meridian t r θ) = 0 := by
  let u := r * Real.cos θ
  let v := r * Real.sin θ
  have hpos : 0 ≤ r := c.g.haStar_pos.le.trans hr
  have huv : (u, v) ∈ openDisk c.g.a := by
    change (r * Real.cos θ)^2 + (r * Real.sin θ)^2 < c.g.a^2
    rw [polar_sq]
    exact (sq_lt_sq₀ hpos c.g.a_pos.le).2 hra
  have hout : c.g.aStar^2 ≤ u^2 + v^2 := by
    change c.g.aStar^2 ≤ (r * Real.cos θ)^2 + (r * Real.sin θ)^2
    rw [polar_sq]
    exact (sq_le_sq₀ c.g.haStar_pos.le hpos).2 hr
  change rubanFiniteCoreOmegaGlobal c.g c.Γ c.χ
    (rubanTubularMap c.g.R0 c.g.b t u v) = 0
  rw [rubanFiniteCoreOmegaGlobal_eq_omegaParam_at_lift c.g c.hχ'per t u v huv]
  have hzero := rubanFiniteCoreG_uv_eq_zero_outside (Γ := c.Γ) c.g.haStar_pos hout
  have hw : rubanFiniteCoreW c.Γ c.g.aStar c.χ (t, u, v) = 0 := by
    simp [rubanFiniteCoreW, hzero]
  simp [rubanFiniteCoreOmegaParam, hw]

/-- Every full meridian strictly outside the compact strand support and inside the
certified tube has circulation equal to the exact total signed filament weight. -/
theorem finiteFilament_meridionalCirculation (n : ℕ) (t r : ℝ)
    (hr : c.g.aStar < r) (hra : r < c.g.a) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪c.velocity (c.meridian t r θ),
        r • polarTan (rubanTorusNormal t) (rubanBinormal c.g.R0 c.g.b t) θ⟫_ℝ) =
      ∑ a ∈ (filamentLabels n).range, c.filamentWeight n a := by
  have hu : ContDiff ℝ 1 c.velocity := c.velocity_contDiff.of_le (by simp)
  rw [c.filamentWeights_sum]
  simp only [meridian, rubanTubularMap_polar]
  rw [circulation_polar_eq_curl_flux hu 0, rubanTorusNormal_cross_binormal]
  simp_rw [← rubanTubularMap_polar, velocity_vorticity_eq_omega]
  rw [← c.circulation_eq_Gamma t]
  apply intervalIntegral.integral_congr
  intro θ _
  let f (s : ℝ) := ⟪c.omega (c.meridian t s θ), rubanUnitTangent c.g.R0 c.g.b t⟫_ℝ * s
  change (∫ s in (0 : ℝ)..r, f s) = ∫ s in (0 : ℝ)..c.g.aStar, f s
  have hf : Continuous f := by
    unfold f meridian
    exact ((c.omega_contDiff.continuous.comp
      ((rubanTubularMap_contDiff c.g.hR0 c.g.hb0 c.g.hb1).continuous.comp
        (show Continuous (fun s : ℝ => (t, s * Real.cos θ, s * Real.sin θ)) by fun_prop))).inner
      continuous_const).mul continuous_id
  have hz : (∫ s in c.g.aStar..r, f s) = 0 := by
    calc
      _ = ∫ _s in c.g.aStar..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hr.le] at hs
        simp [f, c.omega_meridian_eq_zero t s θ hs.1 (hs.2.trans_lt hra)]
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 c.g.aStar) (hf.intervalIntegrable c.g.aStar r), hz, add_zero]

/-- A nonzero meridional period obstructs a scalar potential on the exterior.
It suffices that the potential have the asserted derivative along the loop. -/
theorem meridian_not_exact (t r : ℝ) (hr : c.g.aStar < r) (hra : r < c.g.a)
    (hΓ : c.Γ ≠ 0) :
    ¬ ∃ φ : Space → ℝ, ∀ θ ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasFDerivAt φ ((innerSL ℝ) (c.velocity (c.meridian t r θ))) (c.meridian t r θ) := by
  rintro ⟨φ, hφ⟩
  have hloop : c.meridian t r (2 * Real.pi) = c.meridian t r 0 := by
    simp [meridian, Real.cos_two_pi, Real.sin_two_pi]
  have hd (θ : ℝ) (hθ : θ ∈ [[(0 : ℝ), 2 * Real.pi]]) :
      HasDerivAt (fun s => φ (c.meridian t r s))
        ⟪c.velocity (c.meridian t r θ),
          r • polarTan (rubanTorusNormal t) (rubanBinormal c.g.R0 c.g.b t) θ⟫_ℝ θ :=
    (hφ θ hθ).comp_hasDerivAt θ (hasDerivAt_rubanCrossSectionLoop _ _ _ _ _)
  have hp : Continuous (c.meridian t r) := by
    change Continuous (fun θ => rubanTubularMap c.g.R0 c.g.b t (r * Real.cos θ) (r * Real.sin θ))
    simp only [rubanTubularMap_polar, polarDir]
    fun_prop
  have hi : Continuous (fun θ =>
      ⟪c.velocity (c.meridian t r θ),
        r • polarTan (rubanTorusNormal t) (rubanBinormal c.g.R0 c.g.b t) θ⟫_ℝ) :=
    (c.velocity_contDiff.continuous.comp hp).inner
      ((continuous_polarTan (rubanTorusNormal t) (rubanBinormal c.g.R0 c.g.b t)).const_smul r)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hi.intervalIntegrable 0 (2 * Real.pi))
  rw [hloop, sub_self, c.finiteFilament_meridionalCirculation 0 t r hr hra,
    c.filamentWeights_sum] at h
  exact hΓ h

end

end SST.FiniteCore.RubanFiniteCoreFieldCertificate
