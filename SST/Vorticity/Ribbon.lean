import SST.Vorticity.LinkingInvariance

namespace SST.ThinTube

open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Matrix Topology

noncomputable section

/-- A closed regular centerline with a closed unit normal field. The simplicity condition
identifies only the two labels of the seam. Smoothness is imposed where it is used. -/
structure Ribbon where
  core : Core
  normal : Core
  regular : ∀ s ∈ parameterInterval, core.tangent s ≠ 0
  unit : ∀ s ∈ parameterInterval, ‖normal.position s‖ = 1
  orthogonal : ∀ s ∈ parameterInterval, ⟪core.tangent s, normal.position s⟫_ℝ = 0
  simple : ∀ s ∈ parameterInterval, ∀ t ∈ parameterInterval, core.position s = core.position t →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

/-- The edge displaced along the normal, with the same label orientation. -/
def Ribbon.pushOff (R : Ribbon) (ε : ℝ) : Core where
  position := fun s => R.core.position s + ε • R.normal.position s
  tangent := fun s => R.core.tangent s + ε • R.normal.tangent s
  continuous_position := R.core.continuous_position.add (R.normal.continuous_position.const_smul ε)
  continuous_tangent := R.core.continuous_tangent.add (R.normal.continuous_tangent.const_smul ε)
  hasDerivAt := fun s hs => (R.core.hasDerivAt s hs).add ((R.normal.hasDerivAt s hs).const_smul ε)
  closed := by rw [R.core.closed, R.normal.closed]

@[simp] theorem Ribbon.pushOff_zero (R : Ribbon) : R.pushOff 0 = R.core := by
  cases R with
  | mk C N hR hUnit hOrth hSimple =>
    cases C
    simp [pushOff]

def Ribbon.selfLinking (R : Ribbon) (ε : ℝ) : ℝ := gaussLinking R.core (R.pushOff ε)

/-- The Gauss self-integrand uses the centerline twice. Integrability across the
diagonal is a separate analytical obligation for the writhe integral. -/
def writhe (C : Core) : ℝ := gaussLinking C C

def Ribbon.twistDensity (R : Ribbon) (s : ℝ) : ℝ :=
  let T := ‖R.core.tangent s‖⁻¹ • R.core.tangent s
  (T.ofLp ⬝ᵥ ((R.normal.position s).ofLp ⨯₃ (R.normal.tangent s).ofLp)) / (2 * Real.pi)

def Ribbon.twist (R : Ribbon) : ℝ := ∫ s, R.twistDensity s ∂parameterMeasure

/-- The normal-frame orientation agrees with the T011 Gauss-kernel convention.
At coincident labels the finite-width integrand has an exact inverse-width term. -/
theorem Ribbon.kernel_at_equal_labels (R : Ribbon) {ε s : ℝ}
    (hε : 0 < ε) (hs : s ∈ parameterInterval) :
    coreKernel R.core (R.pushOff ε) (s, s) =
      ‖R.core.tangent s‖ * R.twistDensity s / (2 * ε) := by
  have hr : ‖R.core.tangent s‖ ≠ 0 := norm_ne_zero_iff.mpr (R.regular s hs)
  have diff : R.core.position s - (R.core.position s + ε • R.normal.position s) =
      -(ε • R.normal.position s) := by abel
  rw [coreKernel, gaussKernel_eq_triple]
  change (((R.core.position s - (R.core.position s + ε • R.normal.position s)).ofLp) ⬝ᵥ
      ((R.core.tangent s).ofLp ⨯₃ (R.core.tangent s + ε • R.normal.tangent s).ofLp)) /
      (4 * Real.pi * ‖R.core.position s - (R.core.position s + ε • R.normal.position s)‖ ^ 3) = _
  rw [diff, norm_neg, norm_smul, Real.norm_of_nonneg hε.le, R.unit s hs, mul_one]
  unfold twistDensity
  simp only [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hε.ne', hr]
  ring

/-- T013 makes self-linking independent of the width throughout a disjoint interval. -/
theorem Ribbon.selfLinking_eq_of_widths (R : Ribbon) {times : Set ℝ} {a b : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hC : ContDiff ℝ 2 R.core.position) (hN : ContDiff ℝ 2 R.normal.position)
    (hDisjoint : DisjointCoreMotion (fun _ => R.core) R.pushOff times)
    (ha : a ∈ times) (hb : b ∈ times) : R.selfLinking b = R.selfLinking a := by
  have hc : ContDiff ℝ 2 (coreMotion fun _ => R.core) := hC.comp contDiff_snd
  have he : ContDiff ℝ 2 (coreMotion R.pushOff) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ => R.core.position q.2 + q.1 • R.normal.position q.2)
    exact (hC.comp contDiff_snd).add (contDiff_fst.smul (hN.comp contDiff_snd))
  change gaussLinking R.core (R.pushOff b) = gaussLinking R.core (R.pushOff a)
  exact gaussLinking_eq_of_smooth_deformation (C := fun _ => R.core) (D := R.pushOff)
    (labels₁ := univ) (labels₂ := univ) hTimes hConnected isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hc.contDiffOn he.contDiffOn hDisjoint ha hb

theorem Ribbon.selfLinking_eq_degree (R : Ribbon) {ε δ : ℝ}
    (h : Separated R.core (R.pushOff ε) δ) (data : GaussDegreeData R.core (R.pushOff ε)) :
    R.selfLinking ε = (data.degree : ℝ) :=
  gaussLinking_eq_degree h data

/-- Cut away the periodic diagonal, including its appearances at the two corners. -/
def ribbonOffDiagonal (d : ℝ) : Set Parameters :=
  parameterSquare ∩ {z | d ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ 1 - d}

private theorem isCompact_ribbonOffDiagonal (d : ℝ) : IsCompact (ribbonOffDiagonal d) := by
  have hc : Continuous (fun z : Parameters => |z.1 - z.2|) :=
    (continuous_fst.sub continuous_snd).abs
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))

private theorem Ribbon.ne_of_mem_offDiagonal (R : Ribbon) {d : ℝ} (hd : 0 < d)
    {z : Parameters} (hz : z ∈ ribbonOffDiagonal d) : R.core.position z.1 ≠ R.core.position z.2 := by
  intro heq
  rcases R.simple z.1 hz.1.1 z.2 hz.1.2 heq with he | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hlo := hz.2.1
    rw [he, sub_self, abs_zero] at hlo
    exact hd.not_ge hlo
  · have hhi := hz.2.2
    rw [hl, hr, zero_sub, abs_neg, abs_one] at hhi
    linarith
  · have hhi := hz.2.2
    rw [hl, hr, sub_zero, abs_one] at hhi
    linarith

theorem continuousAt_coreKernel {C D : Core} {z : Parameters}
    (h : C.position z.1 ≠ D.position z.2) : ContinuousAt (coreKernel C D) z := by
  have hArgs : Continuous (fun z : Parameters => (C.position z.1, C.tangent z.1, D.position z.2)) :=
    (C.continuous_position.comp continuous_fst).prodMk
      ((C.continuous_tangent.comp continuous_fst).prodMk (D.continuous_position.comp continuous_snd))
  exact ((continuousAt_biotSavartKernel _ h).comp hArgs.continuousAt).inner
    (D.continuous_tangent.comp continuous_snd).continuousAt

private theorem integrable_coreKernel {C D : Core} {δ : ℝ} (h : Separated C D δ) :
    Integrable (coreKernel C D) parameterArea := by
  have : IsProbabilityMeasure parameterArea := by unfold parameterArea; infer_instance
  rw [← Measure.restrict_eq_self_of_ae_mem ae_parameterSquare]
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
  intro z hz
  apply (continuousAt_coreKernel ?_).continuousWithinAt
  intro he
  have hh := h.2 z.1 hz.1 z.2 hz.2
  rw [he, sub_self, norm_zero] at hh
  exact h.1.not_ge hh

private theorem Ribbon.continuousAt_movingKernel (R : Ribbon) {q : ℝ × Parameters}
    (h : R.core.position q.2.1 ≠ (R.pushOff q.1).position q.2.2) :
    ContinuousAt (fun q : ℝ × Parameters => coreKernel R.core (R.pushOff q.1) q.2) q := by
  have hs : Continuous (fun q : ℝ × Parameters => q.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun q : ℝ × Parameters => q.2.2) := continuous_snd.comp continuous_snd
  have hp : Continuous (fun q : ℝ × Parameters => (R.pushOff q.1).position q.2.2) :=
    (R.core.continuous_position.comp ht).add (continuous_fst.smul (R.normal.continuous_position.comp ht))
  have hv : Continuous (fun q : ℝ × Parameters => (R.pushOff q.1).tangent q.2.2) :=
    (R.core.continuous_tangent.comp ht).add (continuous_fst.smul (R.normal.continuous_tangent.comp ht))
  have hargs : Continuous (fun q : ℝ × Parameters =>
      (R.core.position q.2.1, R.core.tangent q.2.1, (R.pushOff q.1).position q.2.2)) :=
    (R.core.continuous_position.comp hs).prodMk ((R.core.continuous_tangent.comp hs).prodMk hp)
  exact ((continuousAt_biotSavartKernel _ h).comp hargs.continuousAt).inner hv.continuousAt

/-- At each positive cutoff the off-diagonal ribbon integral tends to the corresponding
truncation of the Gauss self-integral. Compactness gives a width-independent bound. -/
theorem Ribbon.tendsto_offDiagonal (R : Ribbon) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε => ∫ z in ribbonOffDiagonal d, coreKernel R.core (R.pushOff ε) z ∂parameterArea)
      (𝓝 0) (𝓝 (∫ z in ribbonOffDiagonal d, coreKernel R.core R.core z ∂parameterArea)) := by
  let K := ribbonOffDiagonal d
  let F (q : ℝ × Parameters) := coreKernel R.core (R.pushOff q.1) q.2
  have hK : IsCompact K := isCompact_ribbonOffDiagonal d
  have hArgs : Continuous (fun z : Parameters => ‖R.core.position z.1 - R.core.position z.2‖) :=
    ((R.core.continuous_position.comp continuous_fst).sub
      (R.core.continuous_position.comp continuous_snd)).norm
  have hMin : ∃ ρ > 0, ∀ z ∈ K, ρ ≤ ‖R.core.position z.1 - R.core.position z.2‖ := by
    by_cases h : K.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h hArgs.continuousOn
      exact ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr (R.ne_of_mem_offDiagonal hd hz)), hmin⟩
    · exact ⟨1, zero_lt_one, fun z hz => (h ⟨z, hz⟩).elim⟩
  obtain ⟨ρ, hρ, hmin⟩ := hMin
  let W := Metric.closedBall (0 : ℝ) (ρ / 2)
  have hF (q : ℝ × Parameters) (hq : q ∈ W ×ˢ K) : ContinuousAt F q := by
    apply R.continuousAt_movingKernel
    intro he
    have hn : |q.1| ≤ ρ / 2 := by simpa [W, Real.dist_eq] using hq.1
    have he' : R.core.position q.2.1 - R.core.position q.2.2 = q.1 • R.normal.position q.2.2 := by
      rw [he]
      change R.core.position q.2.2 + q.1 • R.normal.position q.2.2 - R.core.position q.2.2 = _
      abel
    have hbound := hmin q.2 hq.2
    rw [he', norm_smul, Real.norm_eq_abs, R.unit _ hq.2.1.2, mul_one] at hbound
    linarith
  have hFW : ContinuousOn F (W ×ˢ K) := fun q hq => (hF q hq).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod hK).bddAbove_image hFW.norm
  have hW : W ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds _ (by positivity)
  have hz : ∀ᵐ z ∂parameterArea.restrict K, z ∈ K := ae_restrict_mem hK.measurableSet
  have : IsProbabilityMeasure parameterArea := by unfold parameterArea; infer_instance
  change Tendsto (fun ε => ∫ z, F (ε, z) ∂parameterArea.restrict K) (𝓝 0)
    (𝓝 (∫ z, coreKernel R.core R.core z ∂parameterArea.restrict K))
  have hLimit : (∫ z, F (0, z) ∂parameterArea.restrict K) =
      ∫ z, coreKernel R.core R.core z ∂parameterArea.restrict K := by simp [F]
  rw [← hLimit]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [hW] with ε hε
    exact (show ContinuousOn (fun z => F (ε, z)) K from fun z hz =>
      ((hF (ε, z) ⟨hε, hz⟩).comp (continuous_const.prodMk continuous_id).continuousAt
        ).continuousWithinAt).aestronglyMeasurable hK.measurableSet
  · filter_upwards [hW] with ε hε
    filter_upwards [hz] with z hz'
    exact hM (mem_image_of_mem (fun q => ‖F q‖) ⟨hε, hz'⟩)
  · filter_upwards [hz] with z hz'
    have h0 : (0 : ℝ) ∈ W := Metric.mem_closedBall_self (by positivity)
    have hSlice : ContinuousAt (fun ε : ℝ => (ε, z)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    change Tendsto (fun ε : ℝ => F (ε, z)) (𝓝 0) (𝓝 (F (0, z)))
    exact (hF (0, z) ⟨h0, hz'⟩).tendsto.comp hSlice.tendsto

private theorem ae_eventually_ribbonOffDiagonal :
    ∀ᵐ z ∂parameterArea, ∀ᶠ d in 𝓝 (0 : ℝ), z ∈ ribbonOffDiagonal d := by
  have hI : MeasurableSet parameterInterval := measurableSet_Icc
  have habs : Continuous (fun z : Parameters => |z.1 - z.2|) :=
    (continuous_fst.sub continuous_snd).abs
  let B : Set Parameters := parameterSquare ∩ {z | 0 < |z.1 - z.2| ∧ |z.1 - z.2| < 1}
  have hB : MeasurableSet B :=
    (hI.prod hI).inter ((measurableSet_lt measurable_const habs.measurable).inter
      (measurableSet_lt habs.measurable measurable_const))
  have hne (x : ℝ) : ∀ᵐ y ∂parameterMeasure, y ≠ x := by
    rw [ae_iff]
    simp [parameterMeasure]
  have hMem : ∀ᵐ s ∂parameterMeasure, s ∈ parameterInterval := ae_restrict_mem hI
  have hb : ∀ᵐ z ∂parameterArea, z ∈ B := by
    rw [parameterArea, Measure.ae_prod_mem_iff_ae_ae_mem hB]
    filter_upwards [hMem, hne 0, hne 1] with s hs h0 h1
    filter_upwards [hMem, hne s] with t ht ht'
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 h0.symm
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 h1
    refine ⟨⟨hs, ht⟩, abs_pos.mpr (sub_ne_zero.mpr ht'.symm), abs_lt.mpr ⟨?_, ?_⟩⟩
    · linarith [ht.2]
    · linarith [ht.1]
  filter_upwards [hb] with z hz
  have h1 : 0 < |z.1 - z.2| := hz.2.1
  have h2 : 0 < 1 - |z.1 - z.2| := sub_pos.mpr hz.2.2
  filter_upwards [gt_mem_nhds h1, gt_mem_nhds h2] with d hd hd'
  exact ⟨hz.1, hd.le, by linarith⟩

/-- Provided the Gauss self-integrand is integrable, removing the periodic diagonal cutoff
recovers the writhe. The diagonal and seam corners are null for the product label measure. -/
theorem tendsto_truncated_writhe (C : Core) (hInt : Integrable (coreKernel C C) parameterArea) :
    Tendsto (fun d => ∫ z in ribbonOffDiagonal d, coreKernel C C z ∂parameterArea)
      (𝓝 0) (𝓝 (writhe C)) := by
  simp_rw [← integral_indicator (isCompact_ribbonOffDiagonal _).measurableSet]
  change Tendsto _ _ (𝓝 (∫ z, coreKernel C C z ∂parameterArea))
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖coreKernel C C z‖)
    ?_ ?_ hInt.norm ?_
  · exact Eventually.of_forall fun d =>
      (hInt.indicator (isCompact_ribbonOffDiagonal d).measurableSet).aestronglyMeasurable
  · exact Eventually.of_forall fun d => ae_of_all _ fun z => by
      by_cases hz : z ∈ ribbonOffDiagonal d <;> simp [hz]
  · filter_upwards [ae_eventually_ribbonOffDiagonal] with z hNear
    apply tendsto_const_nhds.congr'
    exact hNear.mono fun d hd => (indicator_of_mem hd _).symm

/-- The complementary band carries the difference between the invariant self-linking
value and the off-diagonal writhe truncation at the fixed cutoff. -/
theorem Ribbon.tendsto_nearDiagonal (R : Ribbon) {d a ε₀ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hε₀ : ε₀ ∈ Ioo 0 a)
    (hC : ContDiff ℝ 2 R.core.position) (hN : ContDiff ℝ 2 R.normal.position)
    (hDisjoint : DisjointCoreMotion (fun _ => R.core) R.pushOff (Ioo 0 a)) :
    Tendsto (fun ε => ∫ z in (ribbonOffDiagonal d)ᶜ, coreKernel R.core (R.pushOff ε) z ∂parameterArea)
      (𝓝[>] 0) (𝓝 (R.selfLinking ε₀ -
        ∫ z in ribbonOffDiagonal d, coreKernel R.core R.core z ∂parameterArea)) := by
  have hWidths : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 a := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ha)] with ε hε hlt
    exact ⟨hε, hlt⟩
  apply (tendsto_const_nhds.sub ((R.tendsto_offDiagonal hd).mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [hWidths] with ε hε
  obtain ⟨δ, hSep⟩ := separated_of_disjoint (hDisjoint ε hε)
  have hSplit := integral_add_compl (isCompact_ribbonOffDiagonal d).measurableSet
    (integrable_coreKernel hSep)
  have hEq := R.selfLinking_eq_of_widths isOpen_Ioo (convex_Ioo 0 a).isPreconnected hC hN
    hDisjoint hε₀ hε
  change _ + _ = R.selfLinking ε at hSplit
  rw [hEq] at hSplit
  linarith

/-- The remaining local estimate for T014 is a bound for the complementary band, uniform
as the positive width tends to zero and then the cutoff tends to zero. -/
theorem Ribbon.selfLinking_eq_writhe_add_twist_of_nearDiagonal (R : Ribbon) {a ε₀ : ℝ}
    (ha : 0 < a) (hε₀ : ε₀ ∈ Ioo 0 a)
    (hC : ContDiff ℝ 2 R.core.position) (hN : ContDiff ℝ 2 R.normal.position)
    (hDisjoint : DisjointCoreMotion (fun _ => R.core) R.pushOff (Ioo 0 a))
    (hInt : Integrable (coreKernel R.core R.core) parameterArea)
    (hLocal : ∀ η > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(∫ z in (ribbonOffDiagonal d)ᶜ, coreKernel R.core (R.pushOff ε) z ∂parameterArea) -
        R.twist| ≤ η) :
    R.selfLinking ε₀ = writhe R.core + R.twist := by
  have hLimit : Tendsto (fun d => R.selfLinking ε₀ -
      (∫ z in ribbonOffDiagonal d, coreKernel R.core R.core z ∂parameterArea) - R.twist)
      (𝓝[>] 0) (𝓝 (R.selfLinking ε₀ - writhe R.core - R.twist)) :=
    (tendsto_const_nhds.sub
      ((tendsto_truncated_writhe R.core hInt).mono_left nhdsWithin_le_nhds)).sub tendsto_const_nhds
  have hBound (η : ℝ) (hη : 0 < η) :
      |R.selfLinking ε₀ - writhe R.core - R.twist| ≤ η := by
    apply le_of_tendsto hLimit.abs
    filter_upwards [self_mem_nhdsWithin, hLocal η hη] with d hd hε
    exact le_of_tendsto ((R.tendsto_nearDiagonal hd ha hε₀ hC hN hDisjoint).sub
      (tendsto_const_nhds (x := R.twist))).abs hε
  by_contra hne
  have hPos : 0 < |R.selfLinking ε₀ - writhe R.core - R.twist| := by
    apply abs_pos.mpr
    intro h
    apply hne
    linarith
  have hHalf := hBound (_ / 2) (half_pos hPos)
  linarith

/-- The local straight-axis model uses the signed arclength offset `x`. The
unscaled density has total mass two in the shrinking-width limit. -/
def ribbonLocalProfile (ε x : ℝ) : ℝ :=
  ε ^ 2 / (Real.sqrt (x ^ 2 + ε ^ 2)) ^ 3

theorem integral_ribbonLocalProfile {ε d : ℝ} (hε : 0 < ε) :
    (∫ x in -d..d, ribbonLocalProfile ε x) = 2 * d / Real.sqrt (d ^ 2 + ε ^ 2) := by
  have hPos (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hS (x : ℝ) : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (hPos x)
  have hDer (x : ℝ) : HasDerivAt (fun y => y / Real.sqrt (y ^ 2 + ε ^ 2))
      (ribbonLocalProfile ε x) x := by
    have hPoly : HasDerivAt (fun y : ℝ => y ^ 2 + ε ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id' x).pow 2).add_const (ε ^ 2)
    have hSqrt := hPoly.sqrt (ne_of_gt (hPos x))
    have h := (hasDerivAt_id' x).div hSqrt (ne_of_gt (hS x))
    refine h.congr_deriv ?_
    let q := Real.sqrt (x ^ 2 + ε ^ 2)
    change (1 * q - x * ((2 * x) / (2 * q))) / q ^ 2 = ε ^ 2 / q ^ 3
    have hq : q ≠ 0 := ne_of_gt (hS x)
    have hAlgebra : (1 * q - x * ((2 * x) / (2 * q))) / q ^ 2 = (q ^ 2 - x ^ 2) / q ^ 3 := by
      field_simp [hq]
    have hSq : q ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (le_of_lt (hPos x))
    rw [hAlgebra, hSq]
    ring
  have hCont : Continuous (ribbonLocalProfile ε) :=
    continuous_const.div ((((continuous_id.pow 2).add continuous_const).sqrt).pow 3)
      (fun x => pow_ne_zero _ (ne_of_gt (hS x)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDer x)
    (hCont.intervalIntegrable (-d) d)]
  rw [neg_sq]
  ring

theorem tendsto_integral_ribbonLocalProfile {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε => ∫ x in -d..d, ribbonLocalProfile ε x) (𝓝[>] 0) (𝓝 2) := by
  have hCont : ContinuousAt (fun ε : ℝ => 2 * d / Real.sqrt (d ^ 2 + ε ^ 2)) 0 := by
    apply continuousAt_const.div
    · exact ((continuousAt_const.add (continuous_id.continuousAt.pow 2)).sqrt)
    · simp [Real.sqrt_sq_eq_abs, hd.ne']
  have hZero : (2 * d / Real.sqrt (d ^ 2 + (0 : ℝ) ^ 2)) = 2 := by
    simp [Real.sqrt_sq_eq_abs, abs_of_pos hd, mul_div_cancel_right₀ _ hd.ne']
  have hLimit := hCont.tendsto
  simp only [hZero] at hLimit
  apply (hLimit.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_ribbonLocalProfile (show 0 < ε from hε)).symm

/-- In the planar case all three signed integrals vanish. -/
theorem Ribbon.selfLinking_eq_writhe_add_twist_of_coplanar (R : Ribbon) {ε height : ℝ}
    (hC : ∀ s ∈ parameterInterval, R.core.position s 2 = height ∧ R.core.tangent s 2 = 0)
    (hN : ∀ s ∈ parameterInterval, R.normal.position s 2 = 0 ∧ R.normal.tangent s 2 = 0) :
    R.selfLinking ε = writhe R.core + R.twist := by
  have hP : ∀ s ∈ parameterInterval,
      (R.pushOff ε).position s 2 = height ∧ (R.pushOff ε).tangent s 2 = 0 := by
    intro s hs
    rcases hC s hs with ⟨hc, hc'⟩
    rcases hN s hs with ⟨hn, hn'⟩
    simp [pushOff, PiLp.add_apply, PiLp.smul_apply, hc, hc', hn, hn']
  have hT : R.twist = 0 := by
    have hI : ∀ᵐ s ∂parameterMeasure, s ∈ parameterInterval := ae_restrict_mem measurableSet_Icc
    have hZero : R.twistDensity =ᵐ[parameterMeasure] fun _ => 0 := by
      filter_upwards [hI] with s hs
      have ht := (hC s hs).2
      rcases hN s hs with ⟨hn, hn'⟩
      change (R.core.tangent s).ofLp 2 = 0 at ht
      change (R.normal.position s).ofLp 2 = 0 at hn
      change (R.normal.tangent s).ofLp 2 = 0 at hn'
      simp only [twistDensity, cross_apply, Matrix.vec3_dotProduct]
      dsimp only [Matrix.cons_val]
      simp [PiLp.smul_apply, ht, hn, hn']
    rw [twist, integral_congr_ae hZero, integral_zero]
  rw [selfLinking, gaussLinking_eq_zero_of_coplanar hC hP, writhe,
    gaussLinking_eq_zero_of_coplanar hC hC, hT, add_zero]

end
end SST.ThinTube
