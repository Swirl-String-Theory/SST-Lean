import SST.Vorticity.LinkingInvariance
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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

/-- The Gauss self-integral uses the centerline twice. Its absolute integrability
for regular simple periodic lifts is proved below. -/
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

/-- The oriented triple product in the T011 Gauss numerator. -/
def ribbonTriple (r v w : Space) : ℝ :=
  r.ofLp ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)

private theorem ribbonTriple_abs_le (r v w : Space) :
    |ribbonTriple r v w| ≤ ‖r‖ * (‖v‖ * ‖w‖) := by
  have hNorm (x : Space) : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hCross : ‖cross v w‖ ≤ ‖v‖ * ‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← hNorm (cross v w)]
    change (v.ofLp ⨯₃ w.ofLp) ⬝ᵥ (v.ofLp ⨯₃ w.ofLp) ≤ (‖v‖ * ‖w‖) ^ 2
    rw [cross_dot_cross, hNorm v, hNorm w, dotProduct_comm w.ofLp v.ofLp]
    nlinarith [sq_nonneg (v.ofLp ⬝ᵥ w.ofLp)]
  have h := abs_real_inner_le_norm r (cross v w)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left hCross (norm_nonneg _))

private theorem periodic_deriv_eq {f f' : ℝ → Space} (hPeriod : Function.Periodic f 1)
    (hDeriv : ∀ s, HasDerivAt f (f' s) s) : Function.Periodic f' 1 := by
  intro s
  have h := (hDeriv (s + 1)).scomp s ((hasDerivAt_id' s).add_const 1)
  rw [show (f ∘ fun x => x + 1) = f from funext hPeriod, one_smul] at h
  exact h.unique (hDeriv s)

private theorem tangent_chord_error (C : Core) {K : NNReal}
    (hDeriv : ∀ x, HasDerivAt C.position (C.tangent x) x)
    (hLip : LipschitzWith K C.tangent) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖(C.position (s + u) - C.position s) - u • C.tangent s‖ ≤ K * u ^ 2 := by
  let F := fun t : ℝ => C.position (s + t) - t • C.tangent s
  have hF (t : ℝ) : HasDerivAt F (C.tangent (s + t) - C.tangent s) t := by
    simpa only [F, Function.comp_def, Pi.sub_def, one_smul] using
      ((hDeriv (s + t)).scomp t ((hasDerivAt_id' t).const_add s)).sub
        ((hasDerivAt_id' t).smul_const (C.tangent s))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := u)
    (fun t _ => (hF t).hasDerivWithinAt) (C := K * u) (by
      intro t ht
      have h := hLip.dist_le_mul (s + t) s
      rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left ht.2.le K.coe_nonneg)) u ⟨hu, le_rfl⟩
  simpa [F, sub_right_comm, pow_two, mul_assoc] using h

private theorem writheKernel_near_bound (C : Core) {K : NNReal}
    (hDeriv : ∀ x, HasDerivAt C.position (C.tangent x) x)
    (hLip : LipschitzWith K C.tangent) {s u m M : ℝ} (hu : 0 ≤ u)
    (hm : 0 < m) (hLo : m ≤ ‖C.tangent s‖) (hHi : ‖C.tangent s‖ ≤ M)
    (hSmall : (K : ℝ) * u ≤ m / 2) :
    ‖coreKernel C C (s, s + u)‖ ≤ M * (K : ℝ) ^ 2 / (4 * Real.pi * (m / 2) ^ 3) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hHi
  rcases hu.eq_or_lt with rfl | hu
  · simp [coreKernel, gaussKernel_eq_triple]
    positivity
  let v := C.tangent s
  let w := C.tangent (s + u)
  let p := C.position s - C.position (s + u)
  have hTaylor : ‖p + u • v‖ ≤ (K : ℝ) * u ^ 2 := by
    rw [← norm_neg (p + u • v)]
    have h : -(p + u • v) = (C.position (s + u) - C.position s) - u • v := by
      dsimp only [p]
      abel
    rw [h]
    exact tangent_chord_error C hDeriv hLip s hu.le
  have hDiff : ‖w - v‖ ≤ (K : ℝ) * u := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hu] using
      hLip.dist_le_mul (s + u) s
  have hChord : (m / 2) * u ≤ ‖p‖ := by
    have hTriangle : ‖u • v‖ ≤ ‖p + u • v‖ + ‖p‖ := by
      have he : u • v = (p + u • v) - p := by abel
      nth_rw 1 [he]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu] at hTriangle
    change m ≤ ‖v‖ at hLo
    nlinarith [mul_le_mul_of_nonneg_left hLo hu.le,
      mul_le_mul_of_nonneg_right hSmall hu.le]
  have hCancel : ribbonTriple p v w = ribbonTriple (p + u • v) v (w - v) := by
    simp only [ribbonTriple, cross_apply, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hNum : |ribbonTriple p v w| ≤ (M * (K : ℝ) ^ 2) * u ^ 3 := by
    rw [hCancel]
    refine (ribbonTriple_abs_le _ _ _).trans ?_
    calc
      _ ≤ ((K : ℝ) * u ^ 2) * (M * ((K : ℝ) * u)) :=
        mul_le_mul hTaylor (mul_le_mul hHi hDiff (norm_nonneg _) hM) (by positivity)
          (by positivity)
      _ = _ := by ring
  have hDen : 0 < 4 * Real.pi * ((m / 2) * u) ^ 3 := by positivity
  have hDen' : 0 < 4 * Real.pi * ‖p‖ ^ 3 := hDen.trans_le <|
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hChord 3) (by positivity)
  simp only [coreKernel, gaussKernel_eq_triple, Real.norm_eq_abs, abs_div]
  change |ribbonTriple p v w| / |4 * Real.pi * ‖p‖ ^ 3| ≤ _
  rw [abs_of_pos hDen']
  calc
    _ ≤ (M * (K : ℝ) ^ 2 * u ^ 3) / (4 * Real.pi * ((m / 2) * u) ^ 3) :=
      div_le_div₀ (by positivity) hNum hDen
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hChord 3) (by positivity))
    _ = _ := by field_simp [Real.pi_ne_zero, hm.ne', hu.ne']

/-- A regular simple ribbon with a periodic differentiable centerline lift and
Lipschitz tangent has an absolutely integrable writhe kernel. The seam
corners use the same local bound as the interior diagonal. -/
theorem Ribbon.integrable_writheKernel_of_periodic_lipschitz (R : Ribbon) {K : NNReal}
    (hPeriod : Function.Periodic R.core.position 1)
    (hDeriv : ∀ s, HasDerivAt R.core.position (R.core.tangent s) s)
    (hLip : LipschitzWith K R.core.tangent) :
    Integrable (coreKernel R.core R.core) parameterArea := by
  have hTangentPeriod := periodic_deriv_eq hPeriod hDeriv
  have hI : IsCompact parameterInterval := isCompact_Icc
  have hV := R.core.continuous_tangent.norm.continuousOn (s := parameterInterval)
  obtain ⟨s₀, hs₀, hMin⟩ := hI.exists_isMinOn ⟨0, by simp [parameterInterval]⟩ hV
  obtain ⟨M, hMax⟩ := hI.bddAbove_image hV
  let m := ‖R.core.tangent s₀‖
  have hm : 0 < m := norm_pos_iff.mpr (R.regular _ hs₀)
  let δ := m / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hKδ : (K : ℝ) * δ ≤ m / 2 := by
    have hDen : 0 < (K : ℝ) + 1 := by positivity
    have he : ((K : ℝ) + 1) * δ = m / 2 := by
      dsimp [δ]
      field_simp [hDen.ne']
    linarith
  let B := M * (K : ℝ) ^ 2 / (4 * Real.pi * (m / 2) ^ 3)
  have hNear (s : ℝ) (hs : s ∈ parameterInterval) {u : ℝ} (hu : 0 ≤ u) (hud : u ≤ δ) :
      ‖coreKernel R.core R.core (s, s + u)‖ ≤ B :=
    writheKernel_near_bound R.core hDeriv hLip hu hm (hMin hs) (hMax ⟨s, hs, rfl⟩)
      ((mul_le_mul_of_nonneg_left hud K.coe_nonneg).trans hKδ)
  have hFar : ContinuousOn (coreKernel R.core R.core) (ribbonOffDiagonal δ) :=
    fun _ hz => (continuousAt_coreKernel (R.ne_of_mem_offDiagonal hδ hz)).continuousWithinAt
  obtain ⟨F, hF⟩ := (isCompact_ribbonOffDiagonal δ).bddAbove_image hFar.norm
  have hSorted (s t : ℝ) (hs : s ∈ parameterInterval) (ht : t ∈ parameterInterval) (hst : s ≤ t) :
      ‖coreKernel R.core R.core (s, t)‖ ≤ max B F := by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    by_cases hNearDiag : t - s ≤ δ
    · have h := hNear s hs hts hNearDiag
      rw [show s + (t - s) = t by ring] at h
      exact h.trans (le_max_left _ _)
    by_cases hNearSeam : 1 - δ < t - s
    · have hst' : 0 ≤ s + 1 - t := by linarith [hs.1, ht.2]
      have h := hNear t ht hst' (by linarith : s + 1 - t ≤ δ)
      rw [show t + (s + 1 - t) = s + 1 by ring] at h
      have he : coreKernel R.core R.core (t, s + 1) = coreKernel R.core R.core (s, t) := by
        simp only [coreKernel, hPeriod s, hTangentPeriod s]
        exact gaussKernel_swap _ _ _ _
      rw [he] at h
      exact h.trans (le_max_left _ _)
    · have hz : (s, t) ∈ ribbonOffDiagonal δ := by
        refine ⟨⟨hs, ht⟩, ?_⟩
        change δ ≤ |s - t| ∧ |s - t| ≤ 1 - δ
        rw [abs_sub_comm, abs_of_nonneg hts]
        exact ⟨(lt_of_not_ge hNearDiag).le, le_of_not_gt hNearSeam⟩
      exact (hF ⟨(s, t), hz, rfl⟩).trans (le_max_right _ _)
  have : IsProbabilityMeasure parameterArea := by unfold parameterArea; infer_instance
  refine (integrable_const (max B F)).mono (measurable_coreKernel _ _).aestronglyMeasurable ?_
  filter_upwards [ae_parameterSquare] with z hz
  apply le_trans _ (le_abs_self (max B F))
  rcases le_total z.1 z.2 with h | h
  · exact hSorted z.1 z.2 hz.1 hz.2 h
  · have he : coreKernel R.core R.core z = coreKernel R.core R.core (z.2, z.1) :=
      gaussKernel_swap _ _ _ _
    rw [he]
    exact hSorted z.2 z.1 hz.2 hz.1 h

/-- For a one-periodic C² centerline lift the Lipschitz-tangent constant
follows from compactness of the parameter interval. -/
theorem Ribbon.integrable_writheKernel_of_periodic_contDiff (R : Ribbon)
    (hPeriod : Function.Periodic R.core.position 1)
    (hDeriv : ∀ s, HasDerivAt R.core.position (R.core.tangent s) s)
    (hC : ContDiff ℝ 2 R.core.position) :
    Integrable (coreKernel R.core R.core) parameterArea := by
  have hTan : ContDiff ℝ 1 R.core.tangent := by
    rw [← show deriv R.core.position = R.core.tangent from funext fun s => (hDeriv s).deriv]
    exact (contDiff_succ_iff_deriv.mp hC).2.2
  have hD : Differentiable ℝ R.core.tangent := hTan.differentiable (by norm_num)
  have hP := periodic_deriv_eq (periodic_deriv_eq hPeriod hDeriv)
    (fun s => (hD s).hasDerivAt)
  have hNorm : Continuous (fun s => ‖deriv R.core.tangent s‖₊) :=
    (hTan.continuous_deriv le_rfl).nnnorm
  have hI : IsCompact parameterInterval := isCompact_Icc
  obtain ⟨K, hK⟩ := hI.bddAbove_image hNorm.continuousOn
  have hLip := lipschitzWith_of_nnnorm_deriv_le (C := K) hD (fun s => by
    obtain ⟨t, ht, he⟩ := hP.exists_mem_Ico₀ zero_lt_one s
    rw [he]
    exact hK ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  exact R.integrable_writheKernel_of_periodic_lipschitz hPeriod hDeriv hLip

/-- T014's two-scale reduction for periodic C² centerlines now
obtains writhe integrability from the centerline rather than assuming it. -/
theorem Ribbon.selfLinking_eq_writhe_add_twist_of_periodic_contDiff (R : Ribbon)
    {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : ε₀ ∈ Ioo 0 a)
    (hC : ContDiff ℝ 2 R.core.position) (hN : ContDiff ℝ 2 R.normal.position)
    (hDisjoint : DisjointCoreMotion (fun _ => R.core) R.pushOff (Ioo 0 a))
    (hPeriod : Function.Periodic R.core.position 1)
    (hDeriv : ∀ s, HasDerivAt R.core.position (R.core.tangent s) s)
    (hLocal : ∀ η > 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |(∫ z in (ribbonOffDiagonal d)ᶜ, coreKernel R.core (R.pushOff ε) z ∂parameterArea) -
        R.twist| ≤ η) :
    R.selfLinking ε₀ = writhe R.core + R.twist :=
  R.selfLinking_eq_writhe_add_twist_of_nearDiagonal ha hε₀ hC hN hDisjoint
    (R.integrable_writheKernel_of_periodic_contDiff hPeriod hDeriv hC) hLocal

/-- Exact expansion for the quadratic displacement and affine tangent polynomials.
The last triple contains only terms of total degree three. -/
theorem ribbonTaylor_numerator (v n acc dn : Space) (ε τ : ℝ) :
    ribbonTriple (-(τ • v + ε • n + ((τ ^ 2 / 2) • acc + (ε * τ) • dn)))
        v (v + (τ • acc + ε • dn)) =
      ε ^ 2 * ribbonTriple v n dn - (ε * τ) * ribbonTriple n v acc +
        ribbonTriple (-((τ ^ 2 / 2) • acc + (ε * τ) • dn)) v (τ • acc + ε • dn) := by
  simp only [ribbonTriple, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- Both order-two terms of the local ribbon kernel, with signed label offset
`τ` and speed `c` at the base label. -/
def ribbonSignedLocalProfile (ε c b k τ : ℝ) : ℝ :=
  (ε ^ 2 * b - ε * τ * k) / (4 * Real.pi * (Real.sqrt ((c * τ) ^ 2 + ε ^ 2)) ^ 3)

/-- The mixed width/label term is odd. Over a symmetric band only the twist
term contributes, with the conversion from labels to arclength given by c. -/
theorem integral_ribbonSignedLocalProfile {ε c d : ℝ} (hε : 0 < ε) (hc : 0 < c) (b k : ℝ) :
    (∫ τ in -d..d, ribbonSignedLocalProfile ε c b k τ) =
      (b / (2 * Real.pi * c)) * ((c * d) / Real.sqrt ((c * d) ^ 2 + ε ^ 2)) := by
  let g := fun τ : ℝ => (ε * τ * k) / (4 * Real.pi * (Real.sqrt ((c * τ) ^ 2 + ε ^ 2)) ^ 3)
  have hOdd (τ : ℝ) : g (-τ) = -g τ := by
    simp only [g, mul_neg, neg_sq, neg_mul, neg_div]
  have hSym : (∫ τ in -d..d, g τ) = -(∫ τ in -d..d, g τ) := by
    calc
      _ = ∫ τ in -d..d, g (-τ) := by rw [intervalIntegral.integral_comp_neg, neg_neg]
      _ = _ := by simp only [hOdd, intervalIntegral.integral_neg]
  have hZero : (∫ τ in -d..d, g τ) = 0 := by linarith
  have hS (τ : ℝ) : Real.sqrt ((c * τ) ^ 2 + ε ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg : Continuous g := by
    dsimp only [g]
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun τ => mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero _ (hS τ))
  have heven : Continuous (fun τ => (b / (4 * Real.pi)) * ribbonLocalProfile ε (c * τ)) := by
    unfold ribbonLocalProfile
    apply Continuous.const_mul
    exact continuous_const.div (by fun_prop) fun τ => pow_ne_zero _ (hS τ)
  have hSplit (τ : ℝ) : ribbonSignedLocalProfile ε c b k τ =
      (b / (4 * Real.pi)) * ribbonLocalProfile ε (c * τ) - g τ := by
    unfold ribbonSignedLocalProfile ribbonLocalProfile
    dsimp only [g]
    field_simp [Real.pi_ne_zero, hS τ]
  have hScale := intervalIntegral.integral_comp_mul_left
    (a := -d) (b := d) (f := ribbonLocalProfile ε) hc.ne'
  rw [mul_neg, integral_ribbonLocalProfile hε] at hScale
  simp only [hSplit, intervalIntegral.integral_sub (heven.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hZero, sub_zero, hScale]
  ring

/-- At an admissible base label the complete signed normal form integrates
to the T014 twist density in the limit of vanishing width. -/
theorem Ribbon.tendsto_integral_signedLocalProfile (R : Ribbon) {d s : ℝ}
    (hd : 0 < d) (hs : s ∈ parameterInterval) (k : ℝ) :
    let c := ‖R.core.tangent s‖
    let b := ribbonTriple (R.core.tangent s) (R.normal.position s) (R.normal.tangent s)
    Tendsto (fun ε => ∫ τ in -d..d, ribbonSignedLocalProfile ε c b k τ)
      (𝓝[>] 0) (𝓝 (R.twistDensity s)) := by
  dsimp only
  let c := ‖R.core.tangent s‖
  let b := ribbonTriple (R.core.tangent s) (R.normal.position s) (R.normal.tangent s)
  have hc : 0 < c := norm_pos_iff.mpr (R.regular s hs)
  have hcd : 0 < c * d := mul_pos hc hd
  have hDensity : R.twistDensity s = b / (2 * Real.pi * c) := by
    unfold twistDensity
    dsimp only [b, ribbonTriple, c]
    simp only [cross_apply, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hc.ne']
  have hCont : ContinuousAt (fun ε : ℝ =>
      (b / (2 * Real.pi * c)) * ((c * d) / Real.sqrt ((c * d) ^ 2 + ε ^ 2))) 0 := by
    apply ContinuousAt.const_mul
    apply continuousAt_const.div
    · fun_prop
    · simp [Real.sqrt_sq_eq_abs, hc.ne', hd.ne']
  have hZero : (b / (2 * Real.pi * c)) *
      ((c * d) / Real.sqrt ((c * d) ^ 2 + (0 : ℝ) ^ 2)) = R.twistDensity s := by
    rw [hDensity]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos hcd, hc.ne', hd.ne']
  have hLimit := hCont.tendsto
  rw [hZero] at hLimit
  apply (hLimit.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_ribbonSignedLocalProfile (show 0 < ε from hε) hc b k).symm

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
