import SST.Vorticity.Helicity
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace SST.ThinTube

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

noncomputable section

abbrev Space := EulerSpace3
abbrev Sample := Space × ℝ

def parameterInterval : Set ℝ := Icc 0 1

def parameterMeasure : Measure ℝ := volume.restrict parameterInterval

instance : IsProbabilityMeasure parameterMeasure :=
  ⟨by simp [parameterMeasure, parameterInterval, Real.volume_Icc]⟩

/-- A closed oriented centerline, with its derivative in the increasing parameter direction. -/
structure Core where
  position : ℝ → Space
  tangent : ℝ → Space
  continuous_position : Continuous position
  continuous_tangent : Continuous tangent
  hasDerivAt : ∀ s ∈ parameterInterval, HasDerivAt position (tangent s) s
  closed : position 0 = position 1

def sampleSet : Set Sample := Metric.closedBall 0 1 ×ˢ parameterInterval

private theorem isCompact_sampleSet : IsCompact sampleSet :=
  (isCompact_closedBall _ _).prod isCompact_Icc

/-- A family of closed strands around a core. A sample consists of a transverse label and a
longitudinal parameter. At thickness `ε` the offset and its derivative are both scaled by `ε`. -/
structure Tube where
  core : Core
  offset : Sample → Space
  offsetTangent : Sample → Space
  continuous_offset : Continuous offset
  continuous_offsetTangent : Continuous offsetTangent
  hasDerivAt_offset : ∀ a s, (a, s) ∈ sampleSet →
    HasDerivAt (fun z => offset (a, z)) (offsetTangent (a, s)) s
  closed_offset : ∀ a ∈ Metric.closedBall (0 : Space) 1, offset (a, 0) = offset (a, 1)
  offset_bound : ∀ q ∈ sampleSet, ‖offset q‖ ≤ 1

def Tube.position (T : Tube) (ε : ℝ) (q : Sample) : Space :=
  T.core.position q.2 + ε • T.offset q

def Tube.tangent (T : Tube) (ε : ℝ) (q : Sample) : Space :=
  T.core.tangent q.2 + ε • T.offsetTangent q

theorem Tube.strand_hasDerivAt (T : Tube) (ε : ℝ) {a : Space} {s : ℝ}
    (hs : (a, s) ∈ sampleSet) :
    HasDerivAt (fun z => T.position ε (a, z)) (T.tangent ε (a, s)) s :=
  (T.core.hasDerivAt s hs.2).add ((T.hasDerivAt_offset a s hs).const_smul ε)

theorem Tube.strand_closed (T : Tube) (ε : ℝ) {a : Space}
    (ha : a ∈ Metric.closedBall (0 : Space) 1) :
    T.position ε (a, 0) = T.position ε (a, 1) := by
  unfold Tube.position
  rw [T.core.closed, T.closed_offset a ha]

private theorem Tube.continuous_position (T : Tube) :
    Continuous (fun q : ℝ × Sample => T.position q.1 q.2) :=
  (T.core.continuous_position.comp (continuous_snd.comp continuous_snd)).add
    (continuous_fst.smul (T.continuous_offset.comp continuous_snd))

private theorem Tube.continuous_tangent (T : Tube) :
    Continuous (fun q : ℝ × Sample => T.tangent q.1 q.2) :=
  (T.core.continuous_tangent.comp (continuous_snd.comp continuous_snd)).add
    (continuous_fst.smul (T.continuous_offsetTangent.comp continuous_snd))

/-- The longitudinal parameter is sampled with unit Lebesgue mass and the transverse
label with a probability profile supported in the unit ball. -/
structure Profile where
  measure : Measure Space
  probability : IsProbabilityMeasure measure
  supported : ∀ᵐ a ∂measure, a ∈ Metric.closedBall (0 : Space) 1

attribute [instance] Profile.probability

def Profile.samples (P : Profile) : Measure Sample := P.measure.prod parameterMeasure

instance (P : Profile) : IsProbabilityMeasure P.samples := by
  unfold Profile.samples
  infer_instance

theorem Profile.ae_mem_sampleSet (P : Profile) : ∀ᵐ q ∂P.samples, q ∈ sampleSet := by
  rw [Profile.samples, Measure.ae_prod_mem_iff_ae_ae_mem isCompact_sampleSet.measurableSet]
  filter_upwards [P.supported] with a ha
  filter_upwards [ae_restrict_mem (μ := volume) (s := parameterInterval)
    measurableSet_Icc] with s hs
  exact ⟨ha, hs⟩

def Separated (C D : Core) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ s ∈ parameterInterval, ∀ t ∈ parameterInterval, δ ≤ ‖C.position s - D.position t‖

theorem separated_of_disjoint {C D : Core}
    (h : Disjoint (C.position '' parameterInterval) (D.position '' parameterInterval)) :
    ∃ δ, Separated C D δ := by
  have hI : IsCompact parameterInterval := isCompact_Icc
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist
    (hI.image C.continuous_position) (hI.image D.continuous_position).isClosed h
  refine ⟨(r : ℝ), hr, ?_⟩
  intro s hs t ht
  have hd := hsep (C.position s) (mem_image_of_mem _ hs) (D.position t) (mem_image_of_mem _ ht)
  rw [edist_nndist, ENNReal.coe_lt_coe] at hd
  exact hd.le

theorem Separated.symm {C D : Core} {δ : ℝ} (h : Separated C D δ) : Separated D C δ :=
  ⟨h.1, fun t ht s hs => by rw [norm_sub_rev]; exact h.2 s hs t ht⟩

private theorem displaced_separated {T U : Tube} {δ ε : ℝ}
    (h : Separated T.core U.core δ) (hε : |ε| ≤ δ / 4) {a b : Sample}
    (ha : a ∈ sampleSet) (hb : b ∈ sampleSet) :
    T.position ε a ≠ U.position ε b := by
  intro heq
  have hRewrite : T.core.position a.2 - U.core.position b.2 =
      ε • U.offset b - ε • T.offset a := by
    dsimp [Tube.position] at heq
    exact sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
  have hOffset (V : Tube) (q : Sample) (hq : q ∈ sampleSet) : ‖ε • V.offset q‖ ≤ |ε| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (V.offset_bound q hq)
  have hBound : δ ≤ |ε| + |ε| :=
    (h.2 a.2 ha.2 b.2 hb.2).trans (hRewrite ▸ (norm_sub_le _ _).trans
      (add_le_add (hOffset U b hb) (hOffset T a ha)))
  linarith [h.1]

def cross (v w : Space) : Space :=
  Helicity.fromCoordinates (v.ofLp ⨯₃ w.ofLp)

private theorem continuous_cross : Continuous (fun z : Space × Space => cross z.1 z.2) := by
  apply Helicity.fromCoordinates.continuous.comp
  apply continuous_pi
  intro i
  have hcoord (i : Fin 3) : Continuous (fun v : Space => v i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact ((hcoord 1 |>.comp continuous_fst).mul (hcoord 2 |>.comp continuous_snd)).sub
      ((hcoord 2 |>.comp continuous_fst).mul (hcoord 1 |>.comp continuous_snd))
  · exact ((hcoord 2 |>.comp continuous_fst).mul (hcoord 0 |>.comp continuous_snd)).sub
      ((hcoord 0 |>.comp continuous_fst).mul (hcoord 2 |>.comp continuous_snd))
  · exact ((hcoord 0 |>.comp continuous_fst).mul (hcoord 1 |>.comp continuous_snd)).sub
      ((hcoord 1 |>.comp continuous_fst).mul (hcoord 0 |>.comp continuous_snd))

/-- Free-space Biot–Savart kernel of a unit filament tangent `v` at `x`, evaluated at `y`. -/
def biotSavartKernel (x v y : Space) : Space :=
  (1 / (4 * Real.pi * ‖y - x‖ ^ 3)) • cross v (y - x)

theorem measurable_biotSavartKernel :
    Measurable (fun z : Space × Space × Space => biotSavartKernel z.1 z.2.1 z.2.2) := by
  unfold biotSavartKernel
  have hd : Continuous (fun z : Space × Space × Space => z.2.2 - z.1) :=
    (continuous_snd.comp continuous_snd).sub continuous_fst
  exact (measurable_const.div (measurable_const.mul (hd.norm.pow 3).measurable)).smul
    (continuous_cross.comp ((continuous_fst.comp continuous_snd).prodMk hd)).measurable

theorem continuousAt_biotSavartKernel (z : Space × Space × Space) (hz : z.1 ≠ z.2.2) :
    ContinuousAt (fun w : Space × Space × Space => biotSavartKernel w.1 w.2.1 w.2.2) z := by
  unfold biotSavartKernel
  have hd : Continuous (fun w : Space × Space × Space => w.2.2 - w.1) :=
    (continuous_snd.comp continuous_snd).sub continuous_fst
  have hne : 4 * Real.pi * ‖z.2.2 - z.1‖ ^ 3 ≠ 0 :=
    ne_of_gt (by positivity [Real.pi_pos, norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)])
  exact (continuousAt_const.div (continuous_const.mul (hd.norm.pow 3)).continuousAt hne).smul
    (continuous_cross.comp ((continuous_fst.comp continuous_snd).prodMk hd)).continuousAt

def gaussKernel (x v y w : Space) : ℝ := ⟪biotSavartKernel x v y, w⟫_ℝ

theorem gaussKernel_eq_triple (x v y w : Space) :
    gaussKernel x v y w =
      ((x - y).ofLp ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)) / (4 * Real.pi * ‖x - y‖ ^ 3) := by
  rw [gaussKernel, biotSavartKernel, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  change (1 / (4 * Real.pi * ‖y - x‖ ^ 3)) * (w.ofLp ⬝ᵥ (v.ofLp ⨯₃ (y - x).ofLp)) = _
  rw [triple_product_permutation w.ofLp v.ofLp (y - x).ofLp,
    triple_product_permutation v.ofLp (y - x).ofLp w.ofLp, ← cross_anticomm v.ofLp w.ofLp,
    dotProduct_neg, norm_sub_rev]
  have h : (y - x).ofLp = -(x - y).ofLp := by
    rw [← WithLp.ofLp_neg, neg_sub]
  rw [h, neg_dotProduct, neg_neg]
  ring

theorem gaussKernel_swap (x v y w : Space) : gaussKernel x v y w = gaussKernel y w x v := by
  rw [gaussKernel_eq_triple, gaussKernel_eq_triple, norm_sub_rev y x,
    ← cross_anticomm v.ofLp w.ofLp, dotProduct_neg]
  have h : (y - x).ofLp = -(x - y).ofLp := by
    rw [← WithLp.ofLp_neg, neg_sub]
  rw [h, neg_dotProduct, neg_neg]

private def coreKernel (C D : Core) (z : ℝ × ℝ) : ℝ :=
  gaussKernel (C.position z.1) (C.tangent z.1) (D.position z.2) (D.tangent z.2)

def gaussLinking (C D : Core) : ℝ :=
  ∫ z, coreKernel C D z ∂(parameterMeasure.prod parameterMeasure)

def interactionKernel (T U : Tube) (ε : ℝ) (z : Sample × Sample) : ℝ :=
  gaussKernel (T.position ε z.1) (T.tangent ε z.1) (U.position ε z.2) (U.tangent ε z.2)

/-- One ordered contribution of a pair of vortex tubes, at unit circulations. -/
def interaction (T U : Tube) (P Q : Profile) (ε : ℝ) : ℝ :=
  ∫ z, interactionKernel T U ε z ∂(P.samples.prod Q.samples)

theorem interaction_swap (T U : Tube) (P Q : Profile) (ε : ℝ) :
    interaction T U P Q ε = interaction U T Q P ε := by
  unfold interaction
  rw [← integral_prod_swap (interactionKernel U T ε)]
  congr 1
  funext z
  exact gaussKernel_swap _ _ _ _

private def arguments (T U : Tube) (z : ℝ × (Sample × Sample)) : Space × Space × Space :=
  (T.position z.1 z.2.1, T.tangent z.1 z.2.1, U.position z.1 z.2.2)

private theorem continuous_arguments (T U : Tube) : Continuous (arguments T U) :=
  (T.continuous_position.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    ((T.continuous_tangent.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (U.continuous_position.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

private theorem measurable_interactionKernel (T U : Tube) :
    Measurable (fun z : ℝ × (Sample × Sample) => interactionKernel T U z.1 z.2) :=
  (continuous_inner (𝕜 := ℝ)).measurable.comp
    ((measurable_biotSavartKernel.comp (continuous_arguments T U).measurable).prodMk
      (U.continuous_tangent.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).measurable)

private theorem continuousAt_interactionKernel (T U : Tube) (z : ℝ × (Sample × Sample))
    (hz : T.position z.1 z.2.1 ≠ U.position z.1 z.2.2) :
    ContinuousAt (fun q : ℝ × (Sample × Sample) => interactionKernel T U q.1 q.2) z :=
  ((continuousAt_biotSavartKernel (arguments T U z) hz).comp
    (continuous_arguments T U).continuousAt).inner
      (U.continuous_tangent.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        ).continuousAt

private theorem ae_samples_prod (P Q : Profile) :
    ∀ᵐ z ∂P.samples.prod Q.samples, z ∈ sampleSet ×ˢ sampleSet := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (isCompact_sampleSet.prod isCompact_sampleSet).measurableSet]
  filter_upwards [P.ae_mem_sampleSet] with a ha
  filter_upwards [Q.ae_mem_sampleSet] with b hb
  exact ⟨ha, hb⟩

theorem interactionKernel_integrable {T U : Tube} {δ ε : ℝ} (P Q : Profile)
    (h : Separated T.core U.core δ) (hε : |ε| ≤ δ / 4) :
    Integrable (interactionKernel T U ε) (P.samples.prod Q.samples) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_samples_prod P Q)]
  refine ContinuousOn.integrableOn_compact (isCompact_sampleSet.prod isCompact_sampleSet) ?_
  intro z hz
  exact ((continuousAt_interactionKernel T U (ε, z) (displaced_separated h hε hz.1 hz.2)).comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

def inducedVelocity (T : Tube) (P : Profile) (Γ ε : ℝ) (x : Space) : Space :=
  Γ • ∫ z, biotSavartKernel (T.position ε z) (T.tangent ε z) x ∂P.samples

private theorem integrable_biotSavart_slice {T U : Tube} {δ ε : ℝ} (P : Profile)
    (h : Separated T.core U.core δ) (hε : |ε| ≤ δ / 4) {b : Sample} (hb : b ∈ sampleSet) :
    Integrable (fun a => biotSavartKernel (T.position ε a) (T.tangent ε a) (U.position ε b))
      P.samples := by
  rw [← Measure.restrict_eq_self_of_ae_mem P.ae_mem_sampleSet]
  refine ContinuousOn.integrableOn_compact isCompact_sampleSet ?_
  intro a ha
  let positions (z : Sample) := (T.position ε z, T.tangent ε z, U.position ε b)
  have hpos : Continuous positions := by
    exact (T.continuous_position.comp (continuous_const.prodMk continuous_id)).prodMk
      ((T.continuous_tangent.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  exact ((continuousAt_biotSavartKernel (positions a) (displaced_separated h hε ha hb)).comp
    hpos.continuousAt).continuousWithinAt

/-- Integrating one tube's induced velocity against the other's oriented current gives
one Gauss interaction. The second ordered contribution is equal by `interaction_swap`. -/
theorem inducedVelocity_pairing {T U : Tube} {δ ε : ℝ} (P Q : Profile) (Γ : ℝ)
    (h : Separated T.core U.core δ) (hε : |ε| ≤ δ / 4) :
    (∫ b, ⟪inducedVelocity T P Γ ε (U.position ε b), U.tangent ε b⟫_ℝ ∂Q.samples) =
      Γ * interaction T U P Q ε := by
  rw [interaction, integral_prod_symm _ (interactionKernel_integrable P Q h hε),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Q.ae_mem_sampleSet] with b hb
  rw [inducedVelocity, real_inner_smul_left, real_inner_comm (U.tangent ε b),
    ← integral_inner (integrable_biotSavart_slice P h hε hb)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun a => real_inner_comm _ _)

private theorem measurable_coreKernel (C D : Core) : Measurable (coreKernel C D) := by
  let g (z : ℝ × ℝ) := (C.position z.1, C.tangent z.1, D.position z.2)
  have hg : Continuous g := (C.continuous_position.comp continuous_fst).prodMk
    ((C.continuous_tangent.comp continuous_fst).prodMk (D.continuous_position.comp continuous_snd))
  have hK : Measurable (fun z : ℝ × ℝ => biotSavartKernel
      (C.position z.1) (C.tangent z.1) (D.position z.2)) := by
    change Measurable ((fun z : Space × Space × Space => biotSavartKernel z.1 z.2.1 z.2.2) ∘ g)
    exact measurable_biotSavartKernel.comp hg.measurable
  have hPair : Measurable (fun z : ℝ × ℝ => (biotSavartKernel
      (C.position z.1) (C.tangent z.1) (D.position z.2), D.tangent z.2)) :=
    hK.prodMk (D.continuous_tangent.comp continuous_snd).measurable
  unfold coreKernel gaussKernel
  exact (continuous_inner (𝕜 := ℝ)).measurable.comp hPair

private def parameters : Sample × Sample → ℝ × ℝ := Prod.map Prod.snd Prod.snd

private theorem parameter_map (P Q : Profile) :
    Measure.map parameters (P.samples.prod Q.samples) = parameterMeasure.prod parameterMeasure := by
  have hsnd (R : Profile) : Measure.map (Prod.snd : Sample → ℝ) R.samples = parameterMeasure :=
    (measurePreserving_snd (μ := R.measure) (ν := parameterMeasure)).map_eq
  calc
    Measure.map parameters (P.samples.prod Q.samples) =
        (Measure.map Prod.snd P.samples).prod (Measure.map Prod.snd Q.samples) :=
      (Measure.map_prod_map P.samples Q.samples measurable_snd measurable_snd).symm
    _ = parameterMeasure.prod parameterMeasure := by rw [hsnd P, hsnd Q]

private theorem interactionKernel_zero (T U : Tube) (z : Sample × Sample) :
    interactionKernel T U 0 z = coreKernel T.core U.core (parameters z) := by
  simp [interactionKernel, coreKernel, parameters, Tube.position, Tube.tangent]

theorem interaction_zero (T U : Tube) (P Q : Profile) :
    interaction T U P Q 0 = gaussLinking T.core U.core := by
  have hMap : Measurable parameters := measurable_snd.prodMap measurable_snd
  have hInt : (∫ z, coreKernel T.core U.core z ∂Measure.map parameters (P.samples.prod Q.samples)) =
      ∫ z, coreKernel T.core U.core (parameters z) ∂(P.samples.prod Q.samples) :=
    integral_map_of_stronglyMeasurable hMap (measurable_coreKernel T.core U.core).stronglyMeasurable
  rw [parameter_map P Q] at hInt
  unfold interaction gaussLinking
  simp only [interactionKernel_zero]
  exact hInt.symm

set_option maxHeartbeats 800000 in
/-- The off-diagonal Biot–Savart kernel has a uniform bound on the compact sample sets as the
thickness tends to zero. Dominated convergence gives the Gauss linking integral of the axes. -/
theorem tendsto_interaction {T U : Tube} {δ : ℝ} (P Q : Profile)
    (h : Separated T.core U.core δ) :
    Tendsto (interaction T U P Q) (𝓝 0) (𝓝 (gaussLinking T.core U.core)) := by
  let K := Metric.closedBall (0 : ℝ) (δ / 4) ×ˢ (sampleSet ×ˢ sampleSet)
  let F (z : ℝ × (Sample × Sample)) := interactionKernel T U z.1 z.2
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sampleSet.prod isCompact_sampleSet)
  have hε (ε : ℝ) (he : ε ∈ Metric.closedBall (0 : ℝ) (δ / 4)) : |ε| ≤ δ / 4 := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using he
  have hF : ContinuousOn F K := by
    intro z hz
    exact (continuousAt_interactionKernel T U z
      (displaced_separated h (hε z.1 hz.1) hz.2.1 hz.2.2)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hF.norm
  have hNear : Metric.closedBall (0 : ℝ) (δ / 4) ∈ 𝓝 0 :=
    Metric.closedBall_mem_nhds _ (by linarith [h.1])
  rw [← interaction_zero T U P Q]
  refine tendsto_integral_filter_of_dominated_convergence (μ := P.samples.prod Q.samples)
    (F := interactionKernel T U) (f := interactionKernel T U 0)
    (fun _ => M) ?_ ?_ (integrable_const M) ?_
  · exact Eventually.of_forall fun ε => ((measurable_interactionKernel T U).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [hNear] with ε he
    filter_upwards [ae_samples_prod P Q] with z hz
    have hMem : (ε, z) ∈ K := ⟨he, hz⟩
    have hImage : ‖F (ε, z)‖ ∈ (fun q => ‖F q‖) '' K := mem_image_of_mem _ hMem
    exact hM hImage
  · filter_upwards [ae_samples_prod P Q] with z hz
    have hSmall : |(0 : ℝ)| ≤ δ / 4 := by rw [abs_zero]; linarith [h.1]
    let slice (e : ℝ) : ℝ × (Sample × Sample) := (e, z)
    have hSlice : ContinuousAt slice 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hCont : ContinuousAt F (slice 0) :=
      continuousAt_interactionKernel T U (0, z) (displaced_separated h hSmall hz.1 hz.2)
    exact hCont.comp hSlice

end
end SST.ThinTube
