import SST.Vorticity.Ribbon
import SST.Vorticity.CoreFrequency
import SST.ElectronClosure.HornMass
import SST.Constants.CanonV0836
import SST.SwirlClock.CircularKinematics
import SST.SwirlClock.WeakSwirl
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod

namespace SST.ThinTube

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

noncomputable section

def Tube.strand (T : Tube) (ε : ℝ) {a : Space} (ha : a ∈ Metric.closedBall 0 1) : Core where
  position := fun s => T.position ε (a, s)
  tangent := fun s => T.tangent ε (a, s)
  continuous_position := T.core.continuous_position.add
    ((T.continuous_offset.comp (continuous_const.prodMk continuous_id)).const_smul ε)
  continuous_tangent := T.core.continuous_tangent.add
    ((T.continuous_offsetTangent.comp (continuous_const.prodMk continuous_id)).const_smul ε)
  hasDerivAt := fun _ hs => T.strand_hasDerivAt ε ⟨ha, hs⟩
  closed := T.strand_closed ε ha

/-- Smooth disjoint transport of two oriented strands to the two edges of a ribbon. -/
def RibbonPairDeformation (C₀ D₀ : Core) (R : Ribbon) (width : ℝ) : Prop :=
  ∃ (C D : ℝ → Core) (times : Set ℝ),
    IsOpen times ∧ IsPreconnected times ∧ (0 : ℝ) ∈ times ∧ (1 : ℝ) ∈ times ∧
    ContDiffOn ℝ 2 (coreMotion C) (times ×ˢ univ) ∧
    ContDiffOn ℝ 2 (coreMotion D) (times ×ˢ univ) ∧
    DisjointCoreMotion C D times ∧
    C 0 = C₀ ∧ D 0 = D₀ ∧ C 1 = R.core ∧ D 1 = R.pushOff width

/-- Almost every distinct pair of transverse labels can be moved to one reference
ribbon. The transverse profile may be carried by a disk in the ambient label space. -/
structure CoherentRibbon (T : Tube) (P : Profile) (R : Ribbon) (ε width : ℝ) : Prop where
  axis : T.core = R.core
  transport : ∀ᵐ a ∂P.measure, ∀ᵐ b ∂P.measure,
    ∀ (ha : a ∈ Metric.closedBall (0 : Space) 1) (hb : b ∈ Metric.closedBall (0 : Space) 1),
      a ≠ b → RibbonPairDeformation (T.strand ε ha) (T.strand ε hb) R width

theorem RibbonPairDeformation.linking_eq {C₀ D₀ : Core} {R : Ribbon} {width : ℝ}
    (h : RibbonPairDeformation C₀ D₀ R width) : gaussLinking C₀ D₀ = R.selfLinking width := by
  obtain ⟨C, D, times, hOpen, hConnected, h0, h1, hC, hD, hDisjoint, hC0, hD0, hC1, hD1⟩ :=
    h
  have hLink := gaussLinking_eq_of_smooth_deformation (C := C) (D := D) hOpen hConnected
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hC hD hDisjoint h0 h1
  rw [hC0, hD0, hC1, hD1] at hLink
  exact hLink.symm

def selfBiotSavartKernel (T : Tube) (ε : ℝ) (z : Sample × Sample) : Space :=
  biotSavartKernel (T.position ε z.1) (T.tangent ε z.1) (T.position ε z.2)

/-- Same-tube current and free-space velocity representation. Absolute Bochner
integrability of the vector Biot–Savart kernel justifies same-tube Fubini. -/
structure SelfRealization (u : Velocity) (region : Set Helicity.Coordinates) (t : ℝ)
    (T : Tube) (P : Profile) (Γ ε : ℝ) : Prop where
  measurable : Measurable (fun x => u (t, x))
  current : RepresentsCurrent u region t T P Γ ε
  induced : ∀ᵐ b ∂P.samples, u (t, T.position ε b) = inducedVelocity T P Γ ε (T.position ε b)
  absolute_integrable : Integrable (selfBiotSavartKernel T ε) (P.samples.prod P.samples)

private theorem Tube.continuous_tangent_at_width (T : Tube) (ε : ℝ) :
    Continuous (T.tangent ε) :=
  (T.core.continuous_tangent.comp continuous_snd).add (T.continuous_offsetTangent.const_smul ε)

private theorem ae_sample_pairs (P : Profile) :
    ∀ᵐ z ∂P.samples.prod P.samples, z.1 ∈ sampleSet ∧ z.2 ∈ sampleSet := by
  change ∀ᵐ z ∂P.samples.prod P.samples, z ∈ sampleSet ×ˢ sampleSet
  rw [Measure.ae_prod_mem_iff_ae_ae_mem]
  · filter_upwards [P.ae_mem_sampleSet] with a ha
    filter_upwards [P.ae_mem_sampleSet] with b hb
    exact ⟨ha, hb⟩
  · exact (measurableSet_closedBall.prod measurableSet_Icc).prod
      (measurableSet_closedBall.prod measurableSet_Icc)

theorem integrable_selfInteraction {T : Tube} {P : Profile} {ε : ℝ}
    (hAbs : Integrable (selfBiotSavartKernel T ε) (P.samples.prod P.samples)) :
    Integrable (interactionKernel T T ε) (P.samples.prod P.samples) := by
  have hComp : IsCompact sampleSet := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hComp.bddAbove_image (T.continuous_tangent_at_width ε).norm.continuousOn
  refine (hAbs.norm.mul_const M).mono' ?_ ?_
  · exact hAbs.aestronglyMeasurable.inner
      ((T.continuous_tangent_at_width ε).comp continuous_snd).aestronglyMeasurable
  · filter_upwards [ae_sample_pairs P] with z hz
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (hM (mem_image_of_mem _ hz.2)) (norm_nonneg _))

/-- Equality of the Eulerian self term with the averaged strand Gauss interaction.
The same-tube interaction is counted once. -/
theorem total_eq_selfInteraction {u : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    {T : Tube} {P : Profile} {Γ ε : ℝ} (h : SelfRealization u region t T P Γ ε) :
    Helicity.total u region t = Γ ^ 2 * interaction T T P P ε := by
  rw [total_eq_mixed, mixedHelicity, h.current _ h.measurable]
  have hPair :
      (∫ b, ⟪u (t, T.position ε b), T.tangent ε b⟫_ℝ ∂P.samples) =
        Γ * interaction T T P P ε := by
    rw [interaction, integral_prod_symm _ (integrable_selfInteraction h.absolute_integrable),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.induced, h.absolute_integrable.prod_left_ae] with b hb hInt
    change Integrable (fun a => biotSavartKernel (T.position ε a) (T.tangent ε a)
      (T.position ε b)) P.samples at hInt
    rw [hb, inducedVelocity, real_inner_smul_left, real_inner_comm (T.tangent ε b),
      ← integral_inner hInt]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun a => real_inner_comm _ _)
  rw [hPair]
  ring

private theorem measurePreserving_prodMap {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} {κ : Measure γ} {ρ : Measure δ}
    [SFinite μ] [SFinite κ] {f : α → β} {g : γ → δ}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g κ ρ) :
    MeasurePreserving (Prod.map f g) (μ.prod κ) (ν.prod ρ) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← hf.map_eq, ← hg.map_eq, Measure.map_prod_map _ _ hf.measurable hg.measurable]

private def groupLabels : Sample × Sample ≃ᵐ (Space × Space) × Parameters :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl Space).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
          MeasurableEquiv.prodAssoc))) |>.trans MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_groupLabels (P : Profile) :
    MeasurePreserving groupLabels (P.samples.prod P.samples)
      ((P.measure.prod P.measure).prod parameterArea) := by
  let μ := P.measure
  let ν := parameterMeasure
  have hSwap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × Space ≃ᵐ Space × ℝ)
      (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hInner := (measurePreserving_prodAssoc μ ν ν).comp
    (measurePreserving_prodMap hSwap (MeasurePreserving.id ν))
  have hUndo := (measurePreserving_prodAssoc ν μ ν).symm MeasurableEquiv.prodAssoc
  have hMid := measurePreserving_prodMap (MeasurePreserving.id μ) (hInner.comp hUndo)
  have hEnd := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm MeasurableEquiv.prodAssoc
  exact hEnd.comp (hMid.comp (measurePreserving_prodAssoc μ ν (μ.prod ν)))

/-- An atomless transverse profile omits the coincident-strand diagonal. The coherent
pair links can therefore be integrated at finite width with their common value. -/
theorem selfInteraction_eq_ribbonLink {T : Tube} {P : Profile} {R : Ribbon} {ε width : ℝ}
    (hInt : Integrable (interactionKernel T T ε) (P.samples.prod P.samples))
    (hP : ∀ a : Space, P.measure {a} = 0) (hR : CoherentRibbon T P R ε width) :
    interaction T T P P ε = R.selfLinking width := by
  have : IsProbabilityMeasure parameterArea := by unfold parameterArea; infer_instance
  let F (z : (Space × Space) × Parameters) :=
    interactionKernel T T ε ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hMap := measurePreserving_groupLabels P
  have hF : Integrable F ((P.measure.prod P.measure).prod parameterArea) :=
    (hMap.integrable_comp_emb groupLabels.measurableEmbedding).mp hInt
  change (∫ z, F (groupLabels z) ∂P.samples.prod P.samples) = _
  rw [hMap.integral_comp groupLabels.measurableEmbedding, integral_prod _ hF,
    integral_prod _ hF.integral_prod_left]
  have hAE : (fun a : Space => ∫ b, ∫ z, F ((a, b), z) ∂parameterArea ∂P.measure) =ᵐ[P.measure]
      fun _ => R.selfLinking width := by
    filter_upwards [P.supported, hR.transport] with a ha hTransport
    have hne : ∀ᵐ b ∂P.measure, a ≠ b := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton'] using hP a
    have hPairs : (fun b => ∫ z, F ((a, b), z) ∂parameterArea) =ᵐ[P.measure]
        fun _ => R.selfLinking width := by
      filter_upwards [P.supported, hne, hTransport] with b hb hab hPair
      exact (hPair ha hb hab).linking_eq
    rw [integral_congr_ae hPairs, integral_const, probReal_univ, one_smul]
  rw [integral_congr_ae hAE, integral_const, probReal_univ, one_smul]

/-- T015 for a coherently framed single tube, at every realized positive width. -/
theorem total_eq_ribbonSelfHelicity {u : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    {T : Tube} {P : Profile} {Γ ε width : ℝ} {R : Ribbon}
    (h : SelfRealization u region t T P Γ ε)
    (hP : ∀ a : Space, P.measure {a} = 0) (hR : CoherentRibbon T P R ε width) :
    Helicity.total u region t = Γ ^ 2 * R.selfLinking width := by
  rw [total_eq_selfInteraction h,
    selfInteraction_eq_ribbonLink (integrable_selfInteraction h.absolute_integrable) hP hR]

theorem tendsto_ribbonSelfHelicity {u : ℝ → Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    {T : Tube} {P : Profile} {Γ width : ℝ} {R : Ribbon}
    (hP : ∀ a : Space, P.measure {a} = 0)
    (h : ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u ε) region t T P Γ ε ∧ CoherentRibbon T P R ε width) :
    Tendsto (fun ε => Helicity.total (u ε) region t) (𝓝[>] 0) (𝓝 (Γ ^ 2 * R.selfLinking width)) := by
  apply tendsto_const_nhds.congr'
  exact h.mono fun _ hε => (total_eq_ribbonSelfHelicity hε.1 hP hε.2).symm

theorem tendsto_ribbonSelfHelicity_of_degree {u : ℝ → Velocity} {region : Set Helicity.Coordinates}
    {t : ℝ} {T : Tube} {P : Profile} {Γ width δ : ℝ} {R : Ribbon}
    (hP : ∀ a : Space, P.measure {a} = 0)
    (h : ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u ε) region t T P Γ ε ∧ CoherentRibbon T P R ε width)
    (hSep : Separated R.core (R.pushOff width) δ) (data : GaussDegreeData R.core (R.pushOff width)) :
    Tendsto (fun ε => Helicity.total (u ε) region t) (𝓝[>] 0) (𝓝 (Γ ^ 2 * (data.degree : ℝ))) := by
  rw [← R.selfLinking_eq_degree hSep data]
  exact tendsto_ribbonSelfHelicity hP h

theorem tendsto_ribbonSelfHelicity_of_writhe_add_twist {u : ℝ → Velocity}
    {region : Set Helicity.Coordinates} {t : ℝ} {T : Tube} {P : Profile} {Γ width : ℝ} {R : Ribbon}
    (hP : ∀ a : Space, P.measure {a} = 0)
    (h : ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u ε) region t T P Γ ε ∧ CoherentRibbon T P R ε width)
    (hCWF : R.selfLinking width = writhe R.core + R.twist) :
    Tendsto (fun ε => Helicity.total (u ε) region t) (𝓝[>] 0)
      (𝓝 (Γ ^ 2 * (writhe R.core + R.twist))) := by
  rw [← hCWF]
  exact tendsto_ribbonSelfHelicity hP h

/-- T001 assigns the helicity unit to circulation squared times dimensionless self-linking. -/
theorem ribbonSelfHelicity_dimension :
    ((CanonV0836.dimensionOf .circulationQuantum) ^ (2 : ℕ) *
      (CanonV0836.dimensionOf .pi)).exponents = [0, 4, -2, 0, 0, 0, 0] := by decide

/-- When a T002 circular contour supplies the current strength, its T003 angular
rate gives the equivalent normalization of the T015 weight. -/
theorem ribbonWeight_of_circular_strength (velocity : ℂ → ℂ) (center : ℂ)
    {angle : ℝ → ℝ} {Γ rad freq speed t width : ℝ} (R : Ribbon)
    (hΓ : Γ = circulationAlong velocity (circleMap center rad) 0 (2 * Real.pi))
    (hr : 0 < rad) (hAngle : HasDerivAt angle freq t)
    (hAt : HasDerivAt (fun s => circleMap center rad (angle s))
      (speed • circleUnitTangent center rad (angle t)) t)
    (hOnCircle : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      velocity (circleMap center rad θ) = speed • circleUnitTangent center rad θ) :
    Γ ^ 2 * R.selfLinking width = (2 * Real.pi * rad * speed) ^ 2 * R.selfLinking width ∧
      Γ ^ 2 * R.selfLinking width = (2 * Real.pi * rad ^ 2 * freq) ^ 2 * R.selfLinking width := by
  constructor
  · rw [hΓ, circulation_circle_of_constant_tangent velocity center hr hOnCircle]
  · rw [hΓ, circulation_circle_of_coreFrequency velocity center hr hAngle hAt hOnCircle]

/-- On the T002 contour the T004 and T005 clock bounds can be written using
the same circulation strength as T015. -/
theorem swirlClock_bounds_of_ribbon_strength (velocity : ℂ → ℂ) (center : ℂ)
    {Γ r speed c : ℝ} (hΓ : Γ = circulationAlong velocity (circleMap center r) 0 (2 * Real.pi))
    (hr : 0 < r) (hc : 0 < c) (hSpeed : |speed| ≤ c)
    (hOnCircle : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      velocity (circleMap center r θ) = speed • circleUnitTangent center r θ) :
    let q := Γ / (2 * Real.pi * r * c)
    0 ≤ swirlClock speed c ∧ swirlClock speed c ≤ 1 ∧
      q ^ 4 / 8 ≤ (1 - q ^ 2 / 2) - swirlClock speed c ∧
      (1 - q ^ 2 / 2) - swirlClock speed c ≤ q ^ 4 / 2 := by
  have hRatio : speed / c = Γ / (2 * Real.pi * r * c) := by
    rw [hΓ]
    exact swirlRatio_eq_of_circleCirculation velocity center c hr hOnCircle
  dsimp only
  rw [← hRatio]
  obtain ⟨_, hLow, hHigh⟩ := swirlClock_bounds_of_abs_le hc hSpeed
  exact ⟨hLow, hHigh, swirlClock_quadratic_error_bounds hc hSpeed⟩

/-- T008 preserves its horn-envelope mass while the T002-normalized helicity
weight at fixed self-linking scales by the square of the speed–radius scale. -/
theorem horn_rescale_and_ribbonWeight {ρ v r c a b width : ℝ} (R : Ribbon)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    massFromHorn (ρ / (a ^ 2 * b ^ 3)) (a * v) (b * r) c = massFromHorn ρ v r c ∧
    (2 * Real.pi * (b * r) * (a * v)) ^ 2 * R.selfLinking width =
      (a * b) ^ 2 * ((2 * Real.pi * r * v) ^ 2 * R.selfLinking width) := by
  refine ⟨massFromHorn_scale ha hb, ?_⟩
  ring

/-- Kelvin preserves the strength of the material core. T013 preserves the
self-linking when its reference push-off is a disjoint material loop as well. -/
theorem ribbonWeight_eq_of_material_loops {u : Velocity} {p : Helicity.ScalarField}
    {R : ℝ → Ribbon} {times labels₁ labels₂ : Set ℝ} {domain : Set Space} {t₀ t₁ width : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hCore : SmoothMaterialLoop u (coreMotion fun t => (R t).core) times domain labels₁ 0 1)
    (hEdge : SmoothMaterialLoop u (coreMotion fun t => (R t).pushOff width) times domain labels₂ 0 1)
    (hDisjoint : DisjointCoreMotion (fun t => (R t).core) (fun t => (R t).pushOff width) times)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    (coreCirculation u (fun t => (R t).core) t₁) ^ 2 * (R t₁).selfLinking width =
      (coreCirculation u (fun t => (R t).core) t₀) ^ 2 * (R t₀).selfLinking width := by
  have hCirc : coreCirculation u (fun t => (R t).core) t₁ =
      coreCirculation u (fun t => (R t).core) t₀ :=
    kelvin_circulation hTimes hConnected hEuler hCore ht₀ ht₁
  have hLink : (R t₁).selfLinking width = (R t₀).selfLinking width :=
    gaussLinking_eq_of_material_loops (C := fun t => (R t).core) (D := fun t => (R t).pushOff width)
      hTimes hConnected hCore hEdge hDisjoint ht₀ ht₁
  rw [hCirc, hLink]

/-- T010 preserves finite-width helicity under zero net flux. With the T015
realizations at both times it therefore preserves their limiting weights. -/
theorem ribbonWeights_eq_of_euler_limits {u : ℝ → Velocity} {p : ℝ → Helicity.ScalarField}
    {times : Set ℝ} {domain : Set Space} {region : Set Helicity.Coordinates}
    {t₀ t₁ Γ₀ Γ₁ width₀ width₁ : ℝ} {T₀ T₁ : Tube} {P₀ P₁ : Profile} {R₀ R₁ : Ribbon}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, Helicity.fromCoordinates x ∈ domain)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (hEuler : ∀ᶠ ε in 𝓝[>] 0, IncompressibleEulerOn (u ε) (p ε) times domain ∧
      ContDiffOn ℝ 2 (u ε) (times ×ˢ domain) ∧ ContDiffOn ℝ 2 (p ε) (times ×ˢ domain) ∧
      ∀ t ∈ times, (∫ x in region, Helicity.div (Helicity.flux (u ε) (p ε))
        (t, Helicity.fromCoordinates x)) = 0)
    (hP₀ : ∀ a : Space, P₀.measure {a} = 0) (hP₁ : ∀ a : Space, P₁.measure {a} = 0)
    (h₀ : ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u ε) region t₀ T₀ P₀ Γ₀ ε ∧
      CoherentRibbon T₀ P₀ R₀ ε width₀)
    (h₁ : ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u ε) region t₁ T₁ P₁ Γ₁ ε ∧
      CoherentRibbon T₁ P₁ R₁ ε width₁) :
    Γ₁ ^ 2 * R₁.selfLinking width₁ = Γ₀ ^ 2 * R₀.selfLinking width₀ :=
  totalHelicity_limits_eq_of_euler hTimes hConnected hRegion hInside ht₀ ht₁ hEuler
    (tendsto_ribbonSelfHelicity hP₀ h₀) (tendsto_ribbonSelfHelicity hP₁ h₁)

private theorem cross_norm_bound (v w : Space) : ‖cross v w‖ ≤ 4 * (‖v‖ * ‖w‖) := by
  let M := ‖v‖ * ‖w‖
  have hM : 0 ≤ M := by positivity
  have hMul (i j : Fin 3) : ‖v i * w j‖ ≤ M := by
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le w j) (norm_nonneg _) (norm_nonneg _)
  have hDiff (i j : Fin 3) : ‖v i * w j - v j * w i‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hMul i j, hMul j i])
  have hCoord (i : Fin 3) : ‖(cross v w) i‖ ≤ 2 * M := by
    fin_cases i
    · exact hDiff 1 2
    · exact hDiff 2 0
    · exact hDiff 0 1
  apply le_of_sq_le_sq _ (by positivity)
  change ‖cross v w‖ ^ 2 ≤ (4 * M) ^ 2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  have hSq (i : Fin 3) : ‖(cross v w) i‖ ^ 2 ≤ (2 * M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hCoord i) 2
  nlinarith [hSq 0, hSq 1, hSq 2, sq_nonneg M]

private def inverseSquare (x : Space) : ℝ := ‖x‖ ^ (-(2 : ℝ))

private theorem biotSavart_norm_bound (x v y : Space) :
    ‖biotSavartKernel x v y‖ ≤ (‖v‖ / Real.pi) * inverseSquare (y - x) := by
  have hp := Real.pi_pos
  by_cases h : y - x = 0
  · simp [biotSavartKernel, inverseSquare, h, Real.zero_rpow (by norm_num : -(2 : ℝ) ≠ 0)]
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr h
  rw [biotSavartKernel, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cross_norm_bound v (y - x)) (by positivity)).trans_eq ?_
  rw [inverseSquare, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  field_simp [Real.pi_ne_zero, hn.ne']

private theorem inverseSquare_locallyIntegrable : LocallyIntegrable inverseSquare (volume : Measure Space) := by
  have hrank : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  refine locallyIntegrable_of_norm_le_rpow (μ := (volume : Measure Space)) (C := 1) (α := 2)
    (by rw [hrank]; norm_num) (by rw [hrank]; norm_num) (ae_of_all _ fun x => ?_) ?_
  · rw [one_mul]
    exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).le
  · exact (show Measurable inverseSquare from by unfold inverseSquare; fun_prop).aestronglyMeasurable

private theorem inverseSquare_pair_integrable (radius : ℝ) :
    Integrable (fun z : Space × Space => inverseSquare (z.2 - z.1))
      (((volume : Measure Space).restrict (Metric.closedBall 0 radius)).prod
        ((volume : Measure Space).restrict (Metric.closedBall 0 radius))) := by
  let μ : Measure Space := volume
  let B : Set Space := Metric.closedBall 0 radius
  let D : Set Space := Metric.closedBall 0 (2 * radius)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hD : IsCompact D := isCompact_closedBall _ _
  have hRad : IntegrableOn inverseSquare D μ := locallyIntegrable_iff.mp inverseSquare_locallyIntegrable D hD
  have hVol : μ B ≠ ⊤ := hB.measure_lt_top.ne
  have hSnd : Integrable inverseSquare (Measure.map Prod.snd ((μ.restrict B).prod (μ.restrict D))) := by
    rw [Measure.map_snd_prod, Measure.restrict_apply_univ]
    exact hRad.smul_measure hVol
  have hShift : IntegrableOn (fun z : Space × Space => inverseSquare z.2) (B ×ˢ D) (μ.prod μ) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hSnd.comp_measurable measurable_snd
  let e := MeasurableEquiv.shearSubRight Space
  have hMap : MeasurePreserving e (μ.prod μ) (μ.prod μ) := measurePreserving_prod_sub μ μ
  have hShift' := (hMap.restrict_preimage_emb e.measurableEmbedding (B ×ˢ D)
    ).integrable_comp_of_integrable hShift
  rw [Measure.prod_restrict]
  exact IntegrableOn.mono_set hShift' (by
    intro z hz
    have h₁ : ‖z.1‖ ≤ radius := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz.1
    have h₂ : ‖z.2‖ ≤ radius := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz.2
    have hDiff : z.2 - z.1 ∈ D := by
      change dist (z.2 - z.1) 0 ≤ 2 * radius
      rw [dist_zero_right]
      exact (norm_sub_le _ _).trans (by linarith)
    exact ⟨hz.1, hDiff⟩)

/-- A bounded spatial density on bounded support suffices for absolute integrability
of the same-tube Biot–Savart kernel, even at arbitrarily close strand pairs. -/
theorem integrable_selfBiotSavart_of_spatial_density (T : Tube) (P : Profile) (ε radius : ℝ)
    {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hDensity : Measure.map (T.position ε) P.samples ≤
      K • (volume : Measure Space).restrict (Metric.closedBall 0 radius)) :
    Integrable (selfBiotSavartKernel T ε) (P.samples.prod P.samples) := by
  have hPos : Continuous (T.position ε) :=
    (T.core.continuous_position.comp continuous_snd).add (T.continuous_offset.const_smul ε)
  have hTan := T.continuous_tangent_at_width ε
  let pos := T.position ε
  let μ := P.samples
  let ν := (volume : Measure Space).restrict (Metric.closedBall 0 radius)
  let F (z : Space × Space) := inverseSquare (z.2 - z.1)
  let posPair (q : Sample × Sample) := Prod.map pos pos q
  have hF : Integrable F (Measure.map posPair (μ.prod μ)) := by
    change Integrable F (Measure.map (Prod.map pos pos) (μ.prod μ))
    rw [← Measure.map_prod_map μ μ hPos.measurable hPos.measurable]
    apply Integrable.mono_measure _ (Measure.prod_mono hDensity hDensity)
    change Integrable F ((K • ν).prod (K • ν))
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact ((inverseSquare_pair_integrable radius).smul_measure hK).smul_measure hK
  have hPull : Integrable (fun q : Sample × Sample =>
      inverseSquare (T.position ε q.2 - T.position ε q.1)) (μ.prod μ) :=
    hF.comp_measurable (hPos.measurable.prodMap hPos.measurable)
  have hComp : IsCompact sampleSet := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hComp.bddAbove_image hTan.norm.continuousOn
  refine (hPull.const_mul (M / Real.pi)).mono' ?_ ?_
  · exact (measurable_biotSavartKernel.comp
      ((hPos.measurable.comp measurable_fst).prodMk
        ((hTan.measurable.comp measurable_fst).prodMk
          (hPos.measurable.comp measurable_snd)))).aestronglyMeasurable
  · filter_upwards [ae_sample_pairs P] with q hq
    exact (biotSavart_norm_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hM (mem_image_of_mem _ hq.1)) Real.pi_pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _))

theorem SelfRealization.of_spatial_density {u : Velocity} {region : Set Helicity.Coordinates}
    {t Γ ε radius : ℝ} {T : Tube} {P : Profile} {K : ℝ≥0∞}
    (hMeas : Measurable (fun x => u (t, x))) (hCurrent : RepresentsCurrent u region t T P Γ ε)
    (hInduced : ∀ᵐ b ∂P.samples, u (t, T.position ε b) = inducedVelocity T P Γ ε (T.position ε b))
    (hK : K ≠ ⊤) (hDensity : Measure.map (T.position ε) P.samples ≤
      K • (volume : Measure Space).restrict (Metric.closedBall 0 radius)) :
    SelfRealization u region t T P Γ ε :=
  ⟨hMeas, hCurrent, hInduced, integrable_selfBiotSavart_of_spatial_density T P ε radius hK hDensity⟩

/-- In the T011 two-tube limit the T015 self terms add to the existing mutual term. -/
theorem tendsto_totalHelicity_of_coherentRibbons {u v : ℝ → Velocity}
    {region : Set Helicity.Coordinates} {t : ℝ} {T U : Tube} {P Q : Profile}
    {R S : Ribbon} {Γ₁ Γ₂ δ width₁ width₂ : ℝ}
    (hRegion : IsCompact region) (hSep : Separated T.core U.core δ)
    (hPair : ∀ᶠ ε in 𝓝[>] 0, PairRealization (u ε) (v ε) region t T U P Q Γ₁ Γ₂ ε)
    (hP : ∀ a : Space, P.measure {a} = 0) (hQ : ∀ a : Space, Q.measure {a} = 0)
    (hU : ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u ε) region t T P Γ₁ ε ∧ CoherentRibbon T P R ε width₁)
    (hV : ∀ᶠ ε in 𝓝[>] 0, SelfRealization (v ε) region t U Q Γ₂ ε ∧ CoherentRibbon U Q S ε width₂) :
    Tendsto (fun ε => Helicity.total (u ε + v ε) region t) (𝓝[>] 0)
      (𝓝 (Γ₁ ^ 2 * R.selfLinking width₁ + Γ₂ ^ 2 * S.selfLinking width₂ +
        linkageTerm Γ₁ Γ₂ (gaussLinking T.core U.core))) :=
  tendsto_totalHelicity hRegion hSep hPair (tendsto_ribbonSelfHelicity hP hU)
    (tendsto_ribbonSelfHelicity hQ hV)

end
end SST.ThinTube
