import SST.Vorticity.SelfHelicity

namespace SST.ThinTube

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

/-- Choose one orientation of each pair of distinct indices for the mutual sum. -/
def tubePairs {ι : Type*} [LinearOrder ι] (s : Finset ι) : Finset (ι × ι) :=
  (s ×ˢ s).filter (fun ij => ij.1 < ij.2)

theorem mem_tubePairs {ι : Type*} [LinearOrder ι] {s : Finset ι} {ij : ι × ι} :
    ij ∈ tubePairs s ↔ ij.1 ∈ s ∧ ij.2 ∈ s ∧ ij.1 < ij.2 := by
  simp [tubePairs, and_assoc]

/-- Every ordered cross term occurs exactly once in the paired sum. -/
theorem sum_square_eq_diag_add_pairs {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (f : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) =
      (∑ i ∈ s, f i i) + ∑ ij ∈ tubePairs s, (f ij.1 ij.2 + f ij.2 ij.1) := by
  classical
  have hDiagonal (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, if i = j then f i j else 0) = f i i := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  have hSplit (i j : ι) :
      f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, hij.asymm]
    · simp
    · simp [hji, hji.ne', hji.asymm]
  calc
    _ = (∑ i ∈ s, ∑ j ∈ s, if i = j then f i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) := by
      simp_rw [← Finset.sum_add_distrib, ← hSplit]
    _ = (∑ i ∈ s, f i i) + ∑ ij ∈ tubePairs s, (f ij.1 ij.2 + f ij.2 ij.1) := by
      rw [Finset.sum_congr rfl hDiagonal]
      have hSwap : (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) =
          ∑ i ∈ s, ∑ j ∈ s, if i < j then f j i else 0 := Finset.sum_comm
      rw [hSwap, add_assoc, ← Finset.sum_add_distrib]
      simp only [tubePairs, Finset.sum_filter, Finset.sum_product]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j <;> simp [h]

private theorem vorticity_zero (q : Helicity.SpaceTime) : vorticity 0 q = 0 := by
  have h (i : Fin 3) : Helicity.components (0 : Velocity) i = 0 := rfl
  simp [vorticity, Helicity.curl, Helicity.directional, h, fderiv_zero]
  rfl

private theorem vorticity_sum {ι : Type*} (s : Finset ι) (u : ι → Velocity)
    (q : Helicity.SpaceTime) (hd : ∀ i ∈ s, DifferentiableAt ℝ (u i) q) :
    vorticity (∑ i ∈ s, u i) q = ∑ i ∈ s, vorticity (u i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vorticity_zero]
  | @insert i s hi ih =>
    have hTail j (hj : j ∈ s) := hd j (Finset.mem_insert_of_mem hj)
    have hSum : DifferentiableAt ℝ (∑ j ∈ s, u j) q := DifferentiableAt.sum hTail
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      vorticity_add (hd i (Finset.mem_insert_self i s)) hSum, ih hTail]

/-- The quadratic Eulerian helicity of a finite superposition expands into a
diagonal sum and one two-direction contribution for each distinct pair. -/
theorem total_sum_eq_self_add_mutual {ι : Type*} [LinearOrder ι] (s : Finset ι) (u : ι → Velocity)
    {region : Set Helicity.Coordinates} {t : ℝ} (hRegion : IsCompact region)
    (hSmooth : ∀ i ∈ s, ∀ x ∈ region, ContDiffAt ℝ 1 (u i) (t, Helicity.fromCoordinates x)) :
    Helicity.total (∑ i ∈ s, u i) region t = (∑ i ∈ s, Helicity.total (u i) region t) +
      ∑ ij ∈ tubePairs s, (mixedHelicity (u ij.1) (u ij.2) region t +
        mixedHelicity (u ij.2) (u ij.1) region t) := by
  have hOrdered : Helicity.total (∑ i ∈ s, u i) region t =
      ∑ i ∈ s, ∑ j ∈ s, mixedHelicity (u i) (u j) region t := by
    rw [total_eq_mixed]
    unfold mixedHelicity
    let F (i j : ι) (x : Helicity.Coordinates) :=
      ⟪u i (t, Helicity.fromCoordinates x), vorticity (u j) (t, Helicity.fromCoordinates x)⟫_ℝ
    have hPoint (x : Helicity.Coordinates) (hx : x ∈ region) :
        ⟪(∑ i ∈ s, u i) (t, Helicity.fromCoordinates x),
          vorticity (∑ j ∈ s, u j) (t, Helicity.fromCoordinates x)⟫_ℝ =
          ∑ i ∈ s, ∑ j ∈ s, F i j x := by
      rw [vorticity_sum s u _ (fun i hi => (hSmooth i hi x hx).differentiableAt one_ne_zero),
        Finset.sum_apply, sum_inner]
      simp_rw [inner_sum, F]
    rw [setIntegral_congr_fun hRegion.measurableSet hPoint]
    have hInt (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : IntegrableOn (F i j) region :=
      integrable_pairing hRegion (hSmooth i hi) (hSmooth j hj)
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hInt i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum _ (hInt i hi)
  rw [hOrdered, sum_square_eq_diag_add_pairs]
  simp only [total_eq_mixed]

/-- T016 with supplied self-helicity limits. T011 is applied to each mutually
disjoint pair independently before taking the finite sum of limits. -/
theorem tendsto_totalHelicity_finset_of_selfLimits {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {u : ι → ℝ → Velocity} {T : ι → Tube} {P : ι → Profile} {Γ S : ι → ℝ}
    {region : Set Helicity.Coordinates} {t : ℝ} (hRegion : IsCompact region)
    (hSmooth : ∀ᶠ ε in 𝓝[>] 0, ∀ i ∈ s, ∀ x ∈ region,
      ContDiffAt ℝ 1 (u i ε) (t, Helicity.fromCoordinates x))
    (hDisjoint : ∀ ij ∈ tubePairs s,
      Disjoint ((T ij.1).core.position '' parameterInterval)
        ((T ij.2).core.position '' parameterInterval))
    (hPair : ∀ ij ∈ tubePairs s, ∀ᶠ ε in 𝓝[>] 0,
      PairRealization (u ij.1 ε) (u ij.2 ε) region t (T ij.1) (T ij.2)
        (P ij.1) (P ij.2) (Γ ij.1) (Γ ij.2) ε)
    (hSelf : ∀ i ∈ s,
      Tendsto (fun ε => Helicity.total (u i ε) region t) (𝓝[>] 0) (𝓝 (S i))) :
    Tendsto (fun ε => Helicity.total (∑ i ∈ s, u i ε) region t) (𝓝[>] 0)
      (𝓝 ((∑ i ∈ s, S i) + ∑ ij ∈ tubePairs s,
        linkageTerm (Γ ij.1) (Γ ij.2) (gaussLinking (T ij.1).core (T ij.2).core))) := by
  have hMutual (ij : ι × ι) (hij : ij ∈ tubePairs s) :
      Tendsto (fun ε => mixedHelicity (u ij.1 ε) (u ij.2 ε) region t +
        mixedHelicity (u ij.2 ε) (u ij.1 ε) region t) (𝓝[>] 0)
        (𝓝 (linkageTerm (Γ ij.1) (Γ ij.2) (gaussLinking (T ij.1).core (T ij.2).core))) := by
    obtain ⟨_, hSep⟩ := separated_of_disjoint (hDisjoint ij hij)
    exact tendsto_mutualHelicity hSep (hPair ij hij)
  apply ((tendsto_finsetSum s hSelf).add (tendsto_finsetSum (tubePairs s) hMutual)).congr'
  exact hSmooth.mono fun ε hε => (total_sum_eq_self_add_mutual s (fun i => u i ε) hRegion hε).symm

/-- T016 for coherently framed tubes. The diagonal terms come from the T015
self-realizations at the same positive widths as the T011 mutual terms. -/
theorem tendsto_totalHelicity_finset_of_ribbons {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {u : ι → ℝ → Velocity} {T : ι → Tube} {P : ι → Profile} {R : ι → Ribbon} {Γ width : ι → ℝ}
    {region : Set Helicity.Coordinates} {t : ℝ} (hRegion : IsCompact region)
    (hSmooth : ∀ᶠ ε in 𝓝[>] 0, ∀ i ∈ s, ∀ x ∈ region,
      ContDiffAt ℝ 1 (u i ε) (t, Helicity.fromCoordinates x))
    (hDisjoint : ∀ ij ∈ tubePairs s,
      Disjoint ((T ij.1).core.position '' parameterInterval)
        ((T ij.2).core.position '' parameterInterval))
    (hPair : ∀ ij ∈ tubePairs s, ∀ᶠ ε in 𝓝[>] 0,
      PairRealization (u ij.1 ε) (u ij.2 ε) region t (T ij.1) (T ij.2)
        (P ij.1) (P ij.2) (Γ ij.1) (Γ ij.2) ε)
    (hAtomless : ∀ i ∈ s, ∀ a : Space, (P i).measure {a} = 0)
    (hSelf : ∀ i ∈ s, ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u i ε) region t (T i) (P i) (Γ i) ε ∧
      CoherentRibbon (T i) (P i) (R i) ε (width i)) :
    Tendsto (fun ε => Helicity.total (∑ i ∈ s, u i ε) region t) (𝓝[>] 0)
      (𝓝 ((∑ i ∈ s, Γ i ^ 2 * (R i).selfLinking (width i)) + ∑ ij ∈ tubePairs s,
        linkageTerm (Γ ij.1) (Γ ij.2) (gaussLinking (T ij.1).core (T ij.2).core))) :=
  tendsto_totalHelicity_finset_of_selfLimits s hRegion hSmooth hDisjoint hPair
    (fun i hi => tendsto_ribbonSelfHelicity (hAtomless i hi) (hSelf i hi))

/-- Replace the self terms with the applicable T014 identities and the mutual
Gauss values with their T012 integer identifications. -/
theorem tendsto_totalHelicity_finset_of_writhe_twist_degree {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {u : ι → ℝ → Velocity} {T : ι → Tube} {P : ι → Profile} {R : ι → Ribbon} {Γ width : ι → ℝ}
    {region : Set Helicity.Coordinates} {t : ℝ} {link : ι × ι → ℤ}
    (hRegion : IsCompact region)
    (hSmooth : ∀ᶠ ε in 𝓝[>] 0, ∀ i ∈ s, ∀ x ∈ region,
      ContDiffAt ℝ 1 (u i ε) (t, Helicity.fromCoordinates x))
    (hDisjoint : ∀ ij ∈ tubePairs s,
      Disjoint ((T ij.1).core.position '' parameterInterval)
        ((T ij.2).core.position '' parameterInterval))
    (hPair : ∀ ij ∈ tubePairs s, ∀ᶠ ε in 𝓝[>] 0,
      PairRealization (u ij.1 ε) (u ij.2 ε) region t (T ij.1) (T ij.2)
        (P ij.1) (P ij.2) (Γ ij.1) (Γ ij.2) ε)
    (hAtomless : ∀ i ∈ s, ∀ a : Space, (P i).measure {a} = 0)
    (hSelf : ∀ i ∈ s, ∀ᶠ ε in 𝓝[>] 0, SelfRealization (u i ε) region t (T i) (P i) (Γ i) ε ∧
      CoherentRibbon (T i) (P i) (R i) ε (width i))
    (hCWF : ∀ i ∈ s, (R i).selfLinking (width i) = writhe (R i).core + (R i).twist)
    (hDegree : ∀ ij ∈ tubePairs s, ∃ d : GaussDegreeData (T ij.1).core (T ij.2).core,
      d.degree = link ij) :
    Tendsto (fun ε => Helicity.total (∑ i ∈ s, u i ε) region t) (𝓝[>] 0)
      (𝓝 ((∑ i ∈ s, Γ i ^ 2 * (writhe (R i).core + (R i).twist)) +
        2 * ∑ ij ∈ tubePairs s, Γ ij.1 * Γ ij.2 * (link ij : ℝ))) := by
  have hLimit := tendsto_totalHelicity_finset_of_ribbons s hRegion hSmooth hDisjoint hPair
    hAtomless hSelf
  have hDiag : (∑ i ∈ s, Γ i ^ 2 * (R i).selfLinking (width i)) =
      ∑ i ∈ s, Γ i ^ 2 * (writhe (R i).core + (R i).twist) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hCWF i hi]
  have hOff : (∑ ij ∈ tubePairs s,
      linkageTerm (Γ ij.1) (Γ ij.2) (gaussLinking (T ij.1).core (T ij.2).core)) =
      2 * ∑ ij ∈ tubePairs s, Γ ij.1 * Γ ij.2 * (link ij : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    obtain ⟨_, hSep⟩ := separated_of_disjoint (hDisjoint ij hij)
    obtain ⟨d, hd⟩ := hDegree ij hij
    rw [gaussLinking_eq_degree hSep d, hd, linkageTerm]
    ring
  rwa [hDiag, hOff] at hLimit

/-- Kelvin and linking invariance preserve the assembled T016 weight when every
core and reference push-off has the stated material-loop transport. -/
theorem finiteRibbonWeight_eq_of_material_loops {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {u : Velocity} {p : Helicity.ScalarField} {R : ι → ℝ → Ribbon} {width : ι → ℝ}
    {times : Set ℝ} {labelsCore labelsEdge : ι → Set ℝ} {domain : Set Space} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hCore : ∀ i ∈ s, SmoothMaterialLoop u (coreMotion fun t => (R i t).core)
      times domain (labelsCore i) 0 1)
    (hEdge : ∀ i ∈ s, SmoothMaterialLoop u (coreMotion fun t => (R i t).pushOff (width i))
      times domain (labelsEdge i) 0 1)
    (hSelf : ∀ i ∈ s, DisjointCoreMotion (fun t => (R i t).core) (fun t => (R i t).pushOff (width i))
      times)
    (hPair : ∀ ij ∈ tubePairs s,
      DisjointCoreMotion (fun t => (R ij.1 t).core) (fun t => (R ij.2 t).core) times)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    let Γ (i : ι) (t : ℝ) := coreCirculation u (fun τ => (R i τ).core) t
    ((∑ i ∈ s, (Γ i t₁) ^ 2 * (R i t₁).selfLinking (width i)) + ∑ ij ∈ tubePairs s,
      linkageTerm (Γ ij.1 t₁) (Γ ij.2 t₁) (gaussLinking (R ij.1 t₁).core (R ij.2 t₁).core)) =
    ((∑ i ∈ s, (Γ i t₀) ^ 2 * (R i t₀).selfLinking (width i)) + ∑ ij ∈ tubePairs s,
      linkageTerm (Γ ij.1 t₀) (Γ ij.2 t₀) (gaussLinking (R ij.1 t₀).core (R ij.2 t₀).core)) := by
  dsimp only
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    exact ribbonWeight_eq_of_material_loops hTimes hConnected hEuler (hCore i hi) (hEdge i hi)
      (hSelf i hi) ht₀ ht₁
  · apply Finset.sum_congr rfl
    intro ij hij
    obtain ⟨hi, hj, _⟩ := mem_tubePairs.mp hij
    exact linkageTerm_eq_of_material_deformation hTimes hConnected hEuler (hCore ij.1 hi)
      (hCore ij.2 hj) (hPair ij hij) ht₀ ht₁

end
end SST.ThinTube
