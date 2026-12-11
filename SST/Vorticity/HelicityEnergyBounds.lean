import SST.Vorticity.EulerEnergy
import SST.Vorticity.VortexLinkHelicity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace SST.EulerEnergy

open Filter MeasureTheory Set
open Helicity (SpaceTime Coordinates fromCoordinates boxBoundaryFlux)
open ThinTube (Velocity vorticity)
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

/-- Enstrophy uses the same factor of one half as the T017 kinetic energy. -/
def enstrophy (u : Velocity) (region : Set Coordinates) (t : ℝ) : ℝ :=
  ∫ x in region, ‖vorticity u (t, fromCoordinates x)‖ ^ 2 / 2

theorem enstrophy_nonneg (u : Velocity) (region : Set Coordinates) (t : ℝ) :
    0 ≤ enstrophy u region t :=
  integral_nonneg fun _ => by positivity

private theorem sq_norm_toLp {f : Coordinates → EulerSpace3} {μ : Measure Coordinates}
    (h : MemLp f 2 μ) : ‖h.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Kinetic helicity controls the product of energy and enstrophy by Cauchy–Schwarz. -/
theorem helicity_sq_le_four_energy_enstrophy {u : Velocity}
    {region : Set Coordinates} {t : ℝ} (hRegion : IsCompact region)
    (hu : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, fromCoordinates x)) :
    (Helicity.total u region t) ^ 2 ≤ 4 * total u region t * enstrophy u region t := by
  let μ : Measure Coordinates := volume.restrict region
  let lift (x : Coordinates) : SpaceTime := (t, fromCoordinates x)
  let U (x : Coordinates) := u (lift x)
  let W (x : Coordinates) := vorticity u (lift x)
  have hLift : Continuous lift := continuous_const.prodMk fromCoordinates.continuous
  have hU : ContinuousOn U region := fun x hx =>
    ((show ContinuousAt u (lift x) from (hu x hx).continuousAt).comp (x := x)
      hLift.continuousAt).continuousWithinAt
  have hW : ContinuousOn W region := fun x hx =>
    ((show ContinuousAt (vorticity u) (lift x) from
      ThinTube.continuousAt_vorticity (hu x hx)).comp (x := x) hLift.continuousAt).continuousWithinAt
  have hUp : MemLp U 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hU.aestronglyMeasurable hRegion.measurableSet)).mpr
      ((hU.norm.pow 2).integrableOn_compact hRegion)
  have hWp : MemLp W 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hW.aestronglyMeasurable hRegion.measurableSet)).mpr
      ((hW.norm.pow 2).integrableOn_compact hRegion)
  let a := hUp.toLp U
  let b := hWp.toLp W
  have hInner : ⟪a, b⟫_ℝ = Helicity.total u region t := by
    rw [L2.inner_def, ThinTube.total_eq_mixed]
    apply integral_congr_ae
    filter_upwards [hUp.coeFn_toLp, hWp.coeFn_toLp] with x ha hb
    change ⟪a x, b x⟫_ℝ = ⟪U x, W x⟫_ℝ
    rw [ha, hb]
  have huSq : ‖a‖ ^ 2 = 2 * total u region t := by
    rw [sq_norm_toLp]
    change (∫ x in region, ‖U x‖ ^ 2) = 2 * ∫ x in region, ‖U x‖ ^ 2 / 2
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  have hwSq : ‖b‖ ^ 2 = 2 * enstrophy u region t := by
    rw [sq_norm_toLp]
    change (∫ x in region, ‖W x‖ ^ 2) = 2 * ∫ x in region, ‖W x‖ ^ 2 / 2
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) a b) 2
  rw [hInner, Real.norm_eq_abs, sq_abs, mul_pow, huSq, hwSq] at h
  nlinarith

theorem energy_lower_of_enstrophy_cap {u : Velocity} {region : Set Coordinates} {t Zmax : ℝ}
    (hRegion : IsCompact region) (hu : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, fromCoordinates x))
    (hZmax : 0 < Zmax) (hCap : enstrophy u region t ≤ Zmax) :
    (Helicity.total u region t) ^ 2 / (4 * Zmax) ≤ total u region t := by
  apply (div_le_iff₀ (by positivity)).mpr
  have h := helicity_sq_le_four_energy_enstrophy hRegion hu
  have hCap' := mul_le_mul_of_nonneg_left hCap
    (show 0 ≤ 4 * total u region t from mul_nonneg (by norm_num) (total_nonneg u region t))
  nlinarith

/-- A positive upper curl scale gives a linear energy lower bound in |H|. -/
theorem energy_lower_of_curl_cap {u : Velocity} {region : Set Coordinates} {t Λ : ℝ}
    (hRegion : IsCompact region) (hu : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, fromCoordinates x))
    (hΛ : 0 < Λ) (hCap : enstrophy u region t ≤ Λ ^ 2 * total u region t) :
    |Helicity.total u region t| / (2 * Λ) ≤ total u region t := by
  apply (div_le_iff₀ (by positivity)).mpr
  have hE := total_nonneg u region t
  have hs := helicity_sq_le_four_energy_enstrophy hRegion hu
  have hCap' := mul_le_mul_of_nonneg_left hCap
    (show 0 ≤ 4 * total u region t from mul_nonneg (by norm_num) hE)
  have hSquare : (Helicity.total u region t) ^ 2 ≤ (total u region t * (2 * Λ)) ^ 2 := by
    nlinarith
  exact abs_le_of_sq_le_sq hSquare (by positivity)

/-- An inverse-curl estimate bounds enstrophy from below at fixed kinetic helicity. -/
theorem enstrophy_lower_of_inverse_curl {u : Velocity} {region : Set Coordinates} {t lam₀ : ℝ}
    (hRegion : IsCompact region) (hu : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, fromCoordinates x))
    (hlam : 0 < lam₀) (hInverse : lam₀ ^ 2 * total u region t ≤ enstrophy u region t) :
    lam₀ * |Helicity.total u region t| / 2 ≤ enstrophy u region t := by
  apply (div_le_iff₀ (by norm_num)).mpr
  have hZ := enstrophy_nonneg u region t
  have hs := helicity_sq_le_four_energy_enstrophy hRegion hu
  have hi := mul_le_mul_of_nonneg_right hInverse (show 0 ≤ 4 * enstrophy u region t by positivity)
  have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg lam₀)
  have hSquare : (lam₀ * Helicity.total u region t) ^ 2 ≤ (enstrophy u region t * 2) ^ 2 := by
    nlinarith
  simpa only [abs_mul, abs_of_pos hlam] using abs_le_of_sq_le_sq hSquare (by positivity)

/-- A constant signed Beltrami parameter gives an exact relation between the two invariants. -/
theorem helicity_eq_two_mul_energy_of_beltrami {u : Velocity} {region : Set Coordinates} {t lam : ℝ}
    (hRegion : MeasurableSet region)
    (hB : ∀ x ∈ region, vorticity u (t, fromCoordinates x) = lam • u (t, fromCoordinates x)) :
    Helicity.total u region t = 2 * lam * total u region t := by
  rw [ThinTube.total_eq_mixed, ThinTube.mixedHelicity, total, ← integral_const_mul]
  apply setIntegral_congr_fun hRegion
  intro x hx
  dsimp only
  rw [hB x hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
  unfold density
  ring

theorem enstrophy_eq_sq_mul_energy_of_beltrami {u : Velocity} {region : Set Coordinates} {t lam : ℝ}
    (hRegion : MeasurableSet region)
    (hB : ∀ x ∈ region, vorticity u (t, fromCoordinates x) = lam • u (t, fromCoordinates x)) :
    enstrophy u region t = lam ^ 2 * total u region t := by
  rw [enstrophy, total, ← integral_const_mul]
  apply setIntegral_congr_fun hRegion
  intro x hx
  dsimp only
  rw [hB x hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold density
  ring

/-- A nonzero Beltrami eigenvalue determines the energy from the signed helicity magnitude. -/
theorem energy_eq_of_beltrami {u : Velocity} {region : Set Coordinates} {t lam : ℝ}
    (hRegion : MeasurableSet region) (hlam : lam ≠ 0)
    (hB : ∀ x ∈ region, vorticity u (t, fromCoordinates x) = lam • u (t, fromCoordinates x)) :
    total u region t = |Helicity.total u region t| / (2 * |lam|) := by
  apply (eq_div_iff (by positivity : 2 * |lam| ≠ 0)).2
  rw [helicity_eq_two_mul_energy_of_beltrami hRegion hB, abs_mul, abs_mul,
    abs_of_nonneg (total_nonneg u region t), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem energy_bounds_of_beltrami_band {u : Velocity} {region : Set Coordinates} {t lam lam₀ Λ : ℝ}
    (hRegion : MeasurableSet region) (hlam₀ : 0 < lam₀)
    (hLow : lam₀ ≤ |lam|) (hHigh : |lam| ≤ Λ)
    (hB : ∀ x ∈ region, vorticity u (t, fromCoordinates x) = lam • u (t, fromCoordinates x)) :
    |Helicity.total u region t| / (2 * Λ) ≤ total u region t ∧
      total u region t ≤ |Helicity.total u region t| / (2 * lam₀) := by
  have hPos := hlam₀.trans_le hLow
  rw [energy_eq_of_beltrami hRegion (abs_pos.mp hPos) hB]
  exact ⟨div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith),
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)⟩

/-- T010 and T017 transport an initial helicity-based energy inequality on a closed box. -/
theorem energy_lower_at_times_of_initial_curl_cap {u : Velocity} {p : Helicity.ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Coordinates} {t₀ t₁ Λ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hU : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hP : ContDiffOn ℝ 2 p (times ×ˢ domain))
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain)
    (hEnergy : ∀ t ∈ times, boxBoundaryFlux (flux u p) a b t = 0)
    (hHelicity : ∀ t ∈ times, boxBoundaryFlux (Helicity.flux u p) a b t = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) (hΛ : 0 < Λ)
    (hCap : enstrophy u (Icc a b) t₀ ≤ Λ ^ 2 * total u (Icc a b) t₀) :
    |Helicity.total u (Icc a b) t₁| / (2 * Λ) ≤ total u (Icc a b) t₁ := by
  rw [Helicity.conserved_on_box hTimes hConnected hEuler hU hP hab hInside hHelicity ht₀ ht₁,
    conserved_on_box hTimes hConnected hEuler hab hInside hEnergy ht₀ ht₁]
  apply energy_lower_of_curl_cap isCompact_Icc _ hΛ hCap
  intro x hx
  exact (hEuler.velocity_smooth.contDiffAt
    ((hTimes.prod hEuler.domain_open).mem_nhds ⟨ht₀, hInside x hx⟩))

/-- A common upper curl scale and convergent energy and helicity give the same
energy bound in the thin-tube limit. -/
theorem energy_limit_lower_of_helicity_limit {u : ℝ → Velocity} {region : Set Coordinates}
    {t Λ E H : ℝ} (hRegion : IsCompact region) (hΛ : 0 < Λ)
    (hSmooth : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ region, ContDiffAt ℝ 1 (u ε) (t, fromCoordinates x))
    (hCap : ∀ᶠ ε in 𝓝[>] 0, enstrophy (u ε) region t ≤ Λ ^ 2 * total (u ε) region t)
    (hE : Tendsto (fun ε => total (u ε) region t) (𝓝[>] 0) (𝓝 E))
    (hH : Tendsto (fun ε => Helicity.total (u ε) region t) (𝓝[>] 0) (𝓝 H)) :
    |H| / (2 * Λ) ≤ E := by
  apply le_of_tendsto_of_tendsto (hH.abs.div_const _) hE
  filter_upwards [hSmooth, hCap] with ε hε hBound
  exact energy_lower_of_curl_cap hRegion hε hΛ hBound

/-- Substitution of the T016 framed link expression in the limiting T018 bound. -/
theorem energy_limit_lower_of_vortex_link {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {u : ι → ℝ → Velocity}
    {T : ι → ThinTube.Tube} {P : ι → ThinTube.Profile} {R : ι → ThinTube.Ribbon}
    {region : Set Coordinates} {t Λ E : ℝ} {Γ width : ι → ℝ} {L : ι × ι → ℤ}
    (hRegion : IsCompact region) (hΛ : 0 < Λ)
    (hSmooth : ∀ᶠ ε in 𝓝[>] 0, ∀ i ∈ s, ∀ x ∈ region,
      ContDiffAt ℝ 1 (u i ε) (t, fromCoordinates x))
    (hDisjoint : ∀ ij ∈ ThinTube.tubePairs s,
      Disjoint ((T ij.1).core.position '' ThinTube.parameterInterval)
        ((T ij.2).core.position '' ThinTube.parameterInterval))
    (hPair : ∀ ij ∈ ThinTube.tubePairs s, ∀ᶠ ε in 𝓝[>] 0,
      ThinTube.PairRealization (u ij.1 ε) (u ij.2 ε) region t (T ij.1) (T ij.2)
        (P ij.1) (P ij.2) (Γ ij.1) (Γ ij.2) ε)
    (hAtomless : ∀ i ∈ s, ∀ a : ThinTube.Space, (P i).measure {a} = 0)
    (hSelf : ∀ i ∈ s, ∀ᶠ ε in 𝓝[>] 0,
      ThinTube.SelfRealization (u i ε) region t (T i) (P i) (Γ i) ε ∧
        ThinTube.CoherentRibbon (T i) (P i) (R i) ε (width i))
    (hCWF : ∀ i ∈ s, (R i).selfLinking (width i) = ThinTube.writhe (R i).core + (R i).twist)
    (hDegree : ∀ ij ∈ ThinTube.tubePairs s,
      ∃ d : ThinTube.GaussDegreeData (T ij.1).core (T ij.2).core, d.degree = L ij)
    (hCap : ∀ᶠ ε in 𝓝[>] 0,
      enstrophy (∑ i ∈ s, u i ε) region t ≤ Λ ^ 2 * total (∑ i ∈ s, u i ε) region t)
    (hE : Tendsto (fun ε => total (∑ i ∈ s, u i ε) region t) (𝓝[>] 0) (𝓝 E)) :
    |(∑ i ∈ s, Γ i ^ 2 * (ThinTube.writhe (R i).core + (R i).twist)) +
      2 * ∑ ij ∈ ThinTube.tubePairs s, Γ ij.1 * Γ ij.2 * (L ij : ℝ)| / (2 * Λ) ≤ E := by
  have hSum : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ region,
      ContDiffAt ℝ 1 (∑ i ∈ s, u i ε) (t, fromCoordinates x) := by
    filter_upwards [hSmooth] with ε hε x hx
    rw [show (∑ i ∈ s, u i ε) = (fun q => ∑ i ∈ s, u i ε q) from
      funext fun q => Finset.sum_apply q s (fun i => u i ε)]
    exact ContDiffAt.sum (fun i hi => hε i hi x hx)
  exact energy_limit_lower_of_helicity_limit hRegion hΛ hSum hCap hE
    (ThinTube.tendsto_totalHelicity_finset_of_writhe_twist_degree s hRegion hSmooth
      hDisjoint hPair hAtomless hSelf hCWF hDegree)

/-- T001 dimensions for total helicity, enstrophy, the curl scale, and both
energy estimates in T017's volume normalization. -/
theorem helicity_energy_dimensions :
    let v := CanonV0836.dimensionOf .swirlSpeed
    let r := CanonV0836.dimensionOf .hornRadius
    let vortDim := v / r
    let E := v ^ (2 : ℕ) * r ^ (3 : ℕ)
    let H := v * vortDim * r ^ (3 : ℕ)
    let Z := vortDim ^ (2 : ℕ) * r ^ (3 : ℕ)
    let Λ := r / r ^ (2 : ℕ)
    H.exponents = [0, 4, -2, 0, 0, 0, 0] ∧
      Z.exponents = [0, 3, -2, 0, 0, 0, 0] ∧
      Λ.exponents = [0, -1, 0, 0, 0, 0, 0] ∧
      (H / Λ).exponents = E.exponents ∧ (H ^ (2 : ℕ) / Z).exponents = E.exponents := by decide

/-- The unit periodic cell used for the counterexamples. -/
def unitCell : Set Coordinates := Icc 0 1

private def wavePhase (B k : ℝ) : SpaceTime →L[ℝ] ℝ :=
  k • (EuclideanSpace.proj 0 ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3 -
    B • ContinuousLinearMap.fst ℝ ℝ EulerSpace3)

private theorem wavePhase_apply (B k : ℝ) (q : SpaceTime) :
    wavePhase B k q = k * (q.2 0 - B * q.1) := rfl

/-- A helical mode of amplitude A transported at longitudinal speed B. -/
def helicalVelocity (B A k : ℝ) : Velocity := fun q =>
  fromCoordinates ![B, A * Real.cos (wavePhase B k q), -(A * Real.sin (wavePhase B k q))]

theorem helicalVelocity_smooth (B A k : ℝ) : ContDiff ℝ ∞ (helicalVelocity B A k) := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul (wavePhase B k).contDiff.cos
  · exact (contDiff_const.mul (wavePhase B k).contDiff.sin).neg

private theorem waveDirectional (B A k : ℝ) (d q : SpaceTime) (i : Fin 3) :
    Helicity.directional d (Helicity.components (helicalVelocity B A k) i) q =
      ![0, A * (-Real.sin (wavePhase B k q) * wavePhase B k d),
        -(A * (Real.cos (wavePhase B k q) * wavePhase B k d))] i := by
  fin_cases i
  · change fderiv ℝ (fun _ : SpaceTime => B) q d = 0
    simp
  · change fderiv ℝ (fun y => A * Real.cos (wavePhase B k y)) q d = _
    rw [((wavePhase B k).hasFDerivAt.cos.const_mul A).fderiv]
    rfl
  · change fderiv ℝ (-(fun y => A * Real.sin (wavePhase B k y))) q d = _
    rw [((wavePhase B k).hasFDerivAt.sin.const_mul A).neg.fderiv]
    rfl

private theorem wavePhase_space (B k : ℝ) (i : Fin 3) :
    wavePhase B k (Helicity.spaceDirection i) = if i = 0 then k else 0 := by
  rw [wavePhase_apply]
  by_cases hi : i = 0
  · simp [hi, EuclideanSpace.basisFun_apply]
  · simp [hi, Ne.symm hi, EuclideanSpace.basisFun_apply]

theorem helicalVelocity_euler (B A k : ℝ) :
    IncompressibleEulerOn (helicalVelocity B A k) (fun _ => 0) univ univ where
  domain_open := isOpen_univ
  velocity_smooth := ((helicalVelocity_smooth B A k).of_le (by simp)).contDiffOn
  pressure_smooth := contDiffOn_const
  divergence_free := by
    intro t _ x _
    rw [← div_components_eq_trace
      ((helicalVelocity_smooth B A k).differentiable (by simp) (t, x))]
    unfold Helicity.div Helicity.spacePartial
    simp [waveDirectional, wavePhase_space]
  momentum := by
    intro t _ x _ w
    let u := helicalVelocity B A k
    let q : SpaceTime := (t, x)
    let d : SpaceTime := (1, u q)
    have hPhase : wavePhase B k d = 0 := by
      rw [wavePhase_apply]
      change k * (B - B * 1) = 0
      ring
    have hu := (helicalVelocity_smooth B A k).differentiable (by simp) q
    have hZero : fderiv ℝ u q d = 0 := by
      ext i
      have hCoord := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
        hu.hasFDerivAt).fderiv
      have hCoord' : Helicity.directional d (Helicity.components u i) q =
          fderiv ℝ u q d i := by
        unfold Helicity.directional
        rw [show fderiv ℝ (Helicity.components u i) q =
          EuclideanSpace.proj i ∘L fderiv ℝ u q from hCoord]
        rfl
      rw [← hCoord']
      change Helicity.directional d (Helicity.components (helicalVelocity B A k) i) q = 0
      fin_cases i <;> simp [waveDirectional, hPhase]
    change ⟪fderiv ℝ u q d, w⟫_ℝ = -fderiv ℝ (fun _ : SpaceTime => (0 : ℝ)) q (0, w)
    simp [hZero]

theorem helicalVelocity_periodic (B A : ℝ) (n : ℕ) (i : Fin 3) (q : SpaceTime) :
    let u := helicalVelocity B A ((n : ℝ) * (2 * Real.pi))
    u (q + (0, fromCoordinates (Pi.single i 1))) = u q := by
  let k := (n : ℝ) * (2 * Real.pi)
  have hShift : wavePhase B k (0, fromCoordinates (Pi.single i 1)) =
      if i = 0 then k else 0 := by
    rw [wavePhase_apply]
    change k * ((Pi.single i (1 : ℝ) : Coordinates) 0 - B * 0) = _
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, Ne.symm hi]
  change helicalVelocity B A k (q + (0, fromCoordinates (Pi.single i 1))) =
    helicalVelocity B A k q
  simp only [helicalVelocity, map_add, hShift]
  by_cases hi : i = 0
  · simp [hi, k, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · simp [hi]

private theorem helicalVorticity (B A k : ℝ) (q : SpaceTime) :
    vorticity (helicalVelocity B A k) q =
      fromCoordinates ![0, k * (A * Real.cos (wavePhase B k q)),
        k * (-(A * Real.sin (wavePhase B k q)))] := by
  unfold vorticity
  congr 1
  funext i
  fin_cases i <;> simp [Helicity.curl, waveDirectional, wavePhase_space] <;> ring

private theorem unitCell_volume : (volume.restrict unitCell).real univ = 1 := by
  rw [measureReal_def, Measure.restrict_apply_univ]
  simp [unitCell, Real.volume_Icc_pi]

theorem helicalVelocity_energy (B A k t : ℝ) :
    total (helicalVelocity B A k) unitCell t = (B ^ 2 + A ^ 2) / 2 := by
  have hDensity (q : SpaceTime) : density (helicalVelocity B A k) q =
      (B ^ 2 + A ^ 2) / 2 := by
    rw [density, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [helicalVelocity, fromCoordinates, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [congrArg (fun z : ℝ => A ^ 2 * z) (Real.sin_sq_add_cos_sq (wavePhase B k q))]
  simp only [total, hDensity, integral_const, unitCell_volume, one_smul]

theorem helicalVelocity_helicity (B A k t : ℝ) :
    Helicity.total (helicalVelocity B A k) unitCell t = k * A ^ 2 := by
  have hDensity (q : SpaceTime) :
      ⟪helicalVelocity B A k q, vorticity (helicalVelocity B A k) q⟫_ℝ = k * A ^ 2 := by
    rw [helicalVorticity, PiLp.inner_apply, Fin.sum_univ_three]
    simp [helicalVelocity, fromCoordinates, mul_comm]
    nlinarith [congrArg (fun z : ℝ => k * A ^ 2 * z)
      (Real.sin_sq_add_cos_sq (wavePhase B k q))]
  simp only [ThinTube.total_eq_mixed, ThinTube.mixedHelicity, hDensity, integral_const,
    unitCell_volume, one_smul]

/-- On the fixed periodic cell, every positive kinetic energy occurs at the
same nonzero helicity for a smooth unforced Euler solution. -/
theorem periodic_euler_exists_of_energy_and_unit_helicity {E : ℝ} (hE : 0 < E) :
    ∃ u : Velocity, ContDiff ℝ ∞ u ∧ IncompressibleEulerOn u (fun _ => 0) univ univ ∧
      (∀ i : Fin 3, ∀ q : SpaceTime, u (q + (0, fromCoordinates (Pi.single i 1))) = u q) ∧
      ∀ t : ℝ, total u unitCell t = E ∧ Helicity.total u unitCell t = 1 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / (2 * E)) / (2 * Real.pi))
  let k := (n : ℝ) * (2 * Real.pi)
  have hk : 1 / (2 * E) < k := (div_lt_iff₀ hπ).mp hn
  have hkpos : 0 < k := lt_trans (by positivity) hk
  have hBound : 1 / k < 2 * E := by
    apply (div_lt_iff₀ hkpos).2
    linarith [(div_lt_iff₀ (show 0 < 2 * E by positivity)).mp hk]
  let A := (Real.sqrt k)⁻¹
  let B := Real.sqrt (2 * E - 1 / k)
  have hA : A ^ 2 = 1 / k := by
    rw [show A ^ 2 = ((Real.sqrt k) ^ 2)⁻¹ by exact inv_pow _ _, Real.sq_sqrt hkpos.le,
      one_div]
  have hB : B ^ 2 = 2 * E - 1 / k := Real.sq_sqrt (sub_nonneg.mpr hBound.le)
  refine ⟨helicalVelocity B A k, helicalVelocity_smooth B A k, helicalVelocity_euler B A k,
    helicalVelocity_periodic B A n, fun t => ⟨?_, ?_⟩⟩
  · rw [helicalVelocity_energy, hA, hB]
    ring
  · rw [helicalVelocity_helicity, hA]
    field_simp

end
end SST.EulerEnergy
