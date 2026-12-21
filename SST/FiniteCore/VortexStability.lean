import SST.FiniteCore.RelativeEquilibrium
import SST.Vorticity.EulerEnergy
import Mathlib.Analysis.ODE.Gronwall

/-! Finite-time stability estimates for an existing smooth Euler comparison.
The kinetic energy is that of the velocity difference. -/

namespace SST.EulerEnergy

open Filter MeasureTheory Set
open Helicity (SpaceTime ScalarField Coordinates fromCoordinates timePartial spacePartial div components)
open scoped ContDiff InnerProductSpace Topology

noncomputable section

private theorem spatial_fderiv_apply {v : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hv : DifferentiableAt ℝ v q) (w : EulerSpace3) :
    fderiv ℝ (fun x => v (q.1, x)) q.2 w = fderiv ℝ v q (0, w) := by
  have h : HasFDerivAt (fun x : EulerSpace3 => (q.1, x))
      (ContinuousLinearMap.inr ℝ ℝ EulerSpace3) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact congrArg (fun L : EulerSpace3 →L[ℝ] EulerSpace3 => L w)
    (hv.hasFDerivAt.comp q.2 h).fderiv

private theorem neg_relativeProduction_le {u v : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hv : DifferentiableAt ℝ v q) {K : ℝ} (hK : ‖fderiv ℝ (fun x => v (q.1, x)) q.2‖ ≤ K) :
    -relativeProduction u v q ≤ (2 * K) * density (u - v) q := by
  let w := (u - v) q
  let D := fderiv ℝ (fun x => v (q.1, x)) q.2
  have hD : D w = fderiv ℝ v q (0, w) := spatial_fderiv_apply hv w
  unfold relativeProduction
  change -⟪w, fderiv ℝ v q (0, w)⟫_ℝ ≤ _
  rw [← hD]
  calc
    -⟪w, D w⟫_ℝ ≤ |⟪w, D w⟫_ℝ| := neg_le_abs _
    _ ≤ ‖w‖ * ‖D w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (K * ‖w‖) := mul_le_mul_of_nonneg_left
      ((D.le_opNorm w).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg w))) (norm_nonneg w)
    _ = (2 * K) * density (u - v) q := by
      change ‖w‖ * (K * ‖w‖) = (2 * K) * (‖w‖ ^ 2 / 2)
      ring

private theorem relativeProduction_contDiffAt_zero {u v : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hu : ContDiffAt ℝ 1 u q) (hv : ContDiffAt ℝ 1 v q) :
    ContinuousAt (relativeProduction u v) q := by
  have hw := (hu.sub hv).continuousAt
  have hD := (hv.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
    ((continuousAt_const : ContinuousAt (fun _ : SpaceTime => (0 : ℝ)) q).prodMk hw)
  exact hw.inner hD

private theorem relativeFlux_div_continuousAt {u v : SpaceTime → EulerSpace3} {p r : ScalarField}
    {q : SpaceTime} (hu : ContDiffAt ℝ 1 u q) (hv : ContDiffAt ℝ 1 v q)
    (hp : ContDiffAt ℝ 1 p q) (hr : ContDiffAt ℝ 1 r q) :
    ContinuousAt (div (relativeFlux u v p r)) q := by
  have hw := hu.sub hv
  have hComponent {a : SpaceTime → EulerSpace3} (ha : ContDiffAt ℝ 1 a q) (i : Fin 3) :
      ContDiffAt ℝ 1 (components a i) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q ha
  have hFlux (i : Fin 3) : ContDiffAt ℝ 1 (relativeFlux u v p r i) q :=
    (((hw.norm_sq ℝ).div_const 2).mul (hComponent hu i)).add ((hp.sub hr).mul (hComponent hw i))
  have hPartial (i : Fin 3) : ContinuousAt (spacePartial i (relativeFlux u v p r i)) q :=
    ((hFlux i).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  exact ((hPartial 0).add (hPartial 1)).add (hPartial 2)

/-- A rigorous differential bound for the actual relative kinetic energy on
a compact region, provided the integrated relative flux divergence is zero. -/
theorem relativeEnergy_derivative_bound {u v : SpaceTime → EulerSpace3} {p r : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates} {t K : ℝ}
    (hTimes : IsOpen times) (hu : IncompressibleEulerOn u p times domain)
    (hv : IncompressibleEulerOn v r times domain)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (ht : t ∈ times)
    (hFlux : (∫ x in region, div (relativeFlux u v p r) (t, fromCoordinates x)) = 0)
    (hK : ∀ x ∈ region, ‖fderiv ℝ (fun y => v (t, y)) (fromCoordinates x)‖ ≤ K) :
    ∃ a : ℝ, HasDerivAt (total (u - v) region) a t ∧ a ≤ (2 * K) * total (u - v) region t := by
  have hNear (q : SpaceTime) (hq : q ∈ times ×ˢ domain) :=
    (hTimes.prod hu.domain_open).mem_nhds hq
  have hSmooth : ContDiffOn ℝ 1 (density (u - v)) (times ×ˢ domain) := by
    intro q hq
    have hw := (hu.velocity_smooth.contDiffAt (hNear q hq)).sub
      (hv.velocity_smooth.contDiffAt (hNear q hq))
    exact ((hw.norm_sq ℝ).div_const 2).contDiffWithinAt
  have hMap : Continuous (fun x : Coordinates => (t, fromCoordinates x)) :=
    continuous_const.prodMk fromCoordinates.continuous
  have hMaps : MapsTo (fun x : Coordinates => (t, fromCoordinates x)) region (times ×ˢ domain) :=
    fun x hx => ⟨ht, hInside x hx⟩
  have hDensity := (hSmooth.continuousOn.comp hMap.continuousOn hMaps).integrableOn_compact
    (μ := volume) hRegion
  have hProdCont : ContinuousOn (fun x : Coordinates => relativeProduction u v (t, fromCoordinates x))
      region := by
    intro x hx
    have hn := hNear (t, fromCoordinates x) (hMaps hx)
    have hc := relativeProduction_contDiffAt_zero (hu.velocity_smooth.contDiffAt hn)
      (hv.velocity_smooth.contDiffAt hn)
    exact (hc.comp (f := fun z : Coordinates => (t, fromCoordinates z))
      hMap.continuousAt).continuousWithinAt
  have hFluxCont : ContinuousOn (fun x : Coordinates => div (relativeFlux u v p r) (t, fromCoordinates x))
      region := by
    intro x hx
    have hn := hNear (t, fromCoordinates x) (hMaps hx)
    have hc := relativeFlux_div_continuousAt (hu.velocity_smooth.contDiffAt hn)
      (hv.velocity_smooth.contDiffAt hn) (hu.pressure_smooth.contDiffAt hn)
      (hv.pressure_smooth.contDiffAt hn)
    exact (hc.comp (f := fun z : Coordinates => (t, fromCoordinates z))
      hMap.continuousAt).continuousWithinAt
  have hProd := hProdCont.integrableOn_compact (μ := volume) hRegion
  have hDiv := hFluxCont.integrableOn_compact (μ := volume) hRegion
  have he := Helicity.integral_time_derivative hTimes hu.domain_open ht hRegion hInside hSmooth
  have hInt : (∫ x in region, timePartial (density (u - v)) (t, fromCoordinates x)) =
      -(∫ x in region, relativeProduction u v (t, fromCoordinates x)) := by
    calc
      _ = ∫ x in region, -div (relativeFlux u v p r) (t, fromCoordinates x) -
        relativeProduction u v (t, fromCoordinates x) := by
        apply setIntegral_congr_fun hRegion.measurableSet
        intro x hx
        have h := relative_local_balance hTimes hu hv (q := (t, fromCoordinates x)) (hMaps hx)
        linarith
      _ = (∫ x in region, -div (relativeFlux u v p r) (t, fromCoordinates x)) -
          (∫ x in region, relativeProduction u v (t, fromCoordinates x)) :=
        integral_sub hDiv.neg hProd
      _ = _ := by rw [integral_neg (fun x => div (relativeFlux u v p r) (t, fromCoordinates x)),
        hFlux, neg_zero, zero_sub]
  rw [hInt] at he
  refine ⟨_, he, ?_⟩
  have hb := setIntegral_mono_on hProd.neg (hDensity.const_mul (2 * K)) hRegion.measurableSet
    (fun x hx => neg_relativeProduction_le
      ((hv.velocity_smooth.contDiffAt (hNear (t, fromCoordinates x) (hMaps hx))).differentiableAt_one)
      (hK x hx))
  change (∫ x in region, -relativeProduction u v (t, fromCoordinates x)) ≤
    ∫ x in region, (2 * K) * density (u - v) (t, fromCoordinates x) at hb
  rwa [integral_neg (fun x => relativeProduction u v (t, fromCoordinates x)),
    integral_const_mul] at hb

/-- Finite-time relative energy stability of two classical Euler solutions
with zero net relative flux through the indicated fixed compact region. -/
theorem relativeEnergy_le_exp {u v : SpaceTime → EulerSpace3} {p r : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates} {t₀ t₁ K : ℝ}
    (hTimes : IsOpen times) (hu : IncompressibleEulerOn u p times domain)
    (hv : IncompressibleEulerOn v r times domain)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (hSpan : Icc t₀ t₁ ⊆ times) (ht : t₀ ≤ t₁)
    (hFlux : ∀ t ∈ Icc t₀ t₁, (∫ x in region, div (relativeFlux u v p r) (t, fromCoordinates x)) = 0)
    (hK : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ region, ‖fderiv ℝ (fun y => v (t, y)) (fromCoordinates x)‖ ≤ K) :
    total (u - v) region t₁ ≤ total (u - v) region t₀ * Real.exp ((2 * K) * (t₁ - t₀)) := by
  let F := total (u - v) region
  have hd (t) (ht' : t ∈ Icc t₀ t₁) :
      HasDerivAt F (deriv F t) t ∧ deriv F t ≤ (2 * K) * F t := by
    obtain ⟨a, ha, hb⟩ := relativeEnergy_derivative_bound hTimes hu hv hRegion hInside
      (hSpan ht') (hFlux t ht') (hK t ht')
    change HasDerivAt F a t at ha
    rw [ha.deriv]
    exact ⟨ha, hb⟩
  have hCont : ContinuousOn (total (u - v) region) (Icc t₀ t₁) :=
    fun t ht' => (hd t ht').1.continuousAt.continuousWithinAt
  have h := le_gronwallBound_of_liminf_deriv_right_le (f' := deriv F) (ε := 0) (K := 2 * K) hCont
    (fun t ht' _ hr => (hd t (Ico_subset_Icc_self ht')).1.hasDerivWithinAt.liminf_right_slope_le hr)
    (le_refl (total (u - v) region t₀))
    (fun t ht' => by simpa only [add_zero] using (hd t (Ico_subset_Icc_self ht')).2)
    t₁ (right_mem_Icc.mpr ht)
  simpa only [gronwallBound_ε0] using h

end
end SST.EulerEnergy

namespace SST.ThinTube

open Set

noncomputable section

private def blendCore (C D : Core) (weight : ℝ) : Core where
  position := fun s => C.position s + weight • (D.position s - C.position s)
  tangent := fun s => C.tangent s + weight • (D.tangent s - C.tangent s)
  continuous_position := C.continuous_position.add
    ((D.continuous_position.sub C.continuous_position).const_smul weight)
  continuous_tangent := C.continuous_tangent.add
    ((D.continuous_tangent.sub C.continuous_tangent).const_smul weight)
  hasDerivAt := fun s hs => (C.hasDerivAt s hs).add
    (((D.hasDerivAt s hs).sub (C.hasDerivAt s hs)).const_smul weight)
  closed := by rw [← C.closed, ← D.closed]

private theorem blendCore_zero (C D : Core) : blendCore C D 0 = C := by
  cases C
  simp [blendCore]

private theorem blendCore_one (C D : Core) : blendCore C D 1 = D := by
  cases D
  simp [blendCore]

/-- Perturbing each of two closed cores by at most a quarter of their
separation preserves Gauss linking. The straight deformation is explicitly
disjoint and uses the original oriented parameters. -/
theorem gaussLinking_eq_of_close_cores {C D C' D' : Core} {δ : ℝ}
    (hSep : Separated C D δ)
    (hC : ContDiff ℝ 2 C.position) (hD : ContDiff ℝ 2 D.position)
    (hC' : ContDiff ℝ 2 C'.position) (hD' : ContDiff ℝ 2 D'.position)
    (hCloseC : ∀ s ∈ parameterInterval, ‖C'.position s - C.position s‖ ≤ δ / 4)
    (hCloseD : ∀ s ∈ parameterInterval, ‖D'.position s - D.position s‖ ≤ δ / 4) :
    gaussLinking C' D' = gaussLinking C D := by
  let times := Ioo (-1 : ℝ) 2
  have hsmooth (P Q : Core) (hP : ContDiff ℝ 2 P.position) (hQ : ContDiff ℝ 2 Q.position) :
      ContDiff ℝ 2 (coreMotion (blendCore P Q)) :=
    (hP.comp contDiff_snd).add (contDiff_fst.smul ((hQ.sub hP).comp contDiff_snd))
  have hDisjoint : DisjointCoreMotion (blendCore C C') (blendCore D D') times := by
    intro weight hWeight
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, hs, rfl⟩ ⟨r, hr, hEq⟩
    let eC := weight • (C'.position s - C.position s)
    let eD := weight • (D'.position r - D.position r)
    change D.position r + eD = C.position s + eC at hEq
    have hsub : C.position s - D.position r = eD - eC := by
      calc
        _ = (C.position s + eC) - (D.position r + eD) + (eD - eC) := by abel
        _ = _ := by rw [← hEq, sub_self, zero_add]
    have hWeight' : |weight| < 2 := abs_lt.mpr ⟨by linarith [hWeight.1], hWeight.2⟩
    have hMove {x : Space} (hx : ‖x‖ ≤ δ / 4) : ‖weight • x‖ < δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |weight| * ‖x‖ ≤ |weight| * (δ / 4) := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        _ < 2 * (δ / 4) := mul_lt_mul_of_pos_right hWeight' (by linarith [hSep.1])
        _ = δ / 2 := by ring
    have hdist := hSep.2 s hs r hr
    rw [hsub] at hdist
    exact (not_lt_of_ge hdist) ((norm_sub_le eD eC).trans_lt
      (by linarith [hMove (hCloseD r hr), hMove (hCloseC s hs)]))
  have hLink := gaussLinking_eq_of_smooth_deformation
    (C := blendCore C C') (D := blendCore D D') (times := times)
    (labels₁ := univ) (labels₂ := univ) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (hsmooth C C' hC hC').contDiffOn (hsmooth D D' hD hD').contDiffOn hDisjoint
    (t₀ := 0) (t₁ := 1) (by norm_num [times]) (by norm_num [times])
  simpa only [blendCore_zero, blendCore_one] using hLink

end
end SST.ThinTube

namespace SST.FiniteCore

open Set ThinTube
open scoped ContDiff

/-- With the T064 pressure condition, the actual Ruban relative equilibrium
is a valid reference for the finite-time Euler energy estimate. -/
theorem RubanFiniteCoreFieldCertificate.relativeEnergy_stability
    (c : RubanFiniteCoreFieldCertificate) (M : EulerRigidMotion)
    (hClosed : ∀ y w z, fderiv ℝ (M.pressureForm c.velocity) y w z =
      fderiv ℝ (M.pressureForm c.velocity) y z w)
    {u : Velocity} {p : Helicity.ScalarField} {region : Set Helicity.Coordinates} {t₀ t₁ K : ℝ}
    (hu : IncompressibleEulerOn u p univ univ) (hRegion : IsCompact region) (ht : t₀ ≤ t₁)
    (hK : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ region,
      ‖fderiv ℝ (fun y => M.velocity c.velocity (t, y)) (Helicity.fromCoordinates x)‖ ≤ K) :
    ∃ r : Helicity.ScalarField, ContDiff ℝ ∞ r ∧
      IncompressibleEulerOn (M.velocity c.velocity) r univ univ ∧
      ((∀ t ∈ Icc t₀ t₁, (∫ x in region, Helicity.div (EulerEnergy.relativeFlux u
        (M.velocity c.velocity) p r) (t, Helicity.fromCoordinates x)) = 0) →
        EulerEnergy.total (u - M.velocity c.velocity) region t₁ ≤
          EulerEnergy.total (u - M.velocity c.velocity) region t₀ * Real.exp ((2 * K) * (t₁ - t₀))) := by
  obtain ⟨r, hr, hEuler⟩ := (c.relativeEulerPressure_iff_closed M).mpr hClosed
  refine ⟨r, hr, hEuler, fun hFlux => ?_⟩
  exact EulerEnergy.relativeEnergy_le_exp isOpen_univ hu hEuler hRegion (fun _ _ => mem_univ _)
    (subset_univ _) ht hFlux hK

/-- The exact T061 link of two supported Ruban strands survives small
positional perturbations in their original label orientation. -/
theorem RubanFiniteCoreFieldCertificate.perturbedStrands_linking_eq_winding_sub_six
    (c : RubanFiniteCoreFieldCertificate) (m : ℤ)
    (hχ : ∀ q, c.χ (q + 2 * Real.pi) = c.χ q + (m : ℝ) * (2 * Real.pi))
    {a b : Space} (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b)
    {C' D' : Core} (hC' : ContDiff ℝ 2 C'.position) (hD' : ContDiff ℝ 2 D'.position) :
    let C := (c.strandTube m hχ).strand c.g.aStar ha
    let D := (c.strandTube m hχ).strand c.g.aStar hb
    ∃ δ > 0, (∀ s ∈ parameterInterval, ‖C'.position s - C.position s‖ ≤ δ / 4) →
      (∀ s ∈ parameterInterval, ‖D'.position s - D.position s‖ ≤ δ / 4) →
      gaussLinking C' D' = (m : ℝ) - 6 := by
  dsimp only
  let C := (c.strandTube m hχ).strand c.g.aStar ha
  let D := (c.strandTube m hχ).strand c.g.aStar hb
  have ha' : ‖a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
  have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hd : Disjoint (C.position '' parameterInterval) (D.position '' parameterInterval) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, _, rfl⟩ ⟨r, _, he⟩
    exact c.strandTube_position_ne_of_distinct_labels m hχ ha' hb' ha₂ hb₂ hab s r he.symm
  obtain ⟨δ, hs⟩ := separated_of_disjoint hd
  refine ⟨δ, hs.1, fun hca hcb => ?_⟩
  exact (gaussLinking_eq_of_close_cores hs
    (c.strandTube_strand_contDiff m hχ c.g.aStar ha)
    (c.strandTube_strand_contDiff m hχ c.g.aStar hb) hC' hD' hca hcb).trans
      (c.strandTube_linking_eq_winding_sub_six m hχ ha hb ha₂ hb₂ hab)

/-- Quantitative comparison at a common initial label for two Cauchy
transports. The two evaluation points follow their own particle flows. -/
theorem cauchyTransport_norm_sub_bound (D₁ D₀ : EulerSpace3 →L[ℝ] EulerSpace3)
    (ω₁ ω₀ : EulerSpace3) :
    ‖D₁ ω₁ - D₀ ω₀‖ ≤ ‖D₁‖ * ‖ω₁ - ω₀‖ + ‖D₁ - D₀‖ * ‖ω₀‖ := by
  have h : D₁ ω₁ - D₀ ω₀ = D₁ (ω₁ - ω₀) + (D₁ - D₀) ω₀ := by
    simp only [map_sub, sub_apply]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (D₁.le_opNorm _) ((D₁ - D₀).le_opNorm _))

end SST.FiniteCore
