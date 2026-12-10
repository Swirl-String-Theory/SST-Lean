import SST.Vorticity.Circulation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Trace

namespace SST

open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Classical unforced constant-density Euler on a spacetime product. `pressure` is pressure per
unit mass. The momentum equation is paired with an arbitrary spatial vector. -/
structure IncompressibleEulerOn [FiniteDimensional ℝ E]
    (velocity : ℝ × E → E) (pressure : ℝ × E → ℝ) (times : Set ℝ) (domain : Set E) : Prop where
  domain_open : IsOpen domain
  velocity_smooth : ContDiffOn ℝ 1 velocity (times ×ˢ domain)
  pressure_smooth : ContDiffOn ℝ 1 pressure (times ×ˢ domain)
  divergence_free : ∀ t ∈ times, ∀ x ∈ domain,
    LinearMap.trace ℝ E (fderiv ℝ (fun y => velocity (t, y)) x).toLinearMap = 0
  momentum : ∀ t ∈ times, ∀ x ∈ domain, ∀ w : E,
    ⟪fderiv ℝ velocity (t, x) (1, velocity (t, x)), w⟫_ℝ =
      -fderiv ℝ pressure (t, x) (0, w)

/-- A closed material loop, with a twice continuously differentiable parametrization on an open
neighborhood of the integration interval in its label coordinate. -/
structure SmoothMaterialLoop (velocity : ℝ × E → E) (γ : ℝ × ℝ → E)
    (times : Set ℝ) (domain : Set E) (labels : Set ℝ) (a b : ℝ) : Prop where
  labels_open : IsOpen labels
  interval_subset : [[a, b]] ⊆ labels
  smooth : ContDiffOn ℝ 2 γ (times ×ˢ labels)
  in_domain : ∀ t ∈ times, ∀ s ∈ [[a, b]], γ (t, s) ∈ domain
  closed : ∀ t ∈ times, γ (t, a) = γ (t, b)
  moves_with : ∀ t ∈ times, ∀ s ∈ [[a, b]],
    HasDerivAt (fun t' => γ (t', s)) (velocity (t, γ (t, s))) t

private theorem hasDerivAt_timeSlice {f : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {t s : ℝ}
    (hf : HasFDerivAt f f' (t, s)) :
    HasDerivAt (fun t' => f (t', s)) (f' (1, 0)) t :=
  hf.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))

private theorem hasDerivAt_labelSlice {f : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {t s : ℝ}
    (hf : HasFDerivAt f f' (t, s)) :
    HasDerivAt (fun s' => f (t, s')) (f' (0, 1)) s :=
  hf.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))

/-- The compact label interval supplies a locally uniform integrable bound for differentiation
under the integral sign. -/
private theorem hasDerivAt_integral_contDiffOn {F : ℝ × ℝ → ℝ} {times labels : Set ℝ}
    {a b t : ℝ} (hTimes : IsOpen times) (hLabels : IsOpen labels)
    (hInterval : [[a, b]] ⊆ labels) (hF : ContDiffOn ℝ 1 F (times ×ˢ labels)) (ht : t ∈ times) :
    IntervalIntegrable (fun s => fderiv ℝ F (t, s) (1, 0)) volume a b ∧
    HasDerivAt (fun x => ∫ s in a..b, F (x, s))
      (∫ s in a..b, fderiv ℝ F (t, s) (1, 0)) t := by
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hTimes t ht
  have hRadius : Metric.closedBall t (ε / 2) ⊆ times :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall
  have hNear : Metric.ball t (ε / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos hε)
  have hFAt (q : ℝ × ℝ) (hq : q ∈ times ×ˢ labels) : ContDiffAt ℝ 1 F q :=
    hF.contDiffAt ((hTimes.prod hLabels).mem_nhds hq)
  have hDerivative : ContinuousOn (fun q => fderiv ℝ F q (1, 0)) (times ×ˢ labels) := by
    intro q hq
    exact (((hFAt q hq).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hSlice (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (times ×ˢ labels))
      {x : ℝ} (hx : x ∈ times) : ContinuousOn (fun s => g (x, s)) [[a, b]] :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hx, hInterval hs⟩)
  have hRectangle : Metric.closedBall t (ε / 2) ×ˢ [[a, b]] ⊆ times ×ˢ labels :=
    fun _ hq => ⟨hRadius hq.1, hInterval hq.2⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (ε / 2)).prod isCompact_uIcc).bddAbove_image
    (hDerivative.norm.mono hRectangle)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (E := ℝ) (μ := volume) (F := fun x s => F (x, s))
    (F' := fun x s => fderiv ℝ F (x, s) (1, 0)) (bound := fun _ => M) hNear ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hNear] with x hx
    exact ((hSlice F hF.continuousOn (hRadius (Metric.ball_subset_closedBall hx))).mono
      uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hSlice F hF.continuousOn ht).intervalIntegrable
  · exact ((hSlice _ hDerivative ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun s hs x hx =>
      hM (mem_image_of_mem (fun q => ‖fderiv ℝ F q (1, 0)‖)
        ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc hs⟩)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun s hs x hx =>
      hasDerivAt_timeSlice ((hFAt (x, s) ⟨hRadius (Metric.ball_subset_closedBall hx),
        hInterval (uIoc_subset_uIcc hs)⟩).differentiableAt one_ne_zero).hasFDerivAt

private theorem hasFDerivAt_loopPartial {γ : ℝ × ℝ → E} {q : ℝ × ℝ}
    (hγ : ContDiffAt ℝ 2 γ q) (e : ℝ × ℝ) :
    HasFDerivAt (fun q' => fderiv ℝ γ q' e) ((fderiv ℝ (fderiv ℝ γ) q).flip e) q := by
  have hd := (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using
    hd.hasFDerivAt.clm_apply (hasFDerivAt_const e q)

/-- The time derivative of circulation on a smooth material loop is zero under unforced Euler. -/
theorem kelvin_hasDerivAt [FiniteDimensional ℝ E] {velocity : ℝ × E → E} {pressure : ℝ × E → ℝ}
    {γ : ℝ × ℝ → E} {times labels : Set ℝ} {domain : Set E} {a b t : ℝ}
    (hTimes : IsOpen times) (hEuler : IncompressibleEulerOn velocity pressure times domain)
    (hLoop : SmoothMaterialLoop velocity γ times domain labels a b) (ht : t ∈ times) :
    HasDerivAt (fun x => circulationAlong (fun y => velocity (x, y)) (fun s => γ (x, s)) a b) 0 t := by
  let A (q : ℝ × ℝ) := fderiv ℝ γ q (1, 0)
  let B (q : ℝ × ℝ) := fderiv ℝ γ q (0, 1)
  let F (q : ℝ × ℝ) := ⟪A q, B q⟫_ℝ
  let Φ (s : ℝ) := ‖A (t, s)‖ ^ 2 / 2 - pressure (t, γ (t, s))
  have hLoopAt (q : ℝ × ℝ) (hq : q ∈ times ×ˢ labels) : ContDiffAt ℝ 2 γ q :=
    hLoop.smooth.contDiffAt ((hTimes.prod hLoop.labels_open).mem_nhds hq)
  have hPart (e : ℝ × ℝ) : ContDiffOn ℝ 1 (fun q => fderiv ℝ γ q e) (times ×ˢ labels) := by
    intro q hq
    exact (((hLoopAt q hq).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hF : ContDiffOn ℝ 1 F (times ×ˢ labels) := (hPart (1, 0)).inner ℝ (hPart (0, 1))
  have hMaterial {x s : ℝ} (hx : x ∈ times) (hs : s ∈ [[a, b]]) :
      A (x, s) = velocity (x, γ (x, s)) := by
    have hγ := (hLoopAt (x, s) ⟨hx, hLoop.interval_subset hs⟩).differentiableAt (by norm_num)
    exact (hasDerivAt_timeSlice hγ.hasFDerivAt).unique (hLoop.moves_with x hx s hs)
  have hTransport (s : ℝ) (hs : s ∈ [[a, b]]) :
      HasDerivAt Φ (fderiv ℝ F (t, s) (1, 0)) s := by
    let q : ℝ × ℝ := (t, s)
    let x := γ q
    let As := fderiv ℝ (fderiv ℝ γ) q (0, 1) (1, 0)
    let DtU := fderiv ℝ velocity (t, x) (1, velocity (t, x))
    have hq : q ∈ times ×ˢ labels := ⟨ht, hLoop.interval_subset hs⟩
    have hx : x ∈ domain := hLoop.in_domain t ht s hs
    have hγ := hLoopAt q hq
    have hSpaceTime : times ×ˢ domain ∈ 𝓝 (t, x) :=
      (hTimes.prod hEuler.domain_open).mem_nhds ⟨ht, hx⟩
    have hU := (hEuler.velocity_smooth.contDiffAt hSpaceTime).differentiableAt one_ne_zero
    have hp := (hEuler.pressure_smooth.contDiffAt hSpaceTime).differentiableAt one_ne_zero
    have hAcceleration : HasDerivAt (fun t' => velocity (t', γ (t', s))) DtU t :=
      hU.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hLoop.moves_with t ht s hs))
    have hAt : HasDerivAt (fun t' => A (t', s)) DtU t :=
      hAcceleration.congr_of_eventuallyEq ((hTimes.eventually_mem ht).mono fun _ ht' =>
        hMaterial ht' hs)
    have hAs : HasDerivAt (fun s' => A (t, s')) As s :=
      hasDerivAt_labelSlice (hasFDerivAt_loopPartial hγ (1, 0))
    have hBt : HasDerivAt (fun t' => B (t', s)) As t := by
      have hSymm := hγ.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
      have h := hasDerivAt_timeSlice (hasFDerivAt_loopPartial hγ (0, 1))
      change HasDerivAt (fun t' => B (t', s)) (fderiv ℝ (fderiv ℝ γ) q (1, 0) (0, 1)) t at h
      rw [hSymm] at h
      exact h
    have hPressure : HasDerivAt (fun s' => pressure (t, γ (t, s')))
        (fderiv ℝ pressure (t, x) (0, B q)) s :=
      hp.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk
        (hasDerivAt_labelSlice (hγ.differentiableAt (by norm_num)).hasFDerivAt))
    have hKinetic : HasDerivAt (fun s' => ‖A (t, s')‖ ^ 2 / 2) ⟪A q, As⟫_ℝ s := by
      have hScale : (2 * ⟪A q, As⟫_ℝ) / 2 = ⟪A q, As⟫_ℝ := by ring
      rw [← hScale]
      exact hAs.norm_sq.div_const 2
    have hTimeF : HasDerivAt (fun t' => F (t', s)) (fderiv ℝ F q (1, 0)) t :=
      hasDerivAt_timeSlice ((hF.contDiffAt ((hTimes.prod hLoop.labels_open).mem_nhds hq)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hDerivative := hTimeF.unique (hAt.inner ℝ hBt)
    rw [hDerivative]
    change HasDerivAt Φ (⟪A q, As⟫_ℝ + ⟪DtU, B q⟫_ℝ) s
    rw [show ⟪DtU, B q⟫_ℝ = -fderiv ℝ pressure (t, x) (0, B q) from
      hEuler.momentum t ht x hx (B q), ← sub_eq_add_neg]
    exact hKinetic.sub hPressure
  obtain ⟨hIntegrable, hDeriv⟩ :=
    hasDerivAt_integral_contDiffOn hTimes hLoop.labels_open hLoop.interval_subset hF ht
  have hClosed : Φ b = Φ a := by
    dsimp [Φ]
    rw [hMaterial ht right_mem_uIcc, hMaterial ht left_mem_uIcc, hLoop.closed t ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hTransport hIntegrable, hClosed, sub_self] at hDeriv
  refine hDeriv.congr_of_eventuallyEq ?_
  filter_upwards [hTimes.eventually_mem ht] with x hx
  unfold circulationAlong
  apply intervalIntegral.integral_congr
  intro s hs
  have hγ := (hLoopAt (x, s) ⟨hx, hLoop.interval_subset hs⟩).differentiableAt (by norm_num)
  change ⟪velocity (x, γ (x, s)), deriv (fun s' => γ (x, s')) s⟫_ℝ = ⟪A (x, s), B (x, s)⟫_ℝ
  rw [(hasDerivAt_labelSlice hγ.hasFDerivAt).deriv, ← hMaterial hx hs]

/-- T009, Kelvin's circulation theorem on an open preconnected time interval. -/
theorem kelvin_circulation [FiniteDimensional ℝ E] {velocity : ℝ × E → E} {pressure : ℝ × E → ℝ}
    {γ : ℝ × ℝ → E} {times labels : Set ℝ} {domain : Set E} {a b t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn velocity pressure times domain)
    (hLoop : SmoothMaterialLoop velocity γ times domain labels a b) (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    circulationAlong (fun y => velocity (t₁, y)) (fun s => γ (t₁, s)) a b =
      circulationAlong (fun y => velocity (t₀, y)) (fun s => γ (t₀, s)) a b := by
  exact hTimes.is_const_of_deriv_eq_zero hConnected
    (fun _ hx => (kelvin_hasDerivAt hTimes hEuler hLoop hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (kelvin_hasDerivAt hTimes hEuler hLoop hx).deriv) ht₁ ht₀

/-- If the initial material loop is the T002 circle, Kelvin preserves its computed circulation. -/
theorem kelvin_circulation_of_initial_circle {velocity : ℝ × ℂ → ℂ} {pressure : ℝ × ℂ → ℝ}
    {γ : ℝ × ℝ → ℂ} {times labels : Set ℝ} {domain : Set ℂ} {t₀ t₁ r v : ℝ} (center : ℂ)
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn velocity pressure times domain)
    (hLoop : SmoothMaterialLoop velocity γ times domain labels 0 (2 * Real.pi))
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) (hr : 0 < r)
    (hInitial : (fun s => γ (t₀, s)) = circleMap center r)
    (hVelocity : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      velocity (t₀, circleMap center r s) = v • circleUnitTangent center r s) :
    circulationAlong (fun y => velocity (t₁, y)) (fun s => γ (t₁, s)) 0 (2 * Real.pi) =
      2 * Real.pi * r * v := by
  rw [kelvin_circulation hTimes hConnected hEuler hLoop ht₀ ht₁, hInitial]
  exact circulation_circle_of_constant_tangent (fun y => velocity (t₀, y)) center hr hVelocity

end SST
