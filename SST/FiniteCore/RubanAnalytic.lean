import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import SST.FiniteCore.BiotSavartAsymptotics
import SST.Vorticity.Ribbon

/-!
# Analytic Ruban T(2,3) centerline (A008 read-only source)

Formalizes the analytic torus-knot parametrization used by Workbench A008
`Ruban_T23_TwistSweep_v0.3.0` as a Lean mathematical object.

\[
X_b(t) = R_0\bigl((1+b\cos 3t)\cos 2t,\;(1+b\cos 3t)\sin 2t,\;b\sin 3t\bigr).
\]

Native outward torus-normal framing convention (A008, immutable):

- `SL_native(0) = -6`
- `SL_native(m) = m - 6`

These are topological framing labels for the oriented T(2,3) curve with
`|p·q| = 6`. They are **not** proofs that nine winding sectors are physically
selected, and they do not identify reference-frame twist with physical internal
vorticity twist.

The discrete XYZ fixture under T036 remains immutable and
`REFERENCE_NOT_PROMOTED`. Coordinate sampling equivalence is distinct from
raw-file SHA equivalence. A certified metric-reach **lower bound** for
`0.150 ≤ b ≤ 0.156` is proved in `RubanReach.lean`
(`rubanReach_ge_certifiedRadius`); see `rubanAnalyticReachObligation` below.
The exact reach value (as opposed to this certified lower bound) remains open.
-/

namespace SST.FiniteCore

open Real
open scoped ContDiff InnerProductSpace

private noncomputable def e0 : EulerSpace3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private noncomputable def e1 : EulerSpace3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private noncomputable def e2 : EulerSpace3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Analytic Ruban T(2,3) centerline at amplitude `b` and torus scale `R0`. -/
noncomputable def rubanCenterline (R0 b t : ℝ) : EulerSpace3 :=
  let ρ := 1 + b * Real.cos (3 * t)
  (R0 * ρ * Real.cos (2 * t)) • e0 +
    (R0 * ρ * Real.sin (2 * t)) • e1 +
    (R0 * b * Real.sin (3 * t)) • e2

theorem rubanCenterline_x (R0 b t : ℝ) :
    rubanCenterline R0 b t 0 =
      R0 * ((1 + b * Real.cos (3 * t)) * Real.cos (2 * t)) := by
  simp [rubanCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem rubanCenterline_y (R0 b t : ℝ) :
    rubanCenterline R0 b t 1 =
      R0 * ((1 + b * Real.cos (3 * t)) * Real.sin (2 * t)) := by
  simp [rubanCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem rubanCenterline_z (R0 b t : ℝ) :
    rubanCenterline R0 b t 2 = R0 * (b * Real.sin (3 * t)) := by
  simp [rubanCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

/-- Periodicity with period `2π` in the angular parameter. -/
theorem rubanCenterline_periodic (R0 b : ℝ) :
    Function.Periodic (rubanCenterline R0 b) (2 * Real.pi) := by
  intro t
  have hcos2 : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
    have : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin2 : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
    have : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have hcos3 : Real.cos (3 * (t + 2 * Real.pi)) = Real.cos (3 * t) := by
    have : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin3 : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
    have : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  simp [rubanCenterline, hcos2, hsin2, hcos3, hsin3]

/-- Speed squared of the analytic curve (A008 formula). -/
noncomputable def rubanSpeedSq (b t : ℝ) : ℝ :=
  4 * (1 + b * Real.cos (3 * t)) ^ 2 + 9 * b ^ 2

/-- Velocity in the angular parametrization, before arclength reparametrization. -/
noncomputable def rubanVelocity (R0 b t : ℝ) : EulerSpace3 :=
  let r := 1 + b * Real.cos (3 * t)
  let dr := b * (-Real.sin (3 * t) * 3)
  (R0 * (dr * Real.cos (2 * t) + r * (-Real.sin (2 * t) * 2))) • e0 +
    (R0 * (dr * Real.sin (2 * t) + r * (Real.cos (2 * t) * 2))) • e1 +
    (R0 * (b * (Real.cos (3 * t) * 3))) • e2

theorem rubanVelocity_x (R0 b t : ℝ) :
    rubanVelocity R0 b t 0 =
      R0 *
        ((b * (-Real.sin (3 * t) * 3)) * Real.cos (2 * t) +
          (1 + b * Real.cos (3 * t)) * (-Real.sin (2 * t) * 2)) := by
  simp [rubanVelocity, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem rubanVelocity_y (R0 b t : ℝ) :
    rubanVelocity R0 b t 1 =
      R0 *
        ((b * (-Real.sin (3 * t) * 3)) * Real.sin (2 * t) +
          (1 + b * Real.cos (3 * t)) * (Real.cos (2 * t) * 2)) := by
  simp [rubanVelocity, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem rubanVelocity_z (R0 b t : ℝ) :
    rubanVelocity R0 b t 2 = R0 * (b * (Real.cos (3 * t) * 3)) := by
  simp [rubanVelocity, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem hasDerivAt_rubanCenterline (R0 b t : ℝ) :
    HasDerivAt (rubanCenterline R0 b) (rubanVelocity R0 b t) t := by
  have hArg (k : ℝ) : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have hCos (k : ℝ) :
      HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * t)).comp t (hArg k)
  have hSin (k : ℝ) :
      HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * t)).comp t (hArg k)
  have hr := ((hCos 3).const_mul b).const_add 1
  have hx := ((hr.mul (hCos 2)).const_mul R0).smul_const e0
  have hy := ((hr.mul (hSin 2)).const_mul R0).smul_const e1
  have hz := (((hSin 3).const_mul b).const_mul R0).smul_const e2
  have h := (hx.add hy).add hz
  have hf : rubanCenterline R0 b =
      (fun x => (R0 * ((1 + b * Real.cos (3 * x)) * Real.cos (2 * x))) • e0) +
      (fun x => (R0 * ((1 + b * Real.cos (3 * x)) * Real.sin (2 * x))) • e1) +
      (fun x => (R0 * (b * Real.sin (3 * x))) • e2) := by
    funext x
    simp only [rubanCenterline, Pi.add_apply]
    simp only [mul_assoc]
  rw [hf]
  exact h

theorem rubanCenterline_deriv_norm_sq (R0 b t : ℝ) :
    ‖deriv (rubanCenterline R0 b) t‖ ^ 2 = R0 ^ 2 * rubanSpeedSq b t := by
  rw [(hasDerivAt_rubanCenterline R0 b t).deriv, EuclideanSpace.norm_sq_eq]
  simp [rubanVelocity, rubanSpeedSq, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
  linear_combination
    (R0 ^ 2 * ((-3 * b * Real.sin (3 * t)) ^ 2 + 4 * (1 + b * Real.cos (3 * t)) ^ 2)) *
      (Real.sin_sq_add_cos_sq (2 * t)) +
    (R0 ^ 2 * 9 * b ^ 2) * (Real.sin_sq_add_cos_sq (3 * t))

/-- The A008 reference normal, outward for the positive-amplitude torus. -/
noncomputable def rubanTorusNormal (t : ℝ) : EulerSpace3 :=
  (Real.cos (3 * t) * Real.cos (2 * t)) • e0 +
    (Real.cos (3 * t) * Real.sin (2 * t)) • e1 + Real.sin (3 * t) • e2

/-- The A008 reference field is a smooth periodic unit normal to the analytic centerline. -/
theorem rubanTorusNormal_geometry (R0 b : ℝ) :
    Function.Periodic rubanTorusNormal (2 * Real.pi) ∧ ContDiff ℝ ∞ rubanTorusNormal ∧
      ∀ t, ‖rubanTorusNormal t‖ = 1 ∧
        ⟪deriv (rubanCenterline R0 b) t, rubanTorusNormal t⟫_ℝ = 0 := by
  refine ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · intro t
    have hc (n : ℕ) : Real.cos (n * (t + 2 * Real.pi)) = Real.cos (n * t) := by
      rw [mul_add]
      simpa only [nsmul_eq_mul] using (Real.cos_periodic.nsmul n) (n * t)
    have hs (n : ℕ) : Real.sin (n * (t + 2 * Real.pi)) = Real.sin (n * t) := by
      rw [mul_add]
      simpa only [nsmul_eq_mul] using (Real.sin_periodic.nsmul n) (n * t)
    have hc₂ : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := hc 2
    have hc₃ : Real.cos (3 * (t + 2 * Real.pi)) = Real.cos (3 * t) := hc 3
    have hs₂ : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := hs 2
    have hs₃ : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := hs 3
    simp only [rubanTorusNormal, hc₂, hc₃, hs₂, hs₃]
  · unfold rubanTorusNormal
    fun_prop
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp [rubanTorusNormal, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
    linear_combination Real.cos (3 * t) ^ 2 * Real.sin_sq_add_cos_sq (2 * t) +
      Real.sin_sq_add_cos_sq (3 * t)
  · rw [(hasDerivAt_rubanCenterline R0 b t).deriv, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three]
    simp [rubanVelocity, rubanTorusNormal, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
    linear_combination (-3 * R0 * b * Real.sin (3 * t) * Real.cos (3 * t)) *
      Real.sin_sq_add_cos_sq (2 * t)

/-- A matched parameter supplies a common witness for a point on a sampled
edge and its analytic counterpart. Endpoint errors and analytic arc variation
give the enclosure for the interpolating segment. -/
theorem ruban_sampled_edge_error (R0 b s t x u δ ε : ℝ) (P Q : EulerSpace3)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hP : ‖P - rubanCenterline R0 b s‖ ≤ δ)
    (hQ : ‖Q - rubanCenterline R0 b t‖ ≤ δ)
    (hs : ‖rubanCenterline R0 b s - rubanCenterline R0 b x‖ ≤ ε)
    (ht : ‖rubanCenterline R0 b t - rubanCenterline R0 b x‖ ≤ ε) :
    ‖(1 - u) • P + u • Q - rubanCenterline R0 b x‖ ≤ δ + ε := by
  let X := rubanCenterline R0 b x
  have hPX : ‖P - X‖ ≤ δ + ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (rubanCenterline R0 b s) _).trans (add_le_add hP hs)
  have hQX : ‖Q - X‖ ≤ δ + ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (rubanCenterline R0 b t) _).trans (add_le_add hQ ht)
  change ‖(1 - u) • P + u • Q - X‖ ≤ _
  rw [show (1 - u) • P + u • Q - X = (1 - u) • (P - X) + u • (Q - X) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu'), Real.norm_of_nonneg hu]
  nlinarith [mul_le_mul_of_nonneg_left hPX (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left hQX hu]

/-- For `|b| < 1` the planar radius factor stays positive. -/
theorem ruban_radius_factor_pos {b t : ℝ} (hb : |b| < 1) :
    0 < 1 + b * Real.cos (3 * t) := by
  have hcos : |Real.cos (3 * t)| ≤ 1 := abs_cos_le_one _
  have hmul : |b * Real.cos (3 * t)| ≤ |b| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hcos (abs_nonneg b)
  have habs : |b * Real.cos (3 * t)| < 1 := lt_of_le_of_lt hmul hb
  have hlt := abs_lt.mp habs
  linarith [hlt.1]

/-- The analytic Ruban centerline has no repeated point on a half-open angular period.
The planar radius determines the meridional cosine. Together with the vertical coordinate
this recovers the angle modulo a full turn, using the coprime frequencies 2 and 3. -/
theorem rubanCenterline_injOn_period {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb : |b| < 1) : Set.InjOn (rubanCenterline R0 b) (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht heq
  let radius (u : ℝ) := R0 * (1 + b * Real.cos (3 * u))
  have hr (u : ℝ) : 0 < radius u := mul_pos hR0 (ruban_radius_factor_pos hb)
  have hx : radius s * Real.cos (2 * s) = radius t * Real.cos (2 * t) := by
    simpa only [radius, rubanCenterline_x, mul_assoc] using
      congrArg (fun v : EulerSpace3 => v 0) heq
  have hy : radius s * Real.sin (2 * s) = radius t * Real.sin (2 * t) := by
    simpa only [radius, rubanCenterline_y, mul_assoc] using
      congrArg (fun v : EulerSpace3 => v 1) heq
  have hsquare (u : ℝ) :
      (radius u * Real.cos (2 * u)) ^ 2 + (radius u * Real.sin (2 * u)) ^ 2 =
        radius u ^ 2 := by
    linear_combination radius u ^ 2 * Real.sin_sq_add_cos_sq (2 * u)
  have hequalRadius : radius s = radius t :=
    (sq_eq_sq₀ (hr s).le (hr t).le).mp <| by rw [← hsquare s, hx, hy, hsquare t]
  rw [← hequalRadius] at hx hy
  have hcos2 := mul_left_cancel₀ (hr s).ne' hx
  have hsin2 := mul_left_cancel₀ (hr s).ne' hy
  have hcos3 : Real.cos (3 * s) = Real.cos (3 * t) :=
    mul_left_cancel₀ hb₀ (add_left_cancel (mul_left_cancel₀ hR0.ne' hequalRadius))
  have hz : R0 * (b * Real.sin (3 * s)) = R0 * (b * Real.sin (3 * t)) := by
    simpa only [rubanCenterline_z] using congrArg (fun v : EulerSpace3 => v 2) heq
  have hsin3 := mul_left_cancel₀ hb₀ (mul_left_cancel₀ hR0.ne' hz)
  have angle_difference (k : ℝ) (hc : Real.cos (k * s) = Real.cos (k * t))
      (hn : Real.sin (k * s) = Real.sin (k * t)) :
      Real.cos (k * (s - t)) = 1 ∧ Real.sin (k * (s - t)) = 0 := by
    rw [mul_sub, Real.cos_sub, Real.sin_sub, hc, hn]
    constructor
    · linear_combination Real.sin_sq_add_cos_sq (k * t)
    · ring
  obtain ⟨hc2, hn2⟩ := angle_difference 2 hcos2 hsin2
  obtain ⟨hc3, hn3⟩ := angle_difference 3 hcos3 hsin3
  have hc : Real.cos (s - t) = 1 := by
    rw [show s - t = 3 * (s - t) - 2 * (s - t) by ring, Real.cos_sub, hc3, hc2, hn3, hn2]
    norm_num
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])).mp hc)

/-- The analytic centerline with labels taken modulo one full turn. -/
noncomputable def rubanCenterlineCircle (R0 b : ℝ) :
    AddCircle (2 * Real.pi) → EulerSpace3 :=
  (rubanCenterline_periodic R0 b).lift

/-- The periodic analytic centerline embeds the angular circle as a closed subset of space. -/
theorem rubanCenterlineCircle_isClosedEmbedding {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb : |b| < 1) : Topology.IsClosedEmbedding (rubanCenterlineCircle R0 b) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  have hContinuous : Continuous (rubanCenterlineCircle R0 b) := by
    apply (isQuotientMap_quotient_mk'.continuous_iff).2
    change Continuous (rubanCenterline R0 b)
    exact continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_rubanCenterline R0 b t).continuousAt
  apply hContinuous.isClosedEmbedding
  intro x y hxy
  obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico y
  change rubanCenterline R0 b s = rubanCenterline R0 b t at hxy
  exact congrArg (fun u : ℝ => (u : AddCircle (2 * Real.pi)))
    (rubanCenterline_injOn_period hR0 hb₀ hb hs ht hxy)

/-- Positive speed lower bound under `|b| < 1`. -/
theorem rubanSpeedSq_pos {b t : ℝ} (hb : |b| < 1) :
    0 < rubanSpeedSq b t := by
  unfold rubanSpeedSq
  have hrad := ruban_radius_factor_pos (b := b) (t := t) hb
  have : 0 < (1 + b * Real.cos (3 * t)) ^ 2 := sq_pos_of_pos hrad
  positivity

private theorem rubanCenterline_smooth (R0 b : ℝ) : ContDiff ℝ ∞ (rubanCenterline R0 b) := by
  unfold rubanCenterline
  fun_prop

private noncomputable def periodicCore {f : ℝ → EulerSpace3} {p : ℝ}
    (hPeriod : Function.Periodic f p) (hSmooth : ContDiff ℝ 1 f) : ThinTube.Core where
  position s := f (p * s)
  tangent s := p • deriv f (p * s)
  continuous_position := hSmooth.continuous.comp (continuous_const.mul continuous_id)
  continuous_tangent :=
    (hSmooth.continuous_deriv_one.comp (continuous_const.mul continuous_id)).const_smul p
  hasDerivAt s _ := by
    have hScale : HasDerivAt (fun x : ℝ => p * x) p s := by
      simpa using (hasDerivAt_id' s).const_mul p
    exact ((hSmooth.differentiable_one _).hasDerivAt.scomp s hScale)
  closed := by simpa using hPeriod.eq.symm

/-- The native A008 ribbon with both fields parametrized by `2π` times the unit label. -/
noncomputable def rubanReferenceRibbon {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb : |b| < 1) : ThinTube.Ribbon := by
  let p := 2 * Real.pi
  have hp : 0 < p := mul_pos (by norm_num) Real.pi_pos
  have hGeometry := rubanTorusNormal_geometry R0 b
  let C := periodicCore (rubanCenterline_periodic R0 b) ((rubanCenterline_smooth R0 b).of_le (by simp))
  let N := periodicCore hGeometry.1 (hGeometry.2.1.of_le (by simp))
  refine ⟨C, N, ?_, ?_, ?_, ?_⟩
  · intro s _
    change p • deriv (rubanCenterline R0 b) (p * s) ≠ 0
    apply smul_ne_zero hp.ne'
    intro hZero
    have hSpeed := rubanCenterline_deriv_norm_sq R0 b (p * s)
    rw [hZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSpeed
    exact (mul_pos (sq_pos_of_pos hR0) (rubanSpeedSq_pos hb)).ne' hSpeed.symm
  · exact fun s _ => (hGeometry.2.2 (p * s)).1
  · intro s _
    change ⟪p • deriv (rubanCenterline R0 b) (p * s), rubanTorusNormal (p * s)⟫_ℝ = 0
    rw [real_inner_smul_left, (hGeometry.2.2 (p * s)).2, mul_zero]
  · have hInj : Set.InjOn C.position (Set.Ico 0 1) := by
      intro s hs t ht hEq
      have hLabel {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : p * x ∈ Set.Ico 0 p :=
        ⟨mul_nonneg hp.le hx.1, by simpa using mul_lt_mul_of_pos_left hx.2 hp⟩
      exact mul_left_cancel₀ hp.ne' <|
        rubanCenterline_injOn_period hR0 hb₀ hb (hLabel hs) (hLabel ht) hEq
    have hZero : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
    intro s hs t ht hEq
    by_cases hsEnd : s = 1
    · subst s
      by_cases htEnd : t = 1
      · exact Or.inl htEnd.symm
      · rw [← C.closed] at hEq
        exact Or.inr (Or.inr ⟨rfl, (hInj hZero ⟨ht.1, lt_of_le_of_ne ht.2 htEnd⟩ hEq).symm⟩)
    · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hsEnd⟩
      by_cases htEnd : t = 1
      · subst t
        rw [← C.closed] at hEq
        exact Or.inr (Or.inl ⟨hInj hs' hZero hEq, rfl⟩)
      · exact Or.inl (hInj hs' ⟨ht.1, lt_of_le_of_ne ht.2 htEnd⟩ hEq)

/-- The constructed ribbon realizes the analytic fields as smooth unit-periodic lifts. -/
theorem rubanReferenceRibbon_geometry {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    let R := rubanReferenceRibbon hR0 hb₀ hb
    R.core.position = (fun s => rubanCenterline R0 b ((2 * Real.pi) * s)) ∧
      R.normal.position = (fun s => rubanTorusNormal ((2 * Real.pi) * s)) ∧
      Function.Periodic R.core.position 1 ∧ ContDiff ℝ ∞ R.core.position ∧
      Function.Periodic R.normal.position 1 ∧ ContDiff ℝ ∞ R.normal.position := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro s
    change rubanCenterline R0 b ((2 * Real.pi) * (s + 1)) = rubanCenterline R0 b ((2 * Real.pi) * s)
    simpa only [mul_add, mul_one] using rubanCenterline_periodic R0 b ((2 * Real.pi) * s)
  · exact (rubanCenterline_smooth R0 b).comp (by fun_prop)
  · intro s
    change rubanTorusNormal ((2 * Real.pi) * (s + 1)) = rubanTorusNormal ((2 * Real.pi) * s)
    simpa only [mul_add, mul_one] using (rubanTorusNormal_geometry R0 b).1 ((2 * Real.pi) * s)
  · exact (rubanTorusNormal_geometry R0 b).2.1.comp (by fun_prop)

private theorem polarChord_sq (r q u v : ℝ) :
    (r * Real.cos u - q * Real.cos v) ^ 2 + (r * Real.sin u - q * Real.sin v) ^ 2 =
      (r - q) ^ 2 + 2 * r * q * (1 - Real.cos (u - v)) := by
  rw [Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq u + q ^ 2 * Real.sin_sq_add_cos_sq v

/-- The outward Ruban push-off is separated from the centerline by at least its width.
The angular positions on the two edges may be chosen independently. The width
restriction keeps the expanded torus in the positive-planar-radius regime. -/
theorem rubanReferenceRibbon_pushOff_separated {R0 b ε : ℝ} (hR0 : 0 < R0)
    (hb : 0 < b) (hb1 : b < 1) (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) :
    let R := rubanReferenceRibbon hR0 hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩)
    ThinTube.Separated R.core (R.pushOff ε) ε := by
  refine ⟨hε, ?_⟩
  intro s _ t _
  let θ := 2 * Real.pi * s
  let φ := 2 * Real.pi * t
  let a := R0 * b
  let A := a + ε
  let r := R0 + a * Real.cos (3 * θ)
  let q := R0 + A * Real.cos (3 * φ)
  let D := rubanCenterline R0 b θ - (rubanCenterline R0 b φ + ε • rubanTorusNormal φ)
  change ε ≤ ‖D‖
  have ha : 0 < a := mul_pos hR0 hb
  have hA : 0 < A := add_pos ha hε
  have hAR : A < R0 := by
    dsimp [A, a]
    linarith [show R0 * (1 - b) = R0 - R0 * b by ring]
  have planar_nonneg (m u : ℝ) (hm : 0 ≤ m) (hmR : m < R0) :
      0 ≤ R0 + m * Real.cos u := by
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos u) hm]
  have hr : 0 ≤ r := planar_nonneg a (3 * θ) ha.le ((lt_add_of_pos_right _ hε).trans hAR)
  have hq : 0 ≤ q := planar_nonneg A (3 * φ) hA.le hAR
  have angular_nonneg {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (u : ℝ) :
      0 ≤ 2 * m * n * (1 - Real.cos u) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm) hn) (sub_nonneg.mpr (Real.cos_le_one u))
  have hX : D 0 = r * Real.cos (2 * θ) - q * Real.cos (2 * φ) := by
    simp [D, r, q, A, a, rubanCenterline_x, rubanTorusNormal, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
    ring
  have hY : D 1 = r * Real.sin (2 * θ) - q * Real.sin (2 * φ) := by
    simp [D, r, q, A, a, rubanCenterline_y, rubanTorusNormal, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
    ring
  have hZ : D 2 = a * Real.sin (3 * θ) - A * Real.sin (3 * φ) := by
    simp [D, A, a, rubanCenterline_z, rubanTorusNormal, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
    ring
  have hRadial : r - q = a * Real.cos (3 * θ) - A * Real.cos (3 * φ) := by
    dsimp [r, q]
    ring
  have hMeridian : ε ^ 2 ≤ (r - q) ^ 2 + (D 2) ^ 2 := by
    rw [hRadial, hZ, polarChord_sq, show (a - A) ^ 2 = ε ^ 2 by dsimp [A]; ring]
    exact le_add_of_nonneg_right (angular_nonneg ha.le hA.le _)
  apply (sq_le_sq₀ hε.le (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hX, hY]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [polarChord_sq]
  linarith [angular_nonneg hr hq (2 * θ - 2 * φ)]

/-- The Gauss self-linking integral of the A008 ribbon is constant over its outward width interval. -/
theorem rubanReferenceRibbon_selfLinking_eq_of_widths {R0 b ε₁ ε₂ : ℝ} (hR0 : 0 < R0)
    (hb : 0 < b) (hb1 : b < 1)
    (hε₁ : ε₁ ∈ Set.Ioo 0 (R0 * (1 - b))) (hε₂ : ε₂ ∈ Set.Ioo 0 (R0 * (1 - b))) :
    let R := rubanReferenceRibbon hR0 hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩)
    R.selfLinking ε₂ = R.selfLinking ε₁ := by
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  let R := rubanReferenceRibbon hR0 hb.ne' hbAbs
  change R.selfLinking ε₂ = R.selfLinking ε₁
  obtain ⟨_, _, _, hC, _, hN⟩ := rubanReferenceRibbon_geometry hR0 hb.ne' hbAbs
  refine R.selfLinking_eq_of_widths (times := Set.Ioo 0 (R0 * (1 - b))) isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (hC.of_le (by simp)) (hN.of_le (by simp)) ?_ hε₁ hε₂
  intro ε hε
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
  have hSep : ThinTube.Separated R.core (R.pushOff ε) ε :=
    rubanReferenceRibbon_pushOff_separated hR0 hb hb1 hε.1 hε.2
  have hDist := hSep.2 s hs t ht
  rw [hEq, sub_self, norm_zero] at hDist
  exact hSep.1.not_ge hDist

/-- The unit-label analytic Ruban core also exists at zero amplitude, where it traverses
the major circle twice. `Core` retains that parametrization and its tangent. -/
noncomputable def rubanAngularCore (R0 b : ℝ) : ThinTube.Core :=
  periodicCore (rubanCenterline_periodic R0 b) ((rubanCenterline_smooth R0 b).of_le (by simp))

private theorem rubanCenterline_ne_of_absAmplitude_lt {R0 a B s t : ℝ}
    (hR0 : 0 < R0) (ha : |a| < B) (hB : B < 1) :
    rubanCenterline R0 a s ≠ rubanCenterline R0 B t := by
  intro hEq
  have hBpos := (abs_nonneg a).trans_lt ha
  let r := R0 * (1 + a * Real.cos (3 * s))
  let q := R0 * (1 + B * Real.cos (3 * t))
  have hr : 0 < r := mul_pos hR0 (ruban_radius_factor_pos (ha.trans hB))
  have hq : 0 < q := mul_pos hR0 (ruban_radius_factor_pos (by rwa [abs_of_pos hBpos]))
  have hx : r * Real.cos (2 * s) = q * Real.cos (2 * t) := by
    simpa only [r, q, rubanCenterline_x, mul_assoc] using congrArg (fun x : EulerSpace3 => x 0) hEq
  have hy : r * Real.sin (2 * s) = q * Real.sin (2 * t) := by
    simpa only [r, q, rubanCenterline_y, mul_assoc] using congrArg (fun x : EulerSpace3 => x 1) hEq
  have hRadius (m w : ℝ) :
      (m * Real.cos w) ^ 2 + (m * Real.sin w) ^ 2 = m ^ 2 := by
    linear_combination m ^ 2 * Real.sin_sq_add_cos_sq w
  have hrq : r = q := (sq_eq_sq₀ hr.le hq.le).mp <| by
    rw [← hRadius r (2 * s), hx, hy, hRadius q (2 * t)]
  have hcos : a * Real.cos (3 * s) = B * Real.cos (3 * t) :=
    add_left_cancel (mul_left_cancel₀ hR0.ne' hrq)
  have hsin : a * Real.sin (3 * s) = B * Real.sin (3 * t) := by
    apply mul_left_cancel₀ hR0.ne'
    simpa only [rubanCenterline_z] using congrArg (fun x : EulerSpace3 => x 2) hEq
  have hsq : a ^ 2 = B ^ 2 := by
    rw [← hRadius a (3 * s), hcos, hsin, hRadius B (3 * t)]
  have hlt : |a| ^ 2 < B ^ 2 := (sq_lt_sq₀ (abs_nonneg a) hBpos.le).mpr ha
  rw [sq_abs, hsq] at hlt
  exact (lt_irrefl _) hlt

private theorem rubanPushOff_position {R0 b ε : ℝ} (hR0 : R0 ≠ 0) (t : ℝ) :
    rubanCenterline R0 b t + ε • rubanTorusNormal t =
      rubanCenterline R0 (b + ε / R0) t := by
  ext i
  fin_cases i <;>
    simp [rubanCenterline_x, rubanCenterline_y, rubanCenterline_z, rubanTorusNormal,
      PiLp.add_apply, PiLp.smul_apply, e0, e1, e2] <;> field_simp [hR0] <;> ring

/-- The T013 homotopy collapses the inner minor radius to zero with the entire
outer push-off fixed. The open signed-amplitude interval contains both endpoints. -/
theorem rubanReferenceRibbon_selfLinking_eq_collapsed {R0 b ε : ℝ} (hR0 : 0 < R0)
    (hb : 0 < b) (hb1 : b < 1) (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) :
    let R := rubanReferenceRibbon hR0 hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩)
    R.selfLinking ε = ThinTube.gaussLinking (rubanAngularCore R0 0) (R.pushOff ε) := by
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  let R := rubanReferenceRibbon hR0 hb.ne' hbAbs
  let B := b + ε / R0
  have hBb : b < B := lt_add_of_pos_right _ (div_pos hε hR0)
  have hBpos : 0 < B := hb.trans hBb
  have hB : B < 1 := by
    have h := (div_lt_iff₀ hR0).mpr (show ε < (1 - b) * R0 by rwa [mul_comm])
    dsimp [B]
    linarith
  have hC : ContDiff ℝ 2 (ThinTube.coreMotion (rubanAngularCore R0)) := by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ => rubanCenterline R0 p.1 ((2 * Real.pi) * p.2))
    unfold rubanCenterline
    fun_prop
  obtain ⟨_, _, _, hCore, _, hNormal⟩ := rubanReferenceRibbon_geometry hR0 hb.ne' hbAbs
  have hD : ContDiff ℝ 2 (ThinTube.coreMotion (fun _ => R.pushOff ε)) := by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ => R.core.position p.2 + ε • R.normal.position p.2)
    exact ((hCore.of_le (by simp)).comp contDiff_snd).add
      (((hNormal.of_le (by simp)).comp contDiff_snd).const_smul ε)
  have hDisjoint : ThinTube.DisjointCoreMotion (rubanAngularCore R0) (fun _ => R.pushOff ε)
      (Set.Ioo (-B) B) := by
    intro a ha
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
    change rubanCenterline R0 b ((2 * Real.pi) * t) +
      ε • rubanTorusNormal ((2 * Real.pi) * t) = rubanCenterline R0 a ((2 * Real.pi) * s) at heq
    rw [rubanPushOff_position hR0.ne'] at heq
    exact rubanCenterline_ne_of_absAmplitude_lt hR0 (abs_lt.mpr ha) hB heq.symm
  have hZero : (0 : ℝ) ∈ Set.Ioo (-B) B := ⟨neg_lt_zero.mpr hBpos, hBpos⟩
  have hStart : b ∈ Set.Ioo (-B) B := ⟨(neg_lt_zero.mpr hBpos).trans hb, hBb⟩
  change ThinTube.gaussLinking (rubanAngularCore R0 b) (R.pushOff ε) =
    ThinTube.gaussLinking (rubanAngularCore R0 0) (R.pushOff ε)
  exact (ThinTube.gaussLinking_eq_of_smooth_deformation (C := rubanAngularCore R0)
    (D := fun _ => R.pushOff ε) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    isOpen_univ isOpen_univ (Set.subset_univ _) (Set.subset_univ _) hC.contDiffOn hD.contDiffOn
    hDisjoint hZero hStart)

/-- The native push-off positions and their derivatives on the parameter interval agree
with the analytic Ruban core at the expanded minor radius. -/
theorem rubanReferenceRibbon_collapsed_eq_angular {R0 b ε : ℝ} (hR0 : 0 < R0)
    (hb : 0 < b) (hb1 : b < 1) (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) :
    let R := rubanReferenceRibbon hR0 hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩)
    R.selfLinking ε = ThinTube.gaussLinking (rubanAngularCore R0 0)
      (rubanAngularCore R0 (b + ε / R0)) := by
  let R := rubanReferenceRibbon hR0 hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩)
  let D := rubanAngularCore R0 (b + ε / R0)
  change R.selfLinking ε = ThinTube.gaussLinking (rubanAngularCore R0 0) D
  rw [rubanReferenceRibbon_selfLinking_eq_collapsed hR0 hb hb1 hε hWidth]
  have hPos : (R.pushOff ε).position = D.position := funext fun t =>
    rubanPushOff_position hR0.ne' ((2 * Real.pi) * t)
  unfold ThinTube.gaussLinking
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ThinTube.ae_parameterSquare] with z hz
  change ThinTube.coreKernel (rubanAngularCore R0 0) (R.pushOff ε) z =
    ThinTube.coreKernel (rubanAngularCore R0 0) D z
  have hDeriv := (R.pushOff ε).hasDerivAt z.2 hz.2
  rw [hPos] at hDeriv
  simp only [ThinTube.coreKernel, hPos, hDeriv.unique (D.hasDerivAt z.2 hz.2)]

/-- Native A008 self-linking label: `SL_native(m) = m - 6`. -/
def slNative (m : ℤ) : ℤ := m - 6

theorem slNative_zero : slNative 0 = -6 := by decide

theorem slNative_add (m : ℤ) : slNative m = m - 6 := rfl

/-- Framing increment: each added turn increases native self-linking by 1. -/
theorem slNative_succ (m : ℤ) : slNative (m + 1) = slNative m + 1 := by
  simp [slNative]; ring

/-- Distinct winding labels remain distinct (do not collapse m=0 to m=3 or m=6). -/
theorem slNative_injective : Function.Injective slNative := by
  intro a b h
  simpa [slNative] using h

/-- Reference self-linking at m=0 is −6 (oriented torus framing of T(2,3)). -/
theorem slNative_ref_eq_neg_six : slNative 0 = -6 := slNative_zero

/-- Selected A008 benchmark labels at B0≈0.154 (topological only). -/
theorem slNative_benchmarks :
    slNative 0 = -6 ∧ slNative 3 = -3 ∧ slNative 6 = 0 ∧
      slNative 9 = 3 ∧ slNative 12 = 6 := by
  decide

/-- Certified metric-reach lower-bound candidate for the A008 amplitude window.
`RubanReach.lean`'s `rubanReach_ge_certifiedRadius` proves the analytic Ruban
centerline's metric reach is at least `rubanReachCandidate R0` for `R0 > 0` and
`0.150 ≤ b ≤ 0.156`. This is a certified **lower bound**, not a claim of the exact
reach value. -/
def rubanReachCandidate (R0 : ℝ) : ℝ := (0.140385 : ℝ) * R0

/-- RC6.4 analytic reach obligation status: the quantitative lower bound
`reach(X_b) ≥ rubanReachCandidate R0` is closed (kernel-checked) for `R0 > 0` and
`0.150 ≤ b ≤ 0.156` via `RubanReach.rubanReach_ge_certifiedRadius`. The exact reach
value for this window remains an open (unresolved) question; only the stated lower
bound is certified. -/
def rubanAnalyticReachObligation : String :=
  "CLOSED_LOWER_BOUND_A008_ANALYTIC_REACH_0p150_0p156_EXACT_REACH_OPEN"

theorem ruban_analytic_reach_obligation_recorded :
    rubanAnalyticReachObligation =
      "CLOSED_LOWER_BOUND_A008_ANALYTIC_REACH_0p150_0p156_EXACT_REACH_OPEN" :=
  rfl

/-- Scientific status of the discrete Ruban fixture remains unpromoted. -/
def rubanAnalyticScientificStatus : String := "REFERENCE_NOT_PROMOTED"

theorem ruban_analytic_status_not_promoted :
    rubanAnalyticScientificStatus = "REFERENCE_NOT_PROMOTED" :=
  rfl

/-- Distinguishes analytic curve, sampled polygon, and physical tube objects. -/
inductive RubanGeometryObjectKind
  | analyticCurve
  | sampledPolygon
  | smoothInterpolant
  | framedDiagnosticRibbon
  | embeddedFiniteCoreTube
deriving DecidableEq, Repr

theorem analytic_ne_sampled :
    RubanGeometryObjectKind.analyticCurve ≠ RubanGeometryObjectKind.sampledPolygon := by
  decide

theorem analytic_ne_physical_tube :
    RubanGeometryObjectKind.analyticCurve ≠
      RubanGeometryObjectKind.embeddedFiniteCoreTube := by
  decide

end SST.FiniteCore
