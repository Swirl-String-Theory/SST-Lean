import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import SST.FiniteCore.RubanAnalytic
import SST.Vorticity.Helicity

/-!
# Ruban Frenet–Serret style framing for twisted ribbons (RC6.3)

Constructs the unit tangent `T`, native normal `N`, and binormal `B = T × N`
for the analytic Ruban centerline, together with integer winding phases and
rotated normals `N_m`.

Angular phase uses `f(t) = t/(2π)` so `f(t+2π)=f(t)+1`.
Equal-arclength phase uses normalized speed measure along one period.
-/

namespace SST.FiniteCore

open Real MeasureTheory intervalIntegral
open scoped ContDiff InnerProductSpace Matrix

/-- Euclidean cross product matching the T011 / Ribbon convention. -/
noncomputable def euclidCross (v w : EulerSpace3) : EulerSpace3 :=
  Helicity.fromCoordinates (v.ofLp ⨯₃ w.ofLp)

/-- Explicit positive speed factor `v_b(t) = √(4(1+b cos 3t)² + 9b²)`. -/
noncomputable def rubanSpeedFactor (b t : ℝ) : ℝ :=
  Real.sqrt (rubanSpeedSq b t)

theorem rubanSpeedFactor_sq (b t : ℝ) :
    rubanSpeedFactor b t ^ 2 = rubanSpeedSq b t := by
  unfold rubanSpeedFactor
  exact Real.sq_sqrt (by
    unfold rubanSpeedSq
    positivity)

/-- For `0 ≤ b < 1`, `v_b(t) ≥ 2(1-b) > 0`. -/
theorem rubanSpeedFactor_ge_two_one_sub {b t : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * (1 - b) ≤ rubanSpeedFactor b t := by
  have hpos : 0 < 1 - b := sub_pos.mpr hb1
  have hsq : (2 * (1 - b)) ^ 2 ≤ rubanSpeedSq b t := by
    have hrs : 1 - b ≤ 1 + b * Real.cos (3 * t) := by
      nlinarith [neg_one_le_cos (3 * t), hb0]
    have := mul_self_le_mul_self hpos.le hrs
    unfold rubanSpeedSq
    nlinarith [sq_nonneg b]
  exact le_sqrt_of_sq_le (by simpa [pow_two] using hsq)

theorem rubanSpeedFactor_pos {b t : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 < rubanSpeedFactor b t :=
  lt_of_lt_of_le (by positivity : 0 < 2 * (1 - b))
    (rubanSpeedFactor_ge_two_one_sub hb0 hb1)

theorem rubanVelocity_norm_eq_R0_speedFactor {R0 b t : ℝ} (hR0 : 0 ≤ R0) :
    ‖rubanVelocity R0 b t‖ = R0 * rubanSpeedFactor b t := by
  have hsq : ‖rubanVelocity R0 b t‖ ^ 2 = (R0 * rubanSpeedFactor b t) ^ 2 := by
    have h := rubanCenterline_deriv_norm_sq R0 b t
    rw [(hasDerivAt_rubanCenterline R0 b t).deriv] at h
    rw [h, ← rubanSpeedFactor_sq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR0 (Real.sqrt_nonneg _))).1 hsq

/-- Positive angular speed of the Ruban centerline. -/
theorem rubanVelocity_norm_pos {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    0 < ‖rubanVelocity R0 b t‖ := by
  have hder : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
    (hasDerivAt_rubanCenterline R0 b t).deriv
  have hsq := rubanCenterline_deriv_norm_sq R0 b t
  have hpos : 0 < R0 ^ 2 * rubanSpeedSq b t :=
    mul_pos (sq_pos_of_pos hR0) (rubanSpeedSq_pos (b := b) (t := t) hb)
  have hsq_pos : 0 < ‖deriv (rubanCenterline R0 b) t‖ ^ 2 := by
    rwa [hsq]
  have hne : deriv (rubanCenterline R0 b) t ≠ 0 :=
    norm_ne_zero_iff.mp ((sq_pos_iff).mp hsq_pos)
  have hnorm_pos : 0 < ‖deriv (rubanCenterline R0 b) t‖ :=
    norm_pos_iff.mpr hne
  rwa [hder] at hnorm_pos

/-- Unit tangent via the explicit positive speed factor. -/
noncomputable def rubanUnitTangent (R0 b t : ℝ) : EulerSpace3 :=
  (R0 * rubanSpeedFactor b t)⁻¹ • rubanVelocity R0 b t

theorem rubanUnitTangent_eq_norm_inv {R0 b t : ℝ} (hR0 : 0 ≤ R0) :
    rubanUnitTangent R0 b t =
      (‖rubanVelocity R0 b t‖)⁻¹ • rubanVelocity R0 b t := by
  rw [rubanUnitTangent, rubanVelocity_norm_eq_R0_speedFactor hR0]

theorem rubanUnitTangent_norm {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanUnitTangent R0 b t‖ = 1 := by
  have hpos := rubanVelocity_norm_pos (R0 := R0) (b := b) (t := t) hR0 hb
  rw [rubanUnitTangent_eq_norm_inv hR0.le]
  simp [norm_smul]
  field_simp [hpos.ne']

theorem rubanUnitTangent_orthogonal_normal {R0 b t : ℝ} (_hR0 : 0 < R0) (_hb : |b| < 1) :
    ⟪rubanUnitTangent R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
  have hgeom := (rubanTorusNormal_geometry R0 b).2.2 t
  have hder : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
    (hasDerivAt_rubanCenterline R0 b t).deriv
  have hinter : ⟪rubanVelocity R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    simpa [hder] using hgeom.2
  simp [rubanUnitTangent, real_inner_smul_left, hinter]

/-- Oriented second normal (binormal) `B = T × N`. -/
noncomputable def rubanBinormal (R0 b t : ℝ) : EulerSpace3 :=
  euclidCross (rubanUnitTangent R0 b t) (rubanTorusNormal t)

/-! ### ContDiff of speed factor, unit tangent, and binormal (Amendment G) -/

theorem rubanSpeedSq_contDiff (b : ℝ) : ContDiff ℝ ∞ (rubanSpeedSq b) := by
  unfold rubanSpeedSq
  fun_prop

theorem rubanSpeedFactor_contDiff {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanSpeedFactor b) := by
  refine (rubanSpeedSq_contDiff b).sqrt fun t =>
    (rubanSpeedSq_pos (b := b) (t := t)
      (abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩)).ne'

theorem rubanVelocity_contDiff (R0 b : ℝ) : ContDiff ℝ ∞ (rubanVelocity R0 b) := by
  have hC : ContDiff ℝ ∞ (rubanCenterline R0 b) := by
    unfold rubanCenterline; fun_prop
  have hEq : rubanVelocity R0 b = deriv (rubanCenterline R0 b) :=
    funext fun t => ((hasDerivAt_rubanCenterline R0 b t).deriv).symm
  rw [hEq]
  exact (contDiff_infty_iff_deriv.mp hC).2

theorem rubanUnitTangent_contDiff {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanUnitTangent R0 b) := by
  have hv := rubanVelocity_contDiff R0 b
  have hs := rubanSpeedFactor_contDiff hb0 hb1
  have hscale : ContDiff ℝ ∞ (fun t => (R0 * rubanSpeedFactor b t)⁻¹) := by
    refine ((contDiff_const (c := R0)).mul hs).inv ?_
    intro t
    exact (mul_pos hR0 (rubanSpeedFactor_pos (t := t) hb0 hb1)).ne'
  exact hscale.smul hv

theorem contDiff_crossProduct :
    ContDiff ℝ ∞ (fun p : Helicity.Coordinates × Helicity.Coordinates =>
      crossProduct p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : Helicity.Coordinates × Helicity.Coordinates =>
      p.1 1 * p.2 2 - p.1 2 * p.2 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Helicity.Coordinates × Helicity.Coordinates =>
      p.1 2 * p.2 0 - p.1 0 * p.2 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Helicity.Coordinates × Helicity.Coordinates =>
      p.1 0 * p.2 1 - p.1 1 * p.2 0)
    fun_prop

theorem euclidCross_contDiff :
    ContDiff ℝ ∞ (fun p : EulerSpace3 × EulerSpace3 => euclidCross p.1 p.2) := by
  have hfrom : ContDiff ℝ ∞ (⇑Helicity.fromCoordinates) :=
    Helicity.fromCoordinates.contDiff
  have hof : ContDiff ℝ ∞ (fun v : EulerSpace3 => v.ofLp) :=
    Helicity.fromCoordinates.symm.contDiff
  have hcomp :
      ContDiff ℝ ∞ (fun p : EulerSpace3 × EulerSpace3 =>
        Helicity.fromCoordinates (crossProduct p.1.ofLp p.2.ofLp)) :=
    hfrom.comp (contDiff_crossProduct.comp (hof.prodMap hof))
  simpa [euclidCross] using hcomp

theorem rubanBinormal_contDiff {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanBinormal R0 b) := by
  have hT := rubanUnitTangent_contDiff hR0 hb0 hb1
  have hN : ContDiff ℝ ∞ rubanTorusNormal := (rubanTorusNormal_geometry 1 0).2.1
  exact euclidCross_contDiff.comp (hT.prodMk hN)

/-- Angular normalized phase with `f(t+2π)=f(t)+1`. -/
noncomputable def rubanAngularPhase (t : ℝ) : ℝ := t / (2 * Real.pi)

theorem rubanAngularPhase_periodic_increment (t : ℝ) :
    rubanAngularPhase (t + 2 * Real.pi) = rubanAngularPhase t + 1 := by
  unfold rubanAngularPhase
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  calc
    (t + 2 * Real.pi) / (2 * Real.pi)
        = t / (2 * Real.pi) + (2 * Real.pi) / (2 * Real.pi) := by rw [add_div]
      _ = t / (2 * Real.pi) + 1 := by rw [div_self h2pi]
      _ = t / (2 * Real.pi) + 1 := rfl

/-- Winding phase `χ_m = 2π m f` for the angular convention. -/
noncomputable def rubanAngularWindingPhase (m : ℤ) (t : ℝ) : ℝ :=
  (2 * Real.pi) * (m : ℝ) * rubanAngularPhase t

theorem rubanAngularWindingPhase_eq_mul (m : ℤ) (t : ℝ) :
    rubanAngularWindingPhase m t = (m : ℝ) * t := by
  simp [rubanAngularWindingPhase, rubanAngularPhase]
  field_simp [Real.pi_ne_zero]

/-- Twisted normal field under angular winding `m`. -/
noncomputable def rubanTwistedNormal_angular (R0 b : ℝ) (m : ℤ) (t : ℝ) : EulerSpace3 :=
  let χ := rubanAngularWindingPhase m t
  Real.cos χ • rubanTorusNormal t + Real.sin χ • rubanBinormal R0 b t

/-- Angular push-off of the twisted ribbon. -/
noncomputable def rubanTwistedPushOff_angular (R0 b : ℝ) (m : ℤ) (ε t : ℝ) : EulerSpace3 :=
  rubanCenterline R0 b t + ε • rubanTwistedNormal_angular R0 b m t

/-! ### Equal-arclength phase (Amendment H) -/

/-- Period length of the speed factor (denominator of the normalized phase). -/
noncomputable def rubanSpeedFactorPeriod (b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), rubanSpeedFactor b θ

theorem rubanSpeedFactor_continuous (b : ℝ) : Continuous (rubanSpeedFactor b) := by
  unfold rubanSpeedFactor rubanSpeedSq
  continuity

theorem rubanSpeedFactor_periodic (b : ℝ) :
    Function.Periodic (rubanSpeedFactor b) (2 * Real.pi) := by
  intro x
  unfold rubanSpeedFactor rubanSpeedSq
  have hcos : Real.cos (3 * (x + 2 * Real.pi)) = Real.cos (3 * x) := by
    have : 3 * (x + 2 * Real.pi) = 3 * x + (3 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  simp [hcos]

theorem rubanSpeedFactor_intervalIntegrable (b a₁ a₂ : ℝ) :
    IntervalIntegrable (rubanSpeedFactor b) volume a₁ a₂ :=
  (rubanSpeedFactor_continuous b).intervalIntegrable _ _

theorem rubanSpeedFactorPeriod_pos {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 < rubanSpeedFactorPeriod b := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfun : (fun _ : ℝ => 2 * (1 - b)) ≤ rubanSpeedFactor b :=
    fun θ => rubanSpeedFactor_ge_two_one_sub (t := θ) hb0 hb1
  have hmono :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * (1 - b) : ℝ)) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), rubanSpeedFactor b θ :=
    intervalIntegral.integral_mono (μ := volume) hle
      (Continuous.intervalIntegrable continuous_const 0 (2 * Real.pi))
      (rubanSpeedFactor_intervalIntegrable b 0 (2 * Real.pi)) hfun
  have hconst :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * (1 - b) : ℝ)) =
        (2 * (1 - b)) * (2 * Real.pi) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hint : (2 * (1 - b)) * (2 * Real.pi) ≤ rubanSpeedFactorPeriod b := by
    rw [← hconst]
    simpa [rubanSpeedFactorPeriod] using hmono
  have : 0 < (2 * (1 - b)) * (2 * Real.pi) := by positivity
  exact lt_of_lt_of_le this hint

/-- Equal-arclength normalized phase
`f(t) = (∫₀ᵗ v_b) / (∫₀^{2π} v_b)`. -/
noncomputable def rubanArclengthPhase (b t : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..t, rubanSpeedFactor b θ) / rubanSpeedFactorPeriod b

theorem ruban_integral_speedFactor_hasDerivAt {b : ℝ} (t : ℝ) :
    HasDerivAt (fun u => ∫ θ in (0 : ℝ)..u, rubanSpeedFactor b θ)
      (rubanSpeedFactor b t) t :=
  let hg := rubanSpeedFactor_continuous b
  intervalIntegral.integral_hasDerivAt_right
    (rubanSpeedFactor_intervalIntegrable b 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuousAt

theorem rubanArclengthPhase_contDiff {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanArclengthPhase b) := by
  have hnum : ContDiff ℝ ∞ (fun t => ∫ θ in (0 : ℝ)..t, rubanSpeedFactor b θ) := by
    refine contDiff_infty_iff_deriv.mpr ⟨?_, ?_⟩
    · exact fun t => (ruban_integral_speedFactor_hasDerivAt t).differentiableAt
    · have hEq :
          deriv (fun t => ∫ θ in (0 : ℝ)..t, rubanSpeedFactor b θ) =
            rubanSpeedFactor b :=
        funext fun t => (ruban_integral_speedFactor_hasDerivAt t).deriv
      rw [hEq]
      exact rubanSpeedFactor_contDiff hb0 hb1
  unfold rubanArclengthPhase
  simp_rw [div_eq_mul_inv]
  exact hnum.mul (contDiff_const (c := (rubanSpeedFactorPeriod b)⁻¹))

theorem rubanArclengthPhase_zero (b : ℝ) : rubanArclengthPhase b 0 = 0 := by
  simp [rubanArclengthPhase]

theorem rubanArclengthPhase_two_pi {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rubanArclengthPhase b (2 * Real.pi) = 1 := by
  have hden := (rubanSpeedFactorPeriod_pos hb0 hb1).ne'
  unfold rubanArclengthPhase rubanSpeedFactorPeriod
  exact div_self hden

theorem rubanArclengthPhase_periodic_increment {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    rubanArclengthPhase b (t + 2 * Real.pi) = rubanArclengthPhase b t + 1 := by
  have hden := (rubanSpeedFactorPeriod_pos hb0 hb1).ne'
  have hper := rubanSpeedFactor_periodic b
  have h_int : ∀ t₁ t₂, IntervalIntegrable (rubanSpeedFactor b) volume t₁ t₂ :=
    rubanSpeedFactor_intervalIntegrable b
  have hshift :
      (∫ θ in (0 : ℝ)..(t + 2 * Real.pi), rubanSpeedFactor b θ) =
        (∫ θ in (0 : ℝ)..t, rubanSpeedFactor b θ) + rubanSpeedFactorPeriod b := by
    have := hper.intervalIntegral_add_eq_add (t := 0) (s := t) h_int
    simpa [rubanSpeedFactorPeriod, zero_add, add_comm t] using this
  simp only [rubanArclengthPhase, hshift, add_div, div_self hden]

/-- Arclength winding phase `χ_m = 2π m f`. -/
noncomputable def rubanArclengthWindingPhase (b : ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  (2 * Real.pi) * (m : ℝ) * rubanArclengthPhase b t

theorem rubanArclengthWindingPhase_sin_periodic {b : ℝ} {m : ℤ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    Real.sin (rubanArclengthWindingPhase b m (t + 2 * Real.pi)) =
      Real.sin (rubanArclengthWindingPhase b m t) := by
  have hinc := rubanArclengthPhase_periodic_increment (b := b) hb0 hb1 t
  simp only [rubanArclengthWindingPhase, hinc]
  have : (2 * Real.pi) * (m : ℝ) * (rubanArclengthPhase b t + 1) =
      (2 * Real.pi) * (m : ℝ) * rubanArclengthPhase b t + (m : ℝ) * (2 * Real.pi) := by ring
  rw [this, Real.sin_add_int_mul_two_pi]

theorem rubanArclengthWindingPhase_cos_periodic {b : ℝ} {m : ℤ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (t : ℝ) :
    Real.cos (rubanArclengthWindingPhase b m (t + 2 * Real.pi)) =
      Real.cos (rubanArclengthWindingPhase b m t) := by
  have hinc := rubanArclengthPhase_periodic_increment (b := b) hb0 hb1 t
  simp only [rubanArclengthWindingPhase, hinc]
  have : (2 * Real.pi) * (m : ℝ) * (rubanArclengthPhase b t + 1) =
      (2 * Real.pi) * (m : ℝ) * rubanArclengthPhase b t + (m : ℝ) * (2 * Real.pi) := by ring
  rw [this, Real.cos_add_int_mul_two_pi]

/-- Twisted normal field under equal-arclength winding `m`. -/
noncomputable def rubanTwistedNormal_arclength (R0 b : ℝ) (m : ℤ) (t : ℝ) : EulerSpace3 :=
  let χ := rubanArclengthWindingPhase b m t
  Real.cos χ • rubanTorusNormal t + Real.sin χ • rubanBinormal R0 b t

/-- Equal-arclength push-off of the twisted ribbon. -/
noncomputable def rubanTwistedPushOff_arclength (R0 b : ℝ) (m : ℤ) (ε t : ℝ) : EulerSpace3 :=
  rubanCenterline R0 b t + ε • rubanTwistedNormal_arclength R0 b m t

/-- Angular and equal-arclength phases remain separate concrete definitions. -/
theorem ruban_phase_conventions_recorded :
    (∀ t, rubanAngularPhase (t + 2 * Real.pi) = rubanAngularPhase t + 1) ∧
      (∀ (_b : ℝ), 0 ≤ _b → _b < 1 → ∀ t,
        rubanArclengthPhase _b (t + 2 * Real.pi) = rubanArclengthPhase _b t + 1) :=
  ⟨rubanAngularPhase_periodic_increment,
    fun _b hb0 hb1 t => rubanArclengthPhase_periodic_increment hb0 hb1 t⟩

/-- Shared qualitative normal-separation radius placeholder for general `|b|<1`.
A concrete positive ε-bound for twisted normals is established in `RubanTwistedRibbon`. -/
noncomputable def rubanQualitativeNormalRadius (R0 b : ℝ) : ℝ := R0 * (1 - |b|) / 4

theorem rubanQualitativeNormalRadius_pos {R0 b : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    0 < rubanQualitativeNormalRadius R0 b := by
  have : 0 < 1 - |b| := sub_pos.mpr hb
  simp [rubanQualitativeNormalRadius]
  positivity

end SST.FiniteCore
