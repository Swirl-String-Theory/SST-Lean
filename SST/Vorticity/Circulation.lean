import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace SST

open scoped InnerProductSpace

/-- The oriented velocity line integral along a parametrized curve. -/
noncomputable def circulationAlong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (velocity : E → E) (path : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ θ in a..b, ⟪velocity (path θ), deriv path θ⟫_ℝ

/-- The tangent in the direction of increasing angle, of unit length for positive radius. -/
noncomputable def circleUnitTangent (center : ℂ) (radius θ : ℝ) : ℂ :=
  radius⁻¹ • deriv (circleMap center radius) θ

private theorem norm_circleDerivative (center : ℂ) {radius : ℝ} (hRadius : 0 < radius) (θ : ℝ) :
    ‖deriv (circleMap center radius) θ‖ = radius := by
  simp [abs_of_pos hRadius]

theorem circleUnitTangent_norm (center : ℂ) {radius : ℝ} (hRadius : 0 < radius) (θ : ℝ) :
    ‖circleUnitTangent center radius θ‖ = 1 := by
  rw [circleUnitTangent, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRadius),
    norm_circleDerivative center hRadius, inv_mul_cancel₀ hRadius.ne']

/-- SST_T002. One counterclockwise turn with constant signed tangential speed.
Only the velocity values along the circle enter the hypothesis. -/
theorem circulation_circle_of_constant_tangent (velocity : ℂ → ℂ) (center : ℂ)
    {r_c vStar : ℝ} (hRadius : 0 < r_c)
    (hVelocity : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      velocity (circleMap center r_c θ) = vStar • circleUnitTangent center r_c θ) :
    circulationAlong velocity (circleMap center r_c) 0 (2 * Real.pi) =
      2 * Real.pi * r_c * vStar := by
  have hIntegrand : Set.EqOn
      (fun θ => ⟪velocity (circleMap center r_c θ), deriv (circleMap center r_c) θ⟫_ℝ)
      (fun _ => vStar * r_c) (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
    dsimp only
    rw [hVelocity θ hθ, circleUnitTangent, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_circleDerivative center hRadius,
      pow_two, ← mul_assoc r_c⁻¹ r_c r_c, inv_mul_cancel₀ hRadius.ne', one_mul]
  rw [circulationAlong, intervalIntegral.integral_congr hIntegrand, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

end SST
