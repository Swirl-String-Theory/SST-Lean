import SST.Dimensions.Mechanical
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SST.FiniteCore

open Set

noncomputable section

/-- The legacy one-dimensional contact-free model. The two terms are prescribed energies. -/
def radiusEnergy (ρ Γ L A B v a : ℝ) : ℝ :=
  ρ * Γ ^ 2 * L * (A * (Real.log L - Real.log a) + B) +
    Real.pi / 2 * ρ * v ^ 2 * a ^ 2 * L

def radiusSlope (ρ Γ L A v a : ℝ) : ℝ :=
  (ρ * L) * (Real.pi * v ^ 2 * a - Γ ^ 2 * A / a)

def stationaryRadius (Γ A v : ℝ) : ℝ := |Γ| / v * Real.sqrt (A / Real.pi)

theorem radiusEnergy_log_ratio (ρ Γ L A B v : ℝ) {a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    radiusEnergy ρ Γ L A B v a =
      ρ * Γ ^ 2 * L * (A * Real.log (L / a) + B) + Real.pi / 2 * ρ * v ^ 2 * a ^ 2 * L := by
  rw [radiusEnergy, Real.log_div hL.ne' ha.ne']

open MechanicalDimension in
theorem radiusEnergy_dimensions :
    let ell := lengthDimension
    let circulation := ell * speed
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    ell / ell = dimensionless ∧
      massDensity * circulation ^ (2 : ℕ) * ell = energy ∧
      massDensity * speed ^ (2 : ℕ) * ell ^ (2 : ℕ) * ell = energy ∧
      ell * speed / circulation = dimensionless := by decide

theorem hasDerivAt_radiusEnergy (ρ Γ L A B v : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (radiusEnergy ρ Γ L A B v) (radiusSlope ρ Γ L A v a) a := by
  have hLog := ((hasDerivAt_const a (Real.log L)).sub (Real.hasDerivAt_log ha.ne')).const_mul A
  have hCore := (((hasDerivAt_id' a).pow 2).const_mul
    (Real.pi / 2 * ρ * v ^ 2)).mul_const L
  convert (((hLog.add_const B).const_mul (ρ * Γ ^ 2 * L)).add hCore) using 1
  all_goals first | rfl | (unfold radiusSlope; ring)

theorem hasDerivAt_radiusSlope (ρ Γ L A v : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (radiusSlope ρ Γ L A v)
      ((ρ * L) * (Real.pi * v ^ 2 + Γ ^ 2 * A / a ^ 2)) a := by
  have hInverse := (hasDerivAt_const a (Γ ^ 2 * A)).div (hasDerivAt_id' a) ha.ne'
  convert (((hasDerivAt_id' a).const_mul (Real.pi * v ^ 2)).sub hInverse).const_mul (ρ * L)
    using 1
  all_goals first | rfl | ring

theorem radiusEnergy_strictConvexOn {ρ Γ L A B v : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 ≤ A) (hv : 0 < v) :
    StrictConvexOn ℝ (Ioi 0) (radiusEnergy ρ Γ L A B v) := by
  have hSlope : StrictMonoOn (radiusSlope ρ Γ L A v) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun a ha => (hasDerivAt_radiusSlope ρ Γ L A v ha).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Ioi] at ha
      rw [(hasDerivAt_radiusSlope ρ Γ L A v ha).deriv]
      positivity
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
  · exact fun a ha => (hasDerivAt_radiusEnergy ρ Γ L A B v ha).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro a ha b hb hab
    rw [(hasDerivAt_radiusEnergy ρ Γ L A B v ha).deriv,
      (hasDerivAt_radiusEnergy ρ Γ L A B v hb).deriv]
    exact hSlope ha hb hab

theorem stationaryRadius_pos {Γ A v : ℝ} (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) :
    0 < stationaryRadius Γ A v := by
  unfold stationaryRadius
  positivity

private theorem stationaryRadius_sq {Γ A v : ℝ} (hA : 0 < A) (hv : 0 < v) :
    Real.pi * v ^ 2 * stationaryRadius Γ A v ^ 2 = Γ ^ 2 * A := by
  unfold stationaryRadius
  rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, hv.ne']

theorem radiusSlope_eq_zero_at_stationaryRadius {ρ Γ L A v : ℝ}
    (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) :
    radiusSlope ρ Γ L A v (stationaryRadius Γ A v) = 0 := by
  have hs := stationaryRadius_pos hΓ hA hv
  have heq : Real.pi * v ^ 2 * stationaryRadius Γ A v =
      Γ ^ 2 * A / stationaryRadius Γ A v := by
    apply (eq_div_iff hs.ne').2
    simpa only [pow_two, mul_assoc] using stationaryRadius_sq (Γ := Γ) hA hv
  simp [radiusSlope, heq]

theorem stationaryRadius_unique {ρ Γ L A B v : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) {a : ℝ} (ha : 0 < a) :
    deriv (radiusEnergy ρ Γ L A B v) a = 0 ↔ a = stationaryRadius Γ A v := by
  rw [(hasDerivAt_radiusEnergy ρ Γ L A B v ha).deriv]
  constructor
  · intro h
    have hbalance : Real.pi * v ^ 2 * a = Γ ^ 2 * A / a := by
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hρ.ne' hL.ne')
    have haSq : Real.pi * v ^ 2 * a ^ 2 = Γ ^ 2 * A := by
      simpa only [pow_two, mul_assoc] using (eq_div_iff ha.ne').1 hbalance
    have hsSq := stationaryRadius_sq (Γ := Γ) hA hv
    have hs := stationaryRadius_pos hΓ hA hv
    have hcoeff : 0 < Real.pi * v ^ 2 := by positivity
    have hSquare : a ^ 2 = stationaryRadius Γ A v ^ 2 :=
      mul_left_cancel₀ hcoeff.ne' (haSq.trans hsSq.symm)
    nlinarith
  · rintro rfl
    exact radiusSlope_eq_zero_at_stationaryRadius hΓ hA hv

theorem stationaryRadius_global_minimum {ρ Γ L A B v : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) :
    let a := stationaryRadius Γ A v
    0 < a ∧ IsMinOn (radiusEnergy ρ Γ L A B v) (Ioi 0) a ∧
      ∀ b : ℝ, 0 < b → IsMinOn (radiusEnergy ρ Γ L A B v) (Ioi 0) b → b = a := by
  dsimp only
  have ha := stationaryRadius_pos hΓ hA hv
  have hConv := radiusEnergy_strictConvexOn (Γ := Γ) (B := B) hρ hL hA.le hv
  have hd := (hasDerivAt_radiusEnergy ρ Γ L A B v ha)
  rw [radiusSlope_eq_zero_at_stationaryRadius hΓ hA hv] at hd
  have ha' : stationaryRadius Γ A v ∈ interior (Ioi (0 : ℝ)) := by
    rw [interior_Ioi]
    exact ha
  have hMin := hConv.convexOn.isMinOn_of_rightDeriv_eq_zero ha'
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
  exact ⟨ha, hMin, fun b hb hm => hConv.eq_of_isMinOn hm hMin hb ha⟩

theorem stationaryRadius_curvature {ρ Γ L A B v : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) :
    let a := stationaryRadius Γ A v
    deriv (deriv (radiusEnergy ρ Γ L A B v)) a = 2 * Real.pi * ρ * v ^ 2 * L ∧
      0 < 2 * Real.pi * ρ * v ^ 2 * L := by
  dsimp only
  let a := stationaryRadius Γ A v
  have ha : 0 < a := stationaryRadius_pos hΓ hA hv
  have hEq : deriv (radiusEnergy ρ Γ L A B v) =ᶠ[nhds a] radiusSlope ρ Γ L A v := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact (hasDerivAt_radiusEnergy ρ Γ L A B v hx).deriv
  have hTerm : Γ ^ 2 * A / a ^ 2 = Real.pi * v ^ 2 :=
    (div_eq_iff (pow_ne_zero _ ha.ne')).2 (stationaryRadius_sq hA hv).symm
  change deriv (deriv (radiusEnergy ρ Γ L A B v)) a = _ ∧ _
  refine ⟨?_, by positivity⟩
  rw [hEq.deriv_eq, (hasDerivAt_radiusSlope ρ Γ L A v ha).deriv, hTerm]
  ring

end
end SST.FiniteCore
