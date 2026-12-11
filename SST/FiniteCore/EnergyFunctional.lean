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

/-- T020 in one statement. The positive stationary point is also the unique
global minimizer of the contact-free T019 energy. -/
theorem stationaryRadius_existsUnique {ρ Γ L A B v : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) :
    ∃! a : ℝ, 0 < a ∧ deriv (radiusEnergy ρ Γ L A B v) a = 0 ∧
      IsMinOn (radiusEnergy ρ Γ L A B v) (Ioi 0) a := by
  have ⟨ha, hMin, _⟩ := stationaryRadius_global_minimum (B := B) hρ hL hΓ hA hv
  exact ⟨stationaryRadius Γ A v,
    ⟨ha, (stationaryRadius_unique hρ hL hΓ hA hv ha).2 rfl, hMin⟩,
    fun _ hb => (stationaryRadius_unique hρ hL hΓ hA hv hb.1).1 hb.2.1⟩

/-- Splitting off the quadratic energy gap leaves the nonnegative
logarithmic remainder `x - 1 - log x` at `x = a/a_*`. -/
theorem stationaryRadius_energy_gap {ρ Γ L A B v a : ℝ}
    (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) (ha : 0 < a) :
    let s := stationaryRadius Γ A v
    radiusEnergy ρ Γ L A B v a - radiusEnergy ρ Γ L A B v s =
      Real.pi / 2 * ρ * v ^ 2 * L * (a - s) ^ 2 +
        ρ * Γ ^ 2 * L * A * (a / s - 1 - Real.log (a / s)) := by
  dsimp only
  let s := stationaryRadius Γ A v
  have hs : 0 < s := stationaryRadius_pos hΓ hA hv
  have hSq : Real.pi * v ^ 2 * s ^ 2 = Γ ^ 2 * A := stationaryRadius_sq hA hv
  have hBalance : Γ ^ 2 * A / s = Real.pi * v ^ 2 * s :=
    (div_eq_iff hs.ne').2 (by linear_combination -hSq)
  have hCross : Γ ^ 2 * A * (a / s - 1) = Real.pi * v ^ 2 * s * (a - s) := by
    calc
      _ = a * (Γ ^ 2 * A / s) - Γ ^ 2 * A := by ring
      _ = _ := by rw [hBalance, ← hSq]; ring
  change radiusEnergy ρ Γ L A B v a - radiusEnergy ρ Γ L A B v s = _
  rw [radiusEnergy, radiusEnergy, Real.log_div ha.ne' hs.ne']
  linear_combination -(ρ * L) * hCross

theorem stationaryRadius_quadratic_gap {ρ Γ L A B v a : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) (ha : 0 < a) :
    let s := stationaryRadius Γ A v
    Real.pi / 2 * ρ * v ^ 2 * L * (a - s) ^ 2 ≤
      radiusEnergy ρ Γ L A B v a - radiusEnergy ρ Γ L A B v s := by
  dsimp only
  rw [stationaryRadius_energy_gap hΓ hA hv ha]
  have hLog := Real.log_le_sub_one_of_pos (div_pos ha (stationaryRadius_pos hΓ hA hv))
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hLog))

/-- The energy decreases up to the unconstrained stationary radius. -/
theorem radiusEnergy_strictAntiOn_to_stationaryRadius {ρ Γ L A B v : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) :
    StrictAntiOn (radiusEnergy ρ Γ L A B v) (Ioc 0 (stationaryRadius Γ A v)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun a ha => (hasDerivAt_radiusEnergy ρ Γ L A B v ha.1).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioc] at ha
    rw [(hasDerivAt_radiusEnergy ρ Γ L A B v ha.1).deriv, radiusSlope]
    apply mul_neg_of_pos_of_neg (mul_pos hρ hL)
    apply sub_neg.mpr
    apply (lt_div_iff₀ ha.1).2
    have hs := stationaryRadius_pos hΓ hA hv
    have hSq : a ^ 2 < stationaryRadius Γ A v ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr ha.2) (add_pos hs ha.1)]
    rw [← stationaryRadius_sq hA hv]
    simpa only [pow_two, mul_assoc] using
      mul_lt_mul_of_pos_left hSq (show 0 < Real.pi * v ^ 2 by positivity)

/-- On a closed upper cutoff the minimizer is the stationary radius clipped
to the allowed range. -/
theorem radiusEnergy_existsUnique_min_Ioc {ρ Γ L A B v R : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) (hR : 0 < R) :
    let m := min (stationaryRadius Γ A v) R
    m ∈ Ioc 0 R ∧ IsMinOn (radiusEnergy ρ Γ L A B v) (Ioc 0 R) m ∧
      ∀ a ∈ Ioc 0 R, IsMinOn (radiusEnergy ρ Γ L A B v) (Ioc 0 R) a → a = m := by
  dsimp only
  let s := stationaryRadius Γ A v
  have ⟨hs, hMin, _⟩ := stationaryRadius_global_minimum (B := B) hρ hL hΓ hA hv
  have hConv := radiusEnergy_strictConvexOn (Γ := Γ) (B := B) hρ hL hA.le hv
  change min s R ∈ Ioc 0 R ∧ IsMinOn _ (Ioc 0 R) (min s R) ∧ _
  have hm : min s R ∈ Ioc 0 R := ⟨lt_min hs hR, min_le_right _ _⟩
  have hRestricted : IsMinOn (radiusEnergy ρ Γ L A B v) (Ioc 0 R) (min s R) := by
    by_cases h : s ≤ R
    · rw [min_eq_left h]
      exact hMin.on_subset fun _ ha => ha.1
    · rw [min_eq_right (le_of_not_ge h)]
      have hRs := (lt_of_not_ge h).le
      have hAnti := radiusEnergy_strictAntiOn_to_stationaryRadius (Γ := Γ) (B := B) hρ hL hΓ hA hv
      exact fun _ ha => hAnti.antitoneOn ⟨ha.1, ha.2.trans hRs⟩ ⟨hR, hRs⟩ ha.2
  have hConvRestricted := hConv.subset (s := Ioc 0 R) (fun _ ha => ha.1) (convex_Ioc 0 R)
  exact ⟨hm, hRestricted, fun _ ha hMinA => hConvRestricted.eq_of_isMinOn hMinA hRestricted ha hm⟩

/-- On an open upper cutoff the global minimum is attained exactly when the
unconstrained stationary radius is inside the allowed interval. -/
theorem radiusEnergy_min_Ioo_iff {ρ Γ L A B v R : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v) :
    (∃ a ∈ Ioo 0 R, IsMinOn (radiusEnergy ρ Γ L A B v) (Ioo 0 R) a) ↔
      stationaryRadius Γ A v < R := by
  constructor
  · rintro ⟨a, ha, hMin⟩
    by_contra! hRs
    let b := (a + R) / 2
    have hb : b ∈ Ioo 0 R := ⟨by dsimp [b]; linarith [ha.1, ha.2], by dsimp [b]; linarith [ha.2]⟩
    have hAnti := radiusEnergy_strictAntiOn_to_stationaryRadius (Γ := Γ) (B := B) hρ hL hΓ hA hv
    have hLt := hAnti (show a ∈ Ioc 0 (stationaryRadius Γ A v) from ⟨ha.1, ha.2.le.trans hRs⟩)
      (show b ∈ Ioc 0 (stationaryRadius Γ A v) from ⟨hb.1, hb.2.le.trans hRs⟩)
      (show a < b by dsimp [b]; linarith [ha.2])
    exact (not_lt_of_ge (hMin hb)) hLt
  · intro h
    have ⟨hs, hMin, _⟩ := stationaryRadius_global_minimum (B := B) hρ hL hΓ hA hv
    exact ⟨stationaryRadius Γ A v, ⟨hs, h⟩, hMin.on_subset fun _ ha => ha.1⟩

/-- If the circulation was set by T002 at a reference radius, matching that
radius with the stationary solution is equivalent to fixing the log coefficient. -/
theorem stationaryRadius_eq_reference_iff {Γ A v r : ℝ}
    (hA : 0 < A) (hv : 0 < v) (hr : 0 < r) (hCirc : 2 * Real.pi * r * v = Γ) :
    stationaryRadius Γ A v = r ↔ A = 1 / (4 * Real.pi) := by
  have hΓ : Γ ≠ 0 := by rw [← hCirc]; positivity
  have hs := stationaryRadius_pos hΓ hA hv
  have hSq := stationaryRadius_sq (Γ := Γ) hA hv
  have hCoeff : 0 < Real.pi * v ^ 2 * r ^ 2 := by positivity
  constructor
  · intro h
    rw [h, ← hCirc] at hSq
    have hBalance : (Real.pi * v ^ 2 * r ^ 2) * (A * (4 * Real.pi)) =
        (Real.pi * v ^ 2 * r ^ 2) * 1 := by
      linear_combination -hSq
    exact (eq_div_iff (by positivity)).2 (mul_left_cancel₀ hCoeff.ne' hBalance)
  · intro h
    have hTarget : Real.pi * v ^ 2 * r ^ 2 = Γ ^ 2 * A := by
      rw [← hCirc, h]
      field_simp [Real.pi_ne_zero]
      ring
    have hScale : 0 < Real.pi * v ^ 2 := by positivity
    have hSquare := mul_left_cancel₀ hScale.ne' (hSq.trans hTarget.symm)
    nlinarith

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
