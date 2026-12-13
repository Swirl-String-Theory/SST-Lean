import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import SST.FiniteCore.RouteB.UnitCircleFilament

/-!
# Formal integrity — unit-circle E_norm benchmark (amendment F)

Corrected asymptotic benchmark:

`E_norm(a) = [log(4/a) - 2 + 3·a²/16 + O(a⁴)] / (4π)`

The continuum log coefficient `1/(4π)` matches T023
(`normalizedEnergy_log_coefficient`). The `O(a⁴)` remainder is recorded as an
explicit unresolved witness obligation unless a concrete BSFilament expansion is
supplied.
-/

namespace SST.FiniteCore.RouteB

open Real SST.FiniteCore

/-- Truncated unit-circle normalized energy through order `a²`. -/
noncomputable def unitCircleENorm_through_a2 (a : ℝ) : ℝ :=
  (Real.log (4 / a) - 2 + 3 * a ^ 2 / 16) / (4 * Real.pi)

/-- Leading log-only truncation. -/
noncomputable def unitCircleENorm_leading (a : ℝ) : ℝ :=
  (Real.log (4 / a) - 2) / (4 * Real.pi)

theorem unitCircleENorm_log_coefficient (a : ℝ) :
    unitCircleENorm_through_a2 a =
      (1 / (4 * Real.pi)) * Real.log (4 / a) +
        (1 / (4 * Real.pi)) * (-2 + 3 * a ^ 2 / 16) := by
  unfold unitCircleENorm_through_a2
  ring

/-- Continuum log coefficient used by the unit-circle asymptotic truncation.
(Alias kept for smoke references; substantive T023 match is
`unitCircle_normalizedEnergy_log_coefficient` in `UnitCircleFilament`.) -/
noncomputable def unitCircle_logCoefficient : ℝ := (1 : ℝ) / (4 * Real.pi)

theorem unitCircle_logCoefficient_eq :
    unitCircle_logCoefficient = (1 : ℝ) / (4 * Real.pi) :=
  rfl

/-- For `a > 0`, the leading log term is well-defined. -/
theorem unitCircleENorm_leading_of_pos {a : ℝ} (ha : 0 < a) :
    unitCircleENorm_leading a =
      (Real.log 4 - Real.log a - 2) / (4 * Real.pi) := by
  unfold unitCircleENorm_leading
  rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) ha.ne']

/-- Difference between a² truncation and leading term. -/
theorem unitCircleENorm_a2_correction (a : ℝ) :
    unitCircleENorm_through_a2 a - unitCircleENorm_leading a =
      (3 * a ^ 2 / 16) / (4 * Real.pi) := by
  unfold unitCircleENorm_through_a2 unitCircleENorm_leading
  ring

/-- Explicit quartic remainder for the genuine hard-cutoff unit-circle
integral, throughout its open admissible interval. -/
theorem unitCircle_normalizedEnergy_quartic_error {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    |unitCircleFilament.normalizedEnergy a - unitCircleENorm_through_a2 a| ≤
      (3 * a ^ 4 / 64) / (4 * Real.pi) := by
  let r := Real.sqrt (4 - a ^ 2)
  let u := 1 - r / 2
  let v := 1 - u / 2
  have hr : 0 ≤ 4 - a ^ 2 := by
    have h := mul_pos (sub_pos.mpr ha2) (show 0 < 2 + a by linarith)
    nlinarith
  have hr2 : r ^ 2 = 4 - a ^ 2 := Real.sq_sqrt hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrle : r ≤ 2 := le_of_sq_le_sq (by nlinarith) (by norm_num)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hrel : a ^ 2 / 4 = 2 * u - u ^ 2 := by dsimp [u]; nlinarith
  have hu_le : u ≤ a ^ 2 / 4 := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  have hlogUpper := Real.log_le_sub_one_of_pos hv
  have hlogLower := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at hlogLower
  have hInv : v⁻¹ - 1 - u / 2 = u ^ 2 / (4 * v) := by
    field_simp [hv.ne']
    dsimp [v]
    ring
  have hDiv : u ^ 2 / (4 * v) ≤ u ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by dsimp [v]; linarith)
  have hnonneg : 0 ≤ Real.log v + u / 2 + 3 * u ^ 2 / 4 := by
    linarith [sq_nonneg u]
  have hUpper : Real.log v + u / 2 + 3 * u ^ 2 / 4 ≤ 3 * a ^ 4 / 64 := by
    have hsq := pow_le_pow_left₀ hu0 hu_le 2
    dsimp only [v] at hlogUpper
    nlinarith
  have harg : (2 + r) / a = (4 / a) * v := by
    dsimp [v, u]
    ring
  rw [unitCircle_normalizedEnergy_eq_exact ha ha2]
  unfold unitCircleENorm_exact unitCircleENorm_through_a2
  change |(Real.log ((2 + r) / a) - r) / (4 * Real.pi) -
    (Real.log (4 / a) - 2 + 3 * a ^ 2 / 16) / (4 * Real.pi)| ≤ _
  rw [harg, Real.log_mul (by positivity) hv.ne', ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hre : r = 2 - 2 * u := by dsimp [u]; ring
  have he : (Real.log (4 / a) + Real.log v - r) -
      (Real.log (4 / a) - 2 + 3 * a ^ 2 / 16) =
        Real.log v + u / 2 + 3 * u ^ 2 / 4 := by rw [hre]; linarith
  rw [he, abs_of_nonneg hnonneg]
  exact div_le_div_of_nonneg_right hUpper (by positivity)

end SST.FiniteCore.RouteB
