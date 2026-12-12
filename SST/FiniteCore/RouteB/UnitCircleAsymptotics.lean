import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import SST.FiniteCore.BiotSavartAsymptotics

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

/-- Remaining obligation after constructing `unitCircleFilament`: prove the
`O(a⁴)` remainder bound matching `unitCircleENorm_through_a2`, and discharge the
exact integral identity recorded in `UnitCircleFilament`. -/
def unitCircleBSFilamentWitnessObligation : String :=
  "PARTIAL_UNIT_CIRCLE_BSFILAMENT_WITNESS_O_A4_AND_EXACT_INTEGRAL"

theorem unitCircle_witness_obligation_recorded :
    unitCircleBSFilamentWitnessObligation =
      "PARTIAL_UNIT_CIRCLE_BSFILAMENT_WITNESS_O_A4_AND_EXACT_INTEGRAL" :=
  rfl

end SST.FiniteCore.RouteB
