import Research.Penrose.NetworkNorm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Normalization of raw bars under doubling and coupling

Each effective edge has a single normalized projector. For a raw composition the
other bars contribute factorials, recorded as `compositionFactor` in the
contract. It also covers a circular component with no surviving boundary ports.
-/

namespace SST.Penrose

def edgeFactorialProduct (labels : List ℕ) : ℕ := (labels.map Nat.factorial).prod

theorem edgeFactorialProduct_pos (labels : List ℕ) : 0 < edgeFactorialProduct labels := by
  induction labels with
  | nil => decide
  | cons n rest ih => exact Nat.mul_pos (Nat.factorial_pos n) ih

theorem coupling_edgeFactor_identity (a b : ℕ) (as gs : List ℕ) :
    edgeFactorialProduct (a :: b :: (as ++ gs)) * a.factorial * b.factorial =
      edgeFactorialProduct (a :: b :: as) * edgeFactorialProduct (a :: b :: gs) := by
  simp only [edgeFactorialProduct, List.map_cons, List.map_append, List.prod_append, List.prod_cons]
  ring

theorem rawDoubleNorm_eq_factor_sq {ι : Type*} [Fintype ι] (t : ι → LoopTerm)
    (effectiveFactor compositionFactor originalFactor : ℕ) (he : effectiveFactor ≠ 0)
    (hbars : compositionFactor * effectiveFactor = originalFactor ^ 2) :
    |(compositionFactor : ℚ) * rawValue (-2) t| =
      (originalFactor : ℚ) ^ 2 * doubledNorm t effectiveFactor := by
  have hbarsQ : (compositionFactor : ℚ) * (effectiveFactor : ℚ) = (originalFactor : ℚ) ^ 2 := by
    exact_mod_cast hbars
  have heQ : (effectiveFactor : ℚ) ≠ 0 := by exact_mod_cast he
  rw [doubledNorm, closedValue, ← hbarsQ]
  have hnon : 0 ≤ (compositionFactor : ℚ) * (effectiveFactor : ℚ) :=
    mul_nonneg (by exact_mod_cast Nat.zero_le compositionFactor)
      (by exact_mod_cast Nat.zero_le effectiveFactor)
  conv_rhs => rw [← abs_of_nonneg hnon, ← abs_mul]
  congr 1
  field_simp

def probabilityFromNorms (alpha beta gamma output : ℚ) : Option ℚ :=
  if 0 < alpha ∧ 0 < gamma then some (beta * output / (alpha * gamma)) else none

def rawProbabilityFromNorms (alpha beta gamma output edgeCorrection : ℚ) : Option ℚ :=
  probabilityFromNorms alpha (beta * edgeCorrection ^ 2) gamma output

theorem rawProbability_eq_P01_normalizedProbability
    (alpha beta gamma output Fα Fβ Fγ correction : ℚ)
    (hα : 0 < Fα) (hγ : 0 < Fγ) (hbars : Fβ * correction = Fα * Fγ) :
    rawProbabilityFromNorms (Fα ^ 2 * alpha) (Fβ ^ 2 * beta) (Fγ ^ 2 * gamma) output correction =
      probabilityFromNorms alpha beta gamma output := by
  unfold rawProbabilityFromNorms probabilityFromNorms
  have ha : 0 < Fα ^ 2 * alpha ↔ 0 < alpha := mul_pos_iff_of_pos_left (pow_pos hα 2)
  have hg : 0 < Fγ ^ 2 * gamma ↔ 0 < gamma := mul_pos_iff_of_pos_left (pow_pos hγ 2)
  simp only [ha, hg]
  split
  · rename_i h
    congr 1
    have hfactor : Fβ ^ 2 * beta * correction ^ 2 = (Fα * Fγ) ^ 2 * beta := by
      rw [← hbars]
      ring
    rw [hfactor]
    field_simp [ne_of_gt h.1, ne_of_gt h.2, ne_of_gt hα, ne_of_gt hγ]
  · rfl

end SST.Penrose
