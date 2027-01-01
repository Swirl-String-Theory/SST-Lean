import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The four-port binor relation

This is the two-dimensional component model with signed symmetry. The separate
three-dimensional vector of abstract pairing coefficients uses the closing Gram
matrix. The relation lives in a radical of that form, not in the free space.
-/

open scoped BigOperators

namespace SST.Penrose

def binorCup (i j : Fin 2) : ℚ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

def binorCap (i j : Fin 2) : ℚ := -binorCup i j

def binorIdentity (i j k l : Fin 2) : ℚ := if i = k ∧ j = l then 1 else 0

def binorCross (i j k l : Fin 2) : ℚ := -binorIdentity j i k l

def binorCupCap (i j k l : Fin 2) : ℚ := binorCup i j * binorCap k l

theorem binor_snake_left (i k : Fin 2) :
    (∑ j, binorCup i j * binorCap j k) = (if i = k then 1 else 0) := by
  fin_cases i <;> fin_cases k <;> norm_num [Fin.sum_univ_succ, binorCup, binorCap]

theorem binor_snake_right (i k : Fin 2) :
    (∑ j, binorCap i j * binorCup j k) = (if i = k then 1 else 0) := by
  fin_cases i <;> fin_cases k <;> norm_num [Fin.sum_univ_succ, binorCup, binorCap]

theorem binor_loop : (∑ i, ∑ j, binorCup i j * binorCap i j) = -2 := by
  norm_num [Fin.sum_univ_succ, binorCup, binorCap]

theorem binor_four_port_relation (i j k l : Fin 2) :
    binorIdentity i j k l + binorCross i j k l + binorCupCap i j k l = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [binorIdentity, binorCross, binorCupCap, binorCup, binorCap]

theorem binor_cross_square (i j k l : Fin 2) :
    (∑ a, ∑ b, binorCross i j a b * binorCross a b k l) = binorIdentity i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_succ, binorCross, binorIdentity]

theorem binor_cup_cap_square (i j k l : Fin 2) :
    (∑ a, ∑ b, binorCupCap i j a b * binorCupCap a b k l) = -2 * binorCupCap i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_succ, binorCupCap, binorCup, binorCap]

theorem binor_cross_cup (i j : Fin 2) :
    (∑ a, ∑ b, binorCross i j a b * binorCup a b) = binorCup i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, binorCross, binorIdentity, binorCup]

theorem binor_cap_cross (i j : Fin 2) :
    (∑ a, ∑ b, binorCap a b * binorCross a b i j) = binorCap i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, binorCross, binorIdentity, binorCup, binorCap]

/-- Gluing identical four-port pairings gives two circles, distinct ones give one. -/
def fourPortGram (ν : ℚ) (i j : Fin 3) : ℚ := if i = j then ν ^ 2 else ν

def fourPortClose (ν : ℚ) (v : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  ∑ j, fourPortGram ν i j * v j

theorem fourPortClose_eq (ν : ℚ) (v : Fin 3 → ℚ) (i : Fin 3) :
    fourPortClose ν v i = (ν ^ 2 - ν) * v i + ν * ∑ j, v j := by
  have h (j : Fin 3) : fourPortGram ν i j * v j =
      (if j = i then (ν ^ 2 - ν) * v i else 0) + ν * v j := by
    by_cases hj : j = i
    · subst j
      simp [fourPortGram, sub_mul]
    · simp [fourPortGram, hj, Ne.symm hj]
  simp [fourPortClose, h, Finset.sum_add_distrib, Finset.mul_sum]

theorem fourPort_radical_minusTwo (v : Fin 3 → ℚ) :
    (∀ i, fourPortClose (-2) v i = 0) ↔ ∃ k : ℚ, ∀ i, v i = k := by
  constructor
  · intro h
    have h₀ := h 0
    refine ⟨v 0, ?_⟩
    intro i
    have hi := h i
    norm_num [fourPortClose_eq] at hi h₀
    linarith
  · rintro ⟨k, hk⟩ i
    simp [fourPortClose_eq, hk, Finset.sum_const, nsmul_eq_mul]
    ring

theorem fourPort_radical_three (v : Fin 3 → ℚ) :
    (∀ i, fourPortClose 3 v i = 0) ↔ ∀ i, v i = 0 := by
  constructor
  · intro h i
    have hrow (j : Fin 3) : 6 * v j + 3 * (∑ k, v k) = 0 := by
      simpa only [fourPortClose_eq, show (3 : ℚ) ^ 2 - 3 = 6 by norm_num] using h j
    have htotal : (∑ j : Fin 3, (6 * v j + 3 * (∑ k, v k))) = 0 := by simp [hrow]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at htotal
    linarith [hrow i]
  · intro h i
    simp [fourPortClose, h]

theorem fourPort_relation_not_free_zero : (fun _ : Fin 3 => (1 : ℚ)) ≠ fun _ => 0 := by
  intro h
  exact one_ne_zero (congrFun h 0)

theorem ordinary_identity_trace_nonneg (n : ℕ) : 0 ≤ (∑ _ : Fin n, (1 : ℚ)) := by
  exact Finset.sum_nonneg fun _ _ => zero_le_one

end SST.Penrose
