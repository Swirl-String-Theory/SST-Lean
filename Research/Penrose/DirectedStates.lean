import Research.Penrose.PermutationTrace
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NormNum

/-! # Directed circuit parity for cubic rotation states -/

open Equiv
open scoped BigOperators

namespace SST.Penrose

theorem cycleCount_le_width (n : ℕ) (σ : Perm (Fin n)) : cycleCount n σ ≤ n := by
  induction n with
  | zero => simp [cycleCount]
  | succ n ih =>
    obtain ⟨⟨p, q⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
    rw [cycleCount_insert]
    have h := ih q
    split <;> omega

theorem permSign_cycleCount (n : ℕ) (σ : Perm (Fin n)) :
    permSign σ = (-1 : ℚ) ^ (n - cycleCount n σ) := by
  induction n with
  | zero =>
    have hs : σ = 1 := Subsingleton.elim _ _
    simp [hs, permSign]
  | succ n ih =>
    obtain ⟨⟨p, q⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
    rw [permSign_insert, cycleCount_insert, ih]
    have h := cycleCount_le_width n q
    by_cases hp : p = 0
    · simp [hp, show n+1-(cycleCount n q+1) = n-cycleCount n q by omega]
    · simp [hp, show n+1-cycleCount n q = (n-cycleCount n q)+1 by omega, pow_succ, mul_comm]

theorem directedCycle_parity_invariant {n : ℕ} (σ τ : Perm (Fin n))
    (h : permSign σ = permSign τ) : cycleCount n σ % 2 = cycleCount n τ % 2 := by
  rw [permSign_cycleCount, permSign_cycleCount, neg_one_pow_eq_pow_mod_two (n-cycleCount n σ),
    neg_one_pow_eq_pow_mod_two (n-cycleCount n τ)] at h
  have hs := cycleCount_le_width n σ
  have ht := cycleCount_le_width n τ
  rcases Nat.mod_two_eq_zero_or_one (n-cycleCount n σ) with hσ | hσ <;>
    rcases Nat.mod_two_eq_zero_or_one (n-cycleCount n τ) with hτ | hτ <;>
    norm_num [hσ,hτ] at h <;> omega

/-- Reversing a rotation at one cubic vertex changes the successor permutation
by an even three-cycle, represented here as two nontrivial transpositions. -/
theorem directedCycle_parity_after_two_swaps {n : ℕ} (σ : Perm (Fin n))
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    cycleCount n ((swap a b * swap c d) * σ) % 2 = cycleCount n σ % 2 := by
  apply directedCycle_parity_invariant
  simp [permSign, Perm.sign_swap hab, Perm.sign_swap hcd]

theorem planar_face_count_parity (v e f components : ℕ) (hdegree : 3*v = 2*e)
    (hsphere : v+f = e+2*components) : f % 2 = (v/2) % 2 := by
  omega

theorem directed_summand_eq (scale circles : ℕ) (h : circles % 2 = scale % 2) :
    (-1 : ℚ)^scale * (-2 : ℚ)^circles = (2 : ℚ)^circles := by
  have he : (-1 : ℚ)^scale = (-1 : ℚ)^circles := by
    rw [neg_one_pow_eq_pow_mod_two scale, neg_one_pow_eq_pow_mod_two circles, h]
  rw [he, show (-2 : ℚ) = (-1)*2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow]
  norm_num

theorem directedState_sum_equiv_signed {ι : Type*} [Fintype ι] (coefficient : ι → ℚ)
    (circles : ι → ℕ) (scale : ℕ) (h : ∀ i, circles i % 2 = scale % 2) :
    (-1 : ℚ)^scale * (∑ i, coefficient i * (-2 : ℚ)^(circles i)) =
      ∑ i, coefficient i * (2 : ℚ)^(circles i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, directed_summand_eq scale _ (h i)]

end SST.Penrose
