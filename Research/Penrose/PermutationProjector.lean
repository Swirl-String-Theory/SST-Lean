import Research.Penrose.PermutationTrace
import Research.Penrose.SpinLabels
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric and alternating permutation projectors

Translation in the finite permutation group computes the product of two
character sums. This keeps the raw bar product separate from the normalized one.
-/

open scoped BigOperators
open Equiv MonoidAlgebra

namespace SST.Penrose

noncomputable section

def rawProjector {G : Type*} [Group G] [Fintype G] (χ : G →* ℚ) : MonoidAlgebra ℚ G :=
  ∑ g, single g (χ g)

private theorem single_mul_rawProjector {G : Type*} [Group G] [Fintype G]
    (ψ : G →* ℚ) (g : G) (r : ℚ) :
    single g r * rawProjector ψ = (r * ψ g⁻¹) • rawProjector ψ := by
  simp only [rawProjector, Finset.mul_sum, Finset.smul_sum, single_mul_single,
    MonoidAlgebra.smul_single']
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  congr 1
  calc
    r * ψ h = r * ψ (g⁻¹ * (g * h)) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (r * ψ g⁻¹) * ψ (g * h) := by rw [map_mul, mul_assoc]

theorem rawProjector_mul {G : Type*} [Group G] [Fintype G] (χ ψ : G →* ℚ) :
    rawProjector χ * rawProjector ψ = (∑ g, χ g * ψ g⁻¹) • rawProjector ψ := by
  conv_lhs => rw [rawProjector]
  simp only [Finset.sum_mul, single_mul_rawProjector, Finset.sum_smul]

theorem rawProjector_square {G : Type*} [Group G] [Fintype G] (χ : G →* ℚ) :
    rawProjector χ * rawProjector χ = (Fintype.card G : ℚ) • rawProjector χ := by
  rw [rawProjector_mul]
  simp only [← map_mul, mul_inv_cancel, map_one, Finset.sum_const, Finset.card_univ, nsmul_one]

def symmetricCharacter (G : Type*) [Group G] : G →* ℚ := 1

def alternatingCharacter (n : ℕ) : Perm (Fin n) →* ℚ :=
  ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)).comp Perm.sign

def rawSym (n : ℕ) : MonoidAlgebra ℚ (Perm (Fin n)) := rawProjector (symmetricCharacter _)

def rawAlt (n : ℕ) : MonoidAlgebra ℚ (Perm (Fin n)) := rawProjector (alternatingCharacter n)

theorem rawAlt_square (n : ℕ) : rawAlt n * rawAlt n = (n.factorial : ℚ) • rawAlt n := by
  simp only [rawAlt, rawProjector_square, Fintype.card_perm, Fintype.card_fin]

theorem rawSym_square (n : ℕ) : rawSym n * rawSym n = (n.factorial : ℚ) • rawSym n := by
  simp only [rawSym, rawProjector_square, Fintype.card_perm, Fintype.card_fin]

def normAlt (n : ℕ) : MonoidAlgebra ℚ (Perm (Fin n)) := (n.factorial : ℚ)⁻¹ • rawAlt n

def normSym (n : ℕ) : MonoidAlgebra ℚ (Perm (Fin n)) := (n.factorial : ℚ)⁻¹ • rawSym n

private theorem normalized_square {A : Type*} [Ring A] [Algebra ℚ A] (x : A) (d : ℚ)
    (hd : d ≠ 0) (hx : x * x = d • x) : (d⁻¹ • x) * (d⁻¹ • x) = d⁻¹ • x := by
  rw [smul_mul_assoc, mul_smul_comm, hx, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ hd, mul_one]

theorem normAlt_idempotent (n : ℕ) : normAlt n * normAlt n = normAlt n :=
  normalized_square _ _ (by exact_mod_cast Nat.factorial_ne_zero n) (rawAlt_square n)

theorem normSym_idempotent (n : ℕ) : normSym n * normSym n = normSym n :=
  normalized_square _ _ (by exact_mod_cast Nat.factorial_ne_zero n) (rawSym_square n)

private theorem sum_character_eq_zero {G : Type*} [Group G] [Fintype G] (χ : G →* ℚ)
    (g : G) (hg : χ g = -1) : ∑ h, χ h = 0 := by
  have hsum : (∑ h, χ h) = ∑ h, χ (g * h) :=
    Fintype.sum_equiv (Equiv.mulLeft g).symm _ _ (by intro h; simp)
  simp only [map_mul, hg, ← Finset.mul_sum] at hsum
  linarith

private theorem alternatingCharacter_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ g, alternatingCharacter n g = 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have h01 : a ≠ b := by
    intro h
    have hv : 0 = 1 := congrArg Fin.val h
    omega
  have hsign : alternatingCharacter n (swap a b) = -1 := by
    simp [alternatingCharacter, Perm.sign_swap h01]
  exact sum_character_eq_zero (alternatingCharacter n) _ hsign

theorem rawSym_mul_rawAlt (n : ℕ) (hn : 2 ≤ n) : rawSym n * rawAlt n = 0 := by
  rw [rawSym, rawAlt, rawProjector_mul]
  have hv : (∑ g : Perm (Fin n), alternatingCharacter n g⁻¹) = 0 :=
    (Fintype.sum_equiv (Equiv.inv (Perm (Fin n))) _ _ (by intro g; rfl)).trans
      (alternatingCharacter_sum n hn)
  simp only [symmetricCharacter, MonoidHom.one_apply, one_mul, hv, zero_smul]

theorem rawAlt_mul_rawSym (n : ℕ) (hn : 2 ≤ n) : rawAlt n * rawSym n = 0 := by
  rw [rawAlt, rawSym, rawProjector_mul]
  simp only [symmetricCharacter, MonoidHom.one_apply, mul_one, alternatingCharacter_sum n hn,
    zero_smul]

theorem normSym_mul_normAlt (n : ℕ) (hn : 2 ≤ n) : normSym n * normAlt n = 0 := by
  simp [normSym, normAlt, rawSym_mul_rawAlt n hn]

theorem normAlt_mul_normSym (n : ℕ) (hn : 2 ≤ n) : normAlt n * normSym n = 0 := by
  simp [normSym, normAlt, rawAlt_mul_rawSym n hn]

/-- Linear extension of a closed permutation diagram's loop value. -/
def diagramTrace (ν : ℚ) {n : ℕ} (x : MonoidAlgebra ℚ (Perm (Fin n))) : ℚ :=
  ∑ σ, x.coeff σ * ν ^ cycleCount n σ

@[simp] theorem diagramTrace_add (ν : ℚ) {n : ℕ} (x y : MonoidAlgebra ℚ (Perm (Fin n))) :
    diagramTrace ν (x + y) = diagramTrace ν x + diagramTrace ν y := by
  simp [diagramTrace, add_mul, Finset.sum_add_distrib]

@[simp] theorem diagramTrace_smul (ν r : ℚ) {n : ℕ} (x : MonoidAlgebra ℚ (Perm (Fin n))) :
    diagramTrace ν (r • x) = r * diagramTrace ν x := by
  simp [diagramTrace, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem rawProjector_coeff {G : Type*} [Group G] [Fintype G] (χ : G →* ℚ) (g : G) :
    (rawProjector χ).coeff g = χ g := by
  classical
  simp [rawProjector, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

private theorem rawProjector_subsingleton {G : Type*} [Group G] [Fintype G] [Subsingleton G]
    (χ : G →* ℚ) : rawProjector χ = 1 := by
  ext g
  have hg : g = 1 := Subsingleton.elim _ _
  subst g
  simp [MonoidAlgebra.one_def]

theorem projectors_zero_width : normAlt 0 = 1 ∧ normSym 0 = 1 := by
  simp [normAlt, normSym, rawAlt, rawSym, rawProjector_subsingleton]

theorem projectors_one_width : normAlt 1 = 1 ∧ normSym 1 = 1 := by
  simp [normAlt, normSym, rawAlt, rawSym, rawProjector_subsingleton]

theorem diagramTrace_rawAlt (ν : ℚ) (n : ℕ) :
    diagramTrace ν (rawAlt n) = ∏ i ∈ Finset.range n, (ν - i) := by
  rw [← trace_alt_eq_falling_product]
  simp [diagramTrace, rawAlt, permutationTrace, alternatingCharacter, permSign]

theorem diagramTrace_rawSym (ν : ℚ) (n : ℕ) :
    diagramTrace ν (rawSym n) = ∏ i ∈ Finset.range n, (ν + i) := by
  rw [← trace_sym_eq_rising_product]
  simp [diagramTrace, rawSym, permutationTrace, symmetricCharacter]

theorem diagramTrace_normAlt_minusTwo (n : ℕ) :
    diagramTrace (-2) (normAlt n) = (-1 : ℚ) ^ n * (n + 1) := by
  rw [normAlt, diagramTrace_smul, diagramTrace_rawAlt, ← trace_alt_eq_falling_product,
    mul_comm, ← div_eq_mul_inv]
  exact minusTwo_alt_trace n

theorem norm_unit_eq_dim (n : ℕ) : |diagramTrace (-2) (normAlt n)| = (spinDim n : ℚ) := by
  rw [diagramTrace_normAlt_minusTwo, abs_mul, abs_pow]
  have h : 0 ≤ (n : ℚ) + 1 := add_nonneg (by exact_mod_cast Nat.zero_le n) zero_le_one
  norm_num [spinDim, abs_of_nonneg h]

theorem diagramTrace_normSym_minusTwo_vanish (n : ℕ) (hn : 3 ≤ n) :
    diagramTrace (-2) (normSym n) = 0 := by
  rw [normSym, diagramTrace_smul, diagramTrace_rawSym]
  have hz : (∏ i ∈ Finset.range n, ((-2 : ℚ) + i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 2 < n)) (by norm_num)
  rw [hz, mul_zero]

end

end SST.Penrose
