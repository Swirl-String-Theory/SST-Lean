import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Signed loop sums and doubled norms

The indexing type represents the legal strand connections of a network. The
reference graph enumerator supplies the local crossing signs and the loop counts.
The scalar identities here apply to any finite such index, including an empty one.
-/

open scoped BigOperators

namespace SST.Penrose

/-- A term in the unnormalized sum for a closed network. -/
structure LoopTerm where
  coefficient : ℚ
  loops : ℕ

def LoopTerm.eval (ν : ℚ) (t : LoopTerm) : ℚ := t.coefficient * ν ^ t.loops

def LoopTerm.disjoint (t u : LoopTerm) : LoopTerm :=
  ⟨t.coefficient * u.coefficient, t.loops + u.loops⟩

@[simp] theorem LoopTerm.eval_disjoint (ν : ℚ) (t u : LoopTerm) :
    (t.disjoint u).eval ν = t.eval ν * u.eval ν := by
  simp only [LoopTerm.eval, LoopTerm.disjoint, pow_add]
  ring

def rawValue {ι : Type*} [Fintype ι] (ν : ℚ) (term : ι → LoopTerm) : ℚ :=
  ∑ i, (term i).eval ν

/-- Divide the closed sum by the factorial product of the edge labels. -/
def closedValue {ι : Type*} [Fintype ι] (ν : ℚ) (term : ι → LoopTerm)
    (edgeFactor : ℕ) : ℚ := rawValue ν term / (edgeFactor : ℚ)

theorem rawValue_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ν : ℚ) (e : ι ≃ κ) (term : κ → LoopTerm) :
    rawValue ν (fun i => term (e i)) = rawValue ν term := by
  exact Fintype.sum_equiv e _ _ (by intro i; rfl)

theorem rawValue_disjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ν : ℚ) (t : ι → LoopTerm) (u : κ → LoopTerm) :
    rawValue ν (fun p : ι × κ => (t p.1).disjoint (u p.2)) =
      rawValue ν t * rawValue ν u := by
  rw [rawValue, Fintype.sum_prod_type, rawValue, rawValue, Finset.sum_mul]
  simp only [LoopTerm.eval_disjoint, Finset.mul_sum]

theorem closedValue_mul_disjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ν : ℚ) (t : ι → LoopTerm) (u : κ → LoopTerm) (F G : ℕ) :
    closedValue ν (fun p : ι × κ => (t p.1).disjoint (u p.2)) (F * G) =
      closedValue ν t F * closedValue ν u G := by
  simp only [closedValue, rawValue_disjoint, Nat.cast_mul, div_mul_div_comm]

theorem closedValue_empty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (ν : ℚ) (t : ι → LoopTerm) (F : ℕ) : closedValue ν t F = 0 := by
  simp [closedValue, rawValue]

/-- Magnitude of the normalized value of a doubled, closed network. -/
def doubledNorm {ι : Type*} [Fintype ι] (t : ι → LoopTerm) (F : ℕ) : ℚ :=
  |closedValue (-2) t F|

theorem doubledNorm_nonneg {ι : Type*} [Fintype ι] (t : ι → LoopTerm) (F : ℕ) :
    0 ≤ doubledNorm t F := abs_nonneg _

theorem doubledNorm_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (t : κ → LoopTerm) (F : ℕ) :
    doubledNorm (fun i => t (e i)) F = doubledNorm t F := by
  simp only [doubledNorm, closedValue, rawValue_relabel]

theorem doubledNorm_mul_disjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : ι → LoopTerm) (u : κ → LoopTerm) (F G : ℕ) :
    doubledNorm (fun p : ι × κ => (t p.1).disjoint (u p.2)) (F * G) =
      doubledNorm t F * doubledNorm u G := by
  simp only [doubledNorm, closedValue_mul_disjoint, abs_mul]

end SST.Penrose
