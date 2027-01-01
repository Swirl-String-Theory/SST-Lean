import Research.Penrose.Binor
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Local Temperley–Lieb relations

The generic interface records the wiring laws for adjacent generators. The
two-dimensional binor model below is a separate representation at loop value
`-2`. No injectivity of that representation is required.
-/

open scoped BigOperators Matrix

namespace SST.Penrose

/-- The two neighboring cup-cap generators in a coefficient algebra. -/
structure TLAdjacent (R B : Type*) [CommRing R] [Ring B] [Algebra R B] (δ : R) where
  u : B
  v : B
  sq_u : u * u = δ • u
  sq_v : v * v = δ • v
  sandwich_u : u * v * u = u
  sandwich_v : v * u * v = v

abbrev BinorTriple := Fin 2 × Fin 2 × Fin 2

private def delta2 (i j : Fin 2) : ℚ := if i = j then 1 else 0

def binorU₁ : Matrix BinorTriple BinorTriple ℚ :=
  fun i j => binorCupCap i.1 i.2.1 j.1 j.2.1 * delta2 i.2.2 j.2.2

def binorU₂ : Matrix BinorTriple BinorTriple ℚ :=
  fun i j => delta2 i.1 j.1 * binorCupCap i.2.1 i.2.2 j.2.1 j.2.2

private theorem binorU₁_square : binorU₁ * binorU₁ = (-2 : ℚ) • binorU₁ := by
  ext ⟨i, j, k⟩ ⟨l, m, n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, binorU₁,
      delta2, binorCupCap, binorCup, binorCap]

private theorem binorU₂_square : binorU₂ * binorU₂ = (-2 : ℚ) • binorU₂ := by
  ext ⟨i, j, k⟩ ⟨l, m, n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, binorU₂,
      delta2, binorCupCap, binorCup, binorCap]

private theorem binorU₁_sandwich : binorU₁ * binorU₂ * binorU₁ = binorU₁ := by
  ext ⟨i, j, k⟩ ⟨l, m, n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, binorU₁, binorU₂,
      delta2, binorCupCap, binorCup, binorCap]

private theorem binorU₂_sandwich : binorU₂ * binorU₁ * binorU₂ = binorU₂ := by
  ext ⟨i, j, k⟩ ⟨l, m, n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, binorU₁, binorU₂,
      delta2, binorCupCap, binorCup, binorCap]

def binorAdjacent : TLAdjacent ℚ (Matrix BinorTriple BinorTriple ℚ) (-2) :=
  ⟨binorU₁, binorU₂, binorU₁_square, binorU₂_square, binorU₁_sandwich, binorU₂_sandwich⟩

end SST.Penrose
