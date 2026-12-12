import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block

/-!
# T048 — Schur complement spectral equivalence (finite matrix model)

For block matrices with an invertible leading block, the Schur identity and
inverse-compression hold. Exact permutation covariance of determinants under
reindexing is available. Route-B `N_RT` / `q₋₂` are **not** inferred.
-/

namespace SST.FiniteCore.TwistClosure

open Matrix

variable {l m n : Type*}
variable [Fintype l] [Fintype m] [Fintype n]
variable [DecidableEq l] [DecidableEq m] [DecidableEq n]

/-- Schur complement of the leading block. -/
noncomputable def schurComplement (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) [Invertible A] : Matrix n n ℝ :=
  D - C * ⅟A * B

/-- LDU / Schur block factorization (Mathlib). -/
theorem schur_fromBlocks_identity (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (D : Matrix l n ℝ) [Invertible A] :
    fromBlocks A B C D =
      fromBlocks (1 : Matrix m m ℝ) 0 (C * ⅟A) 1 *
        fromBlocks A 0 0 (D - C * ⅟A * B) *
        fromBlocks (1 : Matrix m m ℝ) (⅟A * B) 0 1 :=
  fromBlocks_eq_of_invertible₁₁ A B C D

/-- Inverse-compression: the lower-right block of the inverse equals the inverse
of the Schur complement, when both the leading block and Schur complement are invertible. -/
theorem schur_inverse_compression (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    [Invertible A] [Invertible (D - C * ⅟A * B)]
    [Invertible (fromBlocks A B C D)] :
    (⅟(fromBlocks A B C D)).toBlocks₂₂ = ⅟(D - C * ⅟A * B) := by
  rw [invOf_fromBlocks₁₁_eq]
  simp [toBlocks_fromBlocks₂₂]

/-- Invertibility of the block matrix is equivalent to invertibility of the Schur
complement when the leading block is invertible. -/
theorem schur_isUnit_iff (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) [Invertible A] :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (D - C * ⅟A * B) :=
  isUnit_fromBlocks_iff_of_invertible₁₁

/-- Elementary 2×2 Schur complement identity. -/
theorem schurComplement_2x2 (a b c d : ℝ) (ha : a ≠ 0) :
    d - c * a⁻¹ * b = d - (c * b) / a := by
  field_simp [ha]

/-- Constant-mode compression: Schur complement after deleting the leading 1×1 block. -/
noncomputable def constantModeSchur (k : ℕ) (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    [Invertible (!![S 0 0] : Matrix (Fin 1) (Fin 1) ℝ)] :
    Matrix (Fin k) (Fin k) ℝ :=
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![S 0 0]
  let B : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j => S 0 j.succ
  let C : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun i _ => S i.succ 0
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => S i.succ j.succ
  D - C * ⅟A * B

/-- Congruence covariance for projected forms. -/
theorem schur_congruence_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P : Matrix ι ι ℝ) :
    (Pᵀ * A * P)ᵀ = Pᵀ * Aᵀ * P := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exact permutation covariance of the determinant under simultaneous row/column
reindexing by an equivalence. -/
theorem permutation_det_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (A.submatrix σ σ).det = A.det :=
  det_submatrix_equiv_self σ A

/-- Reindex form of the same covariance. -/
theorem permutation_reindex_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (A.reindex σ σ).det = A.det :=
  det_reindex_self σ A

end SST.FiniteCore.TwistClosure
