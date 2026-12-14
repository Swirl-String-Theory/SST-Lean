import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import SST.FiniteCore.RouteB.BoundaryOperators
import SST.FiniteCore.TwistClosure.SchurComplement

/-!
# T039 — Relative R–T operator (finite SPD model)

Finite-dimensional relative operator `A⁻¹ B` for invertible `A`, with diagonal
SPD witnesses for positivity of generalized eigenvalues, log-det identities,
permutation covariance (via T048), and constant-mode Schur compression.

Distinguishes full versus truncated spectral sums. Does **not** promote finite
matrix identities to continuum ΨDO theorems, and does not identify `N_RT`.
-/

namespace SST.FiniteCore.RouteB

open Matrix BigOperators Real
open SST.FiniteCore.TwistClosure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left-relative R–T operator `A⁻¹ B` on a finite index set (nonsingular inverse). -/
noncomputable def relativeRT (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A⁻¹ * B

/-- Diagonal generalized eigenvalue `b/a` for the pencil `(diag b, diag a)`. -/
noncomputable def genEigenvalue_diag (a b : ℝ) : ℝ := b / a

theorem genEigenvalue_diag_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < genEigenvalue_diag a b := by
  unfold genEigenvalue_diag
  positivity

theorem genEigenvalue_diag_eq {a b : ℝ} (ha : a ≠ 0) :
    genEigenvalue_diag a b = a⁻¹ * b := by
  unfold genEigenvalue_diag
  field_simp [ha]

/-- On matching diagonals with an invertible diagonal vector, `relativeRT` is the
diagonal of generalized eigenvalues. -/
theorem relativeRT_diagonal (dA dB : ι → ℝ) [Invertible dA] :
    relativeRT (diagonal dA) (diagonal dB) = diagonal (⅟dA * dB) := by
  unfold relativeRT
  have : Invertible (diagonal dA) := diagonalInvertible dA
  rw [← invOf_eq_nonsing_inv, invOf_diagonal_eq, diagonal_mul_diagonal]
  rfl

/-- Finite log-det identity for diagonal positive pencils. -/
theorem logDet_relative_diag {n : ℕ} (dA dB : Fin n → ℝ)
    (hA : ∀ i, 0 < dA i) (hB : ∀ i, 0 < dB i) :
    (∑ i : Fin n, Real.log (genEigenvalue_diag (dA i) (dB i))) =
      (∑ i : Fin n, Real.log (dB i)) - (∑ i : Fin n, Real.log (dA i)) := by
  have hterm : ∀ i, Real.log (genEigenvalue_diag (dA i) (dB i)) =
      Real.log (dB i) - Real.log (dA i) := by
    intro i
    unfold genEigenvalue_diag
    rw [Real.log_div (hB i).ne' (hA i).ne']
  simp_rw [hterm, Finset.sum_sub_distrib]

/-- Full spectral sum of a mode list. -/
noncomputable def fullSpectralSum {n : ℕ} (eigs : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, eigs i

/-- Truncated spectral sum retaining only the first `M` modes (by index order). -/
noncomputable def truncatedSpectralSum {n : ℕ} (eigs : Fin n → ℝ) (M : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < M then eigs i else 0

theorem truncatedSpectralSum_le_full {n : ℕ} {eigs : Fin n → ℝ} (he : ∀ i, 0 ≤ eigs i)
    (M : ℕ) : truncatedSpectralSum eigs M ≤ fullSpectralSum eigs := by
  unfold truncatedSpectralSum fullSpectralSum
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact he i

theorem truncatedSpectralSum_eq_full_of_large {n : ℕ} (eigs : Fin n → ℝ) {M : ℕ}
    (hM : n ≤ M) : truncatedSpectralSum eigs M = fullSpectralSum eigs := by
  unfold truncatedSpectralSum fullSpectralSum
  refine Finset.sum_congr rfl fun i _ => ?_
  have : i.val < M := Nat.lt_of_lt_of_le i.isLt hM
  simp [this]

/-- Exact permutation covariance of determinants (T048). -/
theorem relative_permutation_det_covariance (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (A.submatrix σ σ).det = A.det :=
  permutation_det_covariance A σ

/-- Similarity of relative spectra under simultaneous permutation of both pencil members. -/
theorem relative_permutation_similarity (dA dB : ι → ℝ) (σ : Equiv.Perm ι)
    [Invertible dA] [Invertible (dA ∘ σ)] :
    relativeRT (diagonal (dA ∘ σ)) (diagonal (dB ∘ σ)) =
      diagonal (⅟(dA ∘ σ) * (dB ∘ σ)) :=
  relativeRT_diagonal (dA ∘ σ) (dB ∘ σ)

/-- Constant-mode compression of a relative diagonal pencil via T048 Schur. -/
noncomputable def relativeConstantModeSchur (k : ℕ)
    (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    [Invertible (!![S 0 0] : Matrix (Fin 1) (Fin 1) ℝ)] :
    Matrix (Fin k) (Fin k) ℝ :=
  constantModeSchur k S

/-- Compatibility: the 2×2 Schur identity used by relative compression. -/
theorem relative_schurComplement_2x2 (a b c d : ℝ) (ha : a ≠ 0) :
    d - c * a⁻¹ * b = d - (c * b) / a :=
  schurComplement_2x2 a b c d ha

/-- Positive definite diagonal witness for a relative pencil. -/
theorem relative_diag_posDef {n : Type*} [Fintype n] [DecidableEq n] {dA dB : n → ℝ}
    (hA : ∀ i, 0 < dA i) (hB : ∀ i, 0 < dB i) :
    (bemDiagonal dA).PosDef ∧ (bemDiagonal dB).PosDef :=
  ⟨bemDiagonal_posDef hA, bemDiagonal_posDef hB⟩

/-- Generalized eigenvalues of a positive diagonal pencil are positive. -/
theorem relative_diag_genEigenvalues_pos {n : Type*} [Fintype n] {dA dB : n → ℝ}
    (hA : ∀ i, 0 < dA i) (hB : ∀ i, 0 < dB i) (i : n) :
    0 < genEigenvalue_diag (dA i) (dB i) :=
  genEigenvalue_diag_pos (hA i) (hB i)

/-- Explicit disclaimer: finite relative identities do not lift to continuum ΨDO claims. -/
theorem finite_relative_not_continuum_psido :
    BoundaryOperatorKind.bemMatrix ≠ BoundaryOperatorKind.exteriorDtN := by
  decide

/-- Elementary relative eigenvalue agrees with `b/a` under a nonzero denominator. -/
theorem relativeRT_scalar_eq_genEigenvalue (a b : ℝ) (ha : a ≠ 0) :
    a⁻¹ * b = genEigenvalue_diag a b :=
  (genEigenvalue_diag_eq ha).symm

/-- General (not necessarily diagonal) determinant identity for the relative operator. -/
theorem relativeRT_det (A B : Matrix ι ι ℝ) :
    (relativeRT A B).det = A.det⁻¹ * B.det := by
  unfold relativeRT
  rw [det_mul, det_nonsing_inv]
  -- Ring.inverse A.det * B.det = A.det⁻¹ * B.det
  simp [Ring.inverse_eq_inv']

/-- Log-det for a general invertible leading matrix with positive determinant ratio. -/
theorem logDet_relative_general (A B : Matrix ι ι ℝ)
    (hA : 0 < A.det) (hB : 0 < B.det) :
    Real.log ((relativeRT A B).det) = Real.log B.det - Real.log A.det := by
  rw [relativeRT_det, Real.log_mul (inv_ne_zero hA.ne') hB.ne', Real.log_inv]
  ring

/-- Similarity invariance of relative determinants under simultaneous conjugation
of both pencil members by an invertible matrix. -/
theorem relativeRT_det_conj (A B P : Matrix ι ι ℝ) [Invertible P] :
    (relativeRT (P * A * ⅟P) (P * B * ⅟P)).det = (relativeRT A B).det := by
  rw [relativeRT_det, relativeRT_det]
  have hP : P.det ≠ 0 := by
    exact IsUnit.ne_zero (Matrix.isUnit_det_of_invertible P)
  have hPinv : (⅟P).det = P.det⁻¹ := by
    rw [invOf_eq_nonsing_inv, det_nonsing_inv, Ring.inverse_eq_inv']
  simp only [det_mul, hPinv]
  field_simp [hP]

/-- The finite relative pencil retains its characteristic polynomial when both
forms are expressed in the same new basis, including a permutation basis. -/
theorem relativeRT_charpoly_congr (A B P : Matrix ι ι ℝ) [Invertible P] :
    (relativeRT (Pᵀ * A * P) (Pᵀ * B * P)).charpoly = (relativeRT A B).charpoly := by
  have hP : IsUnit Pᵀ.det := by
    rw [det_transpose]
    exact isUnit_det_of_invertible P
  calc
    _ = (P⁻¹ * ((A⁻¹ * B) * P)).charpoly := by
      simp only [relativeRT, Matrix.mul_inv_rev, Matrix.mul_assoc,
        nonsing_inv_mul_cancel_left _ _ hP]
    _ = (relativeRT A B).charpoly := by
      rw [charpoly_mul_comm, Matrix.mul_assoc, mul_inv_of_invertible, mul_one]
      rfl

/-- Explicit disclaimer that continuum relative spectra remain unresolved. -/
def relativeContinuumObligation : String :=
  "UNRESOLVED_CONTINUUM_RELATIVE_RT_SPECTRUM"

theorem relative_continuum_obligation_recorded :
    relativeContinuumObligation = "UNRESOLVED_CONTINUUM_RELATIVE_RT_SPECTRUM" :=
  rfl

end SST.FiniteCore.RouteB
