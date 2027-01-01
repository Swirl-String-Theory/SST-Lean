import Research.Penrose.SpinHalfBorn
import SST.ElectronClosure.SpinHalf
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The spin-one carrier and the six-port binor vertex -/

open scoped BigOperators Matrix

namespace SST.Penrose

def pairedMatrix (z : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 0, z 1; z 1, z 2]

def alternatingJ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def tracelessCoords (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![M 0 1, -M 0 0, -M 1 0]

theorem pairedMatrix_mul_J_trace (z : Fin 3 → ℂ) : (pairedMatrix z * alternatingJ).trace = 0 := by
  simp [pairedMatrix, alternatingJ, Matrix.trace, Fin.sum_univ_succ]

theorem tracelessCoords_left_inverse (z : Fin 3 → ℂ) :
    tracelessCoords (pairedMatrix z * alternatingJ) = z := by
  funext i
  fin_cases i <;> simp [tracelessCoords, pairedMatrix, alternatingJ, Matrix.mul_apply,
    Fin.sum_univ_succ]

theorem tracelessCoords_right_inverse (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.trace = 0) :
    pairedMatrix (tracelessCoords M) * alternatingJ = M := by
  have h' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_succ] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tracelessCoords, pairedMatrix, alternatingJ,
    Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals linear_combination -h'

theorem transpose_preserves_J (U : Matrix (Fin 2) (Fin 2) ℂ) (h : U.det = 1) :
    Uᵀ * alternatingJ * U = alternatingJ := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, alternatingJ]
  · ring
  · linear_combination h
  · linear_combination -h
  · ring

theorem paired_conjugation (U M : Matrix (Fin 2) (Fin 2) ℂ) (h : U.det = 1) :
    (U * M * Uᵀ) * alternatingJ * U = U * (M * alternatingJ) := by
  calc
    _ = U * M * (Uᵀ * alternatingJ * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [transpose_preserves_J U h, Matrix.mul_assoc]

def pauliTriple (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then pauliX else if i = 1 then pauliY else pauliZ

def epsilon3 (a b c : Fin 3) : ℤ :=
  if a = b ∨ b = c ∨ c = a then 0
  else if (a,b,c) = (0,1,2) ∨ (a,b,c) = (1,2,0) ∨ (a,b,c) = (2,0,1) then 1 else -1

theorem pauliTrace_pair (a b : Fin 3) :
    (pauliTriple a * pauliTriple b).trace = if a=b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliTriple, Fin.ext_iff] <;>
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply] <;>
    norm_num [pauliX, pauliY, pauliZ, Complex.I_mul_I]

theorem pauliTrace_triple (a b c : Fin 3) :
    (pauliTriple a * pauliTriple b * pauliTriple c).trace = 2*Complex.I*(epsilon3 a b c : ℂ) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [pauliTriple, epsilon3, Fin.ext_iff] <;>
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply] <;>
    norm_num [pauliX, pauliY, pauliZ, Complex.I_mul_I] <;> ring

private def sixU (a b c d e f : Fin 2) : ℚ :=
  binorCup a f * binorCup b c * binorCup d e

private def sixV (a b c d e f : Fin 2) : ℚ :=
  -(binorCup a d * binorCup b e * binorCup c f)

theorem sixPort_rawBars (a b c d e f : Fin 2) :
    sixU a b c d e f + sixU b a c d e f + sixU a b d c e f + sixU a b c d f e +
    sixU b a d c e f + sixU b a c d f e + sixU a b d c f e + sixU b a d c f e =
      4 * (sixU a b c d e f - sixV a b c d e f) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [sixU, sixV, binorCup]

theorem sixPort_vertex_scale_square : (Complex.I / (4 * (Real.sqrt 2 : ℂ)))^2 = -1/32 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [div_pow, mul_pow, h, Complex.I_sq]
  norm_num

end SST.Penrose
