import Research.Penrose.MixedProbability
import Research.Penrose.Binor
import SST.ElectronClosure.FermionicExchange
import SST.Quantum.HilbertStatesBornRule
import Mathlib.Tactic.FinCases

/-!
# Independent Hilbert-space spin-half reference

The operator matrices are built from the existing exchange projectors. Their
Born weights are computed in the maximally mixed density, and are compared to
the combinatorial law only at the end.
-/

open scoped BigOperators Matrix ComplexOrder

namespace SST.Penrose

noncomputable section

abbrev SpinHalfBasis := Fin 2 × Fin 2

private def basisVector (v : SpinHalfBasis) (i j : Fin 2) : ℂ :=
  if i = v.1 ∧ j = v.2 then 1 else 0

/-- `false` denotes the singlet, `true` the triplet. -/
def halfProjector (triplet : Bool) : Matrix SpinHalfBasis SpinHalfBasis ℂ :=
  fun i j =>
    (if triplet then symProjector (basisVector j) else antisymProjector (basisVector j)) i.1 i.2

theorem halfProjector_binor (t : Bool) (i j k l : Fin 2) :
    halfProjector t (i, j) (k, l) =
      ((binorIdentity i j k l + (if t then -binorCross i j k l else binorCross i j k l)) / 2 : ℚ) := by
  cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [halfProjector, basisVector, symProjector, antisymProjector, binorIdentity, binorCross]

private theorem halfProjector_hermitian (t : Bool) : (halfProjector t).IsHermitian := by
  change (halfProjector t)ᴴ = halfProjector t
  ext ⟨i, j⟩ ⟨k, l⟩
  cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.conjTranspose_apply, halfProjector, basisVector, symProjector, antisymProjector]

private theorem halfProjector_mul (s t : Bool) :
    halfProjector s * halfProjector t = if s = t then halfProjector s else 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  cases s <;> cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, halfProjector,
      basisVector, symProjector, antisymProjector]

def halfMeasurement : SST.Quantum.ProjectiveMeasurement SpinHalfBasis Bool where
  projector := halfProjector
  hermitian := halfProjector_hermitian
  idempotent t := by simp [halfProjector_mul]
  orthogonal s t h := by simp [halfProjector_mul, h]
  complete := by
    rw [Fintype.sum_bool]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.one_apply, halfProjector, basisVector, symProjector, antisymProjector]

def halfMixedDensity : SST.Quantum.DensityState SpinHalfBasis where
  operator := Matrix.diagonal fun _ => 1 / 4
  positive := Matrix.PosSemidef.diagonal (fun _ => by norm_num [Complex.nonneg_iff])
  trace_one := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem halfProjector_traces : (halfProjector false).trace = 1 ∧ (halfProjector true).trace = 3 := by
  norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_succ, halfProjector, basisVector,
    symProjector, antisymProjector]

theorem halfMixedBorn_normalized : ∑ t, SST.Quantum.bornWeight halfMixedDensity
    (halfProjector t) = 1 :=
  (SST.Quantum.projectiveBorn_normalized halfMixedDensity halfMeasurement).2

theorem halfMixedBorn_weights :
    SST.Quantum.bornWeight halfMixedDensity (halfProjector false) = 1 / 4 ∧
    SST.Quantum.bornWeight halfMixedDensity (halfProjector true) = 3 / 4 := by
  norm_num [SST.Quantum.bornWeight, halfMixedDensity, Matrix.trace, Matrix.mul_diagonal,
    Fintype.sum_prod_type, Fin.sum_univ_succ, halfProjector, basisVector, symProjector,
    antisymProjector, Complex.div_re]

theorem penrose_spinHalf_eq_born_rank_ratio :
    (mixedProb 1 1 0 : ℝ) = SST.Quantum.bornWeight halfMixedDensity (halfProjector false) ∧
    (mixedProb 1 1 2 : ℝ) = SST.Quantum.bornWeight halfMixedDensity (halfProjector true) := by
  rw [halfMixedBorn_weights.1, halfMixedBorn_weights.2, independent_spin_half_probs.1,
    independent_spin_half_probs.2]
  norm_num

def halfSingletDensity : SST.Quantum.DensityState SpinHalfBasis where
  operator := halfProjector false
  positive := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (halfProjector false)
    rw [show (halfProjector false)ᴴ = halfProjector false from halfProjector_hermitian false,
      halfProjector_mul] at h
    simpa using h
  trace_one := halfProjector_traces.1

theorem prepared_halfSinglet_born_weights :
    SST.Quantum.bornWeight halfSingletDensity (halfProjector false) = 1 ∧
    SST.Quantum.bornWeight halfSingletDensity (halfProjector true) = 0 := by
  simp [SST.Quantum.bornWeight, halfSingletDensity, halfProjector_mul, halfProjector_traces.1]

end

end SST.Penrose
