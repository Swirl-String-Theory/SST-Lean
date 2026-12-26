import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Finite density states and projective measurements, and the Hilbert-space
Robertson bound (SST_T092). -/

namespace SST.Quantum

open Matrix Unitary
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace

noncomputable section

/-- A positive, trace-one operator on a finite complex Hilbert space. -/
structure DensityState (ι : Type*) [Fintype ι] where
  operator : Matrix ι ι ℂ
  positive : operator.PosSemidef
  trace_one : operator.trace = 1

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

theorem density_purity_le_one (ρ : DensityState ι) :
    (ρ.operator ^ 2).trace.re ≤ 1 := by
  let h := ρ.positive.isHermitian
  let ev : ι → ℝ := h.eigenvalues
  let U := h.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ ev)
  have hsum : ∑ i, ev i = 1 := by
    have hc := h.trace_eq_sum_eigenvalues.symm.trans ρ.trace_one
    change (∑ i, (ev i : ℂ)) = 1 at hc
    exact_mod_cast hc
  have hnonneg (i : ι) : 0 ≤ ev i := ρ.positive.eigenvalues_nonneg i
  have hsingle (i : ι) : ev i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := ev) (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hnorm : (ρ.operator ^ 2).trace = ∑ i, (ev i : ℂ) ^ 2 := by
    have hd : ρ.operator = conjStarAlgAut ℂ _ U D := h.spectral_theorem
    calc
      _ = ((conjStarAlgAut ℂ _ U) (D ^ 2)).trace := by
        rw [map_pow, ← hd]
      _ = _ := by
        rw [conjStarAlgAut_apply, trace_mul_comm, ← Matrix.mul_assoc,
          Unitary.coe_star_mul_self, one_mul]
        change ((diagonal (RCLike.ofReal ∘ ev : ι → ℂ)) ^ 2).trace = _
        rw [sq, diagonal_mul_diagonal, trace_diagonal]
        have hcast (x : ℝ) : (RCLike.ofReal x : ℂ) = (x : ℂ) := rfl
        simp only [Function.comp_apply, hcast, sq]
  have hreal := congrArg Complex.reCLM hnorm
  simp only [map_sum, Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] at hreal
  rw [hreal, ← hsum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [mul_nonneg (hnonneg i) (sub_nonneg.mpr (hsingle i))]

/-- An orthogonal resolution of the identity by projectors. -/
structure ProjectiveMeasurement (ι J : Type*) [Fintype ι] [Fintype J] [DecidableEq ι] where
  projector : J → Matrix ι ι ℂ
  hermitian : ∀ j, (projector j).IsHermitian
  idempotent : ∀ j, projector j * projector j = projector j
  orthogonal : ∀ j k, j ≠ k → projector j * projector k = 0
  complete : ∑ j, projector j = 1

/-- Born weight of an observable in a density state. -/
def bornWeight (ρ : DensityState ι) (P : Matrix ι ι ℂ) : ℝ :=
  (P * ρ.operator).trace.re

omit [DecidableEq ι] in
private theorem projector_trace (ρ : DensityState ι) {P : Matrix ι ι ℂ} (hP₂ : P * P = P) :
    (P * ρ.operator * P).trace = (P * ρ.operator).trace := by
  rw [trace_mul_comm (P * ρ.operator) P, ← Matrix.mul_assoc, hP₂]

omit [DecidableEq ι] in
private theorem projector_positive (ρ : DensityState ι) {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) : (P * ρ.operator * P).PosSemidef := by
  simpa only [hP.eq] using ρ.positive.mul_mul_conjTranspose_same P

theorem projectiveBorn_normalized [Fintype J] (ρ : DensityState ι) (M : ProjectiveMeasurement ι J) :
    (∀ j, 0 ≤ bornWeight ρ (M.projector j)) ∧ ∑ j, bornWeight ρ (M.projector j) = 1 := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [bornWeight, ← projector_trace ρ (M.idempotent j)]
    exact (Complex.nonneg_iff.mp (projector_positive ρ (M.hermitian j)).trace_nonneg).1
  · have hcomplex : ∑ j, (M.projector j * ρ.operator).trace = 1 := by
      rw [← trace_sum, ← Matrix.sum_mul, M.complete, one_mul, ρ.trace_one]
    have h := congrArg Complex.reCLM hcomplex
    simpa only [map_sum, Complex.reCLM_apply, Complex.one_re, bornWeight] using h

/-- The nonzero-outcome Lüders update. -/
def ludersUpdate (ρ : DensityState ι) (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hP₂ : P * P = P) (hprob : 0 < bornWeight ρ P) : DensityState ι where
  operator := (bornWeight ρ P)⁻¹ • (P * ρ.operator * P)
  positive := (projector_positive ρ hP).smul (inv_nonneg.mpr hprob.le)
  trace_one := by
    rw [trace_smul, projector_trace ρ hP₂, Complex.real_smul]
    have hreal : (P * ρ.operator).trace = (bornWeight ρ P : ℂ) := by
      apply Complex.ext
      · simp [bornWeight]
      · rw [← projector_trace ρ hP₂, Complex.ofReal_im]
        exact ((Complex.nonneg_iff.mp (projector_positive ρ hP).trace_nonneg).2).symm
    rw [hreal, ← Complex.ofReal_mul, inv_mul_cancel₀ hprob.ne', Complex.ofReal_one]

omit [DecidableEq ι] in
theorem luders_repeat (ρ : DensityState ι) (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hP₂ : P * P = P) (hprob : 0 < bornWeight ρ P) :
    bornWeight (ludersUpdate ρ P hP hP₂ hprob) P = 1 := by
  let ρ' := ludersUpdate ρ P hP hP₂ hprob
  have heq : P * ρ'.operator = ρ'.operator := by
    dsimp [ρ', ludersUpdate]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc P (P * ρ.operator) P,
      ← Matrix.mul_assoc P P ρ.operator, hP₂]
  change (P * ρ'.operator).trace.re = _
  rw [heq, ρ'.trace_one, Complex.one_re]

section Robertson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Center an observable about its real expectation on a unit vector. -/
def centeredAction (A : E →L[ℂ] E) (ψ : E) : E :=
  A ψ - ((⟪ψ, A ψ⟫_ℂ).re : ℂ) • ψ

private theorem symmetric_expectation_im (A : E →L[ℂ] E)
    (hA : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ) (ψ : E) :
    (⟪ψ, A ψ⟫_ℂ).im = 0 := by
  have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) ψ (A ψ))
  rw [hA] at h
  simp only [Complex.conj_im] at h
  linarith

/-- Robertson's standard-deviation inequality for bounded symmetric observables
on a complex Hilbert space. Their commutator appears in the state expectation. -/
theorem robertson_uncertainty (A B : E →L[ℂ] E)
    (hA : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ)
    (hB : ∀ u v, ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ) (ψ : E) :
    |(⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ).im| / 2 ≤
      ‖centeredAction A ψ‖ * ‖centeredAction B ψ‖ := by
  have hcomm : (⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ).im = 2 * (⟪A ψ, B ψ⟫_ℂ).im := by
    rw [inner_sub_right, ← hA ψ (B ψ), ← hB ψ (A ψ), ← inner_conj_symm (B ψ) (A ψ)]
    simp only [Complex.sub_im, Complex.conj_im]
    ring
  have hcenter : (⟪centeredAction A ψ, centeredAction B ψ⟫_ℂ).im = (⟪A ψ, B ψ⟫_ℂ).im := by
    simp only [centeredAction, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero]
    rw [hA ψ ψ, symmetric_expectation_im A hA, symmetric_expectation_im B hB, show (⟪ψ, ψ⟫_ℂ).im = 0 from inner_self_im (𝕜 := ℂ) ψ]
    ring
  rw [hcomm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel_left₀ _ (by norm_num),
    ← hcenter]
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

end Robertson

end
end SST.Quantum
