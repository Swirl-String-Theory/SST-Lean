import Mathlib.LinearAlgebra.Matrix.Kronecker
import SST.Quantum.HilbertStatesBornRule
import SST.ElectronClosure.FermionicExchange

/-! Finite bipartite states and the shared-circulation model (SST_T094). -/

namespace SST.Entanglement

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace Kronecker

noncomputable section

/-- Trace out the second factor in product coordinates. -/
def partialTraceB {A B : Type*} [Fintype B] (D : Matrix (A × B) (A × B) ℂ) :
    Matrix A A ℂ :=
  fun i j => ∑ b, D (i, b) (j, b)

theorem partialTraceB_trace {A B : Type*} [Fintype A] [Fintype B]
    (D : Matrix (A × B) (A × B) ℂ) : (partialTraceB D).trace = D.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceB, Fintype.sum_prod_type]

private def insertB {A B : Type*} [DecidableEq A] [DecidableEq B] (b : B) :
    Matrix (A × B) A ℂ :=
  fun i j => if i = (j,b) then 1 else 0

theorem partialTraceB_positive {A B : Type*} [Fintype A] [Fintype B]
    (D : Matrix (A × B) (A × B) ℂ) (hD : D.PosSemidef) :
    (partialTraceB D).PosSemidef := by
  classical
  have heq : partialTraceB D = ∑ b, (insertB b)ᴴ * D * insertB b := by
    ext i j : 2
    simp [partialTraceB, insertB, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, apply_ite, ite_mul]
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun b _ => hD.conjTranspose_mul_mul_same (insertB b)

def partialTraceState {A B : Type*} [Fintype A] [Fintype B]
    (D : SST.Quantum.DensityState (A × B)) : SST.Quantum.DensityState A where
  operator := partialTraceB D.operator
  positive := partialTraceB_positive D.operator D.positive
  trace_one := (partialTraceB_trace D.operator).trans D.trace_one

/-- The coefficient matrix of a pure state gives Alice's reduced matrix. -/
def pureReducedA {A B : Type*} [Fintype B] (M : Matrix A B ℂ) : Matrix A A ℂ :=
  M * Mᴴ

theorem pureReducedA_eq_partialTrace {A B : Type*} [Fintype B] (M : Matrix A B ℂ) :
    pureReducedA M = partialTraceB (fun i j => M i.1 i.2 * conj (M j.1 j.2)) := by
  ext i j : 2
  simp [pureReducedA, partialTraceB, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem twoQubit_purity_iff_det_zero (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : (pureReducedA M).trace = 1) :
    ((pureReducedA M) ^ 2).trace = 1 ↔ M.det = 0 := by
  let R := pureReducedA M
  have htrace : (R ^ 2).trace = R.trace ^ 2 - 2 * R.det := by
    simp [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  change (R ^ 2).trace = 1 ↔ _
  rw [htrace, show R.trace = 1 from h, one_pow, sub_eq_self, mul_eq_zero,
    or_iff_right (by norm_num : (2 : ℂ) ≠ 0)]
  change (M * Mᴴ).det = 0 ↔ M.det = 0
  rw [Matrix.det_mul, Matrix.det_conjTranspose, mul_eq_zero]
  simp

theorem twoQubit_product_iff_det_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ u v : Fin 2 → ℂ, ∀ i j, M i j = u i * v j) ↔ M.det = 0 := by
  rw [Matrix.det_fin_two, sub_eq_zero]
  constructor
  · rintro ⟨u, v, h⟩
    simp only [h]
    ring
  · intro h
    by_cases h₀ : M 0 0 = 0
    · by_cases h₁ : M 0 1 = 0
      · refine ⟨![0, 1], ![M 1 0, M 1 1], ?_⟩
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h₀, h₁]
      · have h₂ : M 1 0 = 0 := by
          rw [h₀, zero_mul] at h
          exact (mul_eq_zero.mp h.symm).resolve_left h₁
        refine ⟨![M 0 1, M 1 1], ![0, 1], ?_⟩
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h₀, h₂]
    · refine ⟨![M 0 0, M 1 0], ![1, M 0 1 / M 0 0], ?_⟩
      intro i j
      fin_cases i <;> fin_cases j
      · simp
      · simp [mul_div_cancel₀, h₀]
      · simp
      · change M 1 1 = M 1 0 * (M 0 1 / M 0 0)
        rw [← mul_div_assoc]
        apply (eq_div_iff h₀).2
        calc
          _ = M 0 0 * M 1 1 := mul_comm ..
          _ = M 0 1 * M 1 0 := h
          _ = _ := mul_comm ..

/-- Bell states with the two qubit indices as rows and columns. -/
def bellPhi (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (↑((Real.sqrt 2)⁻¹) : ℂ) • !![1, 0; 0, s]

def bellPsi (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (↑((Real.sqrt 2)⁻¹) : ℂ) • !![0, 1; s, 0]

theorem bellPsi_minus_is_singlet :
    bellPsi (-1) = (↑((Real.sqrt 2)⁻¹) : ℂ) • SST.spinSinglet := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [bellPsi, SST.spinSinglet, SST.slaterTwoBody,
    SST.spinUp, SST.spinDown]

theorem bellStates_maximally_mixed (s : ℂ) (hs : s = 1 ∨ s = -1) :
    pureReducedA (bellPhi s) = (1/2 : ℂ) • 1 ∧
    pureReducedA (bellPsi s) = (1/2 : ℂ) • 1 := by
  have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hc : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, hsqrt]
  rcases hs with rfl | rfl <;> constructor <;> ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
    simp [pureReducedA, bellPhi, bellPsi, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hc]

/-- Normalized real Hilbert-space overlap used for the two velocity fields. -/
def normalizedOverlap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ℝ := ⟪u,v⟫_ℝ / (‖u‖ * ‖v‖)

theorem normalizedOverlap_abs_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) : |normalizedOverlap u v| ≤ 1 := by
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  rw [normalizedOverlap, abs_div, abs_of_pos hpos, div_le_one hpos]
  simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm u v

/-- Exact algebra in the angled-filament approximation of SST-77. -/
theorem angledFilament_overlap (radius length angle : ℝ) :
    radius * Real.cos angle / (length * Real.sin angle) =
      (radius / length) * (Real.cos angle / Real.sin angle) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The rate and transit time express the delay threshold in overlap units. -/
theorem sharedCirculation_delay_threshold {speed radius : ℝ} (hv : speed ≠ 0)
    (length overlap : ℝ) :
    2 * (speed / radius * overlap) * (length / speed) < Real.pi / 2 ↔
      overlap * (length / radius) < Real.pi / 4 := by
  have h : 2 * (speed / radius * overlap) * (length / speed) =
      2 * (overlap * (length / radius)) := by
    by_cases hr : radius = 0
    · simp [hr]
    · field_simp [hv, hr]
  rw [h]
  constructor <;> intro hx <;> linarith

end
end SST.Entanglement
