import SST.Symplectic.CanonicalPoisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Tidal transfer and the regular Hamiltonian hyperplane -/

open scoped BigOperators Matrix
open SST.Symplectic

namespace SST.Penrose.OperationalGeometry

noncomputable section

def shear {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 D 0 1

theorem symplectic_shear_of_symmetric_block {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : Dᵀ=D) : IsSymplecticMatrix (shear D) := by
  unfold IsSymplecticMatrix shear symplecticJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hD]

def jacobiGenerator {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 (-R) 0

theorem hamiltonian_generator_preserves_J {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : Rᵀ=R) : (jacobiGenerator R)ᵀ * symplecticJ n + symplecticJ n * jacobiGenerator R = 0 := by
  unfold jacobiGenerator symplecticJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_add]
  simp [hR]
  ext i j
  cases i <;> cases j <;> simp

def jacobiWronskian {I : Type*} [Fintype I] (x dx y dy : ℝ → I → ℝ) (s : ℝ) : ℝ :=
  ∑ i, (x s i*dy s i-dx s i*y s i)

theorem jacobi_wronskian_deriv_zero {I : Type*} [Fintype I] (x dx y dy : ℝ → I → ℝ)
    (R : Matrix I I ℝ) (hR : Rᵀ=R) (s : ℝ)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (dx s i) s)
    (hy : ∀ i, HasDerivAt (fun t => y t i) (dy s i) s)
    (hdx : ∀ i, HasDerivAt (fun t => dx t i) (-(R.mulVec (x s) i)) s)
    (hdy : ∀ i, HasDerivAt (fun t => dy t i) (-(R.mulVec (y s) i)) s) :
    HasDerivAt (jacobiWronskian x dx y dy) 0 s := by
  have h (i : I) := ((hx i).mul (hdy i)).sub ((hdx i).mul (hy i))
  have hsum : HasDerivAt (jacobiWronskian x dx y dy)
      (∑ i, ((dx s i*dy s i+x s i*(-R.mulVec (y s) i)) -
        ((-R.mulVec (x s) i)*y s i+dx s i*dy s i))) s :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  suffices hzero : (∑ i, ((dx s i*dy s i+x s i*(-R.mulVec (y s) i)) -
      ((-R.mulVec (x s) i)*y s i+dx s i*dy s i)))=0 by rwa [hzero] at hsum
  have he (i j : I) : R i j = R j i := by
    exact congrFun (congrFun hR j) i
  have hswap : (∑ i, (R.mulVec (x s) i)*y s i) = ∑ i, x s i*(R.mulVec (y s) i) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [he j i]
    ring
  calc
    _ = (∑ i, (R.mulVec (x s) i)*y s i) - (∑ i, x s i*(R.mulVec (y s) i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := sub_eq_zero.mpr hswap

theorem trig_and_hyperbolic_jacobi (s : ℝ) :
    HasDerivAt Real.sin (Real.cos s) s ∧ HasDerivAt Real.cos (-Real.sin s) s ∧
      HasDerivAt Real.sinh (Real.cosh s) s ∧ HasDerivAt Real.cosh (Real.sinh s) s := by
  exact ⟨Real.hasDerivAt_sin s, Real.hasDerivAt_cos s, Real.hasDerivAt_sinh s, Real.hasDerivAt_cosh s⟩

theorem regular_hamiltonian_level_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X Y u : V) (hr : ω X Y ≠ 0)
    (hnondeg : ∀ z, (∀ v, ω z v=0) → z=0) :
    (∀ v, ω X v=0 → ω u v=0) ↔ ∃ k : ℝ, u=k • X := by
  constructor
  · intro h
    let k : ℝ := ω u Y / ω X Y
    refine ⟨k, sub_eq_zero.mp (hnondeg (u-k • X) ?_)⟩
    intro v
    have hv : ω X (v-(ω X v / ω X Y) • Y) = 0 := by
      simp [hr]
    have hu := h _ hv
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hu ⊢
    dsimp [k]
    field_simp [hr] at hu ⊢
    linear_combination hu
  · rintro ⟨k,rfl⟩ v hv
    simp [hv]

theorem reduced_form_representative_independent {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X u v : V) (a b : ℝ)
    (hXX : ω X X=0) (hXv : ω X v=0) (huX : ω u X=0) :
    ω (u+a • X) (v+b • X) = ω u v := by
  simp [hXX,hXv,huX]

def flatFlow (x direction : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ := fun i => x i+s*direction i

theorem flat_flow_time_slice_unique (x direction : Fin 4 → ℝ) (h : direction 0 ≠ 0) :
    ∃! s : ℝ, flatFlow x direction s 0=0 := by
  refine ⟨-x 0 / direction 0, ?_, ?_⟩
  · unfold flatFlow
    field_simp
    ring
  · intro s hs
    unfold flatFlow at hs
    apply (eq_div_iff h).mpr
    linarith

end
end SST.Penrose.OperationalGeometry
