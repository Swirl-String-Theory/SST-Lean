import Research.Penrose.TreeBorn
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-! # Ordered transfer through a split carrier

The rectangular matrices keep the split carrier and each branch output
distinct. The hypotheses here are local isometry and receiver resolution.
-/

open scoped BigOperators Matrix

namespace SST.Penrose

section Matrices

variable {ι σ κ χ R : Type*} [CommRing R] [StarRing R]

def transferEffect [Fintype κ] (K : Matrix κ ι R) : Matrix ι ι R := Kᴴ * K

theorem transfer_complete [Fintype σ] [Fintype κ] [Fintype χ] [DecidableEq ι] [DecidableEq σ]
    (S : Matrix σ ι R) (P : Matrix κ σ R) (Q : Matrix χ σ R)
    (hS : Sᴴ*S=1) (hR : Pᴴ*P+Qᴴ*Q=1) :
    transferEffect (P*S)+transferEffect (Q*S)=1 := by
  simp only [transferEffect, Matrix.conjTranspose_mul]
  calc
    _ = Sᴴ * (Pᴴ * P + Qᴴ * Q) * S := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [hR, Matrix.mul_one, hS]

omit [StarRing R] in
theorem transfer_intertwines_total [Fintype ι] [Fintype σ] [Fintype κ]
    (S : Matrix σ ι R) (P : Matrix κ σ R)
    (A : Matrix ι ι R) (B : Matrix σ σ R) (C : Matrix κ κ R)
    (hs : B*S=S*A) (hp : C*P=P*B) :
    C*(P*S)=(P*S)*A := by
  rw [← Matrix.mul_assoc, hp, Matrix.mul_assoc, hs, ← Matrix.mul_assoc]

theorem sequential_pullback [Fintype ι] [Fintype κ] (K : Matrix κ ι R) (E : Matrix κ κ R)
    (F : Matrix ι ι R) (h : E*K = K*F) :
    Kᴴ*E*K = transferEffect K * F := by
  rw [transferEffect, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

end Matrices

def transferEigen (m n r : ℚ) : ℚ :=
  (r*(r+2)-(m-n)*(m-n-2))/(4*m*(n+1))

def transferSlopePlus (m n : ℚ) : ℚ := m*(n+1)/((m-1)*(n+2))

def transferSlopeMinus (m n : ℚ) : ℚ := m*(n+1)/((m-1)*n)

theorem transfer_affine_plus (m n r : ℚ) (hm : 1 < m) (hn : 0 < n) :
    transferEigen (m-1) (n+1) r =
      transferSlopePlus m n * transferEigen m n r + 1 - transferSlopePlus m n := by
  have hm₀ : m ≠ 0 := by linarith
  have hm₁ : m-1 ≠ 0 := by linarith
  have hn₁ : n+1 ≠ 0 := by linarith
  have hn₂ : n+2 ≠ 0 := by linarith
  simp only [transferEigen, transferSlopePlus]
  field_simp
  ring

theorem transfer_affine_minus (m n r : ℚ) (hm : 1 < m) (hn : 0 < n) :
    transferEigen (m-1) (n-1) r = transferSlopeMinus m n * transferEigen m n r := by
  have hm₀ : m ≠ 0 := by linarith
  have hm₁ : m-1 ≠ 0 := by linarith
  have hn₀ : n ≠ 0 := by linarith
  have hn₁ : n+1 ≠ 0 := by linarith
  simp only [transferEigen, transferSlopeMinus]
  rw [show n-1+1=n by ring]
  field_simp
  ring

theorem transfer_variance_two_estimators (a b μ s pp mp : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpp : pp = a*s+(1-a)*μ) (hmp : mp = b*(μ-s)) :
    (pp-(1-a)*μ)/a-μ^2 = s-μ^2 ∧ μ*(1-μ)-mp/b = s-μ^2 := by
  rw [hpp, hmp]
  constructor <;> field_simp <;> ring

theorem calibrated_repeatability_gap (μ v : ℚ) (h₀ : 0 < μ) (h₁ : μ < 1) :
    (μ+v/μ)-(μ-v/(1-μ)) = v/(μ*(1-μ)) := by
  have hμ : μ ≠ 0 := ne_of_gt h₀
  have hc : 1-μ ≠ 0 := by linarith
  field_simp
  ring

theorem calibrated_repeatability_iff_sharp (μ v : ℚ) (h₀ : 0 < μ) (h₁ : μ < 1) :
    μ+v/μ = μ-v/(1-μ) ↔ v=0 := by
  rw [← sub_eq_zero, calibrated_repeatability_gap μ v h₀ h₁]
  have h : μ*(1-μ) ≠ 0 := ne_of_gt (mul_pos h₀ (by linarith))
  simp [h]

theorem transfer_variance_centered {ι : Type*} [Fintype ι] (mass e : ι → ℚ) (μ : ℚ)
    (hprob : ∑ i, mass i = 1) (hμ : ∑ i, mass i * e i = μ) :
    (∑ i, mass i*(e i-μ)^2) = (∑ i, mass i*e i^2)-μ^2 := by
  calc
    _ = ∑ i, (mass i*e i^2 - 2*μ*(mass i*e i) + μ^2*mass i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ, hprob]
      ring

theorem transfer_variance_bounds {ι : Type*} [Fintype ι] (mass e : ι → ℚ) (μ : ℚ)
    (hprob : ∑ i, mass i = 1) (hμ : ∑ i, mass i * e i = μ)
    (hm : ∀ i, 0 ≤ mass i) (he : ∀ i, e i ∈ Set.Icc (0 : ℚ) 1) :
    (∑ i, mass i*e i^2)-μ^2 ∈ Set.Icc 0 (μ*(1-μ)) := by
  refine ⟨?_, ?_⟩
  · rw [← transfer_variance_centered mass e μ hprob hμ]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  · have hs : (∑ i, mass i*e i^2) ≤ ∑ i, mass i*e i := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hm i)
      nlinarith only [mul_nonneg (he i).1 (sub_nonneg.mpr (he i).2)]
    rw [hμ] at hs
    nlinarith

theorem transfer_variance_zero_support {ι : Type*} [Fintype ι] (mass e : ι → ℚ) (μ : ℚ)
    (hm : ∀ i, 0 ≤ mass i) :
    (∑ i, mass i*(e i-μ)^2) = 0 ↔ ∀ i, mass i ≠ 0 → e i = μ := by
  classical
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hm i) (sq_nonneg _))]
  simp [mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]

end SST.Penrose
