import Research.Penrose.SpinLabels
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-! # Projector resolution for a fixed tree basis

A coordinate records all internal labels and one root magnetic index. The
coordinate partition is transported along an independently supplied invertible
change of basis, so channels with the same root can still be disjoint.
-/

open scoped BigOperators

namespace SST.Penrose

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Field R]

def branchDiagonal (channel : ι → κ) (branch : κ) : Matrix ι ι R :=
  Matrix.diagonal fun i => if channel i = branch then 1 else 0

theorem branchDiagonal_mul (channel : ι → κ) (a b : κ) :
    (branchDiagonal channel a : Matrix ι ι R) * branchDiagonal channel b =
      if a=b then branchDiagonal channel a else 0 := by
  rw [branchDiagonal, branchDiagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hab : a=b
    · subst b
      by_cases h : channel i = a <;> simp [h]
    · by_cases h : channel i = a
      · simp [h, hab]
      · simp [h, hab]
  · by_cases h : a=b <;> simp [Matrix.diagonal_apply_ne _ hij, h]

omit [Fintype ι] in
theorem branchDiagonal_complete [Fintype κ] (channel : ι → κ) :
    ∑ a, (branchDiagonal channel a : Matrix ι ι R) = 1 := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [branchDiagonal, Matrix.sum_apply]
  · simp [branchDiagonal, Matrix.sum_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

def treeProjector (channel : ι → κ) (basis inverse : Matrix ι ι R) (a : κ) :
    Matrix ι ι R := basis * branchDiagonal channel a * inverse

theorem treeBranch_orthogonal (channel : ι → κ) (basis inverse : Matrix ι ι R)
    (h : inverse * basis = 1) (a b : κ) :
    treeProjector channel basis inverse a * treeProjector channel basis inverse b =
      if a=b then treeProjector channel basis inverse a else 0 := by
  unfold treeProjector
  calc
    _ = basis * branchDiagonal channel a * (inverse * basis) * branchDiagonal channel b * inverse := by
      simp only [Matrix.mul_assoc]
    _ = basis * ((branchDiagonal channel a : Matrix ι ι R) * branchDiagonal channel b) * inverse := by
      rw [h, Matrix.mul_one, Matrix.mul_assoc basis]
    _ = _ := by rw [branchDiagonal_mul]; split <;> simp

theorem treeProjectors_complete [Fintype κ] (channel : ι → κ) (basis inverse : Matrix ι ι R)
    (h : basis * inverse = 1) : ∑ a, treeProjector channel basis inverse a = 1 := by
  simp only [treeProjector, ← Matrix.sum_mul, ← Matrix.mul_sum, branchDiagonal_complete, Matrix.mul_one, h]

theorem treeBranch_rank (channel : ι → κ) (basis inverse : Matrix ι ι R)
    (h : inverse * basis = 1) (a : κ) :
    (treeProjector channel basis inverse a).rank =
      (Finset.univ.filter fun i => channel i = a).card := by
  classical
  let D : Matrix ι ι R := branchDiagonal channel a
  have hr : D.rank = (Finset.univ.filter fun i => channel i = a).card := by
    rw [show D = Matrix.diagonal (fun i => if channel i = a then 1 else 0) by rfl, Matrix.rank_diagonal]
    rw [Fintype.card_subtype]
    congr 1
    ext i
    by_cases h : channel i = a <;> simp [h]
  have he : inverse * (basis * D * inverse) * basis = D := by
    calc
      _ = (inverse*basis) * D * (inverse*basis) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [h]
  rw [← hr]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← he]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [Fintype ι] in
theorem refinedBranch_sum {γ : Type*} [Fintype γ] [DecidableEq γ]
    (channel : ι → κ) (refinement : ι → γ) (a : κ) :
    ∑ b, (branchDiagonal (fun i => (channel i, refinement i)) (a,b) : Matrix ι ι R) =
      branchDiagonal channel a := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    by_cases ha : channel i = a <;> simp [Matrix.sum_apply, branchDiagonal, ha]
  · simp [Matrix.sum_apply, branchDiagonal, Matrix.diagonal_apply_ne _ h]

omit [Fintype ι] [DecidableEq κ] in
/-- Independent resolved subtrees give a complete resolution on their tensor product. -/
theorem tensorBranch_complete {ζ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq ζ]
    (p : κ → Matrix ι ι R) (q : γ → Matrix ζ ζ R)
    (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    ∑ c : κ × γ, Matrix.kronecker (p c.1) (q c.2) = 1 := by
  classical
  ext i j
  rw [Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  change (∑ a, ∑ b, p a i.1 j.1 * q b i.2 j.2) = _
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hp' := congrFun (congrFun hp i.1) j.1
  have hq' := congrFun (congrFun hq i.2) j.2
  rw [Matrix.sum_apply] at hp' hq'
  rw [hp', hq']
  simpa only [Matrix.kroneckerMap_apply] using
    congrFun (congrFun (Matrix.one_kronecker_one (α := R) (m := ι) (n := ζ)) i) j

omit [Fintype ι] [DecidableEq κ] in
/-- Refining each parent sector by its coupled root gives the full tree sum. -/
theorem refineTree_complete {γ : Type*} [Fintype κ] [Fintype γ]
    (p : κ → Matrix ι ι R) (q : κ → γ → Matrix ι ι R)
    (hp : ∑ a, p a = 1) (hq : ∀ a, ∑ b, q a b = p a) :
    ∑ c : κ × γ, q c.1 c.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [hq, hp]

omit [DecidableEq κ] in
theorem refineTree_orthogonal_cross {γ : Type*}
    (p : κ → Matrix ι ι R) (q : κ → γ → Matrix ι ι R)
    (horth : ∀ a b, a ≠ b → p a * p b = 0)
    (hleft : ∀ a b, p a * q a b = q a b)
    (hright : ∀ a b, q a b * p a = q a b)
    {a b : κ} (hab : a ≠ b) (s t : γ) :
    q a s * q b t = 0 := by
  calc
    _ = (q a s * p a) * (p b * q b t) := by rw [hright, hleft]
    _ = q a s * (p a * p b) * q b t := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [horth _ _ hab]

end SST.Penrose
