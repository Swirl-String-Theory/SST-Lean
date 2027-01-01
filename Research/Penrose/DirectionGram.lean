import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic

/-! # Exact realization in Euclidean dimension three -/

open Matrix
open scoped BigOperators Matrix

namespace SST.Penrose

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def DirectionGramRealizable (G : Matrix ι ι ℝ) : Prop :=
  ∃ V : Matrix (Fin 3) ι ℝ, Vᵀ * V = G ∧ ∀ i, ∑ k, V k i ^ 2 = 1

omit [DecidableEq ι] in
theorem directionGram_necessary {G : Matrix ι ι ℝ} (h : DirectionGramRealizable G) :
    G.PosSemidef ∧ (∀ i, G i i = 1) ∧ G.rank ≤ 3 := by
  obtain ⟨V, rfl, hunit⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self V
  · intro i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] using hunit i
  · rw [Matrix.rank_transpose_mul_self]
    simpa only [Fintype.card_fin] using V.rank_le_card_height

omit [Fintype ι] [DecidableEq ι] in
private theorem compress_gram {σ : Type*} [Fintype σ] (e : σ ↪ Fin 3)
    (A : Matrix σ ι ℝ) : ∃ V : Matrix (Fin 3) ι ℝ, Vᵀ * V = Aᵀ * A := by
  classical
  let V : Matrix (Fin 3) ι ℝ := fun k i =>
    if h : ∃ a : σ, e a = k then A (Classical.choose h) i else 0
  have hV (a : σ) (i : ι) : V (e a) i = A a i := by
    let h : ∃ b : σ, e b = e a := ⟨a, rfl⟩
    rw [show V (e a) i = _ from dite_eq_left h]
    rw [e.injective (Classical.choose_spec h)]
  refine ⟨V, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, transpose_apply]
  calc
    ∑ k, V k i * V k j = ∑ k ∈ Finset.univ.image e, V k i * V k j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ h
      have h' : ¬ ∃ a : σ, e a = k := by simpa using h
      simp [V, h']
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
      simp only [hV]

theorem directionGram_realizable_iff (G : Matrix ι ι ℝ) :
    DirectionGramRealizable G ↔ G.PosSemidef ∧ (∀ i, G i i = 1) ∧ G.rank ≤ 3 := by
  refine ⟨directionGram_necessary, ?_⟩
  rintro ⟨h, hdiag, hrank⟩
  classical
  let d := h.isHermitian.eigenvalues
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  have hG : G = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h.isHermitian.spectral_theorem
  have hu : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  have hD : Uᵀ * G * U = Matrix.diagonal d := by
    rw [hG]
    calc
      _ = (Uᵀ*U) * Matrix.diagonal d * (Uᵀ*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hu]
  let σ := {i : ι // d i ≠ 0}
  have hcard : Fintype.card σ ≤ 3 := by
    rw [← Matrix.rank_diagonal d, ← hD]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hrank
  let e : σ ↪ Fin 3 := (Fintype.equivFin σ).toEmbedding.trans
    (Fin.castLEEmb hcard)
  let A : Matrix σ ι ℝ := fun s i => Real.sqrt (d s.1) * U i s.1
  have hA : Aᵀ * A = G := by
    ext i j
    let f : ι → ℝ := fun k => U i k * d k * U j k
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k : ι => d k ≠ 0) f
    have hz : (∑ k : {k : ι // ¬ d k ≠ 0}, f k.1) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [f, not_not.mp k.2]
    rw [hz, add_zero] at hsplit
    calc
      (Aᵀ * A) i j = ∑ k : σ, f k.1 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        change (Real.sqrt (d k.1) * U i k.1) * (Real.sqrt (d k.1) * U j k.1) =
          U i k.1 * d k.1 * U j k.1
        have hd : (Real.sqrt (d k.1))^2 = d k.1 := Real.sq_sqrt (h.eigenvalues_nonneg k.1)
        linear_combination U i k.1 * U j k.1 * hd
      _ = ∑ k, f k := hsplit
      _ = G i j := by
        rw [hG, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, transpose_apply, f]
  obtain ⟨V, hV⟩ := compress_gram e A
  refine ⟨V, hV.trans hA, ?_⟩
  intro i
  have hh := congrFun (congrFun (hV.trans hA) i) i
  simpa only [Matrix.mul_apply, transpose_apply, ← pow_two, hdiag i] using hh

theorem directionGram_impossible_fourOrthogonal :
    ¬ DirectionGramRealizable (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  intro h
  have hr := (directionGram_necessary h).2.2
  simp at hr

theorem directionGram_impossible_threeAntiparallel :
    ¬ DirectionGramRealizable (fun i j : Fin 3 => if i=j then 1 else -1) := by
  intro h
  have hg := (directionGram_necessary h).1.dotProduct_mulVec_nonneg (fun _ => 1)
  have hvec : (fun i j : Fin 3 => if i=j then (1 : ℝ) else -1) *ᵥ (fun _ => 1) =
      fun _ => -1 := by
    funext i
    change (∑ j : Fin 3, (if i=j then (1 : ℝ) else -1)*1) = -1
    simp only [mul_one]
    calc
      _ = ∑ j : Fin 3, ((if j=i then (2 : ℝ) else 0) - 1) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i=j
        · subst j
          norm_num
        · simp [hij, Ne.symm hij]
      _ = _ := by norm_num [Finset.sum_sub_distrib]
  rw [hvec] at hg
  norm_num [dotProduct, Pi.star_apply] at hg

theorem gramTriple_det_eq_volume_sq (V : Matrix (Fin 3) (Fin 3) ℝ) :
    (Vᵀ * V).det = V.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, pow_two]

omit [Fintype ι] [DecidableEq ι] in
theorem directionGram_orthogonal_invariant (V : Matrix (Fin 3) ι ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) :
    (Q*V)ᵀ*(Q*V) = Vᵀ*V := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

theorem reflectedTriple_det (Q V : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.det = -1) :
    (Q*V).det = -V.det := by rw [Matrix.det_mul, hQ, neg_one_mul]

end SST.Penrose
