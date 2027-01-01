import Research.Penrose.DirectionGram
import Mathlib.Tactic

/-! # Euclidean tetrahedra from vertex-zero squared distances -/

open scoped Matrix MatrixOrder

namespace SST.Penrose

noncomputable section

def tetrahedralGram (fromZero : Fin 3 → ℝ) (squaredDistance : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (fromZero i + fromZero j - squaredDistance i j)/2

theorem tetrahedralGram_iff_realizable (B : Matrix (Fin 3) (Fin 3) ℝ) :
    B.PosSemidef ↔ ∃ V : Matrix (Fin 3) (Fin 3) ℝ, Vᵀ*V=B := by
  constructor
  · intro h
    obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    exact ⟨V, by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hV.symm⟩
  · rintro ⟨V,rfl⟩
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self V

theorem tetrahedralGram_recovers_distances (fromZero : Fin 3 → ℝ)
    (d : Matrix (Fin 3) (Fin 3) ℝ) (hd : ∀ i, d i i = 0) (i j : Fin 3) :
    tetrahedralGram fromZero d i i + tetrahedralGram fromZero d j j -
      2*tetrahedralGram fromZero d i j = d i j := by
  simp only [tetrahedralGram, hd]
  ring

theorem tetrahedralGram_volume (V : Matrix (Fin 3) (Fin 3) ℝ) :
    (Vᵀ*V).det / 36 = (V.det/6)^2 := by rw [gramTriple_det_eq_volume_sq]; ring

theorem forbidden_radial_height (height : ℝ) :
    height^2 ≠ (7 : ℝ)^2-(25/2)^2/3 := by
  intro h
  nlinarith

end
end SST.Penrose
