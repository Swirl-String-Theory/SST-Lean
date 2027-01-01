import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! # Exact algebra of the Bateman pair and Hopf initial fields -/

open scoped Matrix

namespace SST.Penrose.BatemanFields

noncomputable section

def hopfDen (x y z t : ℝ) : ℂ := ⟨1 + x^2 + y^2 + z^2 - t^2, 2*t⟩

theorem hopfDen_ne_zero (x y z t : ℝ) : hopfDen x y z t ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [hopfDen] at hr hi
  have ht : t = 0 := by linarith
  subst t
  nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]

theorem bateman_null_of_relation (a b : Fin 3 → ℂ) (atime btime : ℂ)
    (h : a ⨯₃ b = Complex.I • (atime • b - btime • a)) :
    (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 0 := by
  calc
    _ = (Complex.I • (atime • b - btime • a)) ⬝ᵥ (a ⨯₃ b) :=
      congrArg (fun v => v ⬝ᵥ (a ⨯₃ b)) h
    _ = 0 := by
      rw [smul_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
        dot_cross_self,dot_self_cross]
      ring

theorem batemanPower_chain {R : Type*} [CommRing R] (a b : R) (m n : ℕ)
    (first second : Fin 3 → R) :
    ((m * a^(m-1)) • first) ⨯₃ ((n * b^(n-1)) • second) =
      ((m * a^(m-1)) * (n * b^(n-1))) • (first ⨯₃ second) := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [mul_comm (n * b^(n-1)) (m * a^(m-1))]

theorem helicity_of_scaled_field {R : Type*} [CommRing R]
    (f : R) (A B gradient : Fin 3 → R) :
    (f • A) ⬝ᵥ (gradient ⨯₃ A + f • B) = f^2 * (A ⬝ᵥ B) := by
  rw [smul_dotProduct,dotProduct_add,dotProduct_smul,dot_cross_self]
  ring

def initialDen (x y z : ℝ) : ℝ := 1 + x^2 + y^2 + z^2

theorem initialDen_pos (x y z : ℝ) : 0 < initialDen x y z := by
  unfold initialDen
  positivity

def hopfInitialA (x y z : ℝ) : Fin 3 → ℝ :=
  ![2*(x*y+z),1-x^2+y^2-z^2,-2*(x-y*z)] / (fun _ => initialDen x y z ^ 2)

theorem hopf_initialA_norm_squared (x y z : ℝ) :
    hopfInitialA x y z ⬝ᵥ hopfInitialA x y z = 1/(initialDen x y z)^2 := by
  have h := (initialDen_pos x y z).ne'
  simp [hopfInitialA, dotProduct, Fin.sum_univ_three]
  field_simp [h]
  unfold initialDen
  ring

end
end SST.Penrose.BatemanFields
