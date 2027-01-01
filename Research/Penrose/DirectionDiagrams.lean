import Research.Penrose.SpinLabels
import Research.Penrose.NormAdapter
import Research.Penrose.Reidemeister
import Research.Penrose.SpinOneBinor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Vertex orientation and the rational pairing form -/

open scoped BigOperators

namespace SST.Penrose

/-- In the order A, B, C the paired strand counts are x (AB), y (BC), z (CA).
Moving the entire A block through the boundary cut reverses a paired endpoint
exactly a times. The induced crossing parity is independent of the cut. -/
theorem vertex_rotate_count (a x z : ℕ) (ha : a = x + z) :
    (x + z + a) % 2 = 0 := by omega

theorem vertex_swap_exponent (x y z : ℤ) :
    (x+z)*(x+y)-x =
      (x+z)*(x+z-1)/2 + (x+y)*(x+y-1)/2 + (y+z)*(y+z-1)/2 -
      (y*(y-1)+z*(z-1)) := by
  have even_product (n : ℤ) : (n*(n-1)) % 2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [h]
  have half_product (n : ℤ) : 2 * (n*(n-1)/2) = n*(n-1) := by
    have := even_product n
    omega
  apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
  calc
    _ = (x+z)*(x+z-1) + (x+y)*(x+y-1) + (y+z)*(y+z-1) -
        2*(y*(y-1)+z*(z-1)) := by ring
    _ = _ := by
      linear_combination -half_product (x+z) - half_product (x+y) - half_product (y+z)

theorem allVerticesReverse_even {ι : Type*} [Fintype ι] (edgeParity : ι → ℕ) :
    (∑ e, (edgeParity e + edgeParity e)) % 2 = 0 := by
  simp only [← two_mul, ← Finset.mul_sum]
  omega

theorem pairing_plucker (a b c d : Fin 2) :
    binorCup a b * binorCup c d - binorCup a c * binorCup b d +
      binorCup a d * binorCup b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [binorCup]

def pairingSquare {ι : Type*} [Fintype ι] (components : ι → ℚ) : ℚ :=
  ∑ i, components i ^ 2

theorem pairingSquare_eq_zero_iff {ι : Type*} [Fintype ι] (components : ι → ℚ) :
    pairingSquare components = 0 ↔ components = 0 := by
  classical
  rw [pairingSquare, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [funext_iff]

end SST.Penrose
