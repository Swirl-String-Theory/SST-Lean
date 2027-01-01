import Research.Penrose.NormAdapter
import Mathlib.Tactic

/-! # The scalar normalization for P05 vertices and B–E fusion -/

namespace SST.Penrose

def reflectionSign (r : ℕ) : ℚ := (-1)^r

theorem reflectionSign_sq (r : ℕ) : reflectionSign r * reflectionSign r = 1 := by
  rw [reflectionSign, ← mul_pow]
  norm_num

theorem signed_fusion_ratio (b c d e : ℚ) (hb : b ≠ 0) (hd : d ≠ 0)
    (r p x : ℕ) :
    (reflectionSign r*c)/(reflectionSign (r+x)*b) *
      ((reflectionSign p*e)/(reflectionSign (p+x)*d)) = (c/b)*(e/d) := by
  have hx := reflectionSign_sq x
  have hnr : reflectionSign r ≠ 0 := by simp [reflectionSign]
  have hnp : reflectionSign p ≠ 0 := by simp [reflectionSign]
  have hnx : reflectionSign x ≠ 0 := by simp [reflectionSign]
  have hadd (a i : ℕ) : reflectionSign (a+i) = reflectionSign a * reflectionSign i :=
    pow_add _ _ _
  simp only [hadd]
  field_simp [hb, hd, hnr, hnp, hnx]
  linear_combination -(c * e) * hx

def fixedThetaFactorials (x y z : ℕ) : ℚ :=
  ((x.factorial * y.factorial * z.factorial * (x+y+z+1).factorial : ℕ) : ℚ) /
    (( (x+z).factorial * (x+y).factorial * (y+z).factorial : ℕ) : ℚ)

theorem fixedTheta_2_3_3 : fixedThetaFactorials 1 2 1 = 10/3 := by
  norm_num [fixedThetaFactorials, Nat.factorial_succ]

theorem fixedTheta_2_1_1 : fixedThetaFactorials 1 0 1 = 3 := by
  norm_num [fixedThetaFactorials, Nat.factorial_succ]

theorem fuse_rescale_cancel (b c d e α γ : ℚ) (ha : α ≠ 0) (hg : γ ≠ 0)
    (hb : b ≠ 0) (hd : d ≠ 0) :
    (α*γ*c)*e/((α*b)*(γ*d)) = c*e/(b*d) := by
  field_simp

end SST.Penrose
