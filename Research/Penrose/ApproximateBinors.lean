import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! # Relative errors of approximately equal normalized binors -/

namespace SST.Penrose

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def RelError (x y : E) (ε : ℝ) : Prop :=
  0 < ‖y‖ ∧ ‖x - y‖ ≤ ε * ‖y‖

theorem approx_reverse_bound {x y : E} {ε : ℝ} (h : RelError x y ε) (he : ε < 1) :
    RelError y x (ε / (1 - ε)) := by
  have hg : 0 ≤ ε := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h.2) h.1
  have hl : (1 - ε) * ‖y‖ ≤ ‖x‖ := by
    have htriangle : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-x) x
    rw [norm_sub_rev] at htriangle
    linarith [h.2]
  refine ⟨lt_of_lt_of_le (mul_pos (by linarith) h.1) hl, ?_⟩
  rw [norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_right h.2 (by linarith)).trans (by nlinarith [mul_le_mul_of_nonneg_left hl hg])

theorem approx_trans_bound {x y z : E} {ε δ : ℝ}
    (hxy : RelError x y ε) (hyz : RelError y z δ) :
    RelError x z (ε * (1 + δ) + δ) := by
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hxy.2) hxy.1
  have hnorm : ‖y‖ ≤ (1 + δ) * ‖z‖ := by
    have h := norm_add_le (y-z) z
    rw [sub_add_cancel] at h
    linarith [hyz.2]
  refine ⟨hyz.1, ?_⟩
  calc
    ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε * ‖y‖ + δ * ‖z‖ := add_le_add hxy.2 hyz.2
    _ ≤ ε * ((1+δ)*‖z‖) + δ * ‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hnorm he) le_rfl
    _ = _ := by ring

theorem approx_comp_bound (f : E → F) {x y : E} {ε κ : ℝ}
    (h : RelError x y ε) (hκ : 0 ≤ κ)
    (hf : ‖f x - f y‖ ≤ κ * ‖x-y‖) :
    ‖f x - f y‖ ≤ κ * ε * ‖y‖ := by
  calc
    _ ≤ κ * ‖x-y‖ := hf
    _ ≤ κ * (ε * ‖y‖) := mul_le_mul_of_nonneg_left h.2 hκ
    _ = _ := by ring

theorem approx_add_of_nonCancellation {x y u v : E} {ε δ η : ℝ}
    (hxy : RelError x y ε) (huv : RelError u v δ) (hη : 0 < η)
    (hnc : η * (‖y‖ + ‖v‖) ≤ ‖y + v‖) :
    RelError (x + u) (y + v) (max ε δ / η) := by
  have hmax : 0 ≤ max ε δ :=
    (nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hxy.2) hxy.1).trans (le_max_left _ _)
  refine ⟨lt_of_lt_of_le (mul_pos hη (add_pos hxy.1 huv.1)) hnc, ?_⟩
  rw [show x+u-(y+v) = (x-y)+(u-v) by abel,
    div_mul_eq_mul_div, le_div_iff₀ hη]
  have h : ‖(x-y)+(u-v)‖ ≤ max ε δ * (‖y‖+‖v‖) := by
    calc
      _ ≤ ‖x-y‖ + ‖u-v‖ := norm_add_le _ _
      _ ≤ ε*‖y‖ + δ*‖v‖ := add_le_add hxy.2 huv.2
      _ ≤ max ε δ * ‖y‖ + max ε δ * ‖v‖ := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right h hη.le).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hnc hmax])

theorem near_unit_of_real_inner {x y : E} [InnerProductSpace ℝ E]
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {δ : ℝ} (h : 1 - δ ≤ inner ℝ x y) :
    ‖x-y‖ ^ 2 ≤ 2 * δ := by
  rw [norm_sub_sq_real, hx, hy]
  linarith

end SST.Penrose
