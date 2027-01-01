import Research.Penrose.FiniteDirections
import Research.Penrose.DirectionGram
import Mathlib.Tactic

/-! # The spin geometry normalization and ordered determinant bounds -/

open scoped BigOperators Matrix

namespace SST.Penrose

noncomputable section

def casimirDot (j k r : ℝ) : ℝ := (r*(r+1)-j*(j+1)-k*(k+1))/2

theorem casimirDot_lowest (j k : ℝ) : casimirDot j k (k-j) = -j*(k+1) := by
  unfold casimirDot
  ring

theorem casimirDot_highest (j k : ℝ) : casimirDot j k (j+k) = j*k := by
  unfold casimirDot
  ring

theorem casimirDot_true_norm {j k r : ℝ} (hj : 0 ≤ j) (hjk : j ≤ k)
    (hl : k-j ≤ r) (hu : r ≤ j+k) :
    |casimirDot j k r| ≤ j*(k+1) ∧ |casimirDot j k (k-j)| = j*(k+1) := by
  have hr : 0 ≤ r := (sub_nonneg.mpr hjk).trans hl
  have hk : 0 ≤ k := hj.trans hjk
  have h₁ : (k-j)*(k-j+1) ≤ r*(r+1) :=
    mul_le_mul hl (by linarith) (by linarith) hr
  have h₂ : r*(r+1) ≤ (j+k)*(j+k+1) :=
    mul_le_mul hu (by linarith) (by linarith) (add_nonneg hj hk)
  have hn : 0 ≤ j*(k+1) := mul_nonneg hj (by linarith)
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · unfold casimirDot
    nlinarith only [h₁]
  · unfold casimirDot
    nlinarith only [h₂, hj]
  · rw [casimirDot_lowest, neg_mul, abs_neg, abs_of_nonneg hn]

theorem commonSpinGram_positive {ι σ : Type*} [Fintype ι] [Fintype σ]
    (carrier : Matrix σ ι ℝ) : (carrierᴴ * carrier).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self carrier

theorem spin_geometry_minor_bound {detG ordered : ℝ} {δ scale : ℝ}
    (hprod : |detG-ordered| ≤ 96*δ) (hswap : |ordered| ≤ 7776/scale) :
    |detG| ≤ 96*δ+7776/scale := by
  calc
    |detG| = |(detG-ordered)+ordered| := by rw [sub_add_cancel]
    _ ≤ |detG-ordered|+|ordered| := abs_add_le _ _
    _ ≤ _ := add_le_add hprod hswap

private theorem bounded_absolute_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (b : ℝ)
    (h : ∀ i, |f i| ≤ b) : |∑ i, f i| ≤ Fintype.card ι * b := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem spin_geometry_minor_from_local_errors (linearError : Fin 24 → ℝ)
    (commuteError : Fin 24 → Fin 81 → ℝ) (δ scale : ℝ)
    (hprod : ∀ p, |linearError p| ≤ 4*δ)
    (hswap : ∀ p k, |commuteError p k| ≤ 4/scale) :
    |(∑ p, linearError p)+(∑ p, ∑ k, commuteError p k)| ≤ 96*δ+7776/scale := by
  have hl := bounded_absolute_sum linearError (4*δ) hprod
  have hc := bounded_absolute_sum (fun p => ∑ k, commuteError p k) (81*(4/scale))
    (fun p => by simpa using bounded_absolute_sum (commuteError p) (4/scale) (hswap p))
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hl hc
  calc
    _ ≤ |∑ p, linearError p| + |∑ p, ∑ k, commuteError p k| := abs_add_le _ _
    _ ≤ (24 : ℝ)*(4*δ) + 24*(81*(4/scale)) := add_le_add hl hc
    _ = _ := by ring

theorem ordered_product_telescope {R : Type*} [NormedAddCommGroup R]
    (partialValue : ℕ → R) (error : ℕ → ℝ)
    (hstep : ∀ i, ‖partialValue (i+1)-partialValue i‖ ≤ error i) (n : ℕ) :
    ‖partialValue n-partialValue 0‖ ≤ ∑ i ∈ Finset.range n, error i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ ‖partialValue (n+1)-partialValue n‖+‖partialValue n-partialValue 0‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ error n + ∑ i ∈ Finset.range n, error i := add_le_add (hstep n) ih
      _ = _ := add_comm _ _

theorem principal_fourth_eigenvalue_bound {a b c d elementary limit : ℝ}
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : d ≤ b) (hc : d ≤ c)
    (he : a*b*c*d ≤ elementary) (hl : elementary ≤ limit) : d^4 ≤ limit := by
  have h₁ : d*d ≤ a*b := mul_le_mul ha hb hd (hd.trans ha)
  have h₂ : d*d*d ≤ a*b*c := mul_le_mul h₁ hc hd (mul_nonneg (hd.trans ha) (hd.trans hb))
  have h₃ : d*d*d*d ≤ a*b*c*d := mul_le_mul_of_nonneg_right h₂ hd
  calc
    d^4 = d*d*d*d := by ring
    _ ≤ _ := (h₃.trans he).trans hl

end
end SST.Penrose
