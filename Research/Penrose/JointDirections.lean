import Research.Penrose.DirectionGram
import Mathlib.Tactic

/-! # Finite shared directional witnesses and orientation bounds -/

open scoped BigOperators Matrix

namespace SST.Penrose

theorem pair_direction_moment_bound (t r first second var err : ℝ)
    (hfirst : first=r*t) (hsecond : second ≤ var+t^2+err)
    (hr : r ≤ 1) (ht : t^2 ≤ 9) :
    second-2*t*first+t^2 ≤ var+err+18*(1-r) := by
  rw [hfirst]
  nlinarith only [hsecond, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)]

theorem exists_directionGram_near {Ω ι π : Type*} [Fintype Ω] [Fintype ι] [Fintype π]
    (directions : Ω → Matrix (Fin 3) ι ℝ)
    (hunit : ∀ w i, ∑ k, directions w k i ^ 2 = 1)
    (source target : π → ι) (desired bound : π → ℝ)
    (mass : Ω → ℝ) (hm : ∀ w, 0 ≤ mass w) (hprob : ∑ w, mass w = 1)
    (hmoment : ∀ p, ∑ w, mass w *
      (((directions w)ᵀ*directions w) (source p) (target p) - desired p)^2 ≤ bound p) :
    ∃ G : Matrix ι ι ℝ, DirectionGramRealizable G ∧
      ∑ p, (G (source p) (target p)-desired p)^2 ≤ ∑ p, bound p := by
  classical
  let loss : Ω → ℝ := fun w => ∑ p, (((directions w)ᵀ*directions w)
    (source p) (target p) - desired p)^2
  have hne : (Finset.univ : Finset Ω).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hprob
    norm_num at hprob
  obtain ⟨w, _, hmin⟩ := Finset.exists_min_image Finset.univ loss hne
  refine ⟨(directions w)ᵀ*directions w, ⟨directions w, rfl, hunit w⟩, ?_⟩
  change loss w ≤ _
  calc
    loss w = ∑ z, mass z * loss w := by rw [← Finset.sum_mul, hprob, one_mul]
    _ ≤ ∑ z, mass z * loss z := Finset.sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (hmin z hz) (hm z)
    _ ≤ ∑ p, bound p := by
      simp only [loss, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun p _ => hmoment p

theorem exchange_relative_square (second mean : ℚ) :
    second/4 - (mean/2)^2 = (second-mean^2)/4 := by ring

theorem latent_shared_gap (μ second : ℚ) (h₀ : 0 < μ) (h₁ : μ < 1) :
    second/μ-(μ-second)/(1-μ) = (second-μ^2)/(μ*(1-μ)) := by
  have hμ : μ ≠ 0 := ne_of_gt h₀
  have hc : 1-μ ≠ 0 := by linarith
  field_simp
  ring

theorem triple_robertson_bound (j q v w : ℝ) (z : ℂ) (hj : 0 ≤ j)
    (hq : q=2*j*z.im) (hc : ‖z‖ ≤ Real.sqrt (v*w)) :
    |q| ≤ 2*j*Real.sqrt (v*w) := by
  rw [hq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*j)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hc) (by positivity)

end SST.Penrose
