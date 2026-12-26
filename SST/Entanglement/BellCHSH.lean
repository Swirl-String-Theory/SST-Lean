import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Group.AddCircle
import SST.Entanglement.BipartiteStates

/-! Classical and singlet CHSH comparisons (SST_T095). -/

namespace SST.Entanglement

open MeasureTheory
open scoped Matrix ComplexConjugate

noncomputable section

def chsh (e00 e01 e10 e11 : ℝ) : ℝ := e00 + e01 + e10 - e11

theorem classicalCHSH_pointwise {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |chsh (a₀*b₀) (a₀*b₁) (a₁*b₀) (a₁*b₁)| ≤ 2 := by
  have hB : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rcases abs_le.mp hb₀ with ⟨hl₀, hu₀⟩
    rcases abs_le.mp hb₁ with ⟨hl₁, hu₁⟩
    rcases le_total 0 (b₀ + b₁) with hsum | hsum <;>
      rcases le_total 0 (b₀ - b₁) with hdiff | hdiff <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hsum, hdiff] <;> linarith
  rw [show chsh (a₀*b₀) (a₀*b₁) (a₁*b₀) (a₁*b₁) =
    a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) by unfold chsh; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha₀)
    (mul_le_of_le_one_left (abs_nonneg _) ha₁)).trans hB

theorem classicalCHSH_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a₀ a₁ b₀ b₁ : Ω → ℝ)
    (ha₀ : ∀ᵐ w ∂μ, |a₀ w| ≤ 1) (ha₁ : ∀ᵐ w ∂μ, |a₁ w| ≤ 1)
    (hb₀ : ∀ᵐ w ∂μ, |b₀ w| ≤ 1) (hb₁ : ∀ᵐ w ∂μ, |b₁ w| ≤ 1)
    (hi00 : Integrable (fun w => a₀ w * b₀ w) μ)
    (hi01 : Integrable (fun w => a₀ w * b₁ w) μ)
    (hi10 : Integrable (fun w => a₁ w * b₀ w) μ)
    (hi11 : Integrable (fun w => a₁ w * b₁ w) μ) :
    |chsh (∫ w, a₀ w * b₀ w ∂μ) (∫ w, a₀ w * b₁ w ∂μ)
      (∫ w, a₁ w * b₀ w ∂μ) (∫ w, a₁ w * b₁ w ∂μ)| ≤ 2 := by
  let f w := chsh (a₀ w*b₀ w) (a₀ w*b₁ w) (a₁ w*b₀ w) (a₁ w*b₁ w)
  have hfi : Integrable f μ := ((hi00.add hi01).add hi10).sub hi11
  have hpt : ∀ᵐ w ∂μ, |f w| ≤ 2 := by
    filter_upwards [ha₀, ha₁, hb₀, hb₁] with w h₀ h₁ h₂ h₃
    exact classicalCHSH_pointwise h₀ h₁ h₂ h₃
  have hlin : (∫ w, f w ∂μ) = chsh (∫ w, a₀ w*b₀ w ∂μ) (∫ w, a₀ w*b₁ w ∂μ)
      (∫ w, a₁ w*b₀ w ∂μ) (∫ w, a₁ w*b₁ w ∂μ) := by
    unfold f chsh
    change (∫ w, ((((fun x => a₀ x * b₀ x) + (fun x => a₀ x * b₁ x)) +
      (fun x => a₁ x * b₀ x)) - (fun x => a₁ x * b₁ x)) w ∂μ) = _
    rw [integral_sub' ((hi00.add hi01).add hi10) hi11, integral_add' (hi00.add hi01) hi10,
      integral_add' hi00 hi01]
  rw [← hlin]
  calc
    _ ≤ ∫ w, |f w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, (2 : ℝ) ∂μ := integral_mono_ae hfi.abs (integrable_const _) hpt
    _ = 2 := by simp

/-- Expectation of the tensor Pauli observable in the normalized T077 singlet.
The denominator two is the squared norm of the T077 singlet representative. -/
def singletCorrelation (a b : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, conj (SST.spinSinglet i j) *
    (∑ k : Fin 2, ∑ l : Fin 2, SST.pauliVec a i k * SST.pauliVec b j l *
      SST.spinSinglet k l)).re / 2

theorem singletCorrelation_eq (a b : Fin 3 → ℝ) :
    singletCorrelation a b = -(∑ i, a i * b i) := by
  simp [singletCorrelation, SST.spinSinglet, SST.slaterTwoBody, SST.spinUp, SST.spinDown,
    SST.pauliVec, Fin.sum_univ_two, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]

theorem singletCHSH_violation :
    let a₀ : Fin 3 → ℝ := ![1, 0, 0]
    let a₁ : Fin 3 → ℝ := ![0, 0, 1]
    let b₀ : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]
    let b₁ : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹]
    |chsh (singletCorrelation a₀ b₀) (singletCorrelation a₀ b₁)
      (singletCorrelation a₁ b₀) (singletCorrelation a₁ b₁)| = 2 * Real.sqrt 2 ∧
      2 * Real.sqrt 2 > 2 := by
  dsimp only
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have heq : -(1 / Real.sqrt 2) + -(1 / Real.sqrt 2) +
      -(1 / Real.sqrt 2) - 1 / Real.sqrt 2 = -(2 * Real.sqrt 2) := by
    field_simp [hp.ne']
    nlinarith
  constructor
  · simp [singletCorrelation_eq, chsh, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, ← one_div]
    rw [heq, abs_neg, abs_of_pos (by positivity)]
  · nlinarith

def triangularCorrelation (angle : ℝ) : ℝ := 1 - 2 * |angle| / Real.pi

private theorem phaseCircle_antipode (x : AddCircle (2 * Real.pi)) :
    ‖x + (Real.pi : AddCircle (2 * Real.pi))‖ = Real.pi - ‖x‖ := by
  let p := 2 * Real.pi
  obtain ⟨z⟩ := x
  change ‖(z : AddCircle p) + (Real.pi : AddCircle p)‖ = Real.pi - ‖(z : AddCircle p)‖
  have hp : 0 < p := Real.two_pi_pos
  have hhalf : |p| / 2 = Real.pi := by rw [abs_of_pos hp]; dsimp [p]; ring
  let n := round (p⁻¹ * z)
  let r := z - (n : ℝ) * p
  have hnorm : ‖(z : AddCircle p)‖ = |r| := AddCircle.norm_eq p
  have hrs : |r| ≤ Real.pi := by
    rw [← hnorm, ← hhalf]
    exact AddCircle.norm_le_half_period p hp.ne'
  have hr : (r : AddCircle p) = (z : AddCircle p) := by
    change (↑(z - (n : ℝ) * p) : AddCircle p) = _
    rw [← zsmul_eq_mul, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period,
      zsmul_zero, sub_zero]
  rw [hnorm, ← hr, ← AddCircle.coe_add]
  rcases le_total 0 r with hnon | hnon
  · have hh : (↑(r + Real.pi) : AddCircle p) = (↑(r - Real.pi) : AddCircle p) := by
      rw [show r + Real.pi = (r - Real.pi) + p by dsimp [p]; ring, AddCircle.coe_add_period]
    have hb : |r - Real.pi| ≤ |p| / 2 := by
      rw [hhalf]
      exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hrs).2, Real.pi_pos]⟩
    rw [hh, (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 hb, abs_of_nonneg hnon,
      abs_of_nonpos (by linarith [(abs_le.mp hrs).2])]
    ring
  · have hb : |r + Real.pi| ≤ |p| / 2 := by
      rw [hhalf]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hrs).1, Real.pi_pos], by linarith⟩
    rw [(AddCircle.norm_coe_eq_abs_iff p hp.ne').2 hb, abs_of_nonpos hnon,
      abs_of_nonneg (by linarith [(abs_le.mp hrs).1])]
    ring

/-- The geodesic version of the triangular kernel obeys the classical ceiling
at all four measurement settings, with antipodes giving the lower bound. -/
theorem triangularCHSH_bound (a₀ a₁ b₀ b₁ : AddCircle (2 * Real.pi)) :
    let c x y := 1 - 2 * ‖x - y‖ / Real.pi
    |chsh (c a₀ b₀) (c a₀ b₁) (c a₁ b₀) (c a₁ b₁)| ≤ 2 := by
  let c (x y : AddCircle (2 * Real.pi)) := 1 - 2 * ‖x - y‖ / Real.pi
  change |chsh (c a₀ b₀) (c a₀ b₁) (c a₁ b₀) (c a₁ b₁)| ≤ 2
  have up (u v : AddCircle (2 * Real.pi)) : chsh (c u b₀) (c u b₁) (c v b₀) (c v b₁) ≤ 2 := by
    have h : ‖v - b₁‖ ≤ ‖v - b₀‖ + ‖u - b₀‖ + ‖u - b₁‖ := by
      calc
        _ = ‖((v - b₀) + (-(u - b₀))) + (u - b₁)‖ := by congr 1; abel
        _ ≤ ‖(v - b₀) + (-(u - b₀))‖ + ‖u - b₁‖ := norm_add_le ..
        _ ≤ _ := by gcongr; exact (norm_add_le ..).trans_eq (by rw [norm_neg])
    unfold c chsh
    apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    field_simp [Real.pi_ne_zero]
    linarith
  have anti (x y : AddCircle (2 * Real.pi)) : c (x + (Real.pi : AddCircle _)) y = -c x y := by
    unfold c
    rw [show x + (Real.pi : AddCircle _) - y = (x - y) + (Real.pi : AddCircle _) by abel,
      phaseCircle_antipode]
    field_simp [Real.pi_ne_zero]
    ring
  refine abs_le.mpr ⟨?_, up a₀ a₁⟩
  have h := up (a₀ + (Real.pi : AddCircle _)) (a₁ + (Real.pi : AddCircle _))
  simp only [anti, chsh] at h ⊢
  linarith

/-- The triangular threshold-readout kernel differs from the cosine kernel. -/
theorem triangularCorrelation_ne_cos : triangularCorrelation ≠ Real.cos := by
  intro h
  have hh := congrFun h (Real.pi / 3)
  rw [triangularCorrelation, abs_of_pos (by positivity), Real.cos_pi_div_three] at hh
  field_simp [Real.pi_ne_zero] at hh
  nlinarith [Real.pi_pos]

/-- At the singlet CHSH angles, the triangular model attains its classical ceiling. -/
theorem triangularCHSH_standard_angles :
    |chsh (triangularCorrelation (Real.pi / 4)) (triangularCorrelation (Real.pi / 4))
      (triangularCorrelation (Real.pi / 4)) (triangularCorrelation (3 * Real.pi / 4))| = 2 := by
  have h₁ : triangularCorrelation (Real.pi / 4) = 1/2 := by
    rw [triangularCorrelation, abs_of_pos (by positivity)]
    field_simp [Real.pi_ne_zero]
    norm_num
  have h₃ : triangularCorrelation (3 * Real.pi / 4) = -(1/2) := by
    rw [triangularCorrelation, abs_of_pos (by positivity)]
    field_simp [Real.pi_ne_zero]
    norm_num
  norm_num [h₁, h₃, chsh]

theorem visibility_violation_iff {a : ℝ} (ha : 0 ≤ a) :
    |-(a * (2 * Real.sqrt 2))| > 2 ↔ a > 1 / Real.sqrt 2 := by
  have hp : 0 < Real.sqrt 2 := by positivity
  rw [abs_neg, abs_of_nonneg (by positivity), gt_iff_lt, gt_iff_lt,
    div_lt_iff₀ hp]
  constructor <;> intro h <;> linarith

end
end SST.Entanglement
