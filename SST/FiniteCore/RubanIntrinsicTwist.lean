import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# T054 — Thin limit of the torus twist integral

The angular integral is the candidate for the intrinsic twist of a torus
winding. Its identification with the geometric ribbon twist for general
winding numbers is a separate obligation.
-/

namespace SST.FiniteCore

open Filter MeasureTheory Set
open scoped Topology

/-- The proposed intrinsic twist integral, with no added framing turns. -/
noncomputable def torusNativeTwistIntegral (p q b : ℝ) : ℝ :=
  -(p * q) / (2 * Real.pi) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.sqrt (p ^ 2 * (1 + b * Real.cos (q * θ)) ^ 2 + q ^ 2 * b ^ 2))⁻¹

/-- For positive longitudinal winding, the thin limit of the proposed integral
is `-q`. The geometric winding problem uses integer labels. This limit holds
for any real `q`. -/
theorem torusNativeTwistIntegral_tendsto_thin {p q : ℝ} (hp : 0 < p) :
    Tendsto (torusNativeTwistIntegral p q) (𝓝[Set.Ioi 0] 0) (𝓝 (-q)) := by
  let speed (b θ : ℝ) :=
    Real.sqrt (p ^ 2 * (1 + b * Real.cos (q * θ)) ^ 2 + q ^ 2 * b ^ 2)
  have speed_zero (θ : ℝ) : speed 0 θ = p := by
    simp [speed, Real.sqrt_sq hp.le]
  have speed_lower {b : ℝ} (hb : |b| < 1 / 2) (θ : ℝ) : p / 2 ≤ speed b θ := by
    have hcos : |Real.cos (q * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hmul : |b * Real.cos (q * θ)| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) hcos
    have hradial : 1 / 2 ≤ 1 + b * Real.cos (q * θ) := by
      linarith [neg_abs_le (b * Real.cos (q * θ))]
    have hscaled : p / 2 ≤ p * (1 + b * Real.cos (q * θ)) := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hradial hp.le
    have hscaled_nonneg : 0 ≤ p * (1 + b * Real.cos (q * θ)) := by linarith
    have hradicand :
        0 ≤ p ^ 2 * (1 + b * Real.cos (q * θ)) ^ 2 + q ^ 2 * b ^ 2 := by
      positivity
    apply (Real.le_sqrt (by positivity) hradicand).2
    calc
      (p / 2) ^ 2 ≤ (p * (1 + b * Real.cos (q * θ))) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hscaled)
          (add_nonneg (show 0 ≤ p / 2 by positivity) hscaled_nonneg)]
      _ = p ^ 2 * (1 + b * Real.cos (q * θ)) ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hintegral : ContinuousAt (fun b : ℝ =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (speed b θ)⁻¹) 0 := by
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => (p / 2)⁻¹)
    · exact Eventually.of_forall fun b => by
        have h : Continuous (speed b) := by unfold speed; fun_prop
        exact h.measurable.inv.aestronglyMeasurable
    · have hsmall : ∀ᶠ b : ℝ in 𝓝 0, |b| < 1 / 2 :=
        (continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
          (by norm_num)
      filter_upwards [hsmall] with b hb
      exact ae_of_all _ fun θ _ => by
        rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact inv_anti₀ (by positivity) (speed_lower hb θ)
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun θ _ => by
        have h : Continuous (fun b => speed b θ) := by unfold speed; fun_prop
        exact h.continuousAt.inv₀ (by rw [speed_zero]; exact hp.ne')
  have hzero : torusNativeTwistIntegral p q 0 = -q := by
    change -(p * q) / (2 * Real.pi) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (speed 0 θ)⁻¹) = -q
    simp_rw [speed_zero]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hp.ne']
  have hcontinuous : ContinuousAt (torusNativeTwistIntegral p q) 0 :=
    continuousAt_const.mul hintegral
  rw [← hzero]
  exact hcontinuous.continuousWithinAt

end SST.FiniteCore
