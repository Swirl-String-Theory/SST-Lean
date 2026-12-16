import SST.FiniteCore.TorusTwistAsymptotics

/-! T059: conditional scalar geometry coefficients for the `(3,2)` torus. -/

namespace SST.FiniteCore

open scoped Interval

noncomputable section

/-- The scalar geometry diagnostic for the `(3,2)` winding. -/
def torus32GeometricAnomaly (b : ℝ) : ℝ :=
  (|torusNativeTwistIntegral 3 2 b| - 2) / 2

private theorem scalarTwist_nonpos {p b : ℝ} (hp : 0 < p) (hb : |b| < 1)
    {q : ℕ} (hq : q ≠ 0) : torusNativeTwistIntegral p q b ≤ 0 := by
  rw [torusNativeTwistIntegral_eq_angularMean hp hb hq]
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg q)) (by positivity)
  · apply intervalIntegral.integral_nonneg (by positivity)
    intro t _
    unfold torusTwistIntegrand
    positivity

/-- T055 gives the exact quadratic and quartic coefficients for the scalar
geometry diagnostic, together with the same explicit remainder constant. -/
theorem torus32GeometricAnomaly_fourthOrder_remainder {β b : ℝ}
    (hβ : β < 1) (hb : |b| ≤ β) :
    |torus32GeometricAnomaly b - (5 / 18 * b ^ 2 - 47 / 216 * b ^ 4)| ≤
      torusTwistRemainderConstant (2 / 3) β * |b| ^ 6 := by
  have h := torusNativeTwistIntegral_fourthOrder_remainder (p := 3) (q := 2)
    (by norm_num) hβ hb (by decide)
  have hTw := scalarTwist_nonpos (p := 3) (q := 2) (by norm_num) (hb.trans_lt hβ) (by decide)
  norm_num only [Nat.cast_ofNat] at h hTw
  unfold torus32GeometricAnomaly
  rw [abs_of_nonpos hTw]
  have hEq : (-torusNativeTwistIntegral 3 2 b - 2) / 2 -
      (5 / 18 * b ^ 2 - 47 / 216 * b ^ 4) =
      -(torusNativeTwistIntegral 3 2 b + 2 * torusTwistAverageFour (2 / 3) b) / 2 := by
    unfold torusTwistAverageFour
    ring
  rw [hEq, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linear_combination h

/-- The proposed leading-order identification is an explicit hypothesis.
Under it the coefficient of `x²` is exactly `-141/200`, with `x = α/π`
when comparing the model to the supplied QED series. -/
theorem torus32GeometricAnomaly_conditional_coefficients {β b x : ℝ}
    (hβ : β < 1) (hb : |b| ≤ β) (hLeading : b ^ 2 = 9 / 5 * x) :
    |torus32GeometricAnomaly b - (x / 2 - 141 / 200 * x ^ 2)| ≤
      torusTwistRemainderConstant (2 / 3) β * (9 / 5 * x) ^ 3 := by
  have h := torus32GeometricAnomaly_fourthOrder_remainder hβ hb
  have hCoeff : (5 / 18 * b ^ 2 - 47 / 216 * b ^ 4) =
      (x / 2 - 141 / 200 * x ^ 2) := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hLeading]
    ring
  have hSix : |b| ^ 6 = (9 / 5 * x) ^ 3 := by
    rw [← hLeading, ← sq_abs b]
    ring
  rwa [hCoeff, hSix] at h

/-- Exact rational comparison to the decimal benchmark supplied in the proof spec. -/
theorem torus32_conditional_coefficient_discrepancy :
    (-141 / 200 : ℝ) < -328478965579 / 1000000000000 := by norm_num

end
end SST.FiniteCore
