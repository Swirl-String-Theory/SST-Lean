import SST.FiniteCore.RubanAcceleration
import SST.FiniteCore.RubanFraming

/-!
# S2.2 — Ruban speed / acceleration / curvature certificates (RC6.4 §14)

Packages the speed lower bound and the Amendment D acceleration bound
(`RubanAcceleration.lean`) into an explicit curvature-ratio upper bound

```
rubanCurvatureBound R0 b t := ‖X_b''(t)‖ / ‖X_b'(t)‖²
```

For a space curve the Frenet curvature itself obeys `κ = ‖X' × X''‖ / ‖X'‖³ ≤
‖X''‖ / ‖X'‖²` (Cauchy–Schwarz on the cross product). `rubanCurvatureBound` is this
right-hand side, so it is always a valid upper bound for the true curvature. This file
only proves bounds on the ratio itself; it does **not** construct the Frenet frame or
claim the ratio equals `κ`, and — per RC6.4 — a curvature bound is *not* the metric reach
theorem (that is `RubanReach.lean`).
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace

/-- Vector speed lower bound `‖X_b'‖ ≥ 2(1-b) R0` (RC6.4 §14), combining the explicit
speed factor identity (`RubanFraming.lean`) with its `2(1-b)` lower bound. -/
theorem rubanVelocity_norm_ge {R0 b t : ℝ} (hR0 : 0 ≤ R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * (1 - b) * R0 ≤ ‖rubanVelocity R0 b t‖ := by
  rw [rubanVelocity_norm_eq_R0_speedFactor hR0]
  have hsf := rubanSpeedFactor_ge_two_one_sub (b := b) (t := t) hb0 hb1
  have hmul := mul_le_mul_of_nonneg_left hsf hR0
  nlinarith [hmul]

/-- Squared form of the speed lower bound, convenient for ratio estimates. -/
theorem rubanVelocity_norm_sq_ge {R0 b t : ℝ} (hR0 : 0 ≤ R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (2 * (1 - b) * R0) ^ 2 ≤ ‖rubanVelocity R0 b t‖ ^ 2 := by
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1.le
  have h0 : 0 ≤ 2 * (1 - b) * R0 := mul_nonneg (mul_nonneg (by norm_num) h1b) hR0
  have hvel := rubanVelocity_norm_ge (t := t) hR0 hb0 hb1
  have hmul := mul_self_le_mul_self h0 hvel
  simpa [pow_two] using hmul

/-- Curvature-ratio proxy `‖X_b''‖ / ‖X_b'‖²`. Upper-bounds the true Frenet curvature
`κ = ‖X_b' × X_b''‖ / ‖X_b'‖³` via Cauchy–Schwarz; not independently identified with `κ`
in this file. -/
noncomputable def rubanCurvatureBound (R0 b t : ℝ) : ℝ :=
  ‖rubanAcceleration R0 b t‖ / ‖rubanVelocity R0 b t‖ ^ 2

/-! ### Amendment D route: `‖X''‖ ≤ (4+15b) R0` -/

/-- Symbolic Amendment D curvature-ratio upper bound
`κ ≤ (4+15b) / (4(1-b)² R0)` for `0 ≤ b < 1`, `R0 > 0`. -/
theorem rubanCurvatureBound_le {R0 b t : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rubanCurvatureBound R0 b t ≤ (4 + 15 * b) / (4 * (1 - b) ^ 2 * R0) := by
  unfold rubanCurvatureBound
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hnum_nonneg : 0 ≤ (4 + 15 * b) * R0 := by positivity
  have hnum : ‖rubanAcceleration R0 b t‖ ≤ (4 + 15 * b) * R0 :=
    rubanAcceleration_norm_le_of_nonneg hR0.le hb0
  have hvelsq : (2 * (1 - b) * R0) ^ 2 ≤ ‖rubanVelocity R0 b t‖ ^ 2 :=
    rubanVelocity_norm_sq_ge hR0.le hb0 hb1
  have hdenom_pos : 0 < (2 * (1 - b) * R0) ^ 2 := by positivity
  have hratio := div_le_div₀ hnum_nonneg hnum hdenom_pos hvelsq
  have heq :
      (4 + 15 * b) * R0 / (2 * (1 - b) * R0) ^ 2 = (4 + 15 * b) / (4 * (1 - b) ^ 2 * R0) := by
    have hR0ne : R0 ≠ 0 := hR0.ne'
    field_simp
    ring
  rwa [heq] at hratio

/-- At the worst-case endpoint `b = 39/250 = 0.156` of the RC6.4 primary window, the
Amendment D symbolic bound evaluates to the exact rational `198125/89042`. -/
theorem ruban_curvature_D_window_coeff_eq :
    (4 + 15 * (39 / 250 : ℝ)) / (4 * (1 - (39 / 250 : ℝ)) ^ 2) = 198125 / 89042 := by
  norm_num

/-- Amendment D exact rational curvature certificate for the RC6.4 primary window
`3/20 ≤ b ≤ 39/250` (i.e. `0.150 ≤ b ≤ 0.156`): `κ ≤ (198125/89042) / R0`. The coefficient
`(4+15b)/(4(1-b)²)` increases with `b`, so the window maximum occurs at `b = 39/250`. -/
theorem rubanCurvatureBound_le_window_rational {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    rubanCurvatureBound R0 b t ≤ (198125 / 89042) / R0 := by
  have hb0 : 0 ≤ b := le_trans (by norm_num) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  have hsym := rubanCurvatureBound_le (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hcoeff : (4 + 15 * b) / (4 * (1 - b) ^ 2) ≤ 198125 / 89042 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hb_lo, hb_hi, sq_nonneg (b - 39 / 250),
      mul_nonneg (sub_nonneg.mpr hb_lo) (sub_nonneg.mpr hb_hi)]
  have hsplit : (4 + 15 * b) / (4 * (1 - b) ^ 2 * R0) = (4 + 15 * b) / (4 * (1 - b) ^ 2) / R0 := by
    rw [div_div]
  calc rubanCurvatureBound R0 b t
      ≤ (4 + 15 * b) / (4 * (1 - b) ^ 2 * R0) := hsym
    _ = (4 + 15 * b) / (4 * (1 - b) ^ 2) / R0 := hsplit
    _ ≤ (198125 / 89042 : ℝ) / R0 := div_le_div_of_nonneg_right hcoeff hR0.le

/-- Convenient rounded-up certificate `κ ≤ 2.2251 / R0` for the RC6.4 primary window. -/
theorem rubanCurvatureBound_le_window_certificate {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    rubanCurvatureBound R0 b t ≤ (2.2251 : ℝ) / R0 := by
  have hrat := rubanCurvatureBound_le_window_rational (R0 := R0) (b := b) (t := t) hR0 hb_lo hb_hi
  have hcoeff : (198125 / 89042 : ℝ) ≤ 2.2251 := by norm_num
  exact hrat.trans (div_le_div_of_nonneg_right hcoeff hR0.le)

/-! ### Fallback route: `‖X''‖ ≤ (4+22b) R0` (from `15 ≤ 22`) -/

/-- Fallback acceleration bound `‖X_b''‖ ≤ (4+22b) R0`, a loosening of the Amendment D
bound `(4+15b) R0` via `15 ≤ 22` (valid since `b ≥ 0`). Retained as an independent
certificate route if Amendment D's sharper bound were ever unavailable. -/
theorem rubanAcceleration_norm_le_fallback {R0 b t : ℝ} (hR0 : 0 ≤ R0) (hb0 : 0 ≤ b) :
    ‖rubanAcceleration R0 b t‖ ≤ (4 + 22 * b) * R0 := by
  have hD := rubanAcceleration_norm_le_of_nonneg (R0 := R0) (b := b) (t := t) hR0 hb0
  have hle : (4 + 15 * b) * R0 ≤ (4 + 22 * b) * R0 := by nlinarith [hb0, hR0]
  exact hD.trans hle

/-- Fallback symbolic curvature-ratio bound `κ ≤ (4+22b) / (4(1-b)² R0)`. -/
theorem rubanCurvatureBound_le_fallback {R0 b t : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    rubanCurvatureBound R0 b t ≤ (4 + 22 * b) / (4 * (1 - b) ^ 2 * R0) := by
  unfold rubanCurvatureBound
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hnum_nonneg : 0 ≤ (4 + 22 * b) * R0 := by positivity
  have hnum : ‖rubanAcceleration R0 b t‖ ≤ (4 + 22 * b) * R0 :=
    rubanAcceleration_norm_le_fallback hR0.le hb0
  have hvelsq : (2 * (1 - b) * R0) ^ 2 ≤ ‖rubanVelocity R0 b t‖ ^ 2 :=
    rubanVelocity_norm_sq_ge hR0.le hb0 hb1
  have hdenom_pos : 0 < (2 * (1 - b) * R0) ^ 2 := by positivity
  have hratio := div_le_div₀ hnum_nonneg hnum hdenom_pos hvelsq
  have heq :
      (4 + 22 * b) * R0 / (2 * (1 - b) * R0) ^ 2 = (4 + 22 * b) / (4 * (1 - b) ^ 2 * R0) := by
    have hR0ne : R0 ≠ 0 := hR0.ne'
    field_simp
    ring
  rwa [heq] at hratio

/-- Fallback window certificate: at `b = 39/250`, `(4+22b)/(4(1-b)²) ≈ 2.60832`, so
`κ ≤ 2.60832/R0`, with conservative rounded certificate `κ ≤ 2.7/R0`. -/
theorem rubanCurvatureBound_le_fallback_window_certificate {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    rubanCurvatureBound R0 b t ≤ (2.7 : ℝ) / R0 := by
  have hb0 : 0 ≤ b := le_trans (by norm_num) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  have hsym := rubanCurvatureBound_le_fallback (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hcoeff : (4 + 22 * b) / (4 * (1 - b) ^ 2) ≤ (2.7 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hb_lo, hb_hi, sq_nonneg (b - 39 / 250),
      mul_nonneg (sub_nonneg.mpr hb_lo) (sub_nonneg.mpr hb_hi)]
  have hsplit : (4 + 22 * b) / (4 * (1 - b) ^ 2 * R0) = (4 + 22 * b) / (4 * (1 - b) ^ 2) / R0 := by
    rw [div_div]
  calc rubanCurvatureBound R0 b t
      ≤ (4 + 22 * b) / (4 * (1 - b) ^ 2 * R0) := hsym
    _ = (4 + 22 * b) / (4 * (1 - b) ^ 2) / R0 := hsplit
    _ ≤ (2.7 : ℝ) / R0 := div_le_div_of_nonneg_right hcoeff hR0.le

/-- RC6.4 §14 status: Amendment D and fallback curvature certificates are both closed. -/
def rubanS2CurvatureStatus : String :=
  "S2.2_CURVATURE_CERTIFICATES_D_AND_FALLBACK_CLOSED"

theorem rubanS2CurvatureStatus_recorded :
    rubanS2CurvatureStatus = "S2.2_CURVATURE_CERTIFICATES_D_AND_FALLBACK_CLOSED" :=
  rfl

end SST.FiniteCore
