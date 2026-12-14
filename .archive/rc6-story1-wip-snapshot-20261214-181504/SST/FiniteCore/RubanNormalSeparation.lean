import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import SST.FiniteCore.RubanAnalytic
import SST.FiniteCore.RubanFraming
import SST.FiniteCore.RubanFrameOrthonormal

/-!
# S1.2 — Explicit normal separation / safeRadius (RC6.3)

Conservative admissible normal radius covering **all** normal directions (not only
the native outward torus normal). Shared prerequisite for twisted ribbons (S1.3)
and later RC6.4 reach; does **not** claim the full metric reach theorem.
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace

/-- Conservative analytical safe radius (RC6.3 candidate, to be proved admissible). -/
noncomputable def rubanSafeRadius (R0 b : ℝ) : ℝ :=
  R0 * min (b / 2) ((1 - b) ^ 2 / 10)

theorem rubanSafeRadius_pos {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < rubanSafeRadius R0 b := by
  have h1 : 0 < b / 2 := half_pos hb0
  have h2 : 0 < (1 - b) ^ 2 / 10 := by
    have : 0 < 1 - b := sub_pos.mpr hb1
    positivity
  have hmin : 0 < min (b / 2) ((1 - b) ^ 2 / 10) := lt_min h1 h2
  simpa [rubanSafeRadius] using mul_pos hR0 hmin

theorem rubanSafeRadius_le_half_b {R0 b : ℝ} (hR0 : 0 ≤ R0) :
    rubanSafeRadius R0 b ≤ R0 * (b / 2) := by
  simp only [rubanSafeRadius]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hR0

theorem rubanSafeRadius_le_quad {R0 b : ℝ} (hR0 : 0 ≤ R0) :
    rubanSafeRadius R0 b ≤ R0 * ((1 - b) ^ 2 / 10) := by
  simp only [rubanSafeRadius]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hR0

/-- Planar radius factor `r(t) = 1 + b cos(3t)`. -/
noncomputable def rubanPlanarRadiusFactor (b t : ℝ) : ℝ :=
  1 + b * Real.cos (3 * t)

theorem rubanPlanarRadiusFactor_pos {b t : ℝ} (hb : |b| < 1) :
    0 < rubanPlanarRadiusFactor b t :=
  ruban_radius_factor_pos (b := b) (t := t) hb

/-- Polar chord identity in the plane. -/
theorem rubanPolarChord_sq (r q u v : ℝ) :
    (r * Real.cos u - q * Real.cos v) ^ 2 + (r * Real.sin u - q * Real.sin v) ^ 2 =
      (r - q) ^ 2 + 2 * r * q * (1 - Real.cos (u - v)) := by
  rw [Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq u + q ^ 2 * Real.sin_sq_add_cos_sq v

theorem one_sub_cos_eq_two_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  set φ := θ / 2 with hφ
  have hθ : θ = 2 * φ := by simp [hφ]; ring
  rw [hθ]
  have hcos : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have hsin : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  calc
    1 - Real.cos (2 * φ)
        = 1 - (2 * Real.cos φ ^ 2 - 1) := by rw [hcos]
      _ = 2 * (1 - Real.cos φ ^ 2) := by ring
      _ = 2 * Real.sin φ ^ 2 := by
          have : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by linarith [hsin]
          rw [this]

/-- Exact squared chord of the analytic Ruban centerline (parameter difference `s - t`). -/
theorem rubanCenterline_norm_sq_diff (R0 b s t : ℝ) :
    ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 =
      R0 ^ 2 *
        ((rubanPlanarRadiusFactor b s - rubanPlanarRadiusFactor b t) ^ 2 +
          2 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
            (1 - Real.cos (2 * (s - t))) +
          b ^ 2 * (Real.sin (3 * s) - Real.sin (3 * t)) ^ 2) := by
  let rs := rubanPlanarRadiusFactor b s
  let rt := rubanPlanarRadiusFactor b t
  have hx :
      (rubanCenterline R0 b s - rubanCenterline R0 b t) 0 =
        R0 * (rs * Real.cos (2 * s) - rt * Real.cos (2 * t)) := by
    simp [rs, rt, rubanCenterline_x, rubanPlanarRadiusFactor, PiLp.sub_apply]
    ring
  have hy :
      (rubanCenterline R0 b s - rubanCenterline R0 b t) 1 =
        R0 * (rs * Real.sin (2 * s) - rt * Real.sin (2 * t)) := by
    simp [rs, rt, rubanCenterline_y, rubanPlanarRadiusFactor, PiLp.sub_apply]
    ring
  have hz :
      (rubanCenterline R0 b s - rubanCenterline R0 b t) 2 =
        R0 * (b * Real.sin (3 * s) - b * Real.sin (3 * t)) := by
    simp [rubanCenterline_z, PiLp.sub_apply]
    ring
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx, hy, hz]
  simp only [Real.norm_eq_abs, sq_abs]
  have hxy :
      (R0 * (rs * Real.cos (2 * s) - rt * Real.cos (2 * t))) ^ 2 +
          (R0 * (rs * Real.sin (2 * s) - rt * Real.sin (2 * t))) ^ 2 =
        R0 ^ 2 * ((rs - rt) ^ 2 + 2 * rs * rt * (1 - Real.cos (2 * (s - t)))) := by
    have := rubanPolarChord_sq rs rt (2 * s) (2 * t)
    have hangle : 2 * s - 2 * t = 2 * (s - t) := by ring
    calc
      (R0 * (rs * Real.cos (2 * s) - rt * Real.cos (2 * t))) ^ 2 +
            (R0 * (rs * Real.sin (2 * s) - rt * Real.sin (2 * t))) ^ 2
          = R0 ^ 2 *
              ((rs * Real.cos (2 * s) - rt * Real.cos (2 * t)) ^ 2 +
                (rs * Real.sin (2 * s) - rt * Real.sin (2 * t)) ^ 2) := by ring
        _ = R0 ^ 2 * ((rs - rt) ^ 2 + 2 * rs * rt * (1 - Real.cos (2 * s - 2 * t))) := by
            rw [this]
        _ = R0 ^ 2 * ((rs - rt) ^ 2 + 2 * rs * rt * (1 - Real.cos (2 * (s - t)))) := by
            rw [hangle]
  have hz' :
      (R0 * (b * Real.sin (3 * s) - b * Real.sin (3 * t))) ^ 2 =
        R0 ^ 2 * (b ^ 2 * (Real.sin (3 * s) - Real.sin (3 * t)) ^ 2) := by
    ring
  rw [hxy, hz']
  ring

/-- Rewrite the planar `(1-cos(2d))` term as `2 sin²(d)`. -/
theorem rubanCenterline_norm_sq_diff_sin (R0 b s t : ℝ) :
    ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 =
      R0 ^ 2 *
        ((rubanPlanarRadiusFactor b s - rubanPlanarRadiusFactor b t) ^ 2 +
          4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
            Real.sin (s - t) ^ 2 +
          b ^ 2 * (Real.sin (3 * s) - Real.sin (3 * t)) ^ 2) := by
  have h := rubanCenterline_norm_sq_diff R0 b s t
  have hcos := one_sub_cos_eq_two_sin_sq (2 * (s - t))
  have hhalf : (2 * (s - t)) / 2 = s - t := by ring
  rw [h, hcos, hhalf]
  ring

/-- Radius and vertical chord terms collapse to `4 b² sin²(3(s-t)/2)`. -/
theorem rubanRadiusVertical_chord_sq (b s t : ℝ) :
    (rubanPlanarRadiusFactor b s - rubanPlanarRadiusFactor b t) ^ 2 +
        b ^ 2 * (Real.sin (3 * s) - Real.sin (3 * t)) ^ 2 =
      4 * b ^ 2 * Real.sin (3 * (s - t) / 2) ^ 2 := by
  have hrs :
      rubanPlanarRadiusFactor b s - rubanPlanarRadiusFactor b t =
        b * (Real.cos (3 * s) - Real.cos (3 * t)) := by
    simp [rubanPlanarRadiusFactor]; ring
  have hcos := Real.cos_sub_cos (3 * s) (3 * t)
  have hsin := Real.sin_sub_sin (3 * s) (3 * t)
  have hhalf : (3 * s - 3 * t) / 2 = 3 * (s - t) / 2 := by ring
  have htrig := Real.sin_sq_add_cos_sq ((3 * s + 3 * t) / 2)
  rw [hrs]
  calc
    (b * (Real.cos (3 * s) - Real.cos (3 * t))) ^ 2 +
          b ^ 2 * (Real.sin (3 * s) - Real.sin (3 * t)) ^ 2
        = b ^ 2 *
            ((Real.cos (3 * s) - Real.cos (3 * t)) ^ 2 +
              (Real.sin (3 * s) - Real.sin (3 * t)) ^ 2) := by
          ring
      _ = b ^ 2 *
            ((-2 * Real.sin ((3 * s + 3 * t) / 2) *
                Real.sin ((3 * s - 3 * t) / 2)) ^ 2 +
              (2 * Real.sin ((3 * s - 3 * t) / 2) *
                Real.cos ((3 * s + 3 * t) / 2)) ^ 2) := by
          rw [hcos, hsin]
      _ = b ^ 2 *
            (4 * Real.sin ((3 * s + 3 * t) / 2) ^ 2 *
                Real.sin ((3 * s - 3 * t) / 2) ^ 2 +
              4 * Real.cos ((3 * s + 3 * t) / 2) ^ 2 *
                Real.sin ((3 * s - 3 * t) / 2) ^ 2) := by
          ring
      _ = 4 * b ^ 2 * Real.sin ((3 * s - 3 * t) / 2) ^ 2 *
            (Real.sin ((3 * s + 3 * t) / 2) ^ 2 +
              Real.cos ((3 * s + 3 * t) / 2) ^ 2) := by
          ring
      _ = 4 * b ^ 2 * Real.sin ((3 * s - 3 * t) / 2) ^ 2 := by
          rw [htrig, mul_one]
      _ = 4 * b ^ 2 * Real.sin (3 * (s - t) / 2) ^ 2 := by
          rw [hhalf]

theorem rubanCenterline_norm_sq_diff_compact (R0 b s t : ℝ) :
    ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 =
      R0 ^ 2 *
        (4 * b ^ 2 * Real.sin (3 * (s - t) / 2) ^ 2 +
          4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
            Real.sin (s - t) ^ 2) := by
  rw [rubanCenterline_norm_sq_diff_sin]
  have hv := rubanRadiusVertical_chord_sq b s t
  have hsum :
      (rubanPlanarRadiusFactor b s - rubanPlanarRadiusFactor b t) ^ 2 +
            4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
              Real.sin (s - t) ^ 2 +
          b ^ 2 * (Real.sin (3 * s) - Real.sin (3 * t)) ^ 2 =
        4 * b ^ 2 * Real.sin (3 * (s - t) / 2) ^ 2 +
          4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
            Real.sin (s - t) ^ 2 := by
    linear_combination hv
  rw [hsum]

/-- Compact campaign chord identity (normalized by `R0²` when `R0 ≠ 0`). -/
theorem rubanCenterline_chord_sq_compact {R0 b s t : ℝ} (hR0 : R0 ≠ 0) :
    ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 / R0 ^ 2 =
      4 * b ^ 2 * Real.sin (3 * (s - t) / 2) ^ 2 +
        4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
          Real.sin (s - t) ^ 2 :=
  (div_eq_iff (pow_ne_zero 2 hR0)).2 <| by
    simpa [mul_comm] using rubanCenterline_norm_sq_diff_compact R0 b s t

/-- Algebraic nearest-point identity (all normal directions). -/
theorem rubanNormalDisplacement_sq_diff (X Y n : EulerSpace3) :
    ‖X + n - Y‖ ^ 2 - ‖n‖ ^ 2 =
      ‖X - Y‖ ^ 2 + 2 * ⟪n, X - Y⟫_ℝ := by
  have h : X + n - Y = (X - Y) + n := by abel
  calc
    ‖X + n - Y‖ ^ 2 - ‖n‖ ^ 2
        = ‖(X - Y) + n‖ ^ 2 - ‖n‖ ^ 2 := by rw [h]
      _ = (‖X - Y‖ ^ 2 + 2 * ⟪X - Y, n⟫_ℝ + ‖n‖ ^ 2) - ‖n‖ ^ 2 := by
          rw [norm_add_sq_real]
      _ = ‖X - Y‖ ^ 2 + 2 * ⟪n, X - Y⟫_ℝ := by
          rw [real_inner_comm]; ring

/-- If the centerline chord exceeds twice the normal length, every normal
displacement is farther from foreign centerline points than from its basepoint. -/
theorem rubanNormal_nearest_of_chord {X Y n : EulerSpace3}
    (hchord : 2 * ‖n‖ < ‖X - Y‖) :
    ‖n‖ ^ 2 < ‖X + n - Y‖ ^ 2 := by
  have h := rubanNormalDisplacement_sq_diff X Y n
  have hCS : |⟪n, X - Y⟫_ℝ| ≤ ‖n‖ * ‖X - Y‖ := abs_real_inner_le_norm _ _
  have hlo : -(‖n‖ * ‖X - Y‖) ≤ ⟪n, X - Y⟫_ℝ := neg_le_of_abs_le hCS
  have hXYpos : 0 < ‖X - Y‖ :=
    lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 2 * ‖n‖) hchord
  have hgap : 0 < ‖X - Y‖ - 2 * ‖n‖ := sub_pos.mpr hchord
  have hpos : 0 < ‖X - Y‖ ^ 2 + 2 * ⟪n, X - Y⟫_ℝ := by
    have : ‖X - Y‖ ^ 2 + 2 * ⟪n, X - Y⟫_ℝ ≥
        ‖X - Y‖ ^ 2 - 2 * (‖n‖ * ‖X - Y‖) := by linarith
    have hfac : ‖X - Y‖ ^ 2 - 2 * (‖n‖ * ‖X - Y‖) =
        ‖X - Y‖ * (‖X - Y‖ - 2 * ‖n‖) := by ring
    nlinarith [mul_pos hXYpos hgap, this, hfac]
  linarith [h]

/-- All-normal nearest-point: remaining near-diagonal Taylor + region chord gates. -/
def rubanAllNormalNearestPointObligation : String :=
  "OPEN: region chord lower bounds + near-diagonal Taylor using second-deriv identification"

theorem rubanAllNormalNearestPointObligation_recorded :
    rubanAllNormalNearestPointObligation =
      "OPEN: region chord lower bounds + near-diagonal Taylor using second-deriv identification" :=
  rfl

/-- Near-diagonal / intermediate / antipodal split parameter. -/
noncomputable def rubanChordSplitDelta : ℝ := 1 / 5

theorem rubanChordSplitDelta_pos : 0 < rubanChordSplitDelta := by
  norm_num [rubanChordSplitDelta]

/-- `safeRadius` is at most the older qualitative placeholder radius. -/
theorem rubanSafeRadius_le_qualitative {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    rubanSafeRadius R0 b ≤ rubanQualitativeNormalRadius R0 b := by
  have hbAbs : |b| = b := abs_of_pos hb0
  have hqual : rubanQualitativeNormalRadius R0 b = R0 * ((1 - b) / 4) := by
    simp [rubanQualitativeNormalRadius, hbAbs]
    ring
  have hle : rubanSafeRadius R0 b ≤ R0 * ((1 - b) ^ 2 / 10) :=
    rubanSafeRadius_le_quad hR0.le
  have hpos : 0 < 1 - b := sub_pos.mpr hb1
  have hcmp : R0 * ((1 - b) ^ 2 / 10) ≤ R0 * ((1 - b) / 4) := by
    have : (1 - b) ^ 2 / 10 ≤ (1 - b) / 4 := by
      have hbound : 1 - b ≤ (10 : ℝ) / 4 := by linarith [hb1]
      calc
        (1 - b) ^ 2 / 10
            = (1 - b) * ((1 - b) / 10) := by ring
          _ ≤ (1 - b) * (1 / 4) := by
              refine mul_le_mul_of_nonneg_left ?_ hpos.le
              exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10)
                (by norm_num : (0 : ℝ) < 4)).2 (by linarith [hbound])
          _ = (1 - b) / 4 := by ring
    exact mul_le_mul_of_nonneg_left this hR0.le
  calc
    rubanSafeRadius R0 b ≤ R0 * ((1 - b) ^ 2 / 10) := hle
    _ ≤ R0 * ((1 - b) / 4) := hcmp
    _ = rubanQualitativeNormalRadius R0 b := hqual.symm

/-- S1.2 status: `safeRadius` + compact chord + algebraic nearest-of-chord criterion;
region chord gates + second-deriv identification + near-diagonal Taylor still OPEN. -/
def rubanS12Status : String :=
  "S1.2_SAFE_RADIUS_CHORD_NEAREST_CRITERION_OK_REGION_TAYLOR_OPEN"

theorem rubanS12Status_recorded :
    rubanS12Status =
      "S1.2_SAFE_RADIUS_CHORD_NEAREST_CRITERION_OK_REGION_TAYLOR_OPEN" :=
  rfl

end SST.FiniteCore
