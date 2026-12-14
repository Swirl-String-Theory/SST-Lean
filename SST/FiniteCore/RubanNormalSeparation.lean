import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import SST.FiniteCore.RubanAcceleration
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

/-! ### Scalar MVT route for near-diagonal normal projection (Amendment C) -/

/-- Scalar projection of the centerline increment along a fixed normal. -/
noncomputable def rubanNormalProj (R0 b s : ℝ) (n : EulerSpace3) (h : ℝ) : ℝ :=
  ⟪n, rubanCenterline R0 b (s + h) - rubanCenterline R0 b s⟫_ℝ

theorem rubanNormalProj_zero (R0 b s : ℝ) (n : EulerSpace3) :
    rubanNormalProj R0 b s n 0 = 0 := by
  simp [rubanNormalProj]

private theorem hasDerivAt_shift_centerline (R0 b s h : ℝ) :
    HasDerivAt (rubanCenterline R0 b ∘ (fun u => s + u)) (rubanVelocity R0 b (s + h)) h := by
  have hAdd : HasDerivAt (fun u => s + u) (1 : ℝ) h := (hasDerivAt_id h).const_add s
  simpa only [one_smul] using (hasDerivAt_rubanCenterline R0 b (s + h)).scomp h hAdd

private theorem hasDerivAt_shift_velocity (R0 b s h : ℝ) :
    HasDerivAt (rubanVelocity R0 b ∘ (fun u => s + u)) (rubanAcceleration R0 b (s + h)) h := by
  have hAdd : HasDerivAt (fun u => s + u) (1 : ℝ) h := (hasDerivAt_id h).const_add s
  simpa only [one_smul] using (hasDerivAt_rubanVelocity R0 b (s + h)).scomp h hAdd

theorem hasDerivAt_rubanNormalProj (R0 b s : ℝ) (n : EulerSpace3) (h : ℝ) :
    HasDerivAt (rubanNormalProj R0 b s n) (⟪n, rubanVelocity R0 b (s + h)⟫_ℝ) h := by
  have hx := hasDerivAt_shift_centerline R0 b s h
  have hdiff :
      HasDerivAt (fun u => (rubanCenterline R0 b ∘ (fun v => s + v)) u - rubanCenterline R0 b s)
        (rubanVelocity R0 b (s + h)) h :=
    hx.sub_const _
  have hn : HasDerivAt (fun _ : ℝ => n) (0 : EulerSpace3) h := hasDerivAt_const h n
  have hinter := HasDerivAt.inner (𝕜 := ℝ) hn hdiff
  have hval :
      ⟪n, rubanVelocity R0 b (s + h)⟫_ℝ +
          ⟪(0 : EulerSpace3),
            (rubanCenterline R0 b ∘ fun v => s + v) h - rubanCenterline R0 b s⟫_ℝ =
        ⟪n, rubanVelocity R0 b (s + h)⟫_ℝ := by
    rw [inner_zero_left, add_zero]
  -- `rubanNormalProj` is definitionally the same pointwise map.
  simpa [rubanNormalProj, Function.comp_apply] using (hval ▸ hinter)

theorem rubanNormalProj_deriv (R0 b s : ℝ) (n : EulerSpace3) (h : ℝ) :
    deriv (rubanNormalProj R0 b s n) h = ⟪n, rubanVelocity R0 b (s + h)⟫_ℝ :=
  (hasDerivAt_rubanNormalProj R0 b s n h).deriv

theorem rubanNormalProj_deriv_zero (R0 b s : ℝ) (n : EulerSpace3)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0) :
    deriv (rubanNormalProj R0 b s n) 0 = 0 := by
  simpa [rubanNormalProj_deriv, add_zero] using hn

theorem hasDerivAt_rubanNormalProj_deriv (R0 b s : ℝ) (n : EulerSpace3) (h : ℝ) :
    HasDerivAt (fun u => ⟪n, rubanVelocity R0 b (s + u)⟫_ℝ)
      (⟪n, rubanAcceleration R0 b (s + h)⟫_ℝ) h := by
  have hx := hasDerivAt_shift_velocity R0 b s h
  have hn : HasDerivAt (fun _ : ℝ => n) (0 : EulerSpace3) h := hasDerivAt_const h n
  -- Rewrite composition to an explicit lambda for the inner-product chain rule.
  have hx' : HasDerivAt (fun u => rubanVelocity R0 b (s + u)) (rubanAcceleration R0 b (s + h)) h := by
    convert hx; ext u; rfl
  have hinter := HasDerivAt.inner (𝕜 := ℝ) hn hx'
  have hval :
      ⟪n, rubanAcceleration R0 b (s + h)⟫_ℝ + ⟪(0 : EulerSpace3), rubanVelocity R0 b (s + h)⟫_ℝ =
        ⟪n, rubanAcceleration R0 b (s + h)⟫_ℝ := by
    rw [inner_zero_left, add_zero]
  exact hval ▸ hinter

theorem rubanNormalProj_second_deriv (R0 b s : ℝ) (n : EulerSpace3) (h : ℝ) :
    deriv (deriv (rubanNormalProj R0 b s n)) h =
      ⟪n, rubanAcceleration R0 b (s + h)⟫_ℝ := by
  have hfun : deriv (rubanNormalProj R0 b s n) =
      fun u => ⟪n, rubanVelocity R0 b (s + u)⟫_ℝ :=
    funext fun u => rubanNormalProj_deriv R0 b s n u
  rw [hfun]
  exact (hasDerivAt_rubanNormalProj_deriv R0 b s n h).deriv

theorem abs_inner_rubanAcceleration_le {R0 b s : ℝ} {n : EulerSpace3} {u : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    |⟪n, rubanAcceleration R0 b (s + u)⟫_ℝ| ≤ 19 * R0 * ‖n‖ := by
  have hAnorm : ‖rubanAcceleration R0 b (s + u)‖ ≤ 19 * R0 :=
    rubanAcceleration_norm_le_nineteen (t := s + u) hR0.le hb0.le hb1.le
  have hCS : |⟪n, rubanAcceleration R0 b (s + u)⟫_ℝ| ≤
      ‖n‖ * ‖rubanAcceleration R0 b (s + u)‖ := abs_real_inner_le_norm _ _
  have : ‖n‖ * ‖rubanAcceleration R0 b (s + u)‖ ≤ ‖n‖ * (19 * R0) :=
    mul_le_mul_of_nonneg_left hAnorm (norm_nonneg _)
  exact hCS.trans (this.trans_eq (by ring))

theorem abs_rubanNormalProj_second_deriv_le {R0 b s : ℝ} {n : EulerSpace3} {h : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    |deriv (deriv (rubanNormalProj R0 b s n)) h| ≤ 19 * R0 * ‖n‖ := by
  rw [rubanNormalProj_second_deriv]
  exact abs_inner_rubanAcceleration_le hR0 hb0 hb1

/-- Double MVT on an ordered interval: if `f(0)=f'(0)=0` and `|f''|≤M`, then `|f(h)|≤M h²`.
Generic calculus helper (not specific to the `19 R0` bound); kept non-private so RC6.4's
Amendment-D route (`RubanReach.lean`) can reuse it with the sharper `(4+15b) R0` bound. -/
theorem abs_of_double_mvt {f f' f'' : ℝ → ℝ} {h M : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x, |f'' x| ≤ M) (_hM : 0 ≤ M) :
    |f h| ≤ M * h ^ 2 := by
  by_cases hh0 : h = 0
  · simp [hh0, hf0]
  by_cases hh : 0 < h
  · -- Positive: MVT on (0,h) then (0,c).
    have hfc : ContinuousOn f (Set.Icc 0 h) :=
      fun x _ => (hf x).continuousAt.continuousWithinAt
    have hfd : ∀ x ∈ Set.Ioo 0 h, HasDerivAt f (f' x) x := fun x _ => hf x
    obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope f f' hh hfc hfd
    have hc0 : 0 < c := (Set.mem_Ioo.mp hc).1
    have hch : c < h := (Set.mem_Ioo.mp hc).2
    have hgc : ContinuousOn f' (Set.Icc 0 c) :=
      fun x _ => (hf' x).continuousAt.continuousWithinAt
    have hgd : ∀ x ∈ Set.Ioo 0 c, HasDerivAt f' (f'' x) x := fun x _ => hf' x
    obtain ⟨d, hd, hdEq⟩ := exists_hasDerivAt_eq_slope f' f'' hc0 hgc hgd
    have hf_eq : f h = f' c * h := by
      have : f' c = (f h - f 0) / (h - 0) := by simpa [hf0, sub_zero] using hcEq
      field_simp [hh.ne'] at this
      linarith
    have hf'_eq : f' c = f'' d * c := by
      have : f'' d = (f' c - f' 0) / (c - 0) := by simpa [hf'0, sub_zero] using hdEq
      field_simp [hc0.ne'] at this
      linarith
    have : |f h| = |f'' d| * c * h := by
      rw [hf_eq, hf'_eq, abs_mul, abs_mul, abs_of_pos hc0, abs_of_pos hh]
    have hcle : c ≤ h := hch.le
    have hmul : |f'' d| * c * h ≤ |f'' d| * h * h := by
      have := mul_le_mul_of_nonneg_left hcle (abs_nonneg (f'' d))
      exact mul_le_mul_of_nonneg_right this hh.le
    have hbnd := hbound d
    calc
      |f h| = |f'' d| * c * h := this
      _ ≤ |f'' d| * h * h := hmul
      _ ≤ M * h * h :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbnd hh.le) hh.le
      _ = M * h ^ 2 := by ring
  · -- Negative: MVT on (h,0) then (c,0).
    have hhneg : h < 0 := lt_of_le_of_ne (le_of_not_gt hh) hh0
    have hfc : ContinuousOn f (Set.Icc h 0) :=
      fun x _ => (hf x).continuousAt.continuousWithinAt
    have hfd : ∀ x ∈ Set.Ioo h 0, HasDerivAt f (f' x) x := fun x _ => hf x
    obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope f f' hhneg hfc hfd
    have hhc : h < c := (Set.mem_Ioo.mp hc).1
    have hc0 : c < 0 := (Set.mem_Ioo.mp hc).2
    have hgc : ContinuousOn f' (Set.Icc c 0) :=
      fun x _ => (hf' x).continuousAt.continuousWithinAt
    have hgd : ∀ x ∈ Set.Ioo c 0, HasDerivAt f' (f'' x) x := fun x _ => hf' x
    obtain ⟨d, hd, hdEq⟩ := exists_hasDerivAt_eq_slope f' f'' hc0 hgc hgd
    have hf_eq : f h = f' c * h := by
      have : f' c = (f 0 - f h) / (0 - h) := by simpa [hf0] using hcEq
      have hden : (0 : ℝ) - h ≠ 0 := by linarith
      field_simp [hden] at this
      linarith
    have hf'_eq : f' c = f'' d * c := by
      have : f'' d = (f' 0 - f' c) / (0 - c) := by simpa [hf'0] using hdEq
      have hrew : (f' 0 - f' c) / (0 - c) = f' c / c := by
        simp [hf'0, sub_eq_add_neg, div_neg, neg_div, neg_neg]
      rw [hrew] at this
      -- `f'' d = f' c / c` ⇒ `f' c = f'' d * c`
      exact (div_eq_iff (ne_of_lt hc0)).mp this.symm
    have : |f h| = |f'' d| * |c| * |h| := by
      rw [hf_eq, hf'_eq, abs_mul, abs_mul]
    have hc_le : |c| ≤ |h| := by
      rw [abs_of_neg hc0, abs_of_neg hhneg]; linarith
    have hmul : |f'' d| * |c| * |h| ≤ |f'' d| * |h| * |h| := by
      have := mul_le_mul_of_nonneg_left hc_le (abs_nonneg (f'' d))
      exact mul_le_mul_of_nonneg_right this (abs_nonneg h)
    have hbnd := hbound d
    calc
      |f h| = |f'' d| * |c| * |h| := this
      _ ≤ |f'' d| * |h| * |h| := hmul
      _ ≤ M * |h| * |h| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbnd (abs_nonneg h)) (abs_nonneg h)
      _ = M * h ^ 2 := by
          rw [mul_assoc, show |h| * |h| = |h| ^ 2 from (pow_two _).symm, ← sq_abs h]

/-- Scalar MVT bound (weaker than Taylor-with-1/2 remainder; sufficient for separation). -/
theorem abs_rubanNormalProj_le {R0 b s : ℝ} {n : EulerSpace3} {h : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0) :
    |rubanNormalProj R0 b s n h| ≤ 19 * R0 * ‖n‖ * h ^ 2 := by
  let f := rubanNormalProj R0 b s n
  let f' := fun u : ℝ => ⟪n, rubanVelocity R0 b (s + u)⟫_ℝ
  let f'' := fun u : ℝ => ⟪n, rubanAcceleration R0 b (s + u)⟫_ℝ
  have hf0 : f 0 = 0 := rubanNormalProj_zero R0 b s n
  have hf'0 : f' 0 = 0 := by simpa [f', add_zero] using hn
  have hf : ∀ x, HasDerivAt f (f' x) x := hasDerivAt_rubanNormalProj R0 b s n
  have hf' : ∀ x, HasDerivAt f' (f'' x) x := hasDerivAt_rubanNormalProj_deriv R0 b s n
  have hbound : ∀ x, |f'' x| ≤ 19 * R0 * ‖n‖ := fun x =>
    abs_inner_rubanAcceleration_le (s := s) (u := x) hR0 hb0 hb1
  have _hM : 0 ≤ 19 * R0 * ‖n‖ := by positivity
  simpa [f] using abs_of_double_mvt (f := f) (f' := f') (f'' := f'')
    hf0 hf'0 hf hf' hbound _hM

/-! ### Near-region chord strengthening (Amendment D) -/

/-- Near-diagonal / intermediate / antipodal split parameter. -/
noncomputable def rubanChordSplitDelta : ℝ := 1 / 5

theorem rubanChordSplitDelta_pos : 0 < rubanChordSplitDelta := by
  norm_num [rubanChordSplitDelta]

theorem rubanChordSplitDelta_eq : rubanChordSplitDelta = 1 / 5 := rfl

/-- For `0 < d ≤ 1/5`, the cubic Taylor lower bound exceeds `(99/100) d`. -/
theorem ruban_sin_cubic_ge_ninety_nine_hundredths {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ rubanChordSplitDelta) :
    d - d ^ 3 / 6 ≥ (99 / 100) * d := by
  have hδ : d ≤ (1 / 5 : ℝ) := by simpa [rubanChordSplitDelta] using hd1
  have hdsq : d ^ 2 ≤ 6 / 100 := by
    have hsq : d ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      have h := sq_le_sq' (by linarith [hd0.le]) hδ
      simpa [abs_of_nonneg hd0.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)] using h
    exact hsq.trans (by norm_num)
  -- `d - d^3/6 - (99/100)d = d/100 - d^3/6 = (d/100)(1 - d^2 * (100/6)/1)` etc.
  have : 0 ≤ d / 100 - d ^ 3 / 6 := by
    have h : d ^ 2 ≤ 6 / 100 := hdsq
    nlinarith [hd0.le, h]
  linarith

theorem ruban_sin_ge_ninety_nine_hundredths {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ rubanChordSplitDelta) :
    Real.sin d ≥ (99 / 100) * d :=
  ((Real.sin_gt_sub_cube hd0).le).trans'
    (ruban_sin_cubic_ge_ninety_nine_hundredths hd0 hd1)

/-- Planar-radius factors are at least `1-b` for `0 ≤ b < 1`. -/
theorem rubanPlanarRadiusFactor_ge_one_sub {b t : ℝ} (hb0 : 0 ≤ b) (_hb1 : b < 1) :
    1 - b ≤ rubanPlanarRadiusFactor b t := by
  have : -b ≤ b * Real.cos (3 * t) := by
    nlinarith [neg_one_le_cos (3 * t), hb0]
  simp only [rubanPlanarRadiusFactor]
  linarith

private theorem sin_sq_eq_sin_abs_sq (x : ℝ) :
    Real.sin x ^ 2 = Real.sin |x| ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.sin_neg, even_two.neg_pow]

/-- Near-region centerline chord lower bound. -/
theorem rubanCenterline_near_chord_le {R0 b s t : ℝ}
    (_hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    {d : ℝ} (hd : d = |s - t|)
    (hd0 : 0 < d) (hd1 : d ≤ rubanChordSplitDelta) :
    (99 / 50) * (1 - b) * R0 * d ≤ ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ := by
  have hcompact := rubanCenterline_norm_sq_diff_compact R0 b s t
  have hrs : 1 - b ≤ rubanPlanarRadiusFactor b s :=
    rubanPlanarRadiusFactor_ge_one_sub hb0.le hb1
  have hrt : 1 - b ≤ rubanPlanarRadiusFactor b t :=
    rubanPlanarRadiusFactor_ge_one_sub hb0.le hb1
  have hpos : 0 < 1 - b := sub_pos.mpr hb1
  have hprod : (1 - b) * (1 - b) ≤
      rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t :=
    mul_le_mul hrs hrt hpos.le (le_trans hpos.le hrs)
  have hprod' : (1 - b) ^ 2 ≤
      rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t := by
    simpa [pow_two] using hprod
  have hsin_arg : Real.sin (s - t) ^ 2 = Real.sin d ^ 2 := by
    rw [hd, sin_sq_eq_sin_abs_sq]
  have hge :
      R0 ^ 2 * (4 * (1 - b) ^ 2 * Real.sin d ^ 2) ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
    have hdrop :
        R0 ^ 2 *
            (4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
              Real.sin (s - t) ^ 2) ≤
          ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
      have : 0 ≤ 4 * b ^ 2 * Real.sin (3 * (s - t) / 2) ^ 2 := by positivity
      rw [hcompact]
      nlinarith
    have hfac :
        4 * (1 - b) ^ 2 * Real.sin d ^ 2 ≤
          4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
            Real.sin (s - t) ^ 2 := by
      rw [hsin_arg]
      nlinarith [sq_nonneg (Real.sin d), hprod']
    exact (mul_le_mul_of_nonneg_left hfac (sq_nonneg _)).trans hdrop
  have hsin : Real.sin d ≥ (99 / 100) * d := ruban_sin_ge_ninety_nine_hundredths hd0 hd1
  have hchord_sq :
      ((99 / 50) * (1 - b) * R0 * d) ^ 2 ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
    have hsin2 : ((99 / 100) * d) ^ 2 ≤ Real.sin d ^ 2 := by
      have h := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (99 / 100) * d) hsin
      simpa [pow_two] using h
    calc
      ((99 / 50) * (1 - b) * R0 * d) ^ 2
          = R0 ^ 2 * (4 * (1 - b) ^ 2 * ((99 / 100) * d) ^ 2) := by ring
      _ ≤ R0 ^ 2 * (4 * (1 - b) ^ 2 * Real.sin d ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hsin2 (by positivity)
      _ ≤ ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := hge
  exact le_of_sq_le_sq hchord_sq (by positivity)

/-- Squared near-region chord coefficient `9801/2500`. -/
theorem ruban_near_chord_sq_coeff :
    ((99 / 50 : ℝ)) ^ 2 = 9801 / 2500 := by norm_num

/-- Near-region nearest-point gap via scalar MVT (strict). -/
theorem rubanNormal_near_region_strict {R0 b s t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0)
    (hnorm : ‖n‖ < rubanSafeRadius R0 b)
    {d : ℝ} (hd : d = |t - s|)
    (hd0 : 0 < d) (hd1 : d ≤ rubanChordSplitDelta) :
    (301 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 <
      ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 - ‖n‖ ^ 2 := by
  have hchord :=
    rubanCenterline_near_chord_le (R0 := R0) (b := b) (s := s) (t := t)
      hR0 hb0 hb1 (d := d) (by rw [hd, abs_sub_comm]) hd0 hd1
  have hident := rubanNormalDisplacement_sq_diff
    (rubanCenterline R0 b s) (rubanCenterline R0 b t) n
  have hproj :
      |⟪n, rubanCenterline R0 b s - rubanCenterline R0 b t⟫_ℝ| ≤
        19 * R0 * ‖n‖ * d ^ 2 := by
    have hEq :
        ⟪n, rubanCenterline R0 b s - rubanCenterline R0 b t⟫_ℝ =
          -rubanNormalProj R0 b s n (t - s) := by
      have : rubanCenterline R0 b t = rubanCenterline R0 b (s + (t - s)) := by
        simp
      rw [this, rubanNormalProj, ← neg_sub, inner_neg_right]
    rw [hEq, abs_neg]
    have hle :=
      abs_rubanNormalProj_le (R0 := R0) (b := b) (s := s) (n := n) (h := t - s)
        hR0 hb0 hb1 hn
    have : (t - s) ^ 2 = d ^ 2 := by rw [hd, sq_abs]
    simpa [this] using hle
  have hchord_sq :
      (9801 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
    set a := (99 / 50 : ℝ) * (1 - b) * R0 * d
    have ha_nonneg : 0 ≤ a := by positivity
    have hmul := mul_self_le_mul_self ha_nonneg hchord
    have ha : a * a = (9801 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 := by
      simp only [a]; ring
    have hb : ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ *
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ =
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := (pow_two _).symm
    rwa [ha, hb] at hmul
  have hcross :
      2 * ⟪n, rubanCenterline R0 b s - rubanCenterline R0 b t⟫_ℝ ≥
        -(38 * R0 * ‖n‖ * d ^ 2) := by
    have h := neg_le_of_abs_le hproj
    linarith
  have hsafe : ‖n‖ < R0 * ((1 - b) ^ 2 / 10) :=
    lt_of_lt_of_le hnorm (rubanSafeRadius_le_quad hR0.le)
  have hgap :
      ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 - ‖n‖ ^ 2 ≥
        (9801 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 - 38 * R0 * ‖n‖ * d ^ 2 := by
    rw [hident]
    linarith [hchord_sq, hcross]
  have hstrict :
      (9801 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 - 38 * R0 * ‖n‖ * d ^ 2 >
        (301 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 := by
    have h38 :
        38 * R0 * ‖n‖ * d ^ 2 < 38 * R0 * (R0 * ((1 - b) ^ 2 / 10)) * d ^ 2 := by
      have := mul_lt_mul_of_pos_left hsafe (by positivity : 0 < 38 * R0)
      exact mul_lt_mul_of_pos_right this (sq_pos_of_pos hd0)
    have hrew : 38 * R0 * (R0 * ((1 - b) ^ 2 / 10)) * d ^ 2 =
        (19 / 5) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 := by ring
    have hcoeff : (9801 / 2500 : ℝ) - 19 / 5 = 301 / 2500 := by norm_num
    nlinarith [h38, hrew, hcoeff]
  exact lt_of_lt_of_le hstrict hgap

/-! ### Intermediate and antipodal regions (Amendment E) -/

theorem ruban_sin_delta_ge_nineteen_hundredths :
    Real.sin rubanChordSplitDelta ≥ (19 / 100 : ℝ) := by
  have hpos : 0 < rubanChordSplitDelta := rubanChordSplitDelta_pos
  have hcubic := (Real.sin_gt_sub_cube hpos).le
  have hnum : rubanChordSplitDelta - rubanChordSplitDelta ^ 3 / 6 ≥ (19 / 100 : ℝ) := by
    simp only [rubanChordSplitDelta]; norm_num
  exact hcubic.trans' hnum

theorem ruban_delta_le_pi_div_two : rubanChordSplitDelta ≤ Real.pi / 2 := by
  have : (1 / 5 : ℝ) ≤ Real.pi / 2 := by
    have := Real.pi_gt_three
    nlinarith
  simpa [rubanChordSplitDelta] using this

theorem ruban_delta_lt_pi : rubanChordSplitDelta < Real.pi :=
  lt_of_le_of_lt ruban_delta_le_pi_div_two (half_lt_self Real.pi_pos)

/-- On `[δ, π-δ]`, `sin` is minimized at the endpoints. -/
theorem ruban_sin_ge_sin_delta_on_intermediate {d : ℝ}
    (hd0 : rubanChordSplitDelta ≤ d) (hd1 : d ≤ Real.pi - rubanChordSplitDelta) :
    Real.sin rubanChordSplitDelta ≤ Real.sin d := by
  have hδlo : -(Real.pi / 2) ≤ rubanChordSplitDelta := by
    linarith [rubanChordSplitDelta_pos.le, Real.pi_pos]
  rcases le_total d (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hδlo h hd0
  · have hπd : Real.pi - d ≤ Real.pi / 2 := by linarith
    have hδ_le : rubanChordSplitDelta ≤ Real.pi - d := by linarith [hd1]
    have hsinπ : Real.sin d = Real.sin (Real.pi - d) := (Real.sin_pi_sub d).symm
    rw [hsinπ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hδlo hπd hδ_le

/-- Intermediate half-chord lower bound for `δ ≤ |s-t| ≤ π-δ`. -/
theorem rubanCenterline_intermediate_half_chord_le {R0 b s t : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    {d : ℝ} (hd : d = |s - t|)
    (hd0 : rubanChordSplitDelta ≤ d) (hd1 : d ≤ Real.pi - rubanChordSplitDelta) :
    (19 / 100) * (1 - b) * R0 ≤ ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ / 2 := by
  have hcompact := rubanCenterline_norm_sq_diff_compact R0 b s t
  have hrs := rubanPlanarRadiusFactor_ge_one_sub (b := b) (t := s) hb0.le hb1
  have hrt := rubanPlanarRadiusFactor_ge_one_sub (b := b) (t := t) hb0.le hb1
  have hpos : 0 < 1 - b := sub_pos.mpr hb1
  have hprod : (1 - b) ^ 2 ≤
      rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t := by
    simpa [pow_two] using mul_le_mul hrs hrt hpos.le (le_trans hpos.le hrs)
  have hsin_arg : Real.sin (s - t) ^ 2 = Real.sin d ^ 2 := by
    rw [hd, sin_sq_eq_sin_abs_sq]
  have hsin_ge := ruban_sin_ge_sin_delta_on_intermediate hd0 hd1
  have hsinδ_nonneg : 0 ≤ Real.sin rubanChordSplitDelta :=
    Real.sin_nonneg_of_nonneg_of_le_pi rubanChordSplitDelta_pos.le ruban_delta_lt_pi.le
  have hge :
      (2 * (1 - b) * R0 * Real.sin rubanChordSplitDelta) ^ 2 ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
    have hdrop :
        R0 ^ 2 * (4 * (1 - b) ^ 2 * Real.sin d ^ 2) ≤
          ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
      have : 0 ≤ 4 * b ^ 2 * Real.sin (3 * (s - t) / 2) ^ 2 := by positivity
      have hfac :
          4 * (1 - b) ^ 2 * Real.sin d ^ 2 ≤
            4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
              Real.sin (s - t) ^ 2 := by
        rw [hsin_arg]; nlinarith [sq_nonneg (Real.sin d), hprod]
      rw [hcompact]
      exact (mul_le_mul_of_nonneg_left hfac (sq_nonneg _)).trans (by nlinarith)
    have hsin2 : Real.sin rubanChordSplitDelta ^ 2 ≤ Real.sin d ^ 2 := by
      simpa [pow_two] using mul_self_le_mul_self hsinδ_nonneg hsin_ge
    calc
      (2 * (1 - b) * R0 * Real.sin rubanChordSplitDelta) ^ 2
          = R0 ^ 2 * (4 * (1 - b) ^ 2 * Real.sin rubanChordSplitDelta ^ 2) := by ring
      _ ≤ R0 ^ 2 * (4 * (1 - b) ^ 2 * Real.sin d ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hsin2 (by positivity)
      _ ≤ ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := hdrop
  have hchord :
      2 * (1 - b) * R0 * Real.sin rubanChordSplitDelta ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ :=
    le_of_sq_le_sq hge (by positivity)
  have h2 :
      2 * ((19 / 100) * (1 - b) * R0) ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ := by
    have : 2 * (1 - b) * R0 * (19 / 100) ≤
        2 * (1 - b) * R0 * Real.sin rubanChordSplitDelta :=
      mul_le_mul_of_nonneg_left ruban_sin_delta_ge_nineteen_hundredths (by positivity)
    have hrew : 2 * (1 - b) * R0 * (19 / 100) = 2 * ((19 / 100) * (1 - b) * R0) := by ring
    linarith [hchord, this, hrew]
  linarith [h2]

theorem rubanSafeRadius_lt_intermediate_threshold {R0 b : ℝ}
    (hR0 : 0 < R0) (_hb0 : 0 < b) (hb1 : b < 1) :
    rubanSafeRadius R0 b < (19 / 100) * (1 - b) * R0 := by
  have hle := rubanSafeRadius_le_quad (R0 := R0) (b := b) hR0.le
  have hpos : 0 < 1 - b := sub_pos.mpr hb1
  have hquad :
      R0 * ((1 - b) ^ 2 / 10) < (19 / 100) * (1 - b) * R0 := by
    have hfrac : (1 - b) / 10 < (19 / 100 : ℝ) := by
      have h : (1 - b) * 100 < (19 : ℝ) * 10 := by nlinarith [hb1]
      exact (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)
        (by norm_num : (0 : ℝ) < 100)).2 h
    calc
      R0 * ((1 - b) ^ 2 / 10)
          = R0 * ((1 - b) * ((1 - b) / 10)) := by ring
        _ < R0 * ((1 - b) * (19 / 100)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hfrac hpos) hR0
        _ = (19 / 100) * (1 - b) * R0 := by ring
  exact lt_of_le_of_lt hle hquad

/-- `cos(3/10) ≥ 191/200` via `1 - x²/2 ≤ cos x`. -/
theorem ruban_cos_three_tenths_ge :
    Real.cos (3 / 10 : ℝ) ≥ (191 / 200 : ℝ) := by
  have hcos : 1 - (3 / 10 : ℝ) ^ 2 / 2 ≤ Real.cos (3 / 10 : ℝ) :=
    Real.one_sub_sq_div_two_le_cos
  have hnum : (191 / 200 : ℝ) ≤ 1 - (3 / 10 : ℝ) ^ 2 / 2 := by norm_num
  exact le_trans hnum hcos

private theorem sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  have h : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [h, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private theorem cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  have h : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [h, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- On the antipodal window, `|sin(3d/2)| ≥ cos(3/10)`. -/
theorem ruban_abs_sin_three_half_ge_cos_three_tenths {d : ℝ}
    (hd0 : Real.pi - rubanChordSplitDelta ≤ d) (hd1 : d ≤ Real.pi) :
    Real.cos (3 / 10 : ℝ) ≤ |Real.sin (3 * d / 2)| := by
  set θ := 3 * (Real.pi - d) / 2 with hθ
  have hθ_nonneg : 0 ≤ θ := by
    have : 0 ≤ Real.pi - d := sub_nonneg.mpr hd1
    dsimp [θ]; positivity
  have hθ_le : θ ≤ (3 / 10 : ℝ) := by
    have hgap : Real.pi - d ≤ rubanChordSplitDelta := by linarith [hd0]
    have : 3 * (Real.pi - d) / 2 ≤ 3 * rubanChordSplitDelta / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgap (by norm_num)) (by norm_num)
    have hδ : 3 * rubanChordSplitDelta / 2 = (3 / 10 : ℝ) := by
      simp only [rubanChordSplitDelta]; norm_num
    exact (show θ = 3 * (Real.pi - d) / 2 from hθ) ▸ this.trans hδ.le
  have hrew : 3 * d / 2 = 3 * Real.pi / 2 - θ := by rw [hθ]; ring
  have hsin : Real.sin (3 * d / 2) = -Real.cos θ := by
    rw [hrew, Real.sin_sub, sin_three_pi_div_two, cos_three_pi_div_two]
    ring
  have h3_le_pi2 : (3 / 10 : ℝ) ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; nlinarith
  have h3_le_pi : (3 / 10 : ℝ) ≤ Real.pi := le_trans h3_le_pi2 (half_le_self Real.pi_pos.le)
  have hθ_le_pi2 : θ ≤ Real.pi / 2 := le_trans hθ_le h3_le_pi2
  have hcosθ : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_nonneg, Real.pi_pos], hθ_le_pi2⟩
  have habs : |Real.sin (3 * d / 2)| = Real.cos θ := by
    rw [hsin, abs_neg, abs_of_nonneg hcosθ]
  have hmono : Real.cos (3 / 10 : ℝ) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ_nonneg h3_le_pi hθ_le
  simpa [habs] using hmono

private theorem sin_sq_eq_sin_abs_arg_sq (x : ℝ) :
    Real.sin x ^ 2 = Real.sin |x| ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.sin_neg, even_two.neg_pow]

/-- Antipodal half-chord lower bound for `π-δ ≤ |s-t| ≤ π`. -/
theorem rubanCenterline_antipodal_half_chord_le {R0 b s t : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    {d : ℝ} (hd : d = |s - t|)
    (hd0 : Real.pi - rubanChordSplitDelta ≤ d) (hd1 : d ≤ Real.pi) :
    (191 / 200) * b * R0 ≤ ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ / 2 := by
  have hcompact := rubanCenterline_norm_sq_diff_compact R0 b s t
  have hsin3 : Real.sin (3 * (s - t) / 2) ^ 2 = Real.sin (3 * d / 2) ^ 2 := by
    have hscale : |3 * (s - t) / 2| = 3 * d / 2 := by
      have habs : |3 * (s - t) / 2| = 3 * |s - t| / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
      rw [habs, hd]
    rw [sin_sq_eq_sin_abs_arg_sq, hscale]
  have hrs0 : 0 ≤ rubanPlanarRadiusFactor b s :=
    le_trans (sub_nonneg.mpr hb1.le) (rubanPlanarRadiusFactor_ge_one_sub hb0.le hb1)
  have hrt0 : 0 ≤ rubanPlanarRadiusFactor b t :=
    le_trans (sub_nonneg.mpr hb1.le) (rubanPlanarRadiusFactor_ge_one_sub hb0.le hb1)
  have hvert :
      (2 * b * R0 * Real.cos (3 / 10 : ℝ)) ^ 2 ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
    have hdrop :
        R0 ^ 2 * (4 * b ^ 2 * Real.sin (3 * d / 2) ^ 2) ≤
          ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
      have : 0 ≤ 4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t *
          Real.sin (s - t) ^ 2 := by positivity
      rw [hcompact, hsin3]
      nlinarith
    have hge := ruban_abs_sin_three_half_ge_cos_three_tenths hd0 hd1
    have hcos_nonneg : 0 ≤ Real.cos (3 / 10 : ℝ) :=
      le_trans (by norm_num : (0 : ℝ) ≤ 191 / 200) ruban_cos_three_tenths_ge
    have hsin2 : Real.cos (3 / 10 : ℝ) ^ 2 ≤ Real.sin (3 * d / 2) ^ 2 := by
      have h := mul_self_le_mul_self hcos_nonneg hge
      -- `|sin| * |sin| = sin²`
      have habs : |Real.sin (3 * d / 2)| * |Real.sin (3 * d / 2)| =
          Real.sin (3 * d / 2) ^ 2 := by
        rw [← abs_mul, abs_mul_self, pow_two]
      simpa [pow_two, habs] using h
    calc
      (2 * b * R0 * Real.cos (3 / 10 : ℝ)) ^ 2
          = R0 ^ 2 * (4 * b ^ 2 * Real.cos (3 / 10 : ℝ) ^ 2) := by ring
      _ ≤ R0 ^ 2 * (4 * b ^ 2 * Real.sin (3 * d / 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hsin2 (by positivity)
      _ ≤ ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := hdrop
  have hchord :
      2 * b * R0 * Real.cos (3 / 10 : ℝ) ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ :=
    le_of_sq_le_sq hvert (by positivity)
  have h2 :
      2 * ((191 / 200) * b * R0) ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ := by
    have : 2 * b * R0 * (191 / 200) ≤
        2 * b * R0 * Real.cos (3 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left ruban_cos_three_tenths_ge (by positivity)
    have hrew : 2 * b * R0 * (191 / 200) = 2 * ((191 / 200) * b * R0) := by ring
    linarith [hchord, this, hrew]
  linarith [h2]

theorem rubanSafeRadius_lt_antipodal_threshold {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (_hb1 : b < 1) :
    rubanSafeRadius R0 b < (191 / 200) * b * R0 := by
  have hle := rubanSafeRadius_le_half_b (R0 := R0) (b := b) hR0.le
  have hhalf : R0 * (b / 2) < (191 / 200) * b * R0 := by
    have : (1 / 2 : ℝ) < 191 / 200 := by norm_num
    nlinarith [hR0.le, hb0.le, this]
  exact lt_of_le_of_lt hle hhalf

/-- Intermediate-region nearest-point via chord criterion. -/
theorem rubanNormal_intermediate_nearest {R0 b s t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hnorm : ‖n‖ < rubanSafeRadius R0 b)
    {d : ℝ} (hd : d = |s - t|)
    (hd0 : rubanChordSplitDelta ≤ d) (hd1 : d ≤ Real.pi - rubanChordSplitDelta) :
    ‖n‖ ^ 2 < ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 := by
  have hhalf :=
    rubanCenterline_intermediate_half_chord_le hR0 hb0 hb1 (d := d) hd hd0 hd1
  have hsafe := rubanSafeRadius_lt_intermediate_threshold hR0 hb0 hb1
  have hchord : 2 * ‖n‖ < ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ := by
    have hlt : ‖n‖ < (19 / 100) * (1 - b) * R0 := lt_trans hnorm hsafe
    have h2 : 2 * ‖n‖ < 2 * ((19 / 100) * (1 - b) * R0) :=
      mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
    linarith [hhalf, h2]
  exact rubanNormal_nearest_of_chord hchord

/-- Antipodal-region nearest-point via chord criterion. -/
theorem rubanNormal_antipodal_nearest {R0 b s t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hnorm : ‖n‖ < rubanSafeRadius R0 b)
    {d : ℝ} (hd : d = |s - t|)
    (hd0 : Real.pi - rubanChordSplitDelta ≤ d) (hd1 : d ≤ Real.pi) :
    ‖n‖ ^ 2 < ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 := by
  have hhalf :=
    rubanCenterline_antipodal_half_chord_le hR0 hb0 hb1 (d := d) hd hd0 hd1
  have hsafe := rubanSafeRadius_lt_antipodal_threshold hR0 hb0 hb1
  have hchord : 2 * ‖n‖ < ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ := by
    have hlt : ‖n‖ < (191 / 200) * b * R0 := lt_trans hnorm hsafe
    have h2 : 2 * ‖n‖ < 2 * ((191 / 200) * b * R0) :=
      mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
    linarith [hhalf, h2]
  exact rubanNormal_nearest_of_chord hchord

/-- Near-region nearest-point (strict) via the scalar MVT gap. -/
theorem rubanNormal_near_nearest {R0 b s t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0)
    (hnorm : ‖n‖ < rubanSafeRadius R0 b)
    {d : ℝ} (hd : d = |t - s|)
    (hd0 : 0 < d) (hd1 : d ≤ rubanChordSplitDelta) :
    ‖n‖ ^ 2 < ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 := by
  have hgap :=
    rubanNormal_near_region_strict hR0 hb0 hb1 hn hnorm (d := d) hd hd0 hd1
  have hpos : 0 < (301 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 := by
    have : 0 < 1 - b := sub_pos.mpr hb1
    positivity
  linarith [hgap, hpos]

/-- Strict all-normal nearest-point inequality for distinct parameters with
`0 < |s-t| ≤ π`. -/
theorem rubanNormal_all_nearest_point {R0 b s t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0)
    (hnorm : ‖n‖ < rubanSafeRadius R0 b)
    (hne : s ≠ t)
    {d : ℝ} (hd : d = |s - t|) (hdπ : d ≤ Real.pi) :
    ‖n‖ ^ 2 < ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 := by
  have hd0 : 0 < d := by
    rw [hd, abs_pos]
    exact sub_ne_zero.mpr hne
  rcases le_total d rubanChordSplitDelta with hnear | hmid
  · exact rubanNormal_near_nearest hR0 hb0 hb1 hn hnorm
      (d := d) (by rw [hd, abs_sub_comm]) hd0 hnear
  · rcases le_total d (Real.pi - rubanChordSplitDelta) with hint | hanti
    · exact rubanNormal_intermediate_nearest hR0 hb0 hb1 hnorm
        (d := d) hd hmid hint
    · exact rubanNormal_antipodal_nearest hR0 hb0 hb1 hnorm
        (d := d) hd hanti hdπ

/-- Centerline / push-off separation under a nonzero normal displacement. -/
theorem ruban_centerline_pushOff_separated {R0 b s : ℝ} {n : EulerSpace3}
    (hn0 : n ≠ 0) :
    rubanCenterline R0 b s ≠ rubanCenterline R0 b s + n := by
  intro h
  have : n = 0 := by
    have := congrArg (fun v => v - rubanCenterline R0 b s) h
    simpa using this.symm
  exact hn0 this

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

/-- Push-off injectivity on a parameter window of length at most `π`: coinciding
push-offs with unit normals force equal parameters. -/
theorem ruban_pushOff_injOn_half_period {R0 b ε : ℝ} {n : ℝ → EulerSpace3}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b)
    (hnorm : ∀ t, ‖n t‖ = 1)
    (hn_orth : ∀ t, ⟪n t, rubanVelocity R0 b t⟫_ℝ = 0)
    {s t : ℝ} (hne : s ≠ t) (hdπ : |s - t| ≤ Real.pi)
    (heq : rubanCenterline R0 b s + ε • n s = rubanCenterline R0 b t + ε • n t) :
    False := by
  have hnorm_s : ‖ε • n s‖ = ε := by
    simp [norm_smul, hnorm, abs_of_pos hε]
  have hlt : ‖ε • n s‖ < rubanSafeRadius R0 b := by
    rwa [hnorm_s]
  have horth : ⟪ε • n s, rubanVelocity R0 b s⟫_ℝ = 0 := by
    simp [real_inner_smul_left, hn_orth]
  have hnearest :=
    rubanNormal_all_nearest_point (R0 := R0) (b := b) (s := s) (t := t)
      (n := ε • n s) hR0 hb0 hb1 horth hlt hne (d := |s - t|) rfl hdπ
  have hdist :
      ‖rubanCenterline R0 b s + ε • n s - rubanCenterline R0 b t‖ =
        ‖ε • n t‖ := by
    have := congrArg (fun v => ‖v - rubanCenterline R0 b t‖) heq
    simpa using this
  have : ‖ε • n s‖ ^ 2 < ‖ε • n t‖ ^ 2 := by
    simpa [hdist] using hnearest
  have hεt : ‖ε • n t‖ = ε := by simp [norm_smul, hnorm, abs_of_pos hε]
  rw [hnorm_s, hεt] at this
  exact (lt_irrefl _ this)

/-- Uniform admissible ribbon width: any positive amplitude below `safeRadius`
is admissible for every integer winding label (width depends only on `R0,b`). -/
theorem ruban_uniform_admissible_width {R0 b ε : ℝ} (_m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    0 < ε ∧ ε < rubanSafeRadius R0 b ∧ rubanSafeRadius R0 b ≤
      rubanQualitativeNormalRadius R0 b :=
  ⟨hε, hεsafe, rubanSafeRadius_le_qualitative hR0 hb0 hb1⟩

/-- S1.2 status after closing the three chord regions. -/
def rubanS12Status : String :=
  "S1.2_ALL_NORMAL_NEAREST_POINT_CLOSED"

theorem rubanS12Status_recorded :
    rubanS12Status = "S1.2_ALL_NORMAL_NEAREST_POINT_CLOSED" :=
  rfl

end SST.FiniteCore

