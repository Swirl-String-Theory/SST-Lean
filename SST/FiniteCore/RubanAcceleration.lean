import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SST.FiniteCore.RubanAnalytic

/-!
# S1.2 — Ruban acceleration bound (Amendment D)

Cylindrical orthonormal frame and closed-form second derivative field:

```
A(t) = R0 [ -(4+13 b cos(3t)) e_r - 12 b sin(3t) e_φ - 9 b sin(3t) e_z ]
```

Kernel-checked: `‖A‖ ≤ (4+15|b|)|R0|` and `deriv(deriv X)=A`.
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace ContDiff

set_option linter.unusedSimpArgs false

private noncomputable def e0 : EulerSpace3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private noncomputable def e1 : EulerSpace3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private noncomputable def e2 : EulerSpace3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Radial cylindrical basis vector. -/
noncomputable def rubanEr (t : ℝ) : EulerSpace3 :=
  Real.cos (2 * t) • e0 + Real.sin (2 * t) • e1

/-- Azimuthal cylindrical basis vector. -/
noncomputable def rubanEφ (t : ℝ) : EulerSpace3 :=
  (-Real.sin (2 * t)) • e0 + Real.cos (2 * t) • e1

theorem rubanEr_norm (t : ℝ) : ‖rubanEr t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp [rubanEr, e0, e1, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    Real.sin_sq_add_cos_sq]

theorem rubanEφ_norm (t : ℝ) : ‖rubanEφ t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp [rubanEφ, e0, e1, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    Real.sin_sq_add_cos_sq]

theorem rubanEr_orthogonal_Eφ (t : ℝ) : ⟪rubanEr t, rubanEφ t⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [rubanEr, rubanEφ, e0, e1, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem rubanEr_orthogonal_ez (t : ℝ) : ⟪rubanEr t, e2⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [rubanEr, e0, e1, e2]

theorem rubanEφ_orthogonal_ez (t : ℝ) : ⟪rubanEφ t, e2⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [rubanEφ, e0, e1, e2]

theorem ez_norm : ‖(e2 : EulerSpace3)‖ = 1 := by
  simp [e2, PiLp.norm_single]

/-- Closed-form acceleration field (Amendment D). -/
noncomputable def rubanAcceleration (R0 b t : ℝ) : EulerSpace3 :=
  (-(R0 * (4 + 13 * b * Real.cos (3 * t)))) • rubanEr t +
    (-(R0 * (12 * b * Real.sin (3 * t)))) • rubanEφ t +
    (-(R0 * (9 * b * Real.sin (3 * t)))) • e2

/-- `A + 4 R0 e_r` remainder used for the triangle bound. -/
noncomputable def rubanAccelerationRemainder (R0 b t : ℝ) : EulerSpace3 :=
  (-(R0 * (13 * b * Real.cos (3 * t)))) • rubanEr t +
    (-(R0 * (12 * b * Real.sin (3 * t)))) • rubanEφ t +
    (-(R0 * (9 * b * Real.sin (3 * t)))) • e2

theorem rubanAcceleration_eq_add_remainder (R0 b t : ℝ) :
    rubanAcceleration R0 b t =
      (-(4 * R0)) • rubanEr t + rubanAccelerationRemainder R0 b t := by
  simp [rubanAcceleration, rubanAccelerationRemainder]
  module

private theorem orthonormal_triple_norm_sq {u v w : EulerSpace3} {a c d : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (huw : ⟪u, w⟫_ℝ = 0) (hvw : ⟪v, w⟫_ℝ = 0) :
    ‖a • u + c • v + d • w‖ ^ 2 = a ^ 2 + c ^ 2 + d ^ 2 := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv2 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hw2 : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, huw]
  have hwv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm, hvw]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hu2, hv2, hw2, huv, huw, hvw, hvu, hwu, hwv]
  ring

theorem rubanAccelerationRemainder_norm_sq (R0 b t : ℝ) :
    ‖rubanAccelerationRemainder R0 b t‖ ^ 2 =
      R0 ^ 2 * b ^ 2 * (169 * Real.cos (3 * t) ^ 2 + 225 * Real.sin (3 * t) ^ 2) := by
  have h := orthonormal_triple_norm_sq (u := rubanEr t) (v := rubanEφ t) (w := e2)
    (a := -(R0 * (13 * b * Real.cos (3 * t))))
    (c := -(R0 * (12 * b * Real.sin (3 * t))))
    (d := -(R0 * (9 * b * Real.sin (3 * t))))
    (rubanEr_norm t) (rubanEφ_norm t) ez_norm
    (rubanEr_orthogonal_Eφ t) (rubanEr_orthogonal_ez t) (rubanEφ_orthogonal_ez t)
  simp only [rubanAccelerationRemainder] at h ⊢
  rw [h]
  ring

theorem rubanAccelerationRemainder_norm_le (R0 b t : ℝ) :
    ‖rubanAccelerationRemainder R0 b t‖ ≤ |R0| * |b| * 15 := by
  have hsq := rubanAccelerationRemainder_norm_sq R0 b t
  have htrig : 169 * Real.cos (3 * t) ^ 2 + 225 * Real.sin (3 * t) ^ 2 ≤ (225 : ℝ) := by
    have h := Real.sin_sq_add_cos_sq (3 * t)
    have hrew : 169 * Real.cos (3 * t) ^ 2 + 225 * Real.sin (3 * t) ^ 2 =
        169 + 56 * Real.sin (3 * t) ^ 2 := by
      linear_combination 169 * h
    rw [hrew]
    nlinarith [Real.sin_sq_le_one (3 * t)]
  have hbound : ‖rubanAccelerationRemainder R0 b t‖ ^ 2 ≤ (|R0| * |b| * 15) ^ 2 := by
    rw [hsq]
    have hmul : R0 ^ 2 * b ^ 2 *
        (169 * Real.cos (3 * t) ^ 2 + 225 * Real.sin (3 * t) ^ 2) ≤
        R0 ^ 2 * b ^ 2 * 225 :=
      mul_le_mul_of_nonneg_left htrig (by positivity)
    have h225 : (15 : ℝ) ^ 2 = 225 := by norm_num
    have hpow : R0 ^ 2 * b ^ 2 * 225 = (|R0| * |b| * 15) ^ 2 := by
      simp [mul_pow, sq_abs, h225]
    exact hmul.trans hpow.le
  exact le_of_sq_le_sq hbound (by positivity)

theorem rubanAcceleration_norm_le (R0 b t : ℝ) :
    ‖rubanAcceleration R0 b t‖ ≤ (4 + 15 * |b|) * |R0| := by
  rw [rubanAcceleration_eq_add_remainder]
  have h1 : ‖(-(4 * R0) : ℝ) • rubanEr t‖ = 4 * |R0| := by
    rw [norm_smul, rubanEr_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_mul]
    norm_num
  have h2 := rubanAccelerationRemainder_norm_le R0 b t
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  linarith [h2]

theorem rubanAcceleration_norm_le_of_nonneg {R0 b t : ℝ}
    (hR0 : 0 ≤ R0) (hb : 0 ≤ b) :
    ‖rubanAcceleration R0 b t‖ ≤ (4 + 15 * b) * R0 := by
  simpa [abs_of_nonneg hR0, abs_of_nonneg hb] using rubanAcceleration_norm_le R0 b t

theorem rubanAcceleration_norm_le_nineteen {R0 b t : ℝ}
    (hR0 : 0 ≤ R0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ‖rubanAcceleration R0 b t‖ ≤ 19 * R0 := by
  have h := rubanAcceleration_norm_le_of_nonneg (t := t) hR0 hb0
  have : (4 + 15 * b) * R0 ≤ 19 * R0 := by nlinarith
  exact h.trans this

/-- Closed-form bound transfers to any field identified with `rubanAcceleration`. -/
theorem rubanAcceleration_norm_le_of_eq {R0 b t : ℝ} {A : EulerSpace3}
    (hA : A = rubanAcceleration R0 b t) (hR0 : 0 ≤ R0) (hb : 0 ≤ b) :
    ‖A‖ ≤ (4 + 15 * b) * R0 := by
  rw [hA]
  exact rubanAcceleration_norm_le_of_nonneg hR0 hb

/-! ### Coordinate form of acceleration (for derivative identification) -/

/-- X-component of Amendment D acceleration. -/
noncomputable def rubanAccelCoord0 (R0 b t : ℝ) : ℝ :=
  R0 *
    (-(4 + 13 * b * Real.cos (3 * t)) * Real.cos (2 * t) +
      12 * b * Real.sin (3 * t) * Real.sin (2 * t))

/-- Y-component of Amendment D acceleration. -/
noncomputable def rubanAccelCoord1 (R0 b t : ℝ) : ℝ :=
  R0 *
    (-(4 + 13 * b * Real.cos (3 * t)) * Real.sin (2 * t) -
      12 * b * Real.sin (3 * t) * Real.cos (2 * t))

/-- Z-component of Amendment D acceleration. -/
noncomputable def rubanAccelCoord2 (R0 b t : ℝ) : ℝ :=
  -(R0 * (9 * b * Real.sin (3 * t)))

theorem rubanAcceleration_coord0 (R0 b t : ℝ) :
    rubanAcceleration R0 b t 0 = rubanAccelCoord0 R0 b t := by
  simp [rubanAcceleration, rubanAccelCoord0, rubanEr, rubanEφ, e0, e1, e2,
    PiLp.add_apply, PiLp.smul_apply]
  ring

theorem rubanAcceleration_coord1 (R0 b t : ℝ) :
    rubanAcceleration R0 b t 1 = rubanAccelCoord1 R0 b t := by
  simp [rubanAcceleration, rubanAccelCoord1, rubanEr, rubanEφ, e0, e1, e2,
    PiLp.add_apply, PiLp.smul_apply]
  ring

theorem rubanAcceleration_coord2 (R0 b t : ℝ) :
    rubanAcceleration R0 b t 2 = rubanAccelCoord2 R0 b t := by
  simp [rubanAcceleration, rubanAccelCoord2, rubanEr, rubanEφ, e0, e1, e2,
    PiLp.add_apply, PiLp.smul_apply]

theorem rubanAcceleration_eq_coords (R0 b t : ℝ) :
    rubanAcceleration R0 b t =
      rubanAccelCoord0 R0 b t • e0 + rubanAccelCoord1 R0 b t • e1 +
        rubanAccelCoord2 R0 b t • e2 := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [rubanAcceleration_coord0, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  · simp [rubanAcceleration_coord1, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  · simp [rubanAcceleration_coord2, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

/-- Velocity X-component as an explicit scalar map (derivative-friendly form). -/
noncomputable def rubanVelCoord0 (R0 b : ℝ) : ℝ → ℝ := fun t =>
  R0 *
    ((-(3 * b * Real.sin (3 * t))) * Real.cos (2 * t) -
      2 * ((1 + b * Real.cos (3 * t)) * Real.sin (2 * t)))

noncomputable def rubanVelCoord1 (R0 b : ℝ) : ℝ → ℝ := fun t =>
  R0 *
    ((-(3 * b * Real.sin (3 * t))) * Real.sin (2 * t) +
      2 * ((1 + b * Real.cos (3 * t)) * Real.cos (2 * t)))

noncomputable def rubanVelCoord2 (R0 b : ℝ) : ℝ → ℝ := fun t =>
  (R0 * (3 * b)) * Real.cos (3 * t)

theorem rubanVelCoord0_eq_velocity_x (R0 b t : ℝ) :
    rubanVelCoord0 R0 b t = rubanVelocity R0 b t 0 := by
  rw [rubanVelocity_x]
  unfold rubanVelCoord0
  ring

theorem rubanVelCoord1_eq_velocity_y (R0 b t : ℝ) :
    rubanVelCoord1 R0 b t = rubanVelocity R0 b t 1 := by
  rw [rubanVelocity_y]
  unfold rubanVelCoord1
  ring

theorem rubanVelCoord2_eq_velocity_z (R0 b t : ℝ) :
    rubanVelCoord2 R0 b t = rubanVelocity R0 b t 2 := by
  rw [rubanVelocity_z]
  unfold rubanVelCoord2
  ring

theorem rubanVelocity_eq_velCoords (R0 b t : ℝ) :
    rubanVelocity R0 b t =
      rubanVelCoord0 R0 b t • e0 + rubanVelCoord1 R0 b t • e1 +
        rubanVelCoord2 R0 b t • e2 := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [← rubanVelCoord0_eq_velocity_x, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  · simp [← rubanVelCoord1_eq_velocity_y, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  · simp [← rubanVelCoord2_eq_velocity_z, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

private theorem hasDerivAt_trig_arg (k t : ℝ) :
    HasDerivAt (fun x : ℝ => k * x) k t := by
  simpa using (hasDerivAt_id' t).const_mul k

private theorem hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_cos (k * t)).comp t (hasDerivAt_trig_arg k t)

private theorem hasDerivAt_sin_mul (k t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_sin (k * t)).comp t (hasDerivAt_trig_arg k t)

/-- Derivative of `-(3 b sin(3x))` — matches Mathlib's `HasDerivAt.neg` shape. -/
private theorem hasDerivAt_neg_three_b_sin (b t : ℝ) :
    HasDerivAt (fun x => -(3 * b * Real.sin (3 * x)))
      (-(3 * b * (Real.cos (3 * t) * 3))) t :=
  (hasDerivAt_sin_mul 3 t |>.const_mul (3 * b)).neg

/-- Exact product-rule derivative value for velocity X (matches `HasDerivAt.mul/sub`). -/
private theorem accelCoord0_eq_product_deriv (R0 b t : ℝ) :
    R0 *
        (-(3 * b * (Real.cos (3 * t) * 3)) * Real.cos (2 * t) +
            -(3 * b * Real.sin (3 * t)) * (-Real.sin (2 * t) * 2) -
          2 *
            (-3 * b * Real.sin (3 * t) * Real.sin (2 * t) +
              (1 + b * Real.cos (3 * t)) * (Real.cos (2 * t) * 2))) =
      rubanAccelCoord0 R0 b t := by
  unfold rubanAccelCoord0
  ring

/-- Exact product-rule derivative value for velocity Y. -/
private theorem accelCoord1_eq_product_deriv (R0 b t : ℝ) :
    R0 *
        (-(3 * b * (Real.cos (3 * t) * 3)) * Real.sin (2 * t) +
            -(3 * b * Real.sin (3 * t)) * (Real.cos (2 * t) * 2) +
          2 *
            (-3 * b * Real.sin (3 * t) * Real.cos (2 * t) +
              (1 + b * Real.cos (3 * t)) * (-Real.sin (2 * t) * 2))) =
      rubanAccelCoord1 R0 b t := by
  unfold rubanAccelCoord1
  ring

private theorem accelCoord2_eq_product_deriv (R0 b t : ℝ) :
    R0 * (3 * b) * (-Real.sin (3 * t) * 3) = rubanAccelCoord2 R0 b t := by
  unfold rubanAccelCoord2
  ring

/-- Derivative of velocity X-component equals acceleration X-component. -/
theorem hasDerivAt_rubanVelCoord0 (R0 b t : ℝ) :
    HasDerivAt (rubanVelCoord0 R0 b) (rubanAccelCoord0 R0 b t) t := by
  have hCos2 := hasDerivAt_cos_mul 2 t
  have hSin2 := hasDerivAt_sin_mul 2 t
  have hr0 := ((hasDerivAt_cos_mul 3 t).const_mul b).const_add (1 : ℝ)
  have hr : HasDerivAt (fun x => 1 + b * Real.cos (3 * x)) (-3 * b * Real.sin (3 * t)) t := by
    have hval : b * (-Real.sin (3 * t) * 3) = -3 * b * Real.sin (3 * t) := by ring
    exact hval ▸ hr0
  have hdr := hasDerivAt_neg_three_b_sin b t
  have hprod1 := hdr.mul hCos2
  have hprod2 := hr.mul hSin2
  have hinner := hprod1.sub (hprod2.const_mul (2 : ℝ))
  have hscaled := hinner.const_mul R0
  have hf :
      (fun y =>
          R0 *
            (((fun x => -(3 * b * Real.sin (3 * x))) * fun x => Real.cos (2 * x)) -
                fun y => 2 * (((fun x => 1 + b * Real.cos (3 * x)) * fun x => Real.sin (2 * x)) y))
              y) =
        rubanVelCoord0 R0 b := by
    funext y; simp [rubanVelCoord0]
  exact hf ▸ (accelCoord0_eq_product_deriv R0 b t) ▸ hscaled

theorem hasDerivAt_rubanVelCoord1 (R0 b t : ℝ) :
    HasDerivAt (rubanVelCoord1 R0 b) (rubanAccelCoord1 R0 b t) t := by
  have hCos2 := hasDerivAt_cos_mul 2 t
  have hSin2 := hasDerivAt_sin_mul 2 t
  have hr0 := ((hasDerivAt_cos_mul 3 t).const_mul b).const_add (1 : ℝ)
  have hr : HasDerivAt (fun x => 1 + b * Real.cos (3 * x)) (-3 * b * Real.sin (3 * t)) t := by
    have hval : b * (-Real.sin (3 * t) * 3) = -3 * b * Real.sin (3 * t) := by ring
    exact hval ▸ hr0
  have hdr := hasDerivAt_neg_three_b_sin b t
  have hprod1 := hdr.mul hSin2
  have hprod2 := hr.mul hCos2
  have hinner := hprod1.add (hprod2.const_mul (2 : ℝ))
  have hscaled := hinner.const_mul R0
  have hf :
      (fun y =>
          R0 *
            (((fun x => -(3 * b * Real.sin (3 * x))) * fun x => Real.sin (2 * x)) +
                fun y => 2 * (((fun x => 1 + b * Real.cos (3 * x)) * fun x => Real.cos (2 * x)) y))
              y) =
        rubanVelCoord1 R0 b := by
    funext y; simp [rubanVelCoord1]
  exact hf ▸ (accelCoord1_eq_product_deriv R0 b t) ▸ hscaled

theorem hasDerivAt_rubanVelCoord2 (R0 b t : ℝ) :
    HasDerivAt (rubanVelCoord2 R0 b) (rubanAccelCoord2 R0 b t) t :=
  (accelCoord2_eq_product_deriv R0 b t) ▸
    (hasDerivAt_cos_mul 3 t).const_mul (R0 * (3 * b))

/-- Vector velocity is differentiable with derivative `rubanAcceleration`. -/
theorem hasDerivAt_rubanVelocity (R0 b t : ℝ) :
    HasDerivAt (rubanVelocity R0 b) (rubanAcceleration R0 b t) t := by
  have hx := (hasDerivAt_rubanVelCoord0 R0 b t).smul_const e0
  have hy := (hasDerivAt_rubanVelCoord1 R0 b t).smul_const e1
  have hz := (hasDerivAt_rubanVelCoord2 R0 b t).smul_const e2
  have hsum := (hx.add hy).add hz
  have hf : rubanVelocity R0 b =
      (fun x => rubanVelCoord0 R0 b x • e0) +
        (fun x => rubanVelCoord1 R0 b x • e1) +
        (fun x => rubanVelCoord2 R0 b x • e2) := by
    funext x
    exact rubanVelocity_eq_velCoords R0 b x
  rw [hf, rubanAcceleration_eq_coords]
  exact hsum

theorem rubanCenterline_second_deriv (R0 b t : ℝ) :
    deriv (deriv (rubanCenterline R0 b)) t = rubanAcceleration R0 b t := by
  have hfun : deriv (rubanCenterline R0 b) = rubanVelocity R0 b :=
    funext fun u => (hasDerivAt_rubanCenterline R0 b u).deriv
  rw [hfun]
  exact (hasDerivAt_rubanVelocity R0 b t).deriv

theorem rubanCenterline_second_deriv_norm_le {R0 b t : ℝ}
    (hR0 : 0 ≤ R0) (hb : 0 ≤ b) :
    ‖deriv (deriv (rubanCenterline R0 b)) t‖ ≤ (4 + 15 * b) * R0 := by
  rw [rubanCenterline_second_deriv]
  exact rubanAcceleration_norm_le_of_nonneg hR0 hb

theorem rubanCenterline_second_deriv_norm_le_nineteen {R0 b t : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    ‖deriv (deriv (rubanCenterline R0 b)) t‖ ≤ 19 * R0 := by
  have h := rubanCenterline_second_deriv_norm_le (t := t) hR0.le hb0.le
  have : (4 + 15 * b) * R0 ≤ 19 * R0 := by nlinarith [hb1]
  exact h.trans this

def rubanS12AccelStatus : String :=
  "S1.2_ACCEL_BOUND_AND_SECOND_DERIV_IDENTIFICATION_OK"

theorem rubanS12AccelStatus_recorded :
    rubanS12AccelStatus =
      "S1.2_ACCEL_BOUND_AND_SECOND_DERIV_IDENTIFICATION_OK" :=
  rfl

end SST.FiniteCore





