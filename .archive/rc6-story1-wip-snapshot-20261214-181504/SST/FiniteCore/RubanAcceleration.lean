import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SST.FiniteCore.RubanAnalytic
import SST.FiniteCore.RubanNormalSeparation

/-!
# S1.2 — Ruban acceleration bound (Amendment D)

Cylindrical orthonormal frame and closed-form second derivative field:

```
A(t) = R0 [ -(4+13 b cos(3t)) e_r - 12 b sin(3t) e_φ - 9 b sin(3t) e_z ]
```

Kernel-checked: `‖A‖ ≤ (4+15|b|)|R0|`. Identification `deriv(deriv X)=A` is the
remaining acceleration obligation for region Taylor estimates.
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace ContDiff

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
  simp [rubanEr, e0, e1, e2, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]

theorem rubanEφ_orthogonal_ez (t : ℝ) : ⟪rubanEφ t, e2⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [rubanEφ, e0, e1, e2, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]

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

/-- Remaining: identify `deriv (deriv X)` with the Amendment D closed form. -/
def rubanAccelerationDerivObligation : String :=
  "OPEN: deriv (deriv (rubanCenterline R0 b)) t = rubanAcceleration R0 b t"

theorem rubanAccelerationDerivObligation_recorded :
    rubanAccelerationDerivObligation =
      "OPEN: deriv (deriv (rubanCenterline R0 b)) t = rubanAcceleration R0 b t" :=
  rfl

def rubanS12AccelStatus : String :=
  "S1.2_ACCEL_CLOSED_FORM_BOUND_OK_SECOND_DERIV_IDENTIFICATION_OPEN"

theorem rubanS12AccelStatus_recorded :
    rubanS12AccelStatus =
      "S1.2_ACCEL_CLOSED_FORM_BOUND_OK_SECOND_DERIV_IDENTIFICATION_OPEN" :=
  rfl

end SST.FiniteCore



