import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import SST.FiniteCore.RubanCurvature
import SST.FiniteCore.RubanFrameOrthonormal
import SST.FiniteCore.RubanFraming

/-!
# S3.1 — Actual Ruban curvature components (RC6.5)

Geometric components `κ₁ = ⟨A,N⟩/σ²`, `κ₂ = ⟨A,B⟩/σ²` with
`√(κ₁²+κ₂²) ≤ ‖A‖/σ² ≤ 2.2251/R0` on the primary window, plus arclength
identification `κᵢ = ⟨dT/ds, ·⟩`.
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace ContDiff

/-- Speed `σ(t) = ‖X_b'(t)‖`. -/
noncomputable def rubanSpeed (R0 b t : ℝ) : ℝ :=
  ‖rubanVelocity R0 b t‖

/-- Geometric curvature component `κ₁ = ⟨A, N⟩ / σ²`. -/
noncomputable def rubanKappa1 (R0 b t : ℝ) : ℝ :=
  ⟪ rubanAcceleration R0 b t, rubanTorusNormal t⟫_ℝ / rubanSpeed R0 b t ^ 2

/-- Geometric curvature component `κ₂ = ⟨A, B⟩ / σ²`. -/
noncomputable def rubanKappa2 (R0 b t : ℝ) : ℝ :=
  ⟪ rubanAcceleration R0 b t, rubanBinormal R0 b t⟫_ℝ / rubanSpeed R0 b t ^ 2

/-- Norm of the normal curvature vector `(κ₁, κ₂)`. -/
noncomputable def rubanKappaNorm (R0 b t : ℝ) : ℝ :=
  Real.sqrt (rubanKappa1 R0 b t ^ 2 + rubanKappa2 R0 b t ^ 2)

theorem rubanSpeed_eq_R0_speedFactor {R0 b t : ℝ} (hR0 : 0 ≤ R0) :
    rubanSpeed R0 b t = R0 * rubanSpeedFactor b t :=
  rubanVelocity_norm_eq_R0_speedFactor hR0

theorem rubanSpeed_pos {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    0 < rubanSpeed R0 b t :=
  rubanVelocity_norm_pos hR0 hb

/-! ### Norm bound via Cauchy–Schwarz on the normal plane -/

/-- For orthonormal `N,B`, `√(⟨A,N⟩²+⟨A,B⟩²) ≤ ‖A‖`. -/
theorem orthonormal_pair_projection_norm_le {N B A : EulerSpace3}
    (hN : ‖N‖ = 1) (hB : ‖B‖ = 1) (hNB : ⟪ N, B⟫_ℝ = 0) :
    Real.sqrt (⟪ A, N⟫_ℝ ^ 2 + ⟪ A, B⟫_ℝ ^ 2) ≤ ‖A‖ := by
  set x := ⟪ A, N⟫_ℝ
  set y := ⟪ A, B⟫_ℝ
  have hnn : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  have horth : ⟪ x • N, y • B⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hNB, mul_zero, mul_zero]
  have hwsq : ‖x • N + y • B‖ ^ 2 = x ^ 2 + y ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (x := x • N) (y := y • B) horth
    have hxn : ‖x • N‖ = |x| := by rw [norm_smul, hN, mul_one, Real.norm_eq_abs]
    have hyn : ‖y • B‖ = |y| := by rw [norm_smul, hB, mul_one, Real.norm_eq_abs]
    rw [pow_two, h, hxn, hyn, ← pow_two, ← pow_two, sq_abs, sq_abs]
  have hAw : ⟪ A, x • N + y • B⟫_ℝ = x ^ 2 + y ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hCS : |⟪ A, x • N + y • B⟫_ℝ| ≤ ‖A‖ * ‖x • N + y • B‖ := abs_real_inner_le_norm _ _
  rw [hAw, abs_of_nonneg hnn] at hCS
  by_cases h0 : ‖x • N + y • B‖ = 0
  · have hz : x ^ 2 + y ^ 2 = 0 := by rw [← hwsq, h0]; ring
    rw [hz, Real.sqrt_zero]
    exact norm_nonneg A
  · have hwpos : 0 < ‖x • N + y • B‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [← hwsq, pow_two] at hCS
    have hle : ‖x • N + y • B‖ ≤ ‖A‖ := le_of_mul_le_mul_right hCS hwpos
    rw [← hwsq, Real.sqrt_sq (norm_nonneg _)]
    exact hle

theorem ruban_normal_projection_norm_le {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1)
    (A : EulerSpace3) :
    Real.sqrt
        (⟪ A, rubanTorusNormal t⟫_ℝ ^ 2 + ⟪ A, rubanBinormal R0 b t⟫_ℝ ^ 2) ≤ ‖A‖ := by
  have h := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  exact orthonormal_pair_projection_norm_le h.2.1 h.2.2.1 h.2.2.2.2.2.1

theorem rubanKappaNorm_le_curvatureBound {R0 b t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    rubanKappaNorm R0 b t ≤ rubanCurvatureBound R0 b t := by
  unfold rubanKappaNorm rubanKappa1 rubanKappa2 rubanCurvatureBound rubanSpeed
  set σ := ‖rubanVelocity R0 b t‖
  set A := rubanAcceleration R0 b t
  have hσpos : 0 < σ := rubanVelocity_norm_pos hR0 hb
  have hproj := ruban_normal_projection_norm_le (R0 := R0) (b := b) (t := t) hR0 hb A
  have hnn : 0 ≤ ⟪ A, rubanTorusNormal t⟫_ℝ ^ 2 + ⟪ A, rubanBinormal R0 b t⟫_ℝ ^ 2 := by
    positivity
  have hσ4 : Real.sqrt (σ ^ 4) = σ ^ 2 := by
    rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have halg :
      (⟪ A, rubanTorusNormal t⟫_ℝ / σ ^ 2) ^ 2 +
          (⟪ A, rubanBinormal R0 b t⟫_ℝ / σ ^ 2) ^ 2 =
        (⟪ A, rubanTorusNormal t⟫_ℝ ^ 2 + ⟪ A, rubanBinormal R0 b t⟫_ℝ ^ 2) / σ ^ 4 := by
    field_simp
  have hdiv :
      Real.sqrt
          ((⟪ A, rubanTorusNormal t⟫_ℝ / σ ^ 2) ^ 2 +
            (⟪ A, rubanBinormal R0 b t⟫_ℝ / σ ^ 2) ^ 2) =
        Real.sqrt
            (⟪ A, rubanTorusNormal t⟫_ℝ ^ 2 + ⟪ A, rubanBinormal R0 b t⟫_ℝ ^ 2) / σ ^ 2 := by
    rw [halg, Real.sqrt_div (y := σ ^ 4) hnn, hσ4]
  rw [hdiv]
  exact div_le_div_of_nonneg_right hproj (sq_nonneg σ)

theorem rubanKappaNorm_le_window_certificate {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    rubanKappaNorm R0 b t ≤ (2.2251 : ℝ) / R0 := by
  have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  exact (rubanKappaNorm_le_curvatureBound hR0 hb).trans
    (rubanCurvatureBound_le_window_certificate (t := t) hR0 hb_lo hb_hi)

/-! ### Arclength identification -/

noncomputable def rubanUnitTangentDeriv (R0 b t : ℝ) : EulerSpace3 :=
  deriv (rubanUnitTangent R0 b) t

theorem hasDerivAt_rubanUnitTangent {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasDerivAt (rubanUnitTangent R0 b) (rubanUnitTangentDeriv R0 b t) t :=
  ((rubanUnitTangent_contDiff hR0 hb0 hb1).differentiable (by simp) t).hasDerivAt

noncomputable def rubanUnitTangentArclengthDeriv (R0 b t : ℝ) : EulerSpace3 :=
  (rubanSpeed R0 b t)⁻¹ • rubanUnitTangentDeriv R0 b t

/-- `σ' = ⟨V,A⟩/σ`, obtained from `σ = √(‖V‖²)` via the chain rule. -/
private theorem hasDerivAt_rubanSpeed {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    HasDerivAt (rubanSpeed R0 b)
      (⟪ rubanVelocity R0 b t, rubanAcceleration R0 b t⟫_ℝ / rubanSpeed R0 b t) t := by
  have hV := hasDerivAt_rubanVelocity R0 b t
  have hσpos := rubanSpeed_pos (t := t) hR0 hb
  have hsq := hV.norm_sq
  have hne : ‖rubanVelocity R0 b t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hσpos.ne'
  have hsqrt := hsq.sqrt hne
  have hfe : (fun u => Real.sqrt (‖rubanVelocity R0 b u‖ ^ 2)) = rubanSpeed R0 b := by
    funext u
    show Real.sqrt (‖rubanVelocity R0 b u‖ ^ 2) = ‖rubanVelocity R0 b u‖
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfe] at hsqrt
  have hderiv_eq :
      (2 * ⟪ rubanVelocity R0 b t, rubanAcceleration R0 b t⟫_ℝ) /
          (2 * Real.sqrt (‖rubanVelocity R0 b t‖ ^ 2)) =
        ⟪ rubanVelocity R0 b t, rubanAcceleration R0 b t⟫_ℝ / rubanSpeed R0 b t := by
    have hdefeq : rubanSpeed R0 b t = ‖rubanVelocity R0 b t‖ := rfl
    rw [Real.sqrt_sq (norm_nonneg _), hdefeq, mul_div_mul_left _ _ (two_ne_zero)]
  rwa [hderiv_eq] at hsqrt

/-- `T' = σ⁻¹ • A + (−⟨V,A⟩/σ³) • V`, the product-rule derivative of `T = σ⁻¹ • V`. -/
private theorem rubanUnitTangentDeriv_eq {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rubanUnitTangentDeriv R0 b t =
      (rubanSpeed R0 b t)⁻¹ • rubanAcceleration R0 b t +
        (-(⟪ rubanVelocity R0 b t, rubanAcceleration R0 b t⟫_ℝ /
            rubanSpeed R0 b t ^ 3)) • rubanVelocity R0 b t := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hσpos := rubanSpeed_pos (t := t) hR0 hb
  have hσ := hasDerivAt_rubanSpeed (R0 := R0) (b := b) (t := t) hR0 hb
  have hV := hasDerivAt_rubanVelocity R0 b t
  have hinv : HasDerivAt (fun u => (rubanSpeed R0 b u)⁻¹)
      (-(⟪ rubanVelocity R0 b t, rubanAcceleration R0 b t⟫_ℝ / rubanSpeed R0 b t) /
        rubanSpeed R0 b t ^ 2) t :=
    hσ.inv hσpos.ne'
  have hprod := hinv.smul hV
  have hfun_eq : (fun u => (rubanSpeed R0 b u)⁻¹) • rubanVelocity R0 b = rubanUnitTangent R0 b := by
    funext u
    show (rubanSpeed R0 b u)⁻¹ • rubanVelocity R0 b u = rubanUnitTangent R0 b u
    exact (rubanUnitTangent_eq_norm_inv (t := u) hR0.le).symm
  rw [hfun_eq] at hprod
  have hcoeff :
      -(⟪ rubanVelocity R0 b t, rubanAcceleration R0 b t⟫_ℝ / rubanSpeed R0 b t) /
          rubanSpeed R0 b t ^ 2 =
        -(⟪ rubanVelocity R0 b t, rubanAcceleration R0 b t⟫_ℝ / rubanSpeed R0 b t ^ 3) := by
    field_simp [hσpos.ne']
  unfold rubanUnitTangentDeriv
  rw [hprod.deriv, hcoeff]

theorem inner_unitTangentDeriv_normal {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪ rubanUnitTangentDeriv R0 b t, rubanTorusNormal t⟫_ℝ =
      ⟪ rubanAcceleration R0 b t, rubanTorusNormal t⟫_ℝ / rubanSpeed R0 b t := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hσpos := rubanSpeed_pos (t := t) hR0 hb
  have horth : ⟪ rubanVelocity R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    have hgeom := (rubanTorusNormal_geometry R0 b).2.2 t
    have hder : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
      (hasDerivAt_rubanCenterline R0 b t).deriv
    simpa [hder] using hgeom.2
  rw [rubanUnitTangentDeriv_eq hR0 hb0 hb1, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, horth, mul_zero, add_zero]
  exact (div_eq_inv_mul _ _).symm

theorem inner_unitTangentDeriv_binormal {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪ rubanUnitTangentDeriv R0 b t, rubanBinormal R0 b t⟫_ℝ =
      ⟪ rubanAcceleration R0 b t, rubanBinormal R0 b t⟫_ℝ / rubanSpeed R0 b t := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hσpos := rubanSpeed_pos (t := t) hR0 hb
  have horth : ⟪ rubanVelocity R0 b t, rubanBinormal R0 b t⟫_ℝ = 0 := by
    have hTB := rubanBinormal_orthogonal_tangent (R0 := R0) (b := b) (t := t)
    have hTeq := rubanUnitTangent_eq_norm_inv (R0 := R0) (b := b) (t := t) hR0.le
    rw [hTeq, real_inner_smul_left] at hTB
    exact (mul_eq_zero.mp hTB).resolve_left (inv_ne_zero hσpos.ne')
  rw [rubanUnitTangentDeriv_eq hR0 hb0 hb1, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, horth, mul_zero, add_zero]
  exact (div_eq_inv_mul _ _).symm

theorem rubanKappa1_eq_arclength {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rubanKappa1 R0 b t =
      ⟪ rubanUnitTangentArclengthDeriv R0 b t, rubanTorusNormal t⟫_ℝ := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hσpos := rubanSpeed_pos (t := t) hR0 hb
  unfold rubanKappa1 rubanUnitTangentArclengthDeriv
  rw [real_inner_smul_left, inner_unitTangentDeriv_normal hR0 hb0 hb1]
  field_simp [hσpos.ne']

theorem rubanKappa2_eq_arclength {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rubanKappa2 R0 b t =
      ⟪ rubanUnitTangentArclengthDeriv R0 b t, rubanBinormal R0 b t⟫_ℝ := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hσpos := rubanSpeed_pos (t := t) hR0 hb
  unfold rubanKappa2 rubanUnitTangentArclengthDeriv
  rw [real_inner_smul_left, inner_unitTangentDeriv_binormal hR0 hb0 hb1]
  field_simp [hσpos.ne']

/-! ### Inverse-length scaling under positive dilation -/

/-- `(c • x)⁻¹ * c = x⁻¹` for any real `x`, given `c ≠ 0` — holds even when `x = 0`
thanks to the convention `(0:ℝ)⁻¹ = 0`. -/
private theorem inv_mul_cancel_scale {c x : ℝ} (hc : c ≠ 0) : (c * x)⁻¹ * c = x⁻¹ := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · field_simp

/-- `c * X / (c² * σ²) = c⁻¹ * (X/σ²)` for any reals `X, σ`, given `c ≠ 0`. -/
private theorem kappa_scale_eq {c σ X : ℝ} (hc : c ≠ 0) :
    c * X / (c ^ 2 * σ ^ 2) = c⁻¹ * (X / σ ^ 2) := by
  rcases eq_or_ne σ 0 with hσ | hσ
  · simp [hσ]
  · field_simp

/-- Inverse-length scaling under positive dilation `R0 ↦ c R0`. -/
theorem rubanKappaNorm_smul {c R0 b t : ℝ} (hc : 0 < c) :
    rubanKappaNorm (c * R0) b t = c⁻¹ * rubanKappaNorm R0 b t := by
  have hV : rubanVelocity (c * R0) b t = c • rubanVelocity R0 b t := by
    simp [rubanVelocity, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have hA : rubanAcceleration (c * R0) b t = c • rubanAcceleration R0 b t := by
    simp [rubanAcceleration, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have hUT : rubanUnitTangent (c * R0) b t = rubanUnitTangent R0 b t := by
    unfold rubanUnitTangent
    rw [hV, smul_smul, mul_assoc]
    congr 1
    exact inv_mul_cancel_scale hc.ne'
  have hB : rubanBinormal (c * R0) b t = rubanBinormal R0 b t := by
    unfold rubanBinormal
    rw [hUT]
  have hσ : rubanSpeed (c * R0) b t = c * rubanSpeed R0 b t := by
    unfold rubanSpeed
    rw [hV, norm_smul, Real.norm_of_nonneg hc.le]
  have hκ1 : rubanKappa1 (c * R0) b t = c⁻¹ * rubanKappa1 R0 b t := by
    unfold rubanKappa1
    rw [hA, hσ, real_inner_smul_left, mul_pow]
    exact kappa_scale_eq hc.ne'
  have hκ2 : rubanKappa2 (c * R0) b t = c⁻¹ * rubanKappa2 R0 b t := by
    unfold rubanKappa2
    rw [hA, hB, hσ, real_inner_smul_left, mul_pow]
    exact kappa_scale_eq hc.ne'
  unfold rubanKappaNorm
  rw [hκ1, hκ2]
  have hfactor : (c⁻¹ * rubanKappa1 R0 b t) ^ 2 + (c⁻¹ * rubanKappa2 R0 b t) ^ 2 =
      c⁻¹ ^ 2 * (rubanKappa1 R0 b t ^ 2 + rubanKappa2 R0 b t ^ 2) := by ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hc)]

end SST.FiniteCore
