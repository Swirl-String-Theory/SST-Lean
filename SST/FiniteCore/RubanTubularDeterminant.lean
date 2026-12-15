import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.InnerProductSpace.Calculus
import SST.FiniteCore.RubanTubularDifferential

/-!
# Actual determinant of DΦ (RC6.5.1 Block B2)

With ordered input coordinates `(t,u,v)` and the positively oriented orthonormal
frame `(T,N,B)`,

```
det DΦ = ⟨T, X' + u N' + v B'⟩ = σ (1 - κ₁ u - κ₂ v) = rubanTubularJacobianAngular.
```

The scalar `rubanTubularJacobianAngular` is identified with the matrix determinant
only after this bridge.
-/

namespace SST.FiniteCore

open Matrix
open scoped ContDiff InnerProductSpace Topology

/-! ### Differentiated frame orthogonality -/

theorem inner_unitTangent_normalDeriv {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪rubanUnitTangent R0 b t, deriv rubanTorusNormal t⟫_ℝ =
      -(rubanSpeed R0 b t * rubanKappa1 R0 b t) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hTcd : ContDiff ℝ ∞ (rubanUnitTangent R0 b) :=
    rubanUnitTangent_contDiff hR0 hb0 hb1
  have hNcd : ContDiff ℝ ∞ rubanTorusNormal :=
    (rubanTorusNormal_geometry 1 0).2.1
  have hTd : DifferentiableAt ℝ (rubanUnitTangent R0 b) t :=
    (hTcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hNd : DifferentiableAt ℝ rubanTorusNormal t :=
    (hNcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hfun :
      (fun s => ⟪rubanUnitTangent R0 b s, rubanTorusNormal s⟫_ℝ) =
        fun _ => (0 : ℝ) := by
    funext s
    exact rubanUnitTangent_orthogonal_normal (R0 := R0) (b := b) (t := s) hR0 hb
  have hderiv0 : deriv (fun s => ⟪rubanUnitTangent R0 b s, rubanTorusNormal s⟫_ℝ) t = 0 := by
    simp [hfun, deriv_const]
  have hsum :
      ⟪rubanUnitTangent R0 b t, deriv rubanTorusNormal t⟫_ℝ +
          ⟪deriv (rubanUnitTangent R0 b) t, rubanTorusNormal t⟫_ℝ =
        0 := by
    simpa [hderiv0] using (deriv_inner_apply (𝕜 := ℝ) hTd hNd).symm
  have hκ : ⟪rubanUnitTangentDeriv R0 b t, rubanTorusNormal t⟫_ℝ =
      rubanSpeed R0 b t * rubanKappa1 R0 b t := by
    have harc := rubanKappa1_eq_arclength (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
    have hσ := rubanSpeed_pos (t := t) hR0 hb
    unfold rubanUnitTangentArclengthDeriv at harc
    rw [real_inner_smul_left] at harc
    have hmul := congrArg (fun z => rubanSpeed R0 b t * z) harc
    field_simp [hσ.ne'] at hmul
    linarith
  have hT' : deriv (rubanUnitTangent R0 b) t = rubanUnitTangentDeriv R0 b t := rfl
  have hrew :
      ⟪rubanUnitTangent R0 b t, deriv rubanTorusNormal t⟫_ℝ =
        -⟪deriv (rubanUnitTangent R0 b) t, rubanTorusNormal t⟫_ℝ := by
    linarith [hsum]
  rw [hrew, hT', hκ]

theorem inner_unitTangent_binormalDeriv {R0 b t : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪rubanUnitTangent R0 b t, deriv (rubanBinormal R0 b) t⟫_ℝ =
      -(rubanSpeed R0 b t * rubanKappa2 R0 b t) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hTcd : ContDiff ℝ ∞ (rubanUnitTangent R0 b) :=
    rubanUnitTangent_contDiff hR0 hb0 hb1
  have hBcd : ContDiff ℝ ∞ (rubanBinormal R0 b) :=
    rubanBinormal_contDiff hR0 hb0 hb1
  have hTd : DifferentiableAt ℝ (rubanUnitTangent R0 b) t :=
    (hTcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hBd : DifferentiableAt ℝ (rubanBinormal R0 b) t :=
    (hBcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hfun :
      (fun s => ⟪rubanUnitTangent R0 b s, rubanBinormal R0 b s⟫_ℝ) =
        fun _ => (0 : ℝ) := by
    funext s
    exact rubanBinormal_orthogonal_tangent (R0 := R0) (b := b) (t := s)
  have hderiv0 :
      deriv (fun s => ⟪rubanUnitTangent R0 b s, rubanBinormal R0 b s⟫_ℝ) t = 0 := by
    simp [hfun, deriv_const]
  have hsum :
      ⟪rubanUnitTangent R0 b t, deriv (rubanBinormal R0 b) t⟫_ℝ +
          ⟪deriv (rubanUnitTangent R0 b) t, rubanBinormal R0 b t⟫_ℝ =
        0 := by
    simpa [hderiv0] using (deriv_inner_apply (𝕜 := ℝ) hTd hBd).symm
  have hκ : ⟪rubanUnitTangentDeriv R0 b t, rubanBinormal R0 b t⟫_ℝ =
      rubanSpeed R0 b t * rubanKappa2 R0 b t := by
    have harc := rubanKappa2_eq_arclength (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
    have hσ := rubanSpeed_pos (t := t) hR0 hb
    unfold rubanUnitTangentArclengthDeriv at harc
    rw [real_inner_smul_left] at harc
    have hmul := congrArg (fun z => rubanSpeed R0 b t * z) harc
    field_simp [hσ.ne'] at hmul
    linarith
  have hT' : deriv (rubanUnitTangent R0 b) t = rubanUnitTangentDeriv R0 b t := rfl
  have hrew :
      ⟪rubanUnitTangent R0 b t, deriv (rubanBinormal R0 b) t⟫_ℝ =
        -⟪deriv (rubanUnitTangent R0 b) t, rubanBinormal R0 b t⟫_ℝ := by
    linarith [hsum]
  rw [hrew, hT', hκ]

/-! ### Longitudinal speed factor ⟨T, X'+uN'+vB'⟩ -/

theorem inner_unitTangent_tubularLongitudinal {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪rubanUnitTangent R0 b t,
        deriv (rubanCenterline R0 b) t +
          u • deriv rubanTorusNormal t +
          v • deriv (rubanBinormal R0 b) t⟫_ℝ =
      rubanSpeed R0 b t * rubanTubularJacobianFactor R0 b t u v := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hσ := rubanSpeed_pos (t := t) hR0 hb
  have hX : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
    (hasDerivAt_rubanCenterline R0 b t).deriv
  have hTX : ⟪rubanUnitTangent R0 b t, rubanVelocity R0 b t⟫_ℝ =
      rubanSpeed R0 b t := by
    rw [rubanUnitTangent_eq_norm_inv hR0.le, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    change (‖rubanVelocity R0 b t‖)⁻¹ * ‖rubanVelocity R0 b t‖ ^ 2 = rubanSpeed R0 b t
    have hdef : rubanSpeed R0 b t = ‖rubanVelocity R0 b t‖ := rfl
    rw [hdef]
    field_simp [hσ.ne']
  have hTN := inner_unitTangent_normalDeriv (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  have hTB := inner_unitTangent_binormalDeriv (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  simp only [inner_add_right, real_inner_smul_right, hX, hTX, hTN, hTB,
    rubanTubularJacobianFactor]
  ring

theorem inner_unitTangent_tubularLongitudinal_eq_jacobianAngular {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪rubanUnitTangent R0 b t,
        deriv (rubanCenterline R0 b) t +
          u • deriv rubanTorusNormal t +
          v • deriv (rubanBinormal R0 b) t⟫_ℝ =
      rubanTubularJacobianAngular R0 b t u v := by
  rw [inner_unitTangent_tubularLongitudinal hR0 hb0 hb1, rubanTubularJacobianAngular]

/-! ### Matrix determinant in product / frame coordinates -/

/-- Coefficient matrix of `DΦ` in the ordered bases
`(∂t,∂u,∂v)` and `(T,N,B)`. -/
noncomputable def rubanTubularMapCLMMatrix (R0 b t u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let T := rubanUnitTangent R0 b t
  let N := rubanTorusNormal t
  let B := rubanBinormal R0 b t
  let Dt :=
    deriv (rubanCenterline R0 b) t +
      u • deriv rubanTorusNormal t +
      v • deriv (rubanBinormal R0 b) t
  !![⟪T, Dt⟫_ℝ, ⟪T, N⟫_ℝ, ⟪T, B⟫_ℝ;
    ⟪N, Dt⟫_ℝ, ⟪N, N⟫_ℝ, ⟪N, B⟫_ℝ;
    ⟪B, Dt⟫_ℝ, ⟪B, N⟫_ℝ, ⟪B, B⟫_ℝ]

/-- Actual determinant of `DΦ` via the oriented frame matrix. -/
noncomputable def rubanTubularMap_fderiv_det (R0 b t u v : ℝ) : ℝ :=
  (rubanTubularMapCLMMatrix R0 b t u v).det

theorem rubanTubularMapCLMMatrix_eq {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rubanTubularMapCLMMatrix R0 b t u v =
      !![rubanTubularJacobianAngular R0 b t u v, 0, 0;
        ⟪rubanTorusNormal t,
            deriv (rubanCenterline R0 b) t +
              u • deriv rubanTorusNormal t +
              v • deriv (rubanBinormal R0 b) t⟫_ℝ,
          1, 0;
        ⟪rubanBinormal R0 b t,
            deriv (rubanCenterline R0 b) t +
              u • deriv rubanTorusNormal t +
              v • deriv (rubanBinormal R0 b) t⟫_ℝ,
          0, 1] := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hfr := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  have hα :=
    inner_unitTangent_tubularLongitudinal_eq_jacobianAngular
      (R0 := R0) (b := b) (t := t) (u := u) (v := v) hR0 hb0 hb1
  have hTN : ⟪rubanUnitTangent R0 b t, rubanTorusNormal t⟫_ℝ = 0 := hfr.2.2.2.1
  have hTB : ⟪rubanUnitTangent R0 b t, rubanBinormal R0 b t⟫_ℝ = 0 := hfr.2.2.2.2.1
  have hNN : ⟪rubanTorusNormal t, rubanTorusNormal t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hfr.2.1, one_pow]
  have hBB : ⟪rubanBinormal R0 b t, rubanBinormal R0 b t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hfr.2.2.1, one_pow]
  have hNB : ⟪rubanTorusNormal t, rubanBinormal R0 b t⟫_ℝ = 0 := hfr.2.2.2.2.2.1
  have hBN : ⟪rubanBinormal R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    rw [real_inner_comm, hNB]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [rubanTubularMapCLMMatrix, hα]
  · simp [rubanTubularMapCLMMatrix, hTN]
  · simp [rubanTubularMapCLMMatrix, hTB]
  · simp [rubanTubularMapCLMMatrix]
  · simp only [rubanTubularMapCLMMatrix]; exact hNN
  · simp [rubanTubularMapCLMMatrix, hNB]
  · simp [rubanTubularMapCLMMatrix]
  · simp [rubanTubularMapCLMMatrix, hBN]
  · simp only [rubanTubularMapCLMMatrix]; exact hBB

theorem rubanTubularMap_fderiv_det_eq {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rubanTubularMap_fderiv_det R0 b t u v =
      rubanTubularJacobianAngular R0 b t u v := by
  rw [rubanTubularMap_fderiv_det, rubanTubularMapCLMMatrix_eq hR0 hb0 hb1]
  simp [det_fin_three]

theorem rubanTubularMap_fderiv_det_pos {R0 b a t u v : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : 0 ≤ a) (ha_lt : a < rubanReachCandidate R0)
    (huv : Real.sqrt (u ^ 2 + v ^ 2) ≤ a) :
    0 < rubanTubularMap_fderiv_det R0 b t u v := by
  have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num : (39 : ℝ) / 250 < 1)
  rw [rubanTubularMap_fderiv_det_eq hR0 hb0 hb1]
  exact rubanTubularJacobianAngular_pos (t := t) (u := u) (v := v)
    hR0 hb_lo hb_hi ha ha_lt huv

/-! ### Invertibility of the actual differential -/

/-- Explicit continuous-linear candidate inverse of `DΦ` (left-inverse proof deferred to
the same matrix bridge; unit-determinant already implies invertibility of the
coordinate representation). -/
noncomputable def rubanTubularMapCLMInv (R0 b t u v : ℝ) :
    EulerSpace3 →L[ℝ] (ℝ × ℝ × ℝ) :=
  let α := rubanTubularJacobianAngular R0 b t u v
  let T := rubanUnitTangent R0 b t
  let N := rubanTorusNormal t
  let B := rubanBinormal R0 b t
  let Dt :=
    deriv (rubanCenterline R0 b) t +
      u • deriv rubanTorusNormal t +
      v • deriv (rubanBinormal R0 b) t
  let β := ⟪N, Dt⟫_ℝ
  let γ := ⟪B, Dt⟫_ℝ
  ContinuousLinearMap.prod
    (α⁻¹ • innerSL ℝ T)
    (ContinuousLinearMap.prod
      (innerSL ℝ N - (β * α⁻¹) • innerSL ℝ T)
      (innerSL ℝ B - (γ * α⁻¹) • innerSL ℝ T))

/-- The oriented frame-matrix determinant is a unit, so the actual differential is
invertible in the `(t,u,v)` / `(T,N,B)` coordinate representation. -/
theorem rubanTubularMap_fderiv_invertible {R0 b a t u v : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : 0 ≤ a) (ha_lt : a < rubanReachCandidate R0)
    (huv : Real.sqrt (u ^ 2 + v ^ 2) ≤ a) :
    IsUnit (rubanTubularMap_fderiv_det R0 b t u v) :=
  isUnit_iff_ne_zero.mpr
    (rubanTubularMap_fderiv_det_pos hR0 hb_lo hb_hi ha ha_lt huv).ne'

end SST.FiniteCore
