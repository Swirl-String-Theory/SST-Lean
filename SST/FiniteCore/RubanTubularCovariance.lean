import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SST.FiniteCore.RubanTubularMap
import SST.FiniteCore.RubanTubularDifferential
import SST.FiniteCore.RubanTubularDeterminant
import SST.FiniteCore.RubanTwistedRibbon
import SST.FiniteCore.RubanReach
import SST.FiniteCore.TwistClosure.CircularTubeFrame

/-!
# Frame covariance for the Ruban tubular map (RC6.5.1 / RC7-P1)

Extends the pointwise constant-angle covariance to a smooth longitudinally
dependent passive angle `χ(t)`, applies it to RC6.3.1 angular and equal-arclength
frames, and records positive uniform scale behaviour.

RC7-P1 adds the actual parameter-domain rotation `G_χ`, its Fréchet derivative
(including `χ'` terms), `det DG_χ = 1`, and the chain-rule identity connecting
`DΦ_χ` to `DΦ`.

A passive change of normal coordinates is distinct from an active change of
material framing / physical vorticity. Equality of circular tube images does
**not** imply equality of physical vorticity fields.
-/

namespace SST.FiniteCore

open Matrix
open scoped ContDiff InnerProductSpace Topology

/-! ### Pathwise passive rotation χ(t) -/

/-- Pointwise identity along a longitudinally dependent passive angle. -/
theorem rubanTubularMap_frame_rotated_path (R0 b t u v : ℝ) (χ : ℝ → ℝ) :
    let fr := rubanRotatedFrame R0 b t (χ t)
    let uvχ := TwistClosure.rotatedNormalCoords u v (χ t)
    rubanCenterline R0 b t + uvχ.1 • fr.1 + uvχ.2 • fr.2 =
      rubanTubularMap R0 b t u v :=
  rubanTubularMap_frame_rotated R0 b t u v (χ t)

/-- Jacobian factor invariance under a pathwise passive rotation. -/
theorem rubanTubularJacobianFactor_frame_invariant_path (R0 b t u v : ℝ) (χ : ℝ → ℝ) :
    TwistClosure.tubularJacobian
        (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) (χ t)).1
        (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) (χ t)).2
        (TwistClosure.rotatedNormalCoords u v (χ t)).1
        (TwistClosure.rotatedNormalCoords u v (χ t)).2 =
      rubanTubularJacobianFactor R0 b t u v :=
  rubanTubularJacobianFactor_frame_invariant R0 b t u v (χ t)

/-- Angular Jacobian (σ·h) is likewise invariant under pathwise passive rotation. -/
theorem rubanTubularJacobianAngular_frame_invariant_path (R0 b t u v : ℝ) (χ : ℝ → ℝ) :
    rubanSpeed R0 b t *
        TwistClosure.tubularJacobian
          (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) (χ t)).1
          (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) (χ t)).2
          (TwistClosure.rotatedNormalCoords u v (χ t)).1
          (TwistClosure.rotatedNormalCoords u v (χ t)).2 =
      rubanTubularJacobianAngular R0 b t u v := by
  rw [rubanTubularJacobianFactor_frame_invariant_path, rubanTubularJacobianAngular]

/-- Actual frame-matrix determinant equals the pathwise-rotated scalar expression. -/
theorem rubanTubularMap_fderiv_det_frame_invariant_path
    {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) (χ : ℝ → ℝ) :
    rubanTubularMap_fderiv_det R0 b t u v =
      rubanSpeed R0 b t *
        TwistClosure.tubularJacobian
          (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) (χ t)).1
          (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) (χ t)).2
          (TwistClosure.rotatedNormalCoords u v (χ t)).1
          (TwistClosure.rotatedNormalCoords u v (χ t)).2 := by
  rw [rubanTubularMap_fderiv_det_eq hR0 hb0 hb1]
  exact (rubanTubularJacobianAngular_frame_invariant_path R0 b t u v χ).symm

/-! ### Application to RC6.3.1 angular and equal-arclength frames -/

/-- Angular winding `m` is a passive pathwise rotation by `m·t`. -/
theorem rubanTubularMap_angular_winding_frame (R0 b t u v : ℝ) (m : ℤ) :
    let χ := rubanAngularWindingPhase m
    let fr := rubanRotatedFrame R0 b t (χ t)
    let uvχ := TwistClosure.rotatedNormalCoords u v (χ t)
    rubanCenterline R0 b t + uvχ.1 • fr.1 + uvχ.2 • fr.2 =
      rubanTubularMap R0 b t u v :=
  rubanTubularMap_frame_rotated_path R0 b t u v (rubanAngularWindingPhase m)

/-- Equal-arclength winding is likewise a passive pathwise rotation. -/
theorem rubanTubularMap_arclength_winding_frame (R0 b t u v : ℝ) (m : ℤ) :
    let χ := rubanArclengthWindingPhase b m
    let fr := rubanRotatedFrame R0 b t (χ t)
    let uvχ := TwistClosure.rotatedNormalCoords u v (χ t)
    rubanCenterline R0 b t + uvχ.1 • fr.1 + uvχ.2 • fr.2 =
      rubanTubularMap R0 b t u v :=
  rubanTubularMap_frame_rotated_path R0 b t u v (rubanArclengthWindingPhase b m)

/-- Twisted angular normal recovers the rotated-frame first vector. -/
theorem rubanTwistedNormal_angular_eq_rotatedFrame (R0 b : ℝ) (m : ℤ) (t : ℝ) :
    rubanTwistedNormal_angular R0 b m t =
      (rubanRotatedFrame R0 b t (rubanAngularWindingPhase m t)).1 := by
  simp [rubanTwistedNormal_angular, rubanRotatedFrame, TwistClosure.rotatedFrame,
    rubanAngularWindingPhase]

/-- Twisted arclength normal recovers the rotated-frame first vector. -/
theorem rubanTwistedNormal_arclength_eq_rotatedFrame (R0 b : ℝ) (m : ℤ) (t : ℝ) :
    rubanTwistedNormal_arclength R0 b m t =
      (rubanRotatedFrame R0 b t (rubanArclengthWindingPhase b m t)).1 := by
  simp [rubanTwistedNormal_arclength, rubanRotatedFrame, TwistClosure.rotatedFrame,
    rubanArclengthWindingPhase]

/-! ### Positive uniform scale -/

private theorem inv_mul_cancel_scale {c x : ℝ} (hc : c ≠ 0) : (c * x)⁻¹ * c = x⁻¹ := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · field_simp

theorem rubanBinormal_smul {c R0 b t : ℝ} (hc : 0 < c) :
    rubanBinormal (c * R0) b t = rubanBinormal R0 b t := by
  have hV : rubanVelocity (c * R0) b t = c • rubanVelocity R0 b t := by
    simp [rubanVelocity, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have hUT : rubanUnitTangent (c * R0) b t = rubanUnitTangent R0 b t := by
    unfold rubanUnitTangent
    rw [hV, smul_smul]
    congr 1
    -- `(c * R0 * sf)⁻¹ * c = (R0 * sf)⁻¹`
    have hx : c * R0 * rubanSpeedFactor b t = c * (R0 * rubanSpeedFactor b t) := by
      ring
    rw [hx]
    exact inv_mul_cancel_scale (x := R0 * rubanSpeedFactor b t) hc.ne'
  unfold rubanBinormal
  rw [hUT]

theorem rubanKappa1_smul {c R0 b t : ℝ} (hc : 0 < c) :
    rubanKappa1 (c * R0) b t = c⁻¹ * rubanKappa1 R0 b t := by
  have hA : rubanAcceleration (c * R0) b t = c • rubanAcceleration R0 b t := by
    simp [rubanAcceleration, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have hσ : rubanSpeed (c * R0) b t = c * rubanSpeed R0 b t := by
    unfold rubanSpeed
    have hV : rubanVelocity (c * R0) b t = c • rubanVelocity R0 b t := by
      simp [rubanVelocity, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
    rw [hV, norm_smul, Real.norm_of_nonneg hc.le]
  unfold rubanKappa1
  rw [hA, hσ, real_inner_smul_left, mul_pow]
  rcases eq_or_ne (rubanSpeed R0 b t) 0 with hσ0 | hσ0
  · simp [hσ0]
  · field_simp

theorem rubanKappa2_smul {c R0 b t : ℝ} (hc : 0 < c) :
    rubanKappa2 (c * R0) b t = c⁻¹ * rubanKappa2 R0 b t := by
  have hA : rubanAcceleration (c * R0) b t = c • rubanAcceleration R0 b t := by
    simp [rubanAcceleration, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have hB := rubanBinormal_smul (c := c) (R0 := R0) (b := b) (t := t) hc
  have hσ : rubanSpeed (c * R0) b t = c * rubanSpeed R0 b t := by
    unfold rubanSpeed
    have hV : rubanVelocity (c * R0) b t = c • rubanVelocity R0 b t := by
      simp [rubanVelocity, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
    rw [hV, norm_smul, Real.norm_of_nonneg hc.le]
  unfold rubanKappa2
  rw [hA, hB, hσ, real_inner_smul_left, mul_pow]
  rcases eq_or_ne (rubanSpeed R0 b t) 0 with hσ0 | hσ0
  · simp [hσ0]
  · field_simp

/-- Homogeneous tubular embedding under positive dilation of `(R0,u,v)`. -/
theorem rubanTubularMap_smul {c R0 b t u v : ℝ} (hc : 0 < c) :
    rubanTubularMap (c * R0) b t (c * u) (c * v) =
      c • rubanTubularMap R0 b t u v := by
  unfold rubanTubularMap
  rw [rubanCenterline_smul, rubanBinormal_smul hc]
  simp [smul_add, smul_smul]

/-- Dimensionless Jacobian factor is scale-invariant under `(R0,u,v) ↦ (c R0, c u, c v)`. -/
theorem rubanTubularJacobianFactor_smul {c R0 b t u v : ℝ} (hc : 0 < c) :
    rubanTubularJacobianFactor (c * R0) b t (c * u) (c * v) =
      rubanTubularJacobianFactor R0 b t u v := by
  unfold rubanTubularJacobianFactor
  rw [rubanKappa1_smul hc, rubanKappa2_smul hc]
  -- `1 - (c⁻¹ k1)(c u) - (c⁻¹ k2)(c v) = 1 - k1 u - k2 v`
  have h1 : c⁻¹ * rubanKappa1 R0 b t * (c * u) = rubanKappa1 R0 b t * u := by
    field_simp [hc.ne']
  have h2 : c⁻¹ * rubanKappa2 R0 b t * (c * v) = rubanKappa2 R0 b t * v := by
    field_simp [hc.ne']
  simp [h1, h2]

/-- Angular Jacobian scales as length under positive dilation. -/
theorem rubanTubularJacobianAngular_smul {c R0 b t u v : ℝ} (hc : 0 < c) :
    rubanTubularJacobianAngular (c * R0) b t (c * u) (c * v) =
      c * rubanTubularJacobianAngular R0 b t u v := by
  unfold rubanTubularJacobianAngular
  have hσ : rubanSpeed (c * R0) b t = c * rubanSpeed R0 b t := by
    unfold rubanSpeed
    have hV : rubanVelocity (c * R0) b t = c • rubanVelocity R0 b t := by
      simp [rubanVelocity, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
    rw [hV, norm_smul, Real.norm_of_nonneg hc.le]
  rw [hσ, rubanTubularJacobianFactor_smul hc]
  ring

/-! ### RC7-P1: actual coordinate rotation `G_χ` and rotated tubular map -/

/-- Passive normal-coordinate rotation
`G_χ(t,u,v) = (t, cosχ·u + sinχ·v, −sinχ·u + cosχ·v)` with `χ = χ(t)`. -/
noncomputable def rubanCoordRotation (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let t := p.1
  let u := p.2.1
  let v := p.2.2
  let c := Real.cos (χ t)
  let s := Real.sin (χ t)
  (t, c * u + s * v, -s * u + c * v)

theorem rubanCoordRotation_eq (χ : ℝ → ℝ) (t u v : ℝ) :
    rubanCoordRotation χ (t, u, v) =
      (t,
        (TwistClosure.rotatedNormalCoords u v (χ t)).1,
        (TwistClosure.rotatedNormalCoords u v (χ t)).2) := by
  simp [rubanCoordRotation, TwistClosure.rotatedNormalCoords]

/-- Rotated-frame tubular map
`Φ_χ(t,u,v) = X(t) + u N_χ(t) + v B_χ(t)`. -/
noncomputable def rubanTubularMapRotated (R0 b : ℝ) (χ : ℝ → ℝ)
    (t u v : ℝ) : EulerSpace3 :=
  let fr := rubanRotatedFrame R0 b t (χ t)
  rubanCenterline R0 b t + u • fr.1 + v • fr.2

/-- Actual map identity: `Φ_χ ∘ G_χ = Φ`. -/
theorem rubanTubularMapRotated_comp_coordRotation (R0 b : ℝ) (χ : ℝ → ℝ)
    (t u v : ℝ) :
    rubanTubularMapRotated R0 b χ
        (rubanCoordRotation χ (t, u, v)).1
        (rubanCoordRotation χ (t, u, v)).2.1
        (rubanCoordRotation χ (t, u, v)).2.2 =
      rubanTubularMap R0 b t u v := by
  simp [rubanTubularMapRotated, rubanCoordRotation_eq]
  simpa using (rubanTubularMap_frame_rotated R0 b t u v (χ t))

theorem rubanTubularMapRotated_comp_coordRotation_prod (R0 b : ℝ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    (fun q : ℝ × ℝ × ℝ =>
        rubanTubularMapRotated R0 b χ q.1 q.2.1 q.2.2)
      (rubanCoordRotation χ p) =
      rubanTubularMap R0 b p.1 p.2.1 p.2.2 := by
  simpa [Prod.mk.eta] using
    rubanTubularMapRotated_comp_coordRotation R0 b χ p.1 p.2.1 p.2.2

/-- Coefficient matrix of `DG_χ` in the ordered bases `(∂t,∂u,∂v)`.
Includes the longitudinal `χ'` coupling in the first column. -/
noncomputable def rubanCoordRotationCLMMatrix (χ : ℝ → ℝ) (t u v : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let c := Real.cos (χ t)
  let s := Real.sin (χ t)
  let χ' := deriv χ t
  !![1, 0, 0;
    χ' * (-s * u + c * v), c, s;
    χ' * (-c * u - s * v), -s, c]

/-- Actual Fréchet derivative of `G_χ` as a continuous linear map. -/
noncomputable def rubanCoordRotationCLM (χ : ℝ → ℝ) (t u v : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let c := Real.cos (χ t)
  let s := Real.sin (χ t)
  let χ' := deriv χ t
  let a := χ' * (-s * u + c * v)
  let b := χ' * (-c * u - s * v)
  ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
    (ContinuousLinearMap.prod
      (a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        c • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (b • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-s) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem rubanCoordRotationCLM_apply (χ : ℝ → ℝ) (t u v : ℝ) (h : ℝ × ℝ × ℝ) :
    rubanCoordRotationCLM χ t u v h =
      let c := Real.cos (χ t)
      let s := Real.sin (χ t)
      let χ' := deriv χ t
      (h.1,
        χ' * (-s * u + c * v) * h.1 + c * h.2.1 + s * h.2.2,
        χ' * (-c * u - s * v) * h.1 + (-s) * h.2.1 + c * h.2.2) := by
  simp [rubanCoordRotationCLM, mul_comm, add_comm, add_left_comm, smul_eq_mul]

theorem rubanCoordRotationCLMMatrix_det (χ : ℝ → ℝ) (t u v : ℝ) :
    (rubanCoordRotationCLMMatrix χ t u v).det = 1 := by
  simp [rubanCoordRotationCLMMatrix, det_fin_three]
  have hc : Real.cos (χ t) ^ 2 + Real.sin (χ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (χ t)
  linear_combination hc

/-- `det(DG_χ) = 1` at every parameter point. -/
theorem rubanCoordRotation_fderiv_det_eq_one (χ : ℝ → ℝ) (t u v : ℝ) :
    (rubanCoordRotationCLMMatrix χ t u v).det = 1 :=
  rubanCoordRotationCLMMatrix_det χ t u v

/-- Angular winding phase recovers the RC7-P1 map identity. -/
theorem rubanTubularMapRotated_comp_coordRotation_angular
    (R0 b : ℝ) (m : ℤ) (t u v : ℝ) :
    rubanTubularMapRotated R0 b (rubanAngularWindingPhase m)
        (rubanCoordRotation (rubanAngularWindingPhase m) (t, u, v)).1
        (rubanCoordRotation (rubanAngularWindingPhase m) (t, u, v)).2.1
        (rubanCoordRotation (rubanAngularWindingPhase m) (t, u, v)).2.2 =
      rubanTubularMap R0 b t u v :=
  rubanTubularMapRotated_comp_coordRotation R0 b (rubanAngularWindingPhase m) t u v

/-- Equal-arclength winding phase recovers the RC7-P1 map identity. -/
theorem rubanTubularMapRotated_comp_coordRotation_arclength
    (R0 b : ℝ) (m : ℤ) (t u v : ℝ) :
    rubanTubularMapRotated R0 b (rubanArclengthWindingPhase b m)
        (rubanCoordRotation (rubanArclengthWindingPhase b m) (t, u, v)).1
        (rubanCoordRotation (rubanArclengthWindingPhase b m) (t, u, v)).2.1
        (rubanCoordRotation (rubanArclengthWindingPhase b m) (t, u, v)).2.2 =
      rubanTubularMap R0 b t u v :=
  rubanTubularMapRotated_comp_coordRotation R0 b
    (rubanArclengthWindingPhase b m) t u v

/-! ### RC7-P1: inverse rotation `G_{-χ}` and Fréchet / chain-rule obligations -/

/-- Pointwise left inverse: `G_{-χ} ∘ G_χ = id`. -/
theorem rubanCoordRotation_left_inverse (χ : ℝ → ℝ) (t u v : ℝ) :
    rubanCoordRotation (fun s => -χ s) (rubanCoordRotation χ (t, u, v)) = (t, u, v) := by
  dsimp [rubanCoordRotation]
  simp only [Real.cos_neg, Real.sin_neg]
  have hc : Real.cos (χ t) ^ 2 + Real.sin (χ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (χ t)
  refine Prod.ext rfl (Prod.ext ?hu ?hv)
  · -- recovers `u`
    linear_combination u * hc
  · -- recovers `v`
    linear_combination v * hc

/-- Pointwise right inverse: `G_χ ∘ G_{-χ} = id`. -/
theorem rubanCoordRotation_right_inverse (χ : ℝ → ℝ) (t u v : ℝ) :
    rubanCoordRotation χ (rubanCoordRotation (fun s => -χ s) (t, u, v)) = (t, u, v) := by
  -- `left_inverse` for `-χ` is exactly this composition.
  simpa using rubanCoordRotation_left_inverse (fun s => -χ s) t u v

/-- From `Φ_χ ∘ G_χ = Φ` and the inverse identity, `Φ_χ = Φ ∘ G_{-χ}`. -/
theorem rubanTubularMapRotated_eq_comp_coordRotation_neg
    (R0 b : ℝ) (χ : ℝ → ℝ) (t u v : ℝ) :
    rubanTubularMapRotated R0 b χ t u v =
      rubanTubularMap R0 b
        (rubanCoordRotation (fun s => -χ s) (t, u, v)).1
        (rubanCoordRotation (fun s => -χ s) (t, u, v)).2.1
        (rubanCoordRotation (fun s => -χ s) (t, u, v)).2.2 := by
  set q := rubanCoordRotation (fun s => -χ s) (t, u, v)
  have hcomp := rubanTubularMapRotated_comp_coordRotation R0 b χ q.1 q.2.1 q.2.2
  have hG : rubanCoordRotation χ q = (t, u, v) := by
    simpa [q] using rubanCoordRotation_right_inverse χ t u v
  -- `hcomp` : Φ_χ(G_χ(q)) = Φ(q); rewrite G_χ(q) = (t,u,v).
  have hrew :
      rubanTubularMapRotated R0 b χ
          (rubanCoordRotation χ q).1 (rubanCoordRotation χ q).2.1 (rubanCoordRotation χ q).2.2 =
        rubanTubularMapRotated R0 b χ t u v := by
    simp [hG]
  exact (hrew.symm.trans hcomp)

/-- ContDiff of `G_χ` when `χ` is ContDiff. -/
theorem rubanCoordRotation_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (rubanCoordRotation χ) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hχt : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => χ p.1) := hχ.comp ht
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos (χ p.1)) :=
    Real.contDiff_cos.comp hχt
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin (χ p.1)) :=
    Real.contDiff_sin.comp hχt
  have hu2 :
      ContDiff ℝ ∞
        (fun p : ℝ × ℝ × ℝ => Real.cos (χ p.1) * p.2.1 + Real.sin (χ p.1) * p.2.2) :=
    (hc.mul hu).add (hs.mul hv)
  have hv2 :
      ContDiff ℝ ∞
        (fun p : ℝ × ℝ × ℝ => (-Real.sin (χ p.1)) * p.2.1 + Real.cos (χ p.1) * p.2.2) :=
    (hs.neg.mul hu).add (hc.mul hv)
  convert ht.prodMk (hu2.prodMk hv2) using 1
  funext p
  simp [rubanCoordRotation]

theorem rubanCoordRotation_differentiableAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (rubanCoordRotation χ) p :=
  ((rubanCoordRotation_contDiff hχ).differentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt

/-! ### RC7-P1: scalar transverse coordinates `U`, `V` and Fréchet decomposition -/

/-- Transverse coordinate `U = u cos χ + v sin χ`. -/
noncomputable def rubanCoordRotationU (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos (χ p.1) * p.2.1 + Real.sin (χ p.1) * p.2.2

/-- Transverse coordinate `V = −u sin χ + v cos χ`. -/
noncomputable def rubanCoordRotationV (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (-Real.sin (χ p.1)) * p.2.1 + Real.cos (χ p.1) * p.2.2

theorem rubanCoordRotation_eq_UV (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    rubanCoordRotation χ p = (p.1, rubanCoordRotationU χ p, rubanCoordRotationV χ p) := by
  simp [rubanCoordRotation, rubanCoordRotationU, rubanCoordRotationV]
/-- Scalar Fréchet derivative of `U` (aligned with the middle row of `DG_χ`).
`DU[h] = χ'·V·h_t + cos χ · h_u + sin χ · h_v`. -/
noncomputable def rubanCoordRotationU_fderivCLM (χ : ℝ → ℝ) (t u v : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let c := Real.cos (χ t)
  let s := Real.sin (χ t)
  let χ' := deriv χ t
  let a := χ' * (-s * u + c * v)
  a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    c • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Scalar Fréchet derivative of `V` (aligned with the bottom row of `DG_χ`).
`DV[h] = −χ'·U·h_t − sin χ · h_u + cos χ · h_v`. -/
noncomputable def rubanCoordRotationV_fderivCLM (χ : ℝ → ℝ) (t u v : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let c := Real.cos (χ t)
  let s := Real.sin (χ t)
  let χ' := deriv χ t
  let b := χ' * (-c * u - s * v)
  b • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (-s) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem rubanCoordRotationU_fderivCLM_apply (χ : ℝ → ℝ) (t u v : ℝ) (h : ℝ × ℝ × ℝ) :
    rubanCoordRotationU_fderivCLM χ t u v h =
      deriv χ t * (-Real.sin (χ t) * u + Real.cos (χ t) * v) * h.1 +
        Real.cos (χ t) * h.2.1 + Real.sin (χ t) * h.2.2 := by
  simp [rubanCoordRotationU_fderivCLM, smul_eq_mul]

theorem rubanCoordRotationV_fderivCLM_apply (χ : ℝ → ℝ) (t u v : ℝ) (h : ℝ × ℝ × ℝ) :
    rubanCoordRotationV_fderivCLM χ t u v h =
      deriv χ t * (-Real.cos (χ t) * u - Real.sin (χ t) * v) * h.1 +
        (-Real.sin (χ t)) * h.2.1 + Real.cos (χ t) * h.2.2 := by
  simp [rubanCoordRotationV_fderivCLM, smul_eq_mul]

/-- User-facing scalar formula: `DU[h] = χ'·V·h_t + cos χ · h_u + sin χ · h_v`. -/
theorem rubanCoordRotationU_fderivCLM_eq_UV_formula (χ : ℝ → ℝ) (t u v : ℝ)
    (h : ℝ × ℝ × ℝ) :
    rubanCoordRotationU_fderivCLM χ t u v h =
      deriv χ t * rubanCoordRotationV χ (t, u, v) * h.1 +
        Real.cos (χ t) * h.2.1 + Real.sin (χ t) * h.2.2 := by
  simp [rubanCoordRotationU_fderivCLM_apply, rubanCoordRotationV]

/-- User-facing scalar formula: `DV[h] = −χ'·U·h_t − sin χ · h_u + cos χ · h_v`. -/
theorem rubanCoordRotationV_fderivCLM_eq_UV_formula (χ : ℝ → ℝ) (t u v : ℝ)
    (h : ℝ × ℝ × ℝ) :
    rubanCoordRotationV_fderivCLM χ t u v h =
      (-deriv χ t * rubanCoordRotationU χ (t, u, v)) * h.1 +
        (-Real.sin (χ t)) * h.2.1 + Real.cos (χ t) * h.2.2 := by
  simp [rubanCoordRotationV_fderivCLM_apply, rubanCoordRotationU]
  ring

/-- `DG_χ[h] = (h_t, DU[h], DV[h])` — scalar decomposition of the CLM. -/
theorem rubanCoordRotationCLM_eq_UV (χ : ℝ → ℝ) (t u v : ℝ) (h : ℝ × ℝ × ℝ) :
    rubanCoordRotationCLM χ t u v h =
      (h.1,
        rubanCoordRotationU_fderivCLM χ t u v h,
        rubanCoordRotationV_fderivCLM χ t u v h) := by
  simp [rubanCoordRotationCLM, rubanCoordRotationU_fderivCLM, rubanCoordRotationV_fderivCLM]

theorem rubanCoordRotationU_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (rubanCoordRotationU χ) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hχt : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => χ p.1) := hχ.comp ht
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos (χ p.1)) :=
    Real.contDiff_cos.comp hχt
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin (χ p.1)) :=
    Real.contDiff_sin.comp hχt
  exact (hc.mul hu).add (hs.mul hv)

theorem rubanCoordRotationV_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (rubanCoordRotationV χ) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hχt : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => χ p.1) := hχ.comp ht
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos (χ p.1)) :=
    Real.contDiff_cos.comp hχt
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin (χ p.1)) :=
    Real.contDiff_sin.comp hχt
  exact (hs.neg.mul hu).add (hc.mul hv)

private theorem hasDerivAt_rubanCoordRotationU_t {χ : ℝ → ℝ} {t u v : ℝ}
    (hχ : DifferentiableAt ℝ χ t) :
    HasDerivAt (fun t' : ℝ => rubanCoordRotationU χ (t', u, v))
      (deriv χ t * rubanCoordRotationV χ (t, u, v)) t := by
  have hχ' := hχ.hasDerivAt
  have hcos := (Real.hasDerivAt_cos (χ t)).scomp t hχ'
  have hsin := (Real.hasDerivAt_sin (χ t)).scomp t hχ'
  have hsum := (hcos.mul_const u).add (hsin.mul_const v)
  have hderiv :
      deriv χ t • (-Real.sin (χ t)) * u + deriv χ t • Real.cos (χ t) * v =
        deriv χ t * rubanCoordRotationV χ (t, u, v) := by
    simp [rubanCoordRotationV, smul_eq_mul, mul_add, mul_comm, mul_left_comm]
  exact (hsum.congr_deriv hderiv)

private theorem hasDerivAt_rubanCoordRotationU_u (χ : ℝ → ℝ) (t u v : ℝ) :
    HasDerivAt (fun u' : ℝ => rubanCoordRotationU χ (t, u', v))
      (Real.cos (χ t)) u := by
  have hsum :=
    ((hasDerivAt_id' u).const_mul (Real.cos (χ t))).add
      (hasDerivAt_const u (Real.sin (χ t) * v))
  have hderiv : Real.cos (χ t) * 1 + 0 = Real.cos (χ t) := by ring
  exact hsum.congr_deriv hderiv

private theorem hasDerivAt_rubanCoordRotationU_v (χ : ℝ → ℝ) (t u v : ℝ) :
    HasDerivAt (fun v' : ℝ => rubanCoordRotationU χ (t, u, v'))
      (Real.sin (χ t)) v := by
  have hsum :=
    (hasDerivAt_const v (Real.cos (χ t) * u)).add
      ((hasDerivAt_id' v).const_mul (Real.sin (χ t)))
  have hderiv : 0 + Real.sin (χ t) * 1 = Real.sin (χ t) := by ring
  exact hsum.congr_deriv hderiv

private theorem hasDerivAt_rubanCoordRotationV_t {χ : ℝ → ℝ} {t u v : ℝ}
    (hχ : DifferentiableAt ℝ χ t) :
    HasDerivAt (fun t' : ℝ => rubanCoordRotationV χ (t', u, v))
      (-deriv χ t * rubanCoordRotationU χ (t, u, v)) t := by
  have hχ' := hχ.hasDerivAt
  have hcos := (Real.hasDerivAt_cos (χ t)).scomp t hχ'
  have hsin := (Real.hasDerivAt_sin (χ t)).scomp t hχ'
  have hsum := (hsin.neg.mul_const u).add (hcos.mul_const v)
  have hderiv :
      -(deriv χ t • Real.cos (χ t)) * u + deriv χ t • (-Real.sin (χ t)) * v =
        -deriv χ t * rubanCoordRotationU χ (t, u, v) := by
    simp [rubanCoordRotationU, smul_eq_mul, mul_add, mul_comm, mul_left_comm]
  exact hsum.congr_deriv hderiv

private theorem hasDerivAt_rubanCoordRotationV_u (χ : ℝ → ℝ) (t u v : ℝ) :
    HasDerivAt (fun u' : ℝ => rubanCoordRotationV χ (t, u', v))
      (-Real.sin (χ t)) u := by
  have hsum :=
    ((hasDerivAt_id' u).const_mul (-Real.sin (χ t))).add
      (hasDerivAt_const u (Real.cos (χ t) * v))
  have hderiv : (-Real.sin (χ t)) * 1 + 0 = -Real.sin (χ t) := by ring
  exact hsum.congr_deriv hderiv

private theorem hasDerivAt_rubanCoordRotationV_v (χ : ℝ → ℝ) (t u v : ℝ) :
    HasDerivAt (fun v' : ℝ => rubanCoordRotationV χ (t, u, v'))
      (Real.cos (χ t)) v := by
  have hsum :=
    (hasDerivAt_const v ((-Real.sin (χ t)) * u)).add
      ((hasDerivAt_id' v).const_mul (Real.cos (χ t)))
  have hderiv : 0 + Real.cos (χ t) * 1 = Real.cos (χ t) := by ring
  exact hsum.congr_deriv hderiv

theorem rubanCoordRotationU_differentiableAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (rubanCoordRotationU χ) p :=
  ((rubanCoordRotationU_contDiff hχ).differentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt

theorem rubanCoordRotationV_differentiableAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (rubanCoordRotationV χ) p :=
  ((rubanCoordRotationV_contDiff hχ).differentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt

private theorem rubanCoordRotation_prod3_decomp (h : ℝ × ℝ × ℝ) :
    h = h.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        h.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        h.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  apply Prod.ext
  · simp
  · apply Prod.ext <;> simp

private theorem rubanCoordRotationU_fderiv_basis_t {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationU χ) (t, u, v) (1, 0, 0) =
      deriv χ t * rubanCoordRotationV χ (t, u, v) := by
  have hda := rubanCoordRotationU_differentiableAt hχ (t, u, v)
  have hpath : HasDerivAt (fun t' : ℝ => ((t', u, v) : ℝ × ℝ × ℝ)) (1, 0, 0) t := by
    simpa using
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_const t v))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt t hpath
  have hχt : DifferentiableAt ℝ χ t :=
    (hχ.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
  exact HasDerivAt.unique hslice (hasDerivAt_rubanCoordRotationU_t hχt)

private theorem rubanCoordRotationU_fderiv_basis_u {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationU χ) (t, u, v) (0, 1, 0) = Real.cos (χ t) := by
  have hda := rubanCoordRotationU_differentiableAt hχ (t, u, v)
  have hpath : HasDerivAt (fun u' : ℝ => ((t, u', v) : ℝ × ℝ × ℝ)) (0, 1, 0) u := by
    simpa using
      ((hasDerivAt_const u t).prodMk
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt u hpath
  exact HasDerivAt.unique hslice (hasDerivAt_rubanCoordRotationU_u χ t u v)

private theorem rubanCoordRotationU_fderiv_basis_v {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationU χ) (t, u, v) (0, 0, 1) = Real.sin (χ t) := by
  have hda := rubanCoordRotationU_differentiableAt hχ (t, u, v)
  have hpath : HasDerivAt (fun v' : ℝ => ((t, u, v') : ℝ × ℝ × ℝ)) (0, 0, 1) v := by
    simpa using
      ((hasDerivAt_const v t).prodMk
        ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt v hpath
  exact HasDerivAt.unique hslice (hasDerivAt_rubanCoordRotationU_v χ t u v)

theorem rubanCoordRotationU_fderiv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationU χ) (t, u, v) =
      rubanCoordRotationU_fderivCLM χ t u v := by
  apply ContinuousLinearMap.ext
  intro h
  have ht := rubanCoordRotationU_fderiv_basis_t hχ t u v
  have hu := rubanCoordRotationU_fderiv_basis_u hχ t u v
  have hv := rubanCoordRotationU_fderiv_basis_v hχ t u v
  have hL :=
    calc
      fderiv ℝ (rubanCoordRotationU χ) (t, u, v)
          (h.1 • (1, 0, 0) + h.2.1 • (0, 1, 0) + h.2.2 • (0, 0, 1)) =
        h.1 • fderiv ℝ (rubanCoordRotationU χ) (t, u, v) (1, 0, 0) +
          h.2.1 • fderiv ℝ (rubanCoordRotationU χ) (t, u, v) (0, 1, 0) +
          h.2.2 • fderiv ℝ (rubanCoordRotationU χ) (t, u, v) (0, 0, 1) := by
        simp only [map_add, map_smul]
      _ = h.1 • (deriv χ t * rubanCoordRotationV χ (t, u, v)) +
            h.2.1 • Real.cos (χ t) + h.2.2 • Real.sin (χ t) := by
        rw [ht, hu, hv]
      _ = rubanCoordRotationU_fderivCLM χ t u v h := by
        simp [rubanCoordRotationU_fderivCLM_eq_UV_formula, smul_eq_mul, mul_comm]
  rw [← rubanCoordRotation_prod3_decomp h] at hL
  exact hL

theorem rubanCoordRotationU_hasFDerivAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    HasFDerivAt (rubanCoordRotationU χ)
      (rubanCoordRotationU_fderivCLM χ t u v) (t, u, v) := by
  have hda := rubanCoordRotationU_differentiableAt hχ (t, u, v)
  rw [← rubanCoordRotationU_fderiv hχ t u v]
  exact hda.hasFDerivAt

private theorem rubanCoordRotationV_fderiv_basis_t {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationV χ) (t, u, v) (1, 0, 0) =
      -deriv χ t * rubanCoordRotationU χ (t, u, v) := by
  have hda := rubanCoordRotationV_differentiableAt hχ (t, u, v)
  have hpath : HasDerivAt (fun t' : ℝ => ((t', u, v) : ℝ × ℝ × ℝ)) (1, 0, 0) t := by
    simpa using
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_const t v))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt t hpath
  have hχt : DifferentiableAt ℝ χ t :=
    (hχ.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
  exact HasDerivAt.unique hslice (hasDerivAt_rubanCoordRotationV_t hχt)

private theorem rubanCoordRotationV_fderiv_basis_u {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationV χ) (t, u, v) (0, 1, 0) = -Real.sin (χ t) := by
  have hda := rubanCoordRotationV_differentiableAt hχ (t, u, v)
  have hpath : HasDerivAt (fun u' : ℝ => ((t, u', v) : ℝ × ℝ × ℝ)) (0, 1, 0) u := by
    simpa using
      ((hasDerivAt_const u t).prodMk
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt u hpath
  exact HasDerivAt.unique hslice (hasDerivAt_rubanCoordRotationV_u χ t u v)

private theorem rubanCoordRotationV_fderiv_basis_v {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationV χ) (t, u, v) (0, 0, 1) = Real.cos (χ t) := by
  have hda := rubanCoordRotationV_differentiableAt hχ (t, u, v)
  have hpath : HasDerivAt (fun v' : ℝ => ((t, u, v') : ℝ × ℝ × ℝ)) (0, 0, 1) v := by
    simpa using
      ((hasDerivAt_const v t).prodMk
        ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt v hpath
  exact HasDerivAt.unique hslice (hasDerivAt_rubanCoordRotationV_v χ t u v)

theorem rubanCoordRotationV_fderiv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotationV χ) (t, u, v) =
      rubanCoordRotationV_fderivCLM χ t u v := by
  apply ContinuousLinearMap.ext
  intro h
  have ht := rubanCoordRotationV_fderiv_basis_t hχ t u v
  have hu := rubanCoordRotationV_fderiv_basis_u hχ t u v
  have hv := rubanCoordRotationV_fderiv_basis_v hχ t u v
  have hL :=
    calc
      fderiv ℝ (rubanCoordRotationV χ) (t, u, v)
          (h.1 • (1, 0, 0) + h.2.1 • (0, 1, 0) + h.2.2 • (0, 0, 1)) =
        h.1 • fderiv ℝ (rubanCoordRotationV χ) (t, u, v) (1, 0, 0) +
          h.2.1 • fderiv ℝ (rubanCoordRotationV χ) (t, u, v) (0, 1, 0) +
          h.2.2 • fderiv ℝ (rubanCoordRotationV χ) (t, u, v) (0, 0, 1) := by
        simp only [map_add, map_smul]
      _ = h.1 • (-deriv χ t * rubanCoordRotationU χ (t, u, v)) +
            h.2.1 • (-Real.sin (χ t)) + h.2.2 • Real.cos (χ t) := by
        rw [ht, hu, hv]
      _ = rubanCoordRotationV_fderivCLM χ t u v h := by
        simp [rubanCoordRotationV_fderivCLM_eq_UV_formula, smul_eq_mul, mul_comm]
  rw [← rubanCoordRotation_prod3_decomp h] at hL
  exact hL

theorem rubanCoordRotationV_hasFDerivAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    HasFDerivAt (rubanCoordRotationV χ)
      (rubanCoordRotationV_fderivCLM χ t u v) (t, u, v) := by
  have hda := rubanCoordRotationV_differentiableAt hχ (t, u, v)
  rw [← rubanCoordRotationV_fderiv hχ t u v]
  exact hda.hasFDerivAt

/-- Combine longitudinal projection with scalar `DU`/`DV`. -/
theorem rubanCoordRotation_hasFDerivAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    HasFDerivAt (rubanCoordRotation χ)
      (rubanCoordRotationCLM χ t u v) (t, u, v) := by
  have ht : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (t, u, v) := by
    simpa using (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := (t, u, v))
  have hU := rubanCoordRotationU_hasFDerivAt hχ t u v
  have hV := rubanCoordRotationV_hasFDerivAt hχ t u v
  have hprod := ht.prodMk (hU.prodMk hV)
  have hfun :
      rubanCoordRotation χ =
        fun p : ℝ × ℝ × ℝ => (p.1, rubanCoordRotationU χ p, rubanCoordRotationV χ p) := by
    funext p; exact rubanCoordRotation_eq_UV χ p
  rw [hfun]
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro h
  simp [rubanCoordRotationCLM_eq_UV]

theorem rubanCoordRotation_fderiv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotation χ) (t, u, v) = rubanCoordRotationCLM χ t u v :=
  (rubanCoordRotation_hasFDerivAt hχ t u v).fderiv

/-- Same Fréchet acceptance for the inverse rotation `G_{-χ}`. -/
theorem rubanCoordRotation_neg_hasFDerivAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    HasFDerivAt (rubanCoordRotation (fun s => -χ s))
      (rubanCoordRotationCLM (fun s => -χ s) t u v) (t, u, v) :=
  rubanCoordRotation_hasFDerivAt hχ.neg t u v

theorem rubanCoordRotation_neg_fderiv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    fderiv ℝ (rubanCoordRotation (fun s => -χ s)) (t, u, v) =
      rubanCoordRotationCLM (fun s => -χ s) t u v :=
  (rubanCoordRotation_neg_hasFDerivAt hχ t u v).fderiv

/-- Oriented volume Jacobian of `DG_χ` equals the coefficient-matrix determinant `1`. -/
theorem rubanCoordRotation_fderiv_volume_eq_matrix_det {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    (rubanCoordRotationCLMMatrix χ t u v).det = 1 ∧
      fderiv ℝ (rubanCoordRotation χ) (t, u, v) = rubanCoordRotationCLM χ t u v :=
  ⟨rubanCoordRotationCLMMatrix_det χ t u v, rubanCoordRotation_fderiv hχ t u v⟩

/-! ### Chain rule via `Φ_χ = Φ ∘ G_{-χ}` -/

theorem rubanCoordRotation_comp_neg_eq_id (χ : ℝ → ℝ) :
    rubanCoordRotation (fun s => -χ s) ∘ rubanCoordRotation χ = id := by
  funext p
  simpa [Prod.mk.eta] using rubanCoordRotation_left_inverse χ p.1 p.2.1 p.2.2

theorem rubanCoordRotation_neg_comp_eq_id (χ : ℝ → ℝ) :
    rubanCoordRotation χ ∘ rubanCoordRotation (fun s => -χ s) = id := by
  funext p
  simpa [Prod.mk.eta] using rubanCoordRotation_right_inverse χ p.1 p.2.1 p.2.2

/-- Differentiating `G_{-χ} ∘ G_χ = id` yields `DG_{-χ}(G_χ p) ∘ DG_χ p = id`. -/
theorem rubanCoordRotationCLM_comp_inverse {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    let q := rubanCoordRotation χ (t, u, v)
    (rubanCoordRotationCLM (fun s => -χ s) q.1 q.2.1 q.2.2).comp
        (rubanCoordRotationCLM χ t u v) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  intro q
  have hG := rubanCoordRotation_hasFDerivAt hχ t u v
  have hGn := rubanCoordRotation_neg_hasFDerivAt hχ q.1 q.2.1 q.2.2
  have hcomp := hGn.comp (x := (t, u, v)) hG
  have hfun :
      rubanCoordRotation (fun s => -χ s) ∘ rubanCoordRotation χ = id :=
    rubanCoordRotation_comp_neg_eq_id χ
  have hcomp' :
      HasFDerivAt (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
        ((rubanCoordRotationCLM (fun s => -χ s) q.1 q.2.1 q.2.2).comp
          (rubanCoordRotationCLM χ t u v)) (t, u, v) := by
    simpa [hfun] using hcomp
  have hid : HasFDerivAt (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (t, u, v) :=
    hasFDerivAt_id _
  exact HasFDerivAt.unique hcomp' hid

/-- `Φ_χ` as a map on the parameter product. -/
noncomputable def rubanTubularMapRotatedProd (R0 b : ℝ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : EulerSpace3 :=
  rubanTubularMapRotated R0 b χ p.1 p.2.1 p.2.2

theorem rubanTubularMapRotatedProd_eq_comp_neg (R0 b : ℝ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rubanTubularMapRotatedProd R0 b χ p =
      (fun q : ℝ × ℝ × ℝ => rubanTubularMap R0 b q.1 q.2.1 q.2.2)
        (rubanCoordRotation (fun s => -χ s) p) := by
  simpa [rubanTubularMapRotatedProd, Prod.mk.eta] using
    rubanTubularMapRotated_eq_comp_coordRotation_neg R0 b χ p.1 p.2.1 p.2.2

/-- Fréchet derivative of `Φ_χ` via `Φ_χ = Φ ∘ G_{-χ}`. -/
theorem rubanTubularMapRotated_hasFDerivAt {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    let q := rubanCoordRotation (fun s => -χ s) (t, u, v)
    HasFDerivAt (rubanTubularMapRotatedProd R0 b χ)
      ((rubanTubularMapCLM R0 b q.1 q.2.1 q.2.2).comp
        (rubanCoordRotationCLM (fun s => -χ s) t u v)) (t, u, v) := by
  intro q
  have hΦ := rubanTubularMap_hasFDerivAt hR0 hb0 hb1 q.1 q.2.1 q.2.2
  have hG := rubanCoordRotation_neg_hasFDerivAt hχ t u v
  have hcomp := hΦ.comp (x := (t, u, v)) hG
  have hfun :
      rubanTubularMapRotatedProd R0 b χ =
        (fun q : ℝ × ℝ × ℝ => rubanTubularMap R0 b q.1 q.2.1 q.2.2) ∘
          rubanCoordRotation (fun s => -χ s) := by
    funext p
    exact rubanTubularMapRotatedProd_eq_comp_neg R0 b χ p
  simpa [hfun] using hcomp

/-- Chain rule: `D(Φ_χ)(G_χ p) ∘ DG_χ p = D(Φ) p`. -/
theorem rubanTubularMapRotated_fderiv_comp_coordRotation {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t u v : ℝ) :
    let p := (t, u, v)
    let q := rubanCoordRotation χ p
    (fderiv ℝ (rubanTubularMapRotatedProd R0 b χ) q).comp
        (fderiv ℝ (rubanCoordRotation χ) p) =
      fderiv ℝ (fun r : ℝ × ℝ × ℝ => rubanTubularMap R0 b r.1 r.2.1 r.2.2) p := by
  intro p q
  have hΦχ := rubanTubularMapRotated_hasFDerivAt hR0 hb0 hb1 hχ q.1 q.2.1 q.2.2
  have hG := rubanCoordRotation_hasFDerivAt hχ t u v
  -- `G_{-χ}(G_χ p) = p`
  have hqinv : rubanCoordRotation (fun s => -χ s) q = p := by
    simpa [p, q] using rubanCoordRotation_left_inverse χ t u v
  -- Expand both sides onto CLMs.
  have hL :
      (fderiv ℝ (rubanTubularMapRotatedProd R0 b χ) q).comp
          (fderiv ℝ (rubanCoordRotation χ) p) =
        ((rubanTubularMapCLM R0 b p.1 p.2.1 p.2.2).comp
            (rubanCoordRotationCLM (fun s => -χ s) q.1 q.2.1 q.2.2)).comp
          (rubanCoordRotationCLM χ t u v) := by
    have hfΦ := hΦχ.fderiv
    have hfG := hG.fderiv
    -- rewrite the q-point derivative of Φ_χ using HasFDerivAt at q
    have hΦχ_at_q :=
      rubanTubularMapRotated_hasFDerivAt hR0 hb0 hb1 hχ q.1 q.2.1 q.2.2
    rw [hΦχ_at_q.fderiv, hfG]
    -- `G_{-χ} q = p`, so DΦ at G_{-χ} q = DΦ at p
    simp [hqinv, p]
  have hR :
      fderiv ℝ (fun r : ℝ × ℝ × ℝ => rubanTubularMap R0 b r.1 r.2.1 r.2.2) p =
        rubanTubularMapCLM R0 b t u v :=
    rubanTubularMap_fderiv hR0 hb0 hb1 t u v
  -- Cancel `DG_{-χ}(q) ∘ DG_χ(p) = id`
  have hinv := rubanCoordRotationCLM_comp_inverse hχ t u v
  -- assemble: (DΦ(p) ∘ DG_{-χ}(q)) ∘ DG_χ(p) = DΦ(p) ∘ id = DΦ(p)
  calc
    (fderiv ℝ (rubanTubularMapRotatedProd R0 b χ) q).comp
        (fderiv ℝ (rubanCoordRotation χ) p) =
      ((rubanTubularMapCLM R0 b p.1 p.2.1 p.2.2).comp
          (rubanCoordRotationCLM (fun s => -χ s) q.1 q.2.1 q.2.2)).comp
        (rubanCoordRotationCLM χ t u v) := hL
    _ = (rubanTubularMapCLM R0 b t u v).comp
          ((rubanCoordRotationCLM (fun s => -χ s) q.1 q.2.1 q.2.2).comp
            (rubanCoordRotationCLM χ t u v)) := by
        simp [ContinuousLinearMap.comp_assoc]; rfl
    _ = (rubanTubularMapCLM R0 b t u v).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) := by
        simp [hinv, q, p]
    _ = rubanTubularMapCLM R0 b t u v := by simp
    _ = fderiv ℝ (fun r : ℝ × ℝ × ℝ => rubanTubularMap R0 b r.1 r.2.1 r.2.2) p :=
        hR.symm

theorem rubanAngularWindingPhase_contDiff (m : ℤ) :
    ContDiff ℝ ∞ (rubanAngularWindingPhase m) := by
  have hfun : rubanAngularWindingPhase m = fun t : ℝ => (m : ℝ) * t :=
    funext (rubanAngularWindingPhase_eq_mul m)
  rw [hfun]
  exact contDiff_const.mul contDiff_id

/-- Angular differential covariance from the general chain rule. -/
theorem rubanTubularMapRotated_fderiv_comp_coordRotation_angular {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (m : ℤ) (t u v : ℝ) :
    let χ := rubanAngularWindingPhase m
    let p := (t, u, v)
    let q := rubanCoordRotation χ p
    (fderiv ℝ (rubanTubularMapRotatedProd R0 b χ) q).comp
        (fderiv ℝ (rubanCoordRotation χ) p) =
      fderiv ℝ (fun r : ℝ × ℝ × ℝ => rubanTubularMap R0 b r.1 r.2.1 r.2.2) p := by
  intro χ
  exact rubanTubularMapRotated_fderiv_comp_coordRotation hR0 hb0 hb1
    (rubanAngularWindingPhase_contDiff m) t u v

/-- Equal-arclength differential covariance from the general chain rule.
Reuses the certified ContDiff witness `rubanArclengthWindingPhase_contDiff`
(RC6.3.1 / RC6.5.2); does not redefine the analytic phase. -/
theorem rubanTubularMapRotated_fderiv_comp_coordRotation_arclength {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (m : ℤ) (t u v : ℝ) :
    let χ := rubanArclengthWindingPhase b m
    let p := (t, u, v)
    let q := rubanCoordRotation χ p
    (fderiv ℝ (rubanTubularMapRotatedProd R0 b χ) q).comp
        (fderiv ℝ (rubanCoordRotation χ) p) =
      fderiv ℝ (fun r : ℝ × ℝ × ℝ => rubanTubularMap R0 b r.1 r.2.1 r.2.2) p := by
  intro χ
  have hχ : ContDiff ℝ ∞ (rubanArclengthWindingPhase b m) :=
    rubanArclengthWindingPhase_contDiff m hb0 hb1
  exact rubanTubularMapRotated_fderiv_comp_coordRotation hR0 hb0 hb1 hχ t u v

/-! ### Passive vs active framing -/

/-- Marker: passive frame angle is not identified with physical twist. -/
def rubanPassiveFrameVsActiveTwistNote : String :=
  "PASSIVE_COORDINATE_ROTATION_DISTINCT_FROM_ACTIVE_MATERIAL_FRAMING; \
EQUAL_CIRCULAR_TUBE_IMAGES_DO_NOT_IMPLY_EQUAL_PHYSICAL_VORTICITY"

theorem rubanPassiveFrameVsActiveTwistNote_recorded :
    rubanPassiveFrameVsActiveTwistNote =
      "PASSIVE_COORDINATE_ROTATION_DISTINCT_FROM_ACTIVE_MATERIAL_FRAMING; \
EQUAL_CIRCULAR_TUBE_IMAGES_DO_NOT_IMPLY_EQUAL_PHYSICAL_VORTICITY" :=
  rfl

/-- Explicit non-claim: tube-image equality does not certify vorticity equality. -/
def RubanTubeImageImpliesVorticityEquality : Prop := False

theorem RubanTubeImageImpliesVorticityEquality_not_claimed :
    ¬ RubanTubeImageImpliesVorticityEquality :=
  fun h => h

end SST.FiniteCore
