import SST.FiniteCore.RelativeEquilibrium
import SST.FiniteCore.RubanVorticityRealization
import SST.FiniteCore.RubanStrandVolume

/-! P1 verification fixture for the native-phase, unit-circulation Ruban carrier.

Proves:
1. Skew-symmetry of `M.spin` for every `EulerRigidMotion`, its axial vector
   representation `M.spin x = ThinTube.cross (spinVec M) x`, and the explicit
   `zAxisRigidMotion d lam` constructor for the bounded rotation class.
2. Exact Helmholtz-curl identity for the T064 pressure form:
   `D(pressureForm) w z - D(pressureForm) z w = -⟪Dω(v - d - By) - Dv(ω) + Bω, w × z⟫`.
3. Every point outside `rubanFiniteCoreSupportSet geometry` — including all four
   original exterior observation points `(0,0,0)`, `(1,0,0)`, `(0,1,1/8)`,
   `(1/8,1/4,1/8)` — has identically zero pressure residual for every `EulerRigidMotion`.
4. Boundary-tangency theorem on the support torus `Σ = {Φ(t, aStar cos θ, aStar sin θ)}`:
   global T064 closedness forces `⟪boundaryNormal t θ, v(y) - d - B y⟫ = 0` for all `t, θ`.
5. Exact obstruction theorems for stationary, all translations, all z-axis rotations,
   and arbitrary `EulerRigidMotion` in `SE(3)`, plus the exact support-tube integral
   representation of `carrier.velocity`.
-/

namespace SST.Verification.RubanPressureResidual

open FiniteCore Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

def geometry : RubanFiniteCoreGeometry :=
  rubanFiniteCoreGeometry_halfReach 1 (77 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem geometry_parameters :
    geometry.R0 = 1 ∧ geometry.b = 77 / 500 ∧
      geometry.a = 28077 / 400000 ∧ geometry.aStar = 28077 / 800000 := by
  dsimp [geometry, rubanFiniteCoreGeometry_halfReach, rubanFiniteCoreGeometry_ofCertificate,
    rubanTubularCertificate_halfReach, rubanEmbeddedTubularCertificate, rubanReachCandidate]
  norm_num

def carrier : RubanFiniteCoreFieldCertificate :=
  rubanFiniteCoreFieldCertificate_native geometry 1

def zeroControl : RubanFiniteCoreFieldCertificate :=
  rubanFiniteCoreFieldCertificate_native geometry 0

theorem carrier_vorticity_ne_zero : carrier.omega ≠ 0 :=
  fun h => (by norm_num : (1 : ℝ) ≠ 0) (carrier.omega_eq_zero_iff_circulation_eq_zero.mp h)

theorem zeroControl_vorticity : zeroControl.omega = 0 :=
  zeroControl.omega_eq_zero_iff_circulation_eq_zero.mpr rfl

theorem zeroControl_velocity : zeroControl.velocity = 0 := by
  change biotSavartVelocity zeroControl.omega = 0
  rw [zeroControl_vorticity]
  simpa using biotSavartVelocity_smul 0 (0 : E → E)

def observationPoint (i : Fin 4) : E :=
  Helicity.fromCoordinates (![![0, 0, 0], ![1, 0, 0], ![0, 1, 1 / 8], ![1 / 8, 1 / 4, 1 / 8]] i)

def axis (i : Fin 3) : E :=
  Helicity.fromCoordinates (fun j => if i = j then 1 else 0)

def plane (i : Fin 3) : Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 2)] i

/-- Antisymmetric derivative of the pressure covector on one observation plane. -/
def residual (M : EulerRigidMotion) (k : Fin 4) (i : Fin 3) : ℝ :=
  let D := fderiv ℝ (M.pressureForm carrier.velocity) (observationPoint k)
  let w := axis (plane i).1
  let z := axis (plane i).2
  D w z - D z w

/-- Product-rule expansion of the acceleration derivative. Its dependence on
the drift and generator is affine for a fixed velocity and observation point. -/
theorem accelerationDerivative (M : EulerRigidMotion) (y w : E) :
    fderiv ℝ (M.bodyAcceleration carrier.velocity) y w =
      fderiv ℝ (fderiv ℝ carrier.velocity) y w
        (carrier.velocity y - M.drift - M.spin y) +
      fderiv ℝ carrier.velocity y (fderiv ℝ carrier.velocity y w - M.spin w) +
      M.spin (fderiv ℝ carrier.velocity y w) := by
  have hv := (carrier.velocity_contDiff.differentiable (by simp) y).hasFDerivAt
  have hD :=
    ((carrier.velocity_contDiff.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable
      (by simp) y).hasFDerivAt
  have hw := (hv.sub (hasFDerivAt_const M.drift y)).sub M.spin.hasFDerivAt
  have ha := (hD.clm_apply hw).add (M.spin.hasFDerivAt.comp y hv)
  have hBody : fderiv ℝ (M.bodyAcceleration carrier.velocity) y = _ := ha.fderiv
  rw [hBody]
  simp [add_comm]

/-- The pressure covector evaluates the negative acceleration in each direction. -/
theorem pressureDerivative (M : EulerRigidMotion) (y w z : E) :
    fderiv ℝ (M.pressureForm carrier.velocity) y w z =
      -⟪fderiv ℝ (M.bodyAcceleration carrier.velocity) y w, z⟫_ℝ := by
  have hw : ContDiff ℝ ∞ (fun x => carrier.velocity x - M.drift - M.spin x) :=
    (carrier.velocity_contDiff.sub contDiff_const).sub M.spin.contDiff
  have ha : ContDiff ℝ ∞ (M.bodyAcceleration carrier.velocity) :=
    ((carrier.velocity_contDiff.fderiv_right (by simp)).clm_apply hw).add
      (M.spin.contDiff.comp carrier.velocity_contDiff)
  have hd := (ha.differentiable (by simp) y).hasFDerivAt
  have hPressure : fderiv ℝ (M.pressureForm carrier.velocity) y = _ :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp y hd.neg).fderiv
  rw [hPressure]
  simp
  rfl

theorem residual_eq_zero_of_pressure (M : EulerRigidMotion)
    (h : ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ)
    (k : Fin 4) (i : Fin 3) : residual M k i = 0 :=
  sub_eq_zero.mpr (carrier.relativeEulerPressure_iff_closed M |>.mp h
    (observationPoint k) (axis (plane i).1) (axis (plane i).2))

theorem no_pressure_of_residual_ne_zero (M : EulerRigidMotion) (k : Fin 4) (i : Fin 3)
    (h : residual M k i ≠ 0) :
    ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ :=
  fun hp => h (residual_eq_zero_of_pressure M hp k i)

/-! ### Skew-symmetry of rigid-motion angular generators and `z`-axis motion constructor -/

/-- The angular generator of every `EulerRigidMotion` is skew-symmetric. -/
theorem spin_skew (M : EulerRigidMotion) (x y : E) :
    ⟪M.spin x, y⟫_ℝ = -⟪x, M.spin y⟫_ℝ := by
  have hx : HasDerivAt (fun s => M.rotation s x) (M.rotation 0 (M.spin x)) 0 := by
    have h := (M.rotation_deriv 0).clm_apply (hasDerivAt_const (0 : ℝ) x)
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, map_zero, add_zero] using h
  have hy : HasDerivAt (fun s => M.rotation s y) (M.rotation 0 (M.spin y)) 0 := by
    have h := (M.rotation_deriv 0).clm_apply (hasDerivAt_const (0 : ℝ) y)
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, map_zero, add_zero] using h
  have hinner := hx.inner ℝ hy
  have hconst : (fun s => ⟪M.rotation s x, M.rotation s y⟫_ℝ) = fun _ => ⟪x, y⟫_ℝ := by
    funext s
    exact (M.rotation s).inner_map_map x y
  have hzero : HasDerivAt (fun s => ⟪M.rotation s x, M.rotation s y⟫_ℝ) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 _
  have heq := hinner.unique hzero
  rw [(M.rotation 0).inner_map_map, (M.rotation 0).inner_map_map] at heq
  linarith

/-- Axial vector `Ω` representing `M.spin x = Ω × x`. -/
def spinVec (M : EulerRigidMotion) : E :=
  Helicity.fromCoordinates
    ![⟪M.spin (axis 1), axis 2⟫_ℝ, ⟪M.spin (axis 2), axis 0⟫_ℝ, ⟪M.spin (axis 0), axis 1⟫_ℝ]

private theorem fromCoordinates_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    Helicity.fromCoordinates v i = v i := rfl

private theorem axis_coord (i j : Fin 3) : axis i j = if i = j then 1 else 0 := rfl

private theorem inner_axis_right (v : E) (i : Fin 3) : ⟪v, axis i⟫_ℝ = v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [axis_coord]

private theorem expand_axis (x : E) :
    x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [axis_coord]

theorem spin_eq_cross (M : EulerRigidMotion) (x : E) :
    M.spin x = ThinTube.cross (spinVec M) x := by
  have hdiag (i : Fin 3) : ⟪M.spin (axis i), axis i⟫_ℝ = 0 := by
    have h := spin_skew M (axis i) (axis i)
    have hc : ⟪axis i, M.spin (axis i)⟫_ℝ = ⟪M.spin (axis i), axis i⟫_ℝ := real_inner_comm _ _
    linarith
  have h01 : ⟪M.spin (axis 1), axis 0⟫_ℝ = -⟪M.spin (axis 0), axis 1⟫_ℝ := by
    rw [spin_skew M (axis 1) (axis 0), real_inner_comm]
  have h02 : ⟪M.spin (axis 2), axis 0⟫_ℝ = -⟪M.spin (axis 0), axis 2⟫_ℝ := by
    rw [spin_skew M (axis 2) (axis 0), real_inner_comm]
  have h12 : ⟪M.spin (axis 2), axis 1⟫_ℝ = -⟪M.spin (axis 1), axis 2⟫_ℝ := by
    rw [spin_skew M (axis 2) (axis 1), real_inner_comm]
  apply WithLp.ofLp_injective 2
  funext i
  have hcomp : M.spin x i = ⟪M.spin x, axis i⟫_ℝ := (inner_axis_right _ i).symm
  have hlin : ⟪M.spin x, axis i⟫_ℝ =
      x 0 * ⟪M.spin (axis 0), axis i⟫_ℝ +
      x 1 * ⟪M.spin (axis 1), axis i⟫_ℝ +
      x 2 * ⟪M.spin (axis 2), axis i⟫_ℝ := by
    conv_lhs => rw [expand_axis x]
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]
  rw [hcomp, hlin]
  fin_cases i
  · change x 0 * ⟪M.spin (axis 0), axis 0⟫_ℝ + x 1 * ⟪M.spin (axis 1), axis 0⟫_ℝ +
      x 2 * ⟪M.spin (axis 2), axis 0⟫_ℝ = ThinTube.cross (spinVec M) x 0
    rw [cross_apply_zero]
    simp only [spinVec, fromCoordinates_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, hdiag 0, h01]
    ring
  · change x 0 * ⟪M.spin (axis 0), axis 1⟫_ℝ + x 1 * ⟪M.spin (axis 1), axis 1⟫_ℝ +
      x 2 * ⟪M.spin (axis 2), axis 1⟫_ℝ = ThinTube.cross (spinVec M) x 1
    rw [cross_apply_one]
    simp only [spinVec, fromCoordinates_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, hdiag 1, h12]
    ring
  · change x 0 * ⟪M.spin (axis 0), axis 2⟫_ℝ + x 1 * ⟪M.spin (axis 1), axis 2⟫_ℝ +
      x 2 * ⟪M.spin (axis 2), axis 2⟫_ℝ = ThinTube.cross (spinVec M) x 2
    rw [cross_apply_two]
    simp only [spinVec, fromCoordinates_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag 2]
    linear_combination x 0 * h02

/-- Orthogonal projection onto the `xy`-plane. -/
def xyProjCLM : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Helicity.fromCoordinates ![x 0, x 1, 0]
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 2; funext i
        fin_cases i <;> simp [Helicity.fromCoordinates]
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 2; funext i
        fin_cases i <;> simp [Helicity.fromCoordinates] }

/-- Orthogonal projection onto the `z`-axis. -/
def zProjCLM : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Helicity.fromCoordinates ![0, 0, x 2]
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 2; funext i
        fin_cases i <;> simp [Helicity.fromCoordinates]
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 2; funext i
        fin_cases i <;> simp [Helicity.fromCoordinates] }

/-- Skew-symmetric generator `x ↦ lam • (e₃ × x)`. -/
def zSpinCLM (lam : ℝ) : E →L[ℝ] E :=
  lam • crossCLM (axis 2)

/-- Rotation about the `e₃` axis by angle `θ` as a linear map. -/
def zRotLM (θ : ℝ) : E →ₗ[ℝ] E where
  toFun x := Helicity.fromCoordinates
    ![Real.cos θ * x 0 - Real.sin θ * x 1,
      Real.sin θ * x 0 + Real.cos θ * x 1,
      x 2]
  map_add' x y := by
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [Helicity.fromCoordinates] <;> ring
  map_smul' c x := by
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [Helicity.fromCoordinates] <;> ring

/-- Rotation about `e₃` by angle `θ` as a linear isometry equivalence. -/
def zRot (θ : ℝ) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.ofBounds
    (LinearEquiv.ofLinearMap (zRotLM θ) (zRotLM (-θ))
      (by
        ext x i
        fin_cases i <;>
          simp [zRotLM, Helicity.fromCoordinates, Real.cos_neg, Real.sin_neg]
        · linear_combination (x 0) * Real.sin_sq_add_cos_sq θ
        · linear_combination (x 1) * Real.sin_sq_add_cos_sq θ)
      (by
        ext x i
        fin_cases i <;>
          simp [zRotLM, Helicity.fromCoordinates, Real.cos_neg, Real.sin_neg]
        · linear_combination (x 0) * Real.sin_sq_add_cos_sq θ
        · linear_combination (x 1) * Real.sin_sq_add_cos_sq θ))
    (fun x => by
      have hsq : ‖zRotLM θ x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [zRotLM, Helicity.fromCoordinates, Fin.sum_univ_three]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))
    (fun x => by
      have hsq : ‖zRotLM (-θ) x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [zRotLM, Helicity.fromCoordinates, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

private theorem zRot_apply (θ : ℝ) (x : E) : zRot θ x = zRotLM θ x := rfl

private theorem zRot_symm_apply (θ : ℝ) (x : E) : (zRot θ).symm x = zRotLM (-θ) x := rfl

private theorem zRot_toCLM_eq (θ : ℝ) :
    (zRot θ).toContinuousLinearEquiv.toContinuousLinearMap =
      Real.cos θ • xyProjCLM + Real.sin θ • crossCLM (axis 2) + zProjCLM := by
  ext x i
  change (zRot θ x) i = _
  rw [zRot_apply]
  fin_cases i <;>
    simp [zRotLM, xyProjCLM, zProjCLM, fromCoordinates_apply,
      cross_apply_zero, cross_apply_one, cross_apply_two, axis_coord] <;> ring

private theorem zRot_clm_contDiff (lam : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => (zRot (lam * t)).toContinuousLinearEquiv.toContinuousLinearMap) := by
  simp_rw [zRot_toCLM_eq]
  have harg : ContDiff ℝ ∞ (fun t : ℝ => lam * t) := contDiff_const.mul contDiff_id
  exact (((Real.contDiff_cos.comp harg).smul contDiff_const).add
    ((Real.contDiff_sin.comp harg).smul contDiff_const)).add contDiff_const

private theorem zRot_hasDerivAt (lam t : ℝ) :
    HasDerivAt (fun s : ℝ => (zRot (lam * s)).toContinuousLinearEquiv.toContinuousLinearMap)
      ((zRot (lam * t)).toContinuousLinearEquiv.toContinuousLinearMap ∘L zSpinCLM lam) t := by
  simp_rw [zRot_toCLM_eq]
  have harg : HasDerivAt (fun s : ℝ => lam * s) lam t := by
    simpa using (hasDerivAt_id' t).const_mul lam
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (lam * s)) (-Real.sin (lam * t) * lam) t :=
    (Real.hasDerivAt_cos (lam * t)).comp t harg
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (lam * s)) (Real.cos (lam * t) * lam) t :=
    (Real.hasDerivAt_sin (lam * t)).comp t harg
  have htot := ((hcos.smul_const xyProjCLM).add (hsin.smul_const (crossCLM (axis 2)))).add
    (hasDerivAt_const t zProjCLM)
  refine htot.congr_deriv ?_
  ext x i
  fin_cases i <;>
    simp [zSpinCLM, xyProjCLM, zProjCLM, fromCoordinates_apply,
      cross_apply_zero, cross_apply_one, cross_apply_two, axis_coord] <;> ring

/-- Concrete `EulerRigidMotion` for the bounded rotation class `B x = lam • (e₃ × x)`
with constant body-frame drift `d`. -/
def zAxisRigidMotion (d : E) (lam : ℝ) : EulerRigidMotion where
  origin := fun t => ∫ s in (0 : ℝ)..t, zRot (lam * s) d
  rotation := fun t => zRot (lam * t)
  drift := d
  spin := zSpinCLM lam
  origin_smooth := by
    have hcont : ContDiff ℝ ∞ (fun s : ℝ => zRot (lam * s) d) :=
      (zRot_clm_contDiff lam).clm_apply contDiff_const
    have hderiv (t : ℝ) :
        HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, zRot (lam * s) d) (zRot (lam * t) d) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont.continuous.intervalIntegrable 0 t)
        (hcont.continuous.stronglyMeasurableAtFilter _ _) hcont.continuous.continuousAt
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    have : deriv (fun r : ℝ => ∫ s in (0 : ℝ)..r, zRot (lam * s) d) =
        fun t => zRot (lam * t) d := funext fun t => (hderiv t).deriv
    rwa [this]
  rotation_smooth := zRot_clm_contDiff lam
  inverse_smooth := by
    have h := zRot_clm_contDiff (-lam)
    convert h using 1
    funext t; ext x i
    change ((zRot (lam * t)).symm x) i = (zRot (-lam * t) x) i
    rw [zRot_symm_apply, zRot_apply]
    fin_cases i <;>
      simp [zRotLM, fromCoordinates_apply, Real.cos_neg, Real.sin_neg]
  origin_deriv := fun t => by
    have hcont : ContDiff ℝ ∞ (fun s : ℝ => zRot (lam * s) d) :=
      (zRot_clm_contDiff lam).clm_apply contDiff_const
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.continuous.intervalIntegrable 0 t)
      (hcont.continuous.stronglyMeasurableAtFilter _ _) hcont.continuous.continuousAt
  rotation_deriv := zRot_hasDerivAt lam

theorem zAxisRigidMotion_spin_apply (d : E) (lam : ℝ) (x : E) :
    (zAxisRigidMotion d lam).spin x = lam • ThinTube.cross (axis 2) x := rfl

theorem zAxisRigidMotion_drift (d : E) (lam : ℝ) :
    (zAxisRigidMotion d lam).drift = d := rfl

/-! ### Exact Helmholtz vorticity-curl identity for the T064 pressure form -/

private theorem carrier_curl_coords (y : E) :
    carrier.omega y 0 = fderiv ℝ carrier.velocity y (axis 1) 2 - fderiv ℝ carrier.velocity y (axis 2) 1 ∧
    carrier.omega y 1 = fderiv ℝ carrier.velocity y (axis 2) 0 - fderiv ℝ carrier.velocity y (axis 0) 2 ∧
    carrier.omega y 2 = fderiv ℝ carrier.velocity y (axis 0) 1 - fderiv ℝ carrier.velocity y (axis 1) 0 := by
  have hω := (carrier.velocity_vorticity_eq_omega 0 y).symm
  have hv := (carrier.velocity_contDiff.differentiable (by simp) y).hasFDerivAt
  have hspace (j : Fin 3) (i : Fin 3) :
      Helicity.spacePartial j (Helicity.components (rubanFiniteCoreTimeIndependentLift carrier.velocity) i) ((0 : ℝ), y) =
        fderiv ℝ carrier.velocity y (axis j) i := by
    have hL := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hv).comp ((0 : ℝ), y)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), y)))
    have hdir : Helicity.spaceDirection j = ((0 : ℝ), axis j) := by
      refine Prod.ext rfl ?_
      apply WithLp.ofLp_injective 2; funext k
      simp [axis_coord]
      by_cases hjk : j = k <;> simp [hjk, eq_comm]
    change fderiv ℝ (((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ carrier.velocity) ∘ Prod.snd) ((0 : ℝ), y)
      (Helicity.spaceDirection j) = _
    rw [hL.fderiv, hdir]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (fun v : E => v 0) hω
    simpa [ThinTube.vorticity, Helicity.fromCoordinates, Helicity.curl, hspace] using h0
  · have h1 := congrArg (fun v : E => v 1) hω
    simpa [ThinTube.vorticity, Helicity.fromCoordinates, Helicity.curl, hspace] using h1
  · have h2 := congrArg (fun v : E => v 2) hω
    simpa [ThinTube.vorticity, Helicity.fromCoordinates, Helicity.curl, hspace] using h2

private theorem carrier_div_coords (y : E) :
    fderiv ℝ carrier.velocity y (axis 0) 0 +
      fderiv ℝ carrier.velocity y (axis 1) 1 +
      fderiv ℝ carrier.velocity y (axis 2) 2 = 0 := by
  have hdiv := carrier.velocity_helicity_div_eq_zero 0 y
  rw [helicity_div_eq_rubanFiniteCore_div_x_of_contDiff carrier.velocity_contDiff y 0] at hdiv
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hax (i : Fin 3) : e i = axis i := by
    apply WithLp.ofLp_injective 2; funext j
    simp [e, EuclideanSpace.basisFun_apply, axis_coord]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [rubanFiniteCore_div_x, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace,
    Fin.sum_univ_three] at hdiv
  simpa [Matrix.diag_apply, LinearMap.toMatrix_apply, hax, e, EuclideanSpace.basisFun_repr] using hdiv

private theorem antisymm_fderiv_velocity (y w z : E) :
    ⟪fderiv ℝ carrier.velocity y z, w⟫_ℝ - ⟪fderiv ℝ carrier.velocity y w, z⟫_ℝ =
      -⟪carrier.omega y, ThinTube.cross w z⟫_ℝ := by
  obtain ⟨h0, h1, h2⟩ := carrier_curl_coords y
  have hJ (u : E) : fderiv ℝ carrier.velocity y u =
      u 0 • fderiv ℝ carrier.velocity y (axis 0) +
      u 1 • fderiv ℝ carrier.velocity y (axis 1) +
      u 2 • fderiv ℝ carrier.velocity y (axis 2) := by
    conv_lhs => rw [expand_axis u]
    simp [map_add, map_smul]
  rw [hJ z, hJ w]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero, cross_apply_one,
    cross_apply_two, h0, h1, h2]
  ring

private theorem sndFDeriv_antisymm (y u w z : E) :
    ⟪fderiv ℝ (fderiv ℝ carrier.velocity) y z u, w⟫_ℝ -
      ⟪fderiv ℝ (fderiv ℝ carrier.velocity) y w u, z⟫_ℝ =
      -⟪fderiv ℝ carrier.omega y u, ThinTube.cross w z⟫_ℝ := by
  have hfn : (fun x => ⟪fderiv ℝ carrier.velocity x z, w⟫_ℝ -
      ⟪fderiv ℝ carrier.velocity x w, z⟫_ℝ) =
      fun x => -⟪carrier.omega x, ThinTube.cross w z⟫_ℝ :=
    funext fun x => antisymm_fderiv_velocity x w z
  have hDv := ((carrier.velocity_contDiff.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable
    (by simp) y).hasFDerivAt
  have hDω := (carrier.omega_contDiff.differentiable (by simp) y).hasFDerivAt
  have hL : HasFDerivAt (fun x => ⟪fderiv ℝ carrier.velocity x z, w⟫_ℝ -
      ⟪fderiv ℝ carrier.velocity x w, z⟫_ℝ)
      (((innerSL ℝ).flip w ∘L (ContinuousLinearMap.apply ℝ E z).comp (fderiv ℝ (fderiv ℝ carrier.velocity) y)) -
       ((innerSL ℝ).flip z ∘L (ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ carrier.velocity) y))) y := by
    have h1 := ((innerSL ℝ).flip w).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ E z).hasFDerivAt.comp y hDv)
    have h2 := ((innerSL ℝ).flip z).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp y hDv)
    exact h1.sub h2
  have hR : HasFDerivAt (fun x => -⟪carrier.omega x, ThinTube.cross w z⟫_ℝ)
      (-(((innerSL ℝ).flip (ThinTube.cross w z)).comp (fderiv ℝ carrier.omega y))) y :=
    (((innerSL ℝ).flip (ThinTube.cross w z)).hasFDerivAt.comp y hDω).neg
  rw [hfn] at hL
  have heq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hL.unique hR)
  have hsymm := (carrier.velocity_contDiff.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have hsz : fderiv ℝ (fderiv ℝ carrier.velocity) y u z = fderiv ℝ (fderiv ℝ carrier.velocity) y z u :=
    hsymm u z
  have hsw : fderiv ℝ (fderiv ℝ carrier.velocity) y u w = fderiv ℝ (fderiv ℝ carrier.velocity) y w u :=
    hsymm u w
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply, hsz, hsw] at heq
  exact heq

private theorem algebraic_vortex_stretching (M : EulerRigidMotion) (y w z : E) :
    let J := fderiv ℝ carrier.velocity y
    ⟪J (J z - M.spin z) + M.spin (J z), w⟫_ℝ -
      ⟪J (J w - M.spin w) + M.spin (J w), z⟫_ℝ =
      ⟪J (carrier.omega y) - M.spin (carrier.omega y), ThinTube.cross w z⟫_ℝ := by
  intro J
  obtain ⟨h0, h1, h2⟩ := carrier_curl_coords y
  have hdiv := carrier_div_coords y
  have hJ (u : E) : J u =
      u 0 • J (axis 0) + u 1 • J (axis 1) + u 2 • J (axis 2) := by
    conv_lhs => rw [expand_axis u]
    simp [map_add, map_smul]
  simp_rw [map_sub, spin_eq_cross M]
  rw [hJ (J z), hJ (ThinTube.cross (spinVec M) z), hJ (J w),
    hJ (ThinTube.cross (spinVec M) w), hJ (carrier.omega y), hJ z, hJ w]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero, cross_apply_one,
    cross_apply_two, h0, h1, h2]
  linear_combination
    ( (J (axis 2) 1 - J (axis 1) 2) * (w 1 * z 2 - w 2 * z 1) +
      (J (axis 0) 2 - J (axis 2) 0) * (w 2 * z 0 - w 0 * z 2) +
      (J (axis 1) 0 - J (axis 0) 1) * (w 0 * z 1 - w 1 * z 0) ) * hdiv

/-- Exact Helmholtz vorticity-curl identity for the T064 body pressure form. -/
theorem pressureForm_antisymm_eq_helmholtz (M : EulerRigidMotion) (y w z : E) :
    fderiv ℝ (M.pressureForm carrier.velocity) y w z -
      fderiv ℝ (M.pressureForm carrier.velocity) y z w =
    -⟪fderiv ℝ carrier.omega y (carrier.velocity y - M.drift - M.spin y) -
        fderiv ℝ carrier.velocity y (carrier.omega y) + M.spin (carrier.omega y),
      ThinTube.cross w z⟫_ℝ := by
  rw [pressureDerivative, pressureDerivative, accelerationDerivative, accelerationDerivative]
  set u := carrier.velocity y - M.drift - M.spin y
  set J := fderiv ℝ carrier.velocity y
  have h1 := sndFDeriv_antisymm y u w z
  have h2 := algebraic_vortex_stretching M y w z
  simp only [inner_add_left, inner_sub_left, neg_sub_neg] at h1 h2 ⊢
  linarith

/-- Global T064 pressure closure forces the steady relative-frame Helmholtz vorticity
equation at every point of `ℝ³`. -/
theorem helmholtz_eq_zero_of_pressure (M : EulerRigidMotion)
    (h : ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ)
    (y : E) :
    fderiv ℝ carrier.omega y (carrier.velocity y - M.drift - M.spin y) -
      fderiv ℝ carrier.velocity y (carrier.omega y) + M.spin (carrier.omega y) = 0 := by
  have hclosed := (carrier.relativeEulerPressure_iff_closed M).mp h
  set V := fderiv ℝ carrier.omega y (carrier.velocity y - M.drift - M.spin y) -
      fderiv ℝ carrier.velocity y (carrier.omega y) + M.spin (carrier.omega y)
  have hV (w z : E) : ⟪V, ThinTube.cross w z⟫_ℝ = 0 := by
    have h0 := pressureForm_antisymm_eq_helmholtz M y w z
    rw [hclosed y w z, sub_self] at h0
    linarith
  have hc0 : ThinTube.cross (axis 1) (axis 2) = axis 0 := by
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two, axis_coord]
  have hc1 : ThinTube.cross (axis 2) (axis 0) = axis 1 := by
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two, axis_coord]
  have hc2 : ThinTube.cross (axis 0) (axis 1) = axis 2 := by
    apply WithLp.ofLp_injective 2; funext i
    fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two, axis_coord]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · simpa [hc0, inner_axis_right] using hV (axis 1) (axis 2)
  · simpa [hc1, inner_axis_right] using hV (axis 2) (axis 0)
  · simpa [hc2, inner_axis_right] using hV (axis 0) (axis 1)

/-! ### Exact vanishing of all exterior pressure residuals -/

/-- Outside `rubanFiniteCoreSupportSet geometry`, the T064 pressure form is identically
closed for every `EulerRigidMotion`. -/
theorem pressureForm_antisymm_eq_zero_of_not_mem_supportSet
    (M : EulerRigidMotion) {y : E} (hy : y ∉ rubanFiniteCoreSupportSet geometry) (w z : E) :
    fderiv ℝ (M.pressureForm carrier.velocity) y w z -
      fderiv ℝ (M.pressureForm carrier.velocity) y z w = 0 := by
  have hev : carrier.omega =ᶠ[nhds y] fun _ => (0 : E) :=
    rubanFiniteCoreOmegaGlobal_eventually_zero_of_not_mem_tube geometry 1 (fun _ => 0) hy
  have hω0 : carrier.omega y = 0 := hev.self_of_nhds
  have hDω0 : fderiv ℝ carrier.omega y = 0 := by
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_const (0 : E) y).fderiv
  rw [pressureForm_antisymm_eq_helmholtz, hω0, hDω0]
  simp

private theorem not_mem_supportSet_of_centerline_dist_sq_gt {y : E}
    (h : ∀ t : ℝ, geometry.aStar ^ 2 < ‖y - rubanCenterline geometry.R0 geometry.b t‖ ^ 2) :
    y ∉ rubanFiniteCoreSupportSet geometry := by
  rintro ⟨⟨θ, u, v⟩, huv, hy⟩
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico θ
  dsimp only at hy
  rw [rubanTubularMapCircle_coe] at hy
  have hnorm : ‖y - rubanCenterline geometry.R0 geometry.b t‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [← hy]
    exact rubanTubularMap_displacement_norm geometry.hR0
      (abs_lt.mpr ⟨by linarith [geometry.hb0], geometry.hb1⟩)
  have hsq : ‖y - rubanCenterline geometry.R0 geometry.b t‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [hnorm, Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg v))]
  have hle : u ^ 2 + v ^ 2 ≤ geometry.aStar ^ 2 := huv
  linarith [h t]

/-- All four original observation points lie strictly outside the support of `carrier.omega`. -/
theorem observationPoint_not_mem_supportSet (k : Fin 4) :
    observationPoint k ∉ rubanFiniteCoreSupportSet geometry := by
  obtain ⟨hR0, hb, -, haStar⟩ := geometry_parameters
  apply not_mem_supportSet_of_centerline_dist_sq_gt
  intro t
  rw [hR0, hb, haStar]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, rubanCenterline_x, rubanCenterline_y,
    rubanCenterline_z, one_mul, Real.norm_eq_abs, sq_abs]
  set c2 := Real.cos (2 * t)
  set s2 := Real.sin (2 * t)
  set c3 := Real.cos (3 * t)
  set s3 := Real.sin (3 * t)
  have h2 : s2 ^ 2 + c2 ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * t)
  have h3 : s3 ^ 2 + c3 ^ 2 = 1 := Real.sin_sq_add_cos_sq (3 * t)
  have hc3_lo : -1 ≤ c3 := Real.neg_one_le_cos (3 * t)
  have hc3_hi : c3 ≤ 1 := Real.cos_le_one (3 * t)
  have hc2_hi : c2 ≤ 1 := Real.cos_le_one (2 * t)
  have hs2_hi : s2 ≤ 1 := Real.sin_le_one (2 * t)
  have hr_pos : 0 < 1 + (77 : ℝ) / 500 * c3 := by linarith
  fin_cases k
  · have hpt : observationPoint 0 0 = 0 ∧ observationPoint 0 1 = 0 ∧ observationPoint 0 2 = 0 := by
      simp [observationPoint, fromCoordinates_apply]
    change (28077 / 800000) ^ 2 <
      (observationPoint 0 0 - (1 + 77 / 500 * c3) * c2) ^ 2 +
      (observationPoint 0 1 - (1 + 77 / 500 * c3) * s2) ^ 2 +
      (observationPoint 0 2 - 77 / 500 * s3) ^ 2
    rw [hpt.1, hpt.2.1, hpt.2.2]
    have hsum :
        (0 - (1 + 77 / 500 * c3) * c2) ^ 2 + (0 - (1 + 77 / 500 * c3) * s2) ^ 2 +
          (0 - 77 / 500 * s3) ^ 2 = (1 + 77 / 500 * c3) ^ 2 + (77 / 500 * s3) ^ 2 := by
      linear_combination (1 + 77 / 500 * c3) ^ 2 * h2
    rw [hsum]
    nlinarith [sq_nonneg (77 / 500 * s3)]
  · have hpt : observationPoint 1 0 = 1 ∧ observationPoint 1 1 = 0 ∧ observationPoint 1 2 = 0 := by
      simp [observationPoint, fromCoordinates_apply]
    change (28077 / 800000) ^ 2 <
      (observationPoint 1 0 - (1 + 77 / 500 * c3) * c2) ^ 2 +
      (observationPoint 1 1 - (1 + 77 / 500 * c3) * s2) ^ 2 +
      (observationPoint 1 2 - 77 / 500 * s3) ^ 2
    rw [hpt.1, hpt.2.1, hpt.2.2]
    have hsum :
        (1 - (1 + 77 / 500 * c3) * c2) ^ 2 + (0 - (1 + 77 / 500 * c3) * s2) ^ 2 +
          (0 - 77 / 500 * s3) ^ 2 =
        (77 / 500) ^ 2 + 2 * (1 + 77 / 500 * c3) * (1 - c2) := by
      linear_combination (1 + 77 / 500 * c3) ^ 2 * h2 + (77 / 500) ^ 2 * h3
    rw [hsum]
    nlinarith
  · have hpt : observationPoint 2 0 = 0 ∧ observationPoint 2 1 = 1 ∧
        observationPoint 2 2 = 1 / 8 := by
      simp [observationPoint, fromCoordinates_apply]
    change (28077 / 800000) ^ 2 <
      (observationPoint 2 0 - (1 + 77 / 500 * c3) * c2) ^ 2 +
      (observationPoint 2 1 - (1 + 77 / 500 * c3) * s2) ^ 2 +
      (observationPoint 2 2 - 77 / 500 * s3) ^ 2
    rw [hpt.1, hpt.2.1, hpt.2.2]
    have hsum :
        (0 - (1 + 77 / 500 * c3) * c2) ^ 2 + (1 - (1 + 77 / 500 * c3) * s2) ^ 2 +
          (1 / 8 - 77 / 500 * s3) ^ 2 =
        (77 / 500) ^ 2 - 77 / 2000 * s3 + 1 / 64 + 2 * (1 + 77 / 500 * c3) * (1 - s2) := by
      linear_combination (1 + 77 / 500 * c3) ^ 2 * h2 + (77 / 500) ^ 2 * h3
    rw [hsum]
    by_cases hgap : (1 : ℝ) / 100 ≤ 1 - s2
    · have hs3_hi : s3 ≤ 1 := Real.sin_le_one (3 * t)
      nlinarith only [hgap, hc3_lo, hs3_hi]
    · have hs2_ge : (99 : ℝ) / 100 < s2 := by linarith only [hgap]
      have hsin6a : Real.sin (6 * t) = 2 * s3 * c3 := by
        rw [show (6 : ℝ) * t = 2 * (3 * t) by ring, Real.sin_two_mul]
      have hsin6b : Real.sin (6 * t) = 3 * s2 - 4 * s2 ^ 3 := by
        rw [show (6 : ℝ) * t = 3 * (2 * t) by ring, Real.sin_three_mul]
      have hsin6_le : 2 * s3 * c3 ≤ -9 / 10 := by
        rw [← hsin6a, hsin6b]
        nlinarith only [hs2_ge, hs2_hi, sq_nonneg (s2 - 1)]
      have hprod_sq : (81 : ℝ) / 100 ≤ 4 * s3 ^ 2 * c3 ^ 2 := by
        nlinarith only [hsin6_le]
      have hquad : (2 * s3 ^ 2 - 1) ^ 2 ≤ 19 / 100 := by
        have hid : (2 * s3 ^ 2 - 1) ^ 2 + 4 * s3 ^ 2 * c3 ^ 2 = 1 := by
          linear_combination 4 * s3 ^ 2 * h3
        linarith only [hid, hprod_sq]
      have hs3_sq : s3 ^ 2 ≤ 3 / 4 := by
        nlinarith only [hquad]
      have hs3_le : s3 ≤ 9 / 10 := by
        nlinarith only [hs3_sq]
      nlinarith only [hs3_le, hr_pos, hs2_hi]
  · have hpt : observationPoint 3 0 = 1 / 8 ∧ observationPoint 3 1 = 1 / 4 ∧
        observationPoint 3 2 = 1 / 8 := by
      simp [observationPoint, fromCoordinates_apply]
    change (28077 / 800000) ^ 2 <
      (observationPoint 3 0 - (1 + 77 / 500 * c3) * c2) ^ 2 +
      (observationPoint 3 1 - (1 + 77 / 500 * c3) * s2) ^ 2 +
      (observationPoint 3 2 - 77 / 500 * s3) ^ 2
    rw [hpt.1, hpt.2.1, hpt.2.2]
    have hxy :
        (1 / 8 - (1 + 77 / 500 * c3) * c2) ^ 2 + (1 / 4 - (1 + 77 / 500 * c3) * s2) ^ 2 =
        (1 + 77 / 500 * c3) ^ 2 + 5 / 64 - (1 + 77 / 500 * c3) * (1 / 4 * c2 + 1 / 2 * s2) := by
      linear_combination (1 + 77 / 500 * c3) ^ 2 * h2
    have hcs : 1 / 4 * c2 + 1 / 2 * s2 ≤ 3 / 5 := by
      have hsq : (1 / 4 * c2 + 1 / 2 * s2) ^ 2 ≤ 5 / 16 := by
        have : (1 / 4 * c2 + 1 / 2 * s2) ^ 2 + (1 / 2 * c2 - 1 / 4 * s2) ^ 2 = 5 / 16 := by
          linear_combination (5 / 16 : ℝ) * h2
        nlinarith [sq_nonneg (1 / 2 * c2 - 1 / 4 * s2)]
      nlinarith
    rw [hxy]
    nlinarith [sq_nonneg (1 / 8 - 77 / 500 * s3)]

/-- Every one of the 12 original exterior residual rows vanishes identically for
every `EulerRigidMotion`. -/
theorem observationPoint_residual_eq_zero (M : EulerRigidMotion) (k : Fin 4) (i : Fin 3) :
    residual M k i = 0 :=
  pressureForm_antisymm_eq_zero_of_not_mem_supportSet M
    (observationPoint_not_mem_supportSet k) _ _

/-! ### Boundary tangency theorem on the support torus `Σ` -/

/-- Point on the support boundary torus `Σ = {Φ(t, aStar cos θ, aStar sin θ)}`. -/
def boundaryPoint (t θ : ℝ) : E :=
  rubanTubularMap geometry.R0 geometry.b t
    (geometry.aStar * Real.cos θ) (geometry.aStar * Real.sin θ)

/-- Outward-oriented normal covector on the support boundary torus `Σ`, scaled by
the positive chart Jacobian `J(t, aStar cos θ, aStar sin θ)`. -/
def boundaryNormal (t θ : ℝ) : E :=
  let u := geometry.aStar * Real.cos θ
  let v := geometry.aStar * Real.sin θ
  let D := rubanLongitudinal geometry.R0 geometry.b t u v
  let J := rubanTubularJacobianAngular geometry.R0 geometry.b t u v
  J • (Real.cos θ • rubanTorusNormal t + Real.sin θ • rubanBinormal geometry.R0 geometry.b t) -
    (Real.cos θ * ⟪rubanTorusNormal t, D⟫_ℝ +
      Real.sin θ * ⟪rubanBinormal geometry.R0 geometry.b t, D⟫_ℝ) •
      rubanUnitTangent geometry.R0 geometry.b t

private theorem boundaryPoint_mem_openDisk (t θ : ℝ) :
    ((t, geometry.aStar * Real.cos θ, geometry.aStar * Real.sin θ) : RubanTubeParameters).2 ∈
      openDisk geometry.a := by
  change (geometry.aStar * Real.cos θ) ^ 2 + (geometry.aStar * Real.sin θ) ^ 2 < geometry.a ^ 2
  have hsq : (geometry.aStar * Real.cos θ) ^ 2 + (geometry.aStar * Real.sin θ) ^ 2 =
      geometry.aStar ^ 2 := by
    linear_combination geometry.aStar ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [hsq]
  exact (sq_lt_sq₀ geometry.haStar_pos.le geometry.a_pos.le).2 geometry.haStar_lt_a

/-- Unit radial normal vector `cos θ • N(t) + sin θ • B(t)` on the support boundary torus `Σ`. -/
def radialUnit (t θ : ℝ) : E :=
  Real.cos θ • rubanTorusNormal t + Real.sin θ • rubanBinormal geometry.R0 geometry.b t

private theorem radial_orthogonal_longitudinal (g : RubanFiniteCoreGeometry) (t θ : ℝ) :
    Real.cos θ * ⟪rubanTorusNormal t,
        rubanLongitudinal g.R0 g.b t (g.aStar * Real.cos θ) (g.aStar * Real.sin θ)⟫_ℝ +
      Real.sin θ * ⟪rubanBinormal g.R0 g.b t,
        rubanLongitudinal g.R0 g.b t (g.aStar * Real.cos θ) (g.aStar * Real.sin θ)⟫_ℝ = 0 := by
  have hb : |g.b| < 1 := abs_lt.mpr ⟨by linarith [g.hb0], g.hb1⟩
  have hN_cd : ContDiff ℝ ∞ rubanTorusNormal := (rubanTorusNormal_geometry 1 0).2.1
  have hB_cd : ContDiff ℝ ∞ (rubanBinormal g.R0 g.b) :=
    rubanBinormal_contDiff g.hR0 g.hb0 g.hb1
  have hN_d : HasDerivAt rubanTorusNormal (deriv rubanTorusNormal t) t :=
    (hN_cd.differentiable (by simp) t).hasDerivAt
  have hB_d : HasDerivAt (rubanBinormal g.R0 g.b) (deriv (rubanBinormal g.R0 g.b) t) t :=
    (hB_cd.differentiable (by simp) t).hasDerivAt
  have hNN : ⟪rubanTorusNormal t, deriv rubanTorusNormal t⟫_ℝ = 0 := by
    have hconst : (fun s => ⟪rubanTorusNormal s, rubanTorusNormal s⟫_ℝ) = fun _ => (1 : ℝ) := by
      funext s
      rw [real_inner_self_eq_norm_sq, (rubanTorusNormal_geometry 1 0).2.2 s |>.1, one_pow]
    have h1 := hN_d.inner ℝ hN_d
    have h0 : HasDerivAt (fun s => ⟪rubanTorusNormal s, rubanTorusNormal s⟫_ℝ) 0 t := by
      rw [hconst]; exact hasDerivAt_const t 1
    have heq := h1.unique h0
    have hc : ⟪deriv rubanTorusNormal t, rubanTorusNormal t⟫_ℝ =
        ⟪rubanTorusNormal t, deriv rubanTorusNormal t⟫_ℝ := real_inner_comm _ _
    linarith
  have hBB : ⟪rubanBinormal g.R0 g.b t, deriv (rubanBinormal g.R0 g.b) t⟫_ℝ = 0 := by
    have hconst : (fun s => ⟪rubanBinormal g.R0 g.b s, rubanBinormal g.R0 g.b s⟫_ℝ) =
        fun _ => (1 : ℝ) := by
      funext s
      rw [real_inner_self_eq_norm_sq, (rubanFrame_orthonormal g.hR0 hb (t := s)).2.2.1, one_pow]
    have h1 := hB_d.inner ℝ hB_d
    have h0 : HasDerivAt (fun s => ⟪rubanBinormal g.R0 g.b s, rubanBinormal g.R0 g.b s⟫_ℝ) 0 t := by
      rw [hconst]; exact hasDerivAt_const t 1
    have heq := h1.unique h0
    have hc : ⟪deriv (rubanBinormal g.R0 g.b) t, rubanBinormal g.R0 g.b t⟫_ℝ =
        ⟪rubanBinormal g.R0 g.b t, deriv (rubanBinormal g.R0 g.b) t⟫_ℝ := real_inner_comm _ _
    linarith
  have hNB : ⟪rubanTorusNormal t, deriv (rubanBinormal g.R0 g.b) t⟫_ℝ +
      ⟪rubanBinormal g.R0 g.b t, deriv rubanTorusNormal t⟫_ℝ = 0 := by
    have hconst : (fun s => ⟪rubanTorusNormal s, rubanBinormal g.R0 g.b s⟫_ℝ) =
        fun _ => (0 : ℝ) := by
      funext s
      exact (rubanFrame_orthonormal g.hR0 hb (t := s)).2.2.2.2.2.1
    have h1 := hN_d.inner ℝ hB_d
    have h0 : HasDerivAt (fun s => ⟪rubanTorusNormal s, rubanBinormal g.R0 g.b s⟫_ℝ) 0 t := by
      rw [hconst]; exact hasDerivAt_const t 0
    have heq := h1.unique h0
    have hc : ⟪deriv rubanTorusNormal t, rubanBinormal g.R0 g.b t⟫_ℝ =
        ⟪rubanBinormal g.R0 g.b t, deriv rubanTorusNormal t⟫_ℝ := real_inner_comm _ _
    linarith
  have hNV : ⟪rubanTorusNormal t, deriv (rubanCenterline g.R0 g.b) t⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (rubanTorusNormal_geometry g.R0 g.b).2.2 t |>.2
  have hBV : ⟪rubanBinormal g.R0 g.b t, deriv (rubanCenterline g.R0 g.b) t⟫_ℝ = 0 := by
    rw [(hasDerivAt_rubanCenterline g.R0 g.b t).deriv]
    have h := rubanTubular_displacement_orthogonal_velocity g.hR0 hb (t := t) (u := 0) (v := 1)
    simpa using h
  simp only [rubanLongitudinal, inner_add_right, real_inner_smul_right, hNV, hBV, hNN, hBB]
  linear_combination g.aStar * Real.cos θ * Real.sin θ * hNB

private theorem boundaryNormal_eq_smul_radialUnit (t θ : ℝ) :
    boundaryNormal t θ =
      rubanTubularJacobianAngular geometry.R0 geometry.b t
        (geometry.aStar * Real.cos θ) (geometry.aStar * Real.sin θ) • radialUnit t θ := by
  have hcoeff := radial_orthogonal_longitudinal geometry t θ
  simp only [boundaryNormal, radialUnit, hcoeff, zero_smul, sub_zero]

private theorem radialUnit_inner_eq_invCLM (g : RubanFiniteCoreGeometry) (t θ : ℝ) (w : E) :
    Real.cos θ * (rubanTubularMapCLMInv g.R0 g.b t
          (g.aStar * Real.cos θ) (g.aStar * Real.sin θ) w).2.1 +
      Real.sin θ * (rubanTubularMapCLMInv g.R0 g.b t
          (g.aStar * Real.cos θ) (g.aStar * Real.sin θ) w).2.2 =
      ⟪Real.cos θ • rubanTorusNormal t + Real.sin θ • rubanBinormal g.R0 g.b t, w⟫_ℝ := by
  rw [rubanTubularMapCLMInv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hcoeff := radial_orthogonal_longitudinal g t θ
  linear_combination -(⟪rubanUnitTangent g.R0 g.b t, w⟫_ℝ /
    rubanTubularJacobianAngular g.R0 g.b t (g.aStar * Real.cos θ) (g.aStar * Real.sin θ)) * hcoeff

private theorem deriv_rubanFiniteCoreRho_of_lt_one {ξ : ℝ} (hξ : ξ < 1) :
    HasDerivAt rubanFiniteCoreRho (-(1 - ξ) ^ (-2 : ℤ) * rubanFiniteCoreRho ξ) ξ := by
  have hpos : 0 < 1 - ξ := sub_pos.mpr hξ
  have hexp (x : ℝ) (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
    unfold expNegInvGlue
    simp [not_le.mpr hx]
  have hev : rubanFiniteCoreRho =ᶠ[nhds ξ] fun s => Real.exp (-(1 - s)⁻¹) := by
    filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs
    exact hexp (1 - s) (sub_pos.mpr hs)
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) ξ := by
    simpa using (hasDerivAt_id' ξ).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => -(1 - s)⁻¹) (-((1 - ξ) ^ 2)⁻¹) ξ := by
    have hi := (h1.inv hpos.ne').neg
    refine hi.congr_deriv ?_
    field_simp [hpos.ne']
  have h3 := h2.exp
  refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [rubanFiniteCoreRho, hexp (1 - ξ) hpos, zpow_neg, zpow_ofNat]
  ring

private def tubeAxisDir (g : RubanFiniteCoreGeometry) (p : RubanTubeParameters) : E :=
  (rubanFiniteCoreJ g.R0 g.b p)⁻¹ • rubanLongitudinal g.R0 g.b p.1 p.2.1 p.2.2

private def tubeXi (g : RubanFiniteCoreGeometry) (p : RubanTubeParameters) : ℝ :=
  rubanFiniteCoreXi g.aStar p.2.1 p.2.2

private theorem tubeAxisDir_contDiffOn (g : RubanFiniteCoreGeometry) (t : ℝ)
    (e : OpenPartialHomeomorph RubanTubeParameters E)
    (hsrc : e.source ⊆ rubanTubularWindow g.a t)
    (hsymm : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun y => tubeAxisDir g (e.symm y)) e.target := by
  have hDt : ContDiff ℝ ∞ (fun p : RubanTubeParameters =>
      rubanLongitudinal g.R0 g.b p.1 p.2.1 p.2.2) := by
    have hC : ContDiff ℝ ∞ (deriv (rubanCenterline g.R0 g.b)) :=
      (rubanCenterline_contDiff g.R0 g.b).iterate_deriv 1
    have hN : ContDiff ℝ ∞ (deriv rubanTorusNormal) :=
      ((rubanTorusNormal_geometry 1 0).2.1).iterate_deriv 1
    have hB : ContDiff ℝ ∞ (deriv (rubanBinormal g.R0 g.b)) :=
      (rubanBinormal_contDiff g.hR0 g.hb0 g.hb1).iterate_deriv 1
    unfold rubanLongitudinal
    exact (hC.comp contDiff_fst).add
      ((contDiff_fst.comp contDiff_snd).smul (hN.comp contDiff_fst)) |>.add
      ((contDiff_snd.comp contDiff_snd).smul (hB.comp contDiff_fst))
  have hT : ContDiff ℝ ∞ (fun p : RubanTubeParameters => rubanUnitTangent g.R0 g.b p.1) :=
    (rubanUnitTangent_contDiff g.hR0 g.hb0 g.hb1).comp contDiff_fst
  have hJ : ContDiff ℝ ∞ (rubanFiniteCoreJ g.R0 g.b) := by
    have heqJ : rubanFiniteCoreJ g.R0 g.b = fun p =>
        ⟪rubanUnitTangent g.R0 g.b p.1, rubanLongitudinal g.R0 g.b p.1 p.2.1 p.2.2⟫_ℝ := by
      funext p
      exact (inner_unitTangent_tubularLongitudinal_eq_jacobianAngular g.hR0 g.hb0 g.hb1).symm
    rw [heqJ]
    exact ContDiff.inner (𝕜 := ℝ) hT hDt
  have hJne : ∀ y ∈ e.target, rubanFiniteCoreJ g.R0 g.b (e.symm y) ≠ 0 := fun y hy =>
    rubanFiniteCoreJ_ne_zero_of_mem_disk g.hR0 g.hb_lo g.hb_hi g.hadm (hsrc (e.map_target hy)).2
  exact ((hJ.comp_contDiffOn hsymm).inv hJne).smul (hDt.comp_contDiffOn hsymm)

private theorem tubeXi_contDiffOn (g : RubanFiniteCoreGeometry)
    (e : OpenPartialHomeomorph RubanTubeParameters E)
    (hsymm : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun y => tubeXi g (e.symm y)) e.target := by
  have hξ0 : ContDiff ℝ ∞ (tubeXi g) := by
    unfold tubeXi rubanFiniteCoreXi
    exact (((contDiff_fst.comp contDiff_snd).pow 2).add
      ((contDiff_snd.comp contDiff_snd).pow 2)).div_const (g.aStar ^ 2)
  exact hξ0.comp_contDiffOn hsymm

private theorem rubanTubularLift_line_hasDerivAt (R0 b t u v : ℝ) (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hJne : rubanTubularJacobianAngular R0 b t u v ≠ 0) (w : E) :
    let h := rubanTubularMapCLMInv R0 b t u v w
    HasDerivAt (fun s : ℝ => rubanTubularLift R0 b (t + s * h.1, u + s * h.2.1, v + s * h.2.2))
      w 0 := by
  intro h
  set h1 := h.1
  set h2 := h.2.1
  set h3 := h.2.2
  have ht1 : HasDerivAt (fun s : ℝ => t + s * h1) h1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const h1).const_add t
  have hu1 : HasDerivAt (fun s : ℝ => u + s * h2) h2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const h2).const_add u
  have hv1 : HasDerivAt (fun s : ℝ => v + s * h3) h3 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const h3).const_add v
  have hC0 : HasDerivAt (rubanCenterline R0 b) (deriv (rubanCenterline R0 b) t) t :=
    ((rubanCenterline_contDiff R0 b).differentiable (by simp) t).hasDerivAt
  have hN0 : HasDerivAt rubanTorusNormal (deriv rubanTorusNormal t) t :=
    (((rubanTorusNormal_geometry 1 0).2.1).differentiable (by simp) t).hasDerivAt
  have hB0 : HasDerivAt (rubanBinormal R0 b) (deriv (rubanBinormal R0 b) t) t :=
    ((rubanBinormal_contDiff hR0 hb0 hb1).differentiable (by simp) t).hasDerivAt
  have hC0' : HasDerivAt (rubanCenterline R0 b) (deriv (rubanCenterline R0 b) t) (t + 0 * h1) := by
    simpa using hC0
  have hN0' : HasDerivAt rubanTorusNormal (deriv rubanTorusNormal t) (t + 0 * h1) := by
    simpa using hN0
  have hB0' : HasDerivAt (rubanBinormal R0 b) (deriv (rubanBinormal R0 b) t) (t + 0 * h1) := by
    simpa using hB0
  have hC := hC0'.scomp (0 : ℝ) ht1
  have hN := hN0'.scomp (0 : ℝ) ht1
  have hB := hB0'.scomp (0 : ℝ) ht1
  have htot := (hC.add (hu1.smul hN)).add (hv1.smul hB)
  have hder : (h1 • deriv (rubanCenterline R0 b) t +
      ((u + 0 * h2) • (h1 • deriv rubanTorusNormal t) + h2 • (rubanTorusNormal ∘ fun s => t + s * h1) 0)) +
      ((v + 0 * h3) • (h1 • deriv (rubanBinormal R0 b) t) +
        h3 • (rubanBinormal R0 b ∘ fun s => t + s * h1) 0) = w := by
    have hright := rubanTubularMapCLM_rightInverse hR0 hb0 hb1 hJne w
    rw [← hright, rubanTubularMapCLM_apply]
    change _ = h1 • (deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
        v • deriv (rubanBinormal R0 b) t) + h2 • rubanTorusNormal t +
        h3 • rubanBinormal R0 b t
    simp only [Function.comp_apply, zero_mul, add_zero]
    module
  have hfun : (fun s : ℝ => rubanTubularLift R0 b (t + s * h1, u + s * h2, v + s * h3)) =
      ((fun s => rubanCenterline R0 b (t + s * h1)) +
        ((fun s => u + s * h2) • (fun s => rubanTorusNormal (t + s * h1)))) +
      ((fun s => v + s * h3) • (fun s => rubanBinormal R0 b (t + s * h1))) := by
    funext s; rfl
  rw [hfun]
  exact htot.congr_deriv hder

private theorem tubeXi_fderiv_eq (g : RubanFiniteCoreGeometry) (t u v : ℝ)
    (e : OpenPartialHomeomorph RubanTubeParameters E)
    (he : (e : RubanTubeParameters → E) = rubanTubularLift g.R0 g.b)
    (hξ_cd : ContDiffOn ℝ ∞ (fun y => tubeXi g (e.symm y)) e.target)
    (hp_mem : (t, u, v) ∈ e.source)
    (hJne : rubanTubularJacobianAngular g.R0 g.b t u v ≠ 0)
    (w : E) :
    fderiv ℝ (fun y => tubeXi g (e.symm y)) (rubanTubularMap g.R0 g.b t u v) w =
      (2 * u * (rubanTubularMapCLMInv g.R0 g.b t u v w).2.1 +
        2 * v * (rubanTubularMapCLMInv g.R0 g.b t u v w).2.2) / g.aStar ^ 2 := by
  set y0 : E := rubanTubularMap g.R0 g.b t u v
  have hy0_mem : y0 ∈ e.target := by
    have hm := e.map_source hp_mem
    rwa [he] at hm
  have hf_at : HasFDerivAt (fun y => tubeXi g (e.symm y))
      (fderiv ℝ (fun y => tubeXi g (e.symm y)) y0) y0 :=
    ((hξ_cd.contDiffAt (e.open_target.mem_nhds hy0_mem)).differentiableAt (by simp)).hasFDerivAt
  set h := rubanTubularMapCLMInv g.R0 g.b t u v w
  let c : ℝ → RubanTubeParameters := fun s => (t + s * h.1, u + s * h.2.1, v + s * h.2.2)
  have hc0 : c 0 = (t, u, v) := by simp [c]
  have hc_cont : Continuous c := by fun_prop
  have hΦc : HasDerivAt (fun s => rubanTubularLift g.R0 g.b (c s)) w 0 :=
    rubanTubularLift_line_hasDerivAt g.R0 g.b t u v g.hR0 g.hb0 g.hb1 hJne w
  have hΦc0 : rubanTubularLift g.R0 g.b (c 0) = y0 := by
    simp [c, y0, rubanTubularLift]
  have hLHS : HasDerivAt (fun s => tubeXi g (e.symm (rubanTubularLift g.R0 g.b (c s))))
      (fderiv ℝ (fun y => tubeXi g (e.symm y)) y0 w) 0 := by
    have hf_at0 : HasFDerivAt (fun y => tubeXi g (e.symm y))
        (fderiv ℝ (fun y => tubeXi g (e.symm y)) y0) (rubanTubularLift g.R0 g.b (c 0)) := by
      rwa [hΦc0]
    exact hf_at0.comp_hasDerivAt (0 : ℝ) hΦc
  have hev : (fun s => tubeXi g (e.symm (rubanTubularLift g.R0 g.b (c s)))) =ᶠ[nhds (0 : ℝ)]
      fun s => ((u + s * h.2.1) ^ 2 + (v + s * h.2.2) ^ 2) / g.aStar ^ 2 := by
    have hmem : c ⁻¹' e.source ∈ nhds (0 : ℝ) :=
      (e.open_source.preimage hc_cont).mem_nhds (show c 0 ∈ e.source by rwa [hc0])
    filter_upwards [hmem] with s hs
    have hinv : e.symm (rubanTubularLift g.R0 g.b (c s)) = c s := by
      have hl := e.left_inv hs
      rwa [he] at hl
    rw [hinv]
    rfl
  have hRHS : HasDerivAt (fun s : ℝ => ((u + s * h.2.1) ^ 2 + (v + s * h.2.2) ^ 2) / g.aStar ^ 2)
      ((2 * u * h.2.1 + 2 * v * h.2.2) / g.aStar ^ 2) 0 := by
    have hu1 : HasDerivAt (fun s : ℝ => u + s * h.2.1) h.2.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const h.2.1).const_add u
    have hv1 : HasDerivAt (fun s : ℝ => v + s * h.2.2) h.2.2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const h.2.2).const_add v
    refine (((hu1.pow 2).add (hv1.pow 2)).div_const (g.aStar ^ 2)).congr_deriv ?_
    simp only [zero_mul, add_zero, Nat.add_one_sub_one, pow_one]
    ring
  exact (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS

private lemma boundary_xi_deriv_alg (a c s x y : ℝ) (ha : a ≠ 0) :
    (2 * (a * c) * x + 2 * (a * s) * y) / a ^ 2 = (2 / a) * (c * x + s * y) := by
  field_simp [ha]

private theorem tubeXi_fderiv_boundary_eq (g : RubanFiniteCoreGeometry) (t θ : ℝ)
    (e : OpenPartialHomeomorph RubanTubeParameters E)
    (he : (e : RubanTubeParameters → E) = rubanTubularLift g.R0 g.b)
    (hξ_cd : ContDiffOn ℝ ∞ (fun y => tubeXi g (e.symm y)) e.target)
    (hpStar_mem : (t, g.aStar * Real.cos θ, g.aStar * Real.sin θ) ∈ e.source)
    (w : E) :
    fderiv ℝ (fun y => tubeXi g (e.symm y))
        (rubanTubularMap g.R0 g.b t (g.aStar * Real.cos θ) (g.aStar * Real.sin θ)) w =
      (2 / g.aStar) *
        ⟪Real.cos θ • rubanTorusNormal t + Real.sin θ • rubanBinormal g.R0 g.b t, w⟫_ℝ := by
  have hpStar : (g.aStar * Real.cos θ, g.aStar * Real.sin θ) ∈ openDisk g.a := by
    change (g.aStar * Real.cos θ) ^ 2 + (g.aStar * Real.sin θ) ^ 2 < g.a ^ 2
    have hsq : (g.aStar * Real.cos θ) ^ 2 + (g.aStar * Real.sin θ) ^ 2 = g.aStar ^ 2 := by
      calc (g.aStar * Real.cos θ) ^ 2 + (g.aStar * Real.sin θ) ^ 2
          = g.aStar ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = g.aStar ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
        _ = g.aStar ^ 2 := mul_one _
    rw [hsq]
    exact (sq_lt_sq₀ g.haStar_pos.le g.a_pos.le).2 g.haStar_lt_a
  have hJne : rubanTubularJacobianAngular g.R0 g.b t
      (g.aStar * Real.cos θ) (g.aStar * Real.sin θ) ≠ 0 :=
    rubanFiniteCoreJ_ne_zero_of_mem_disk (p := (t, g.aStar * Real.cos θ, g.aStar * Real.sin θ))
      g.hR0 g.hb_lo g.hb_hi g.hadm hpStar
  rw [tubeXi_fderiv_eq g t (g.aStar * Real.cos θ) (g.aStar * Real.sin θ) e he hξ_cd hpStar_mem
    hJne w]
  rw [← radialUnit_inner_eq_invCLM g t θ w]
  exact boundary_xi_deriv_alg g.aStar (Real.cos θ) (Real.sin θ) _ _ g.haStar_pos.ne'

private theorem boundaryTangency_ray_point (g : RubanFiniteCoreGeometry) (M : EulerRigidMotion)
    (v : E → E) (t θ s : ℝ) (hs_pos : 0 < s) (hs_lt1 : s < 1)
    (e : OpenPartialHomeomorph RubanTubeParameters E)
    (he : (e : RubanTubeParameters → E) = rubanTubularLift g.R0 g.b)
    (hsrc : e.source ⊆ rubanTubularWindow g.a t)
    (hV_cd : ContDiffOn ℝ ∞ (fun y => tubeAxisDir g (e.symm y)) e.target)
    (hξ_cd : ContDiffOn ℝ ∞ (fun y => tubeXi g (e.symm y)) e.target)
    (hs_src : (t, s * (g.aStar * Real.cos θ), s * (g.aStar * Real.sin θ)) ∈ e.source)
    (hHelm :
      fderiv ℝ (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0))
          (rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ)))
          (v (rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ))) -
            M.drift - M.spin (rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ)))) -
        fderiv ℝ v (rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ)))
          (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0)
            (rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ)))) +
        M.spin (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0)
            (rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ)))) = 0) :
    let y := rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ));
    let u := v y - M.drift - M.spin y;
    -(fderiv ℝ (fun x => tubeXi g (e.symm x)) y u) • tubeAxisDir g (e.symm y) +
      (1 - s ^ 2) ^ 2 • (fderiv ℝ (fun x => tubeAxisDir g (e.symm x)) y u -
        fderiv ℝ v y (tubeAxisDir g (e.symm y)) + M.spin (tubeAxisDir g (e.symm y))) = 0 := by
  set p := (t, s * (g.aStar * Real.cos θ), s * (g.aStar * Real.sin θ))
  set y := rubanTubularMap g.R0 g.b t (s * (g.aStar * Real.cos θ)) (s * (g.aStar * Real.sin θ))
  set u := v y - M.drift - M.spin y
  have hs_mem_tgt : y ∈ e.target := by
    have hm := e.map_source hs_src
    rwa [he] at hm
  have hsymm_s : e.symm y = p := by
    have hl := e.left_inv hs_src
    rwa [he] at hl
  have hξ_val : tubeXi g (e.symm y) = s ^ 2 := by
    rw [hsymm_s]
    simp only [tubeXi, rubanFiniteCoreXi, p]
    have ha2 : g.aStar ^ 2 ≠ 0 := pow_ne_zero 2 g.haStar_pos.ne'
    have hnum : (s * (g.aStar * Real.cos θ)) ^ 2 + (s * (g.aStar * Real.sin θ)) ^ 2 =
        s ^ 2 * g.aStar ^ 2 := by
      linear_combination s ^ 2 * g.aStar ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hnum, mul_div_cancel_right₀ _ ha2]
  have hs2_lt1 : s ^ 2 < 1 := by nlinarith only [hs_pos, hs_lt1]
  have hG_pos : 0 < rubanFiniteCoreG 1 g.aStar (s ^ 2) := by
    unfold rubanFiniteCoreG
    exact mul_pos (div_pos one_pos (mul_pos Real.pi_pos (pow_pos g.haStar_pos 2)))
      (rubanFiniteCoreFderiv_pos_of_lt_one hs2_lt1)
  have hG_deriv : HasDerivAt (rubanFiniteCoreG 1 g.aStar)
      (-(1 - s ^ 2) ^ (-2 : ℤ) * rubanFiniteCoreG 1 g.aStar (s ^ 2)) (s ^ 2) := by
    have hr := deriv_rubanFiniteCoreRho_of_lt_one hs2_lt1
    have hf : HasDerivAt rubanFiniteCoreFderiv
        (-(1 - s ^ 2) ^ (-2 : ℤ) * rubanFiniteCoreFderiv (s ^ 2)) (s ^ 2) := by
      refine (hr.div_const rubanFiniteCoreZ).congr_deriv ?_
      unfold rubanFiniteCoreFderiv; ring
    refine (hf.const_mul (1 / (Real.pi * g.aStar ^ 2))).congr_deriv ?_
    unfold rubanFiniteCoreG; ring
  have hOmegaEq : ∀ x ∈ e.target,
      rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0) x =
        rubanFiniteCoreG 1 g.aStar (tubeXi g (e.symm x)) • tubeAxisDir g (e.symm x) := by
    intro x hx
    have hdisk : (e.symm x).2 ∈ openDisk g.a := (hsrc (e.map_target hx)).2
    have hright : rubanTubularLift g.R0 g.b (e.symm x) = x := by
      have := e.right_inv hx
      rwa [he] at this
    conv_lhs => rw [← hright]
    change rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0)
      (rubanTubularMap g.R0 g.b (e.symm x).1 (e.symm x).2.1 (e.symm x).2.2) = _
    rw [rubanFiniteCoreOmegaGlobal_eq_omegaParam_at_lift g rubanNativePhase_deriv_periodic _ _ _ hdisk,
      rubanFiniteCoreOmegaParam_apply]
    simp only [rubanFiniteCoreW, rubanFiniteCoreG_uv, tubeXi, tubeAxisDir, rubanLongitudinal,
      rubanFiniteCoreJ, deriv_const, neg_zero, zero_mul, mul_zero, zero_smul, add_zero]
    rw [smul_smul, smul_smul, mul_comm]
  have hev_y : rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0) =ᶠ[nhds y]
      fun x => rubanFiniteCoreG 1 g.aStar (tubeXi g (e.symm x)) • tubeAxisDir g (e.symm x) := by
    filter_upwards [e.open_target.mem_nhds hs_mem_tgt] with x hx
    exact hOmegaEq x hx
  have hξ_at : HasFDerivAt (fun x => tubeXi g (e.symm x))
      (fderiv ℝ (fun x => tubeXi g (e.symm x)) y) y :=
    ((hξ_cd.contDiffAt (e.open_target.mem_nhds hs_mem_tgt)).differentiableAt (by simp)).hasFDerivAt
  have hV_at : HasFDerivAt (fun x => tubeAxisDir g (e.symm x))
      (fderiv ℝ (fun x => tubeAxisDir g (e.symm x)) y) y :=
    ((hV_cd.contDiffAt (e.open_target.mem_nhds hs_mem_tgt)).differentiableAt (by simp)).hasFDerivAt
  have hGcomp : HasFDerivAt (fun x => rubanFiniteCoreG 1 g.aStar (tubeXi g (e.symm x)))
      ((-(1 - s ^ 2) ^ (-2 : ℤ) * rubanFiniteCoreG 1 g.aStar (s ^ 2)) •
        fderiv ℝ (fun x => tubeXi g (e.symm x)) y) y := by
    have hGd : HasDerivAt (rubanFiniteCoreG 1 g.aStar)
        (-(1 - s ^ 2) ^ (-2 : ℤ) * rubanFiniteCoreG 1 g.aStar (s ^ 2)) (tubeXi g (e.symm y)) := by
      rwa [hξ_val]
    have hc : HasFDerivAt (rubanFiniteCoreG 1 g.aStar ∘ fun x => tubeXi g (e.symm x))
        ((-(1 - s ^ 2) ^ (-2 : ℤ) * rubanFiniteCoreG 1 g.aStar (s ^ 2)) •
          fderiv ℝ (fun x => tubeXi g (e.symm x)) y) y :=
      hGd.comp_hasFDerivAt y hξ_at
    exact hc
  have hprod : HasFDerivAt
      (fun x => rubanFiniteCoreG 1 g.aStar (tubeXi g (e.symm x)) • tubeAxisDir g (e.symm x)) _ y :=
    hGcomp.smul hV_at
  have hDω_s : fderiv ℝ (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0)) y u =
      ((-(1 - s ^ 2) ^ (-2 : ℤ) * rubanFiniteCoreG 1 g.aStar (s ^ 2)) *
        fderiv ℝ (fun x => tubeXi g (e.symm x)) y u) • tubeAxisDir g (e.symm y) +
      rubanFiniteCoreG 1 g.aStar (s ^ 2) • fderiv ℝ (fun x => tubeAxisDir g (e.symm x)) y u := by
    rw [hev_y.fderiv_eq, hprod.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hξ_val, smul_eq_mul, add_comm]
  have hω_s : rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0) y =
      rubanFiniteCoreG 1 g.aStar (s ^ 2) • tubeAxisDir g (e.symm y) := by
    rw [hOmegaEq y hs_mem_tgt, hξ_val]
  set Gs := rubanFiniteCoreG 1 g.aStar (s ^ 2)
  set Vs := tubeAxisDir g (e.symm y)
  set Dξs := fderiv ℝ (fun x => tubeXi g (e.symm x)) y u
  set DVs := fderiv ℝ (fun x => tubeAxisDir g (e.symm x)) y u
  change fderiv ℝ (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0)) y u -
    fderiv ℝ v y (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0) y) +
    M.spin (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0) y) = 0 at hHelm
  rw [hDω_s, hω_s, map_smul, map_smul] at hHelm
  have hscale := congrArg (((1 - s ^ 2) ^ 2 / Gs) • ·) hHelm
  have h1s2 : 1 - s ^ 2 ≠ 0 := (sub_pos.mpr hs2_lt1).ne'
  have hGne : Gs ≠ 0 := hG_pos.ne'
  have hcoeff : ((1 - s ^ 2) ^ 2 / Gs) * (-(1 - s ^ 2) ^ (-2 : ℤ) * Gs) = -1 := by
    rw [zpow_neg, zpow_ofNat]
    field_simp [h1s2, hGne]
  have hcoeff2 : ((1 - s ^ 2) ^ 2 / Gs) * Gs = (1 - s ^ 2) ^ 2 := by
    field_simp [hGne]
  simp only [smul_add, smul_sub, smul_smul, smul_zero] at hscale
  rw [← mul_assoc, hcoeff, hcoeff2] at hscale
  change -Dξs • Vs + (1 - s ^ 2) ^ 2 • (DVs - fderiv ℝ v y Vs + M.spin Vs) = 0
  rw [← hscale]
  module

private theorem boundaryTangency_aux (g : RubanFiniteCoreGeometry) (M : EulerRigidMotion)
    (v : E → E) (hv : ContDiff ℝ ∞ v)
    (hHelmAll : ∀ y : E,
      fderiv ℝ (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0)) y (v y - M.drift - M.spin y) -
        fderiv ℝ v y (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0) y) +
        M.spin (rubanFiniteCoreOmegaGlobal g 1 (fun _ => 0) y) = 0)
    (t θ : ℝ) :
    ⟪Real.cos θ • rubanTorusNormal t + Real.sin θ • rubanBinormal g.R0 g.b t,
      v (rubanTubularMap g.R0 g.b t (g.aStar * Real.cos θ) (g.aStar * Real.sin θ)) -
        M.drift - M.spin (rubanTubularMap g.R0 g.b t (g.aStar * Real.cos θ) (g.aStar * Real.sin θ))⟫_ℝ = 0 := by
  let uStar := g.aStar * Real.cos θ
  let vStar := g.aStar * Real.sin θ
  let pStar : RubanTubeParameters := (t, uStar, vStar)
  let yStar : E := rubanTubularMap g.R0 g.b t uStar vStar
  have hpStar : pStar.2 ∈ openDisk g.a := by
    change uStar ^ 2 + vStar ^ 2 < g.a ^ 2
    have hsq : uStar ^ 2 + vStar ^ 2 = g.aStar ^ 2 := by
      dsimp only [uStar, vStar]
      linear_combination g.aStar ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hsq]
    exact (sq_lt_sq₀ g.haStar_pos.le g.a_pos.le).2 g.haStar_lt_a
  obtain ⟨e, he, hpStar_mem, hsrc, -, hsymm⟩ :=
    rubanTubularMap_exists_contDiff_localInverse g.hR0 g.hb_lo g.hb_hi g.hadm pStar hpStar
  have hyStar_mem : yStar ∈ e.target := by
    have hm := e.map_source hpStar_mem
    rwa [he] at hm
  have hV_cd := tubeAxisDir_contDiffOn g t e hsrc hsymm
  have hξ_cd := tubeXi_contDiffOn g e hsymm
  let pRay : ℝ → RubanTubeParameters := fun s => (t, s * uStar, s * vStar)
  let γ : ℝ → E := fun s => rubanTubularLift g.R0 g.b (pRay s)
  have hpRay_cont : Continuous pRay := by fun_prop
  have hγ_cont : Continuous γ :=
    (rubanTubularMap_contDiff g.hR0 g.hb0 g.hb1).continuous.comp hpRay_cont
  have hpRay_one : pRay 1 = pStar := by simp [pRay, pStar]
  have hγ_one : γ 1 = yStar := by simp [γ, pRay, yStar, rubanTubularLift]
  let uRel : E → E := fun y => v y - M.drift - M.spin y
  let Rfun : E → E := fun y =>
    fderiv ℝ (fun x => tubeAxisDir g (e.symm x)) y (uRel y) -
      fderiv ℝ v y (tubeAxisDir g (e.symm y)) + M.spin (tubeAxisDir g (e.symm y))
  have huRel_cont : Continuous uRel :=
    (hv.continuous.sub continuous_const).sub M.spin.continuous
  have hR_contAt : ContinuousAt Rfun yStar := by
    have hDV_cont : ContinuousAt (fderiv ℝ (fun x => tubeAxisDir g (e.symm x))) yStar :=
      ((hV_cd.contDiffAt (e.open_target.mem_nhds hyStar_mem)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
    have hDv_cont : ContinuousAt (fderiv ℝ v) yStar :=
      (hv.continuous_fderiv (by simp)).continuousAt
    have hV_cont : ContinuousAt (fun x => tubeAxisDir g (e.symm x)) yStar :=
      (hV_cd.contDiffAt (e.open_target.mem_nhds hyStar_mem)).continuousAt
    exact ((hDV_cont.clm_apply huRel_cont.continuousAt).sub
      (hDv_cont.clm_apply hV_cont)).add (M.spin.continuous.continuousAt.comp hV_cont)
  have hDξ_contAt : ContinuousAt (fun y => fderiv ℝ (fun x => tubeXi g (e.symm x)) y (uRel y)) yStar :=
    (((hξ_cd.contDiffAt (e.open_target.mem_nhds hyStar_mem)).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt).clm_apply huRel_cont.continuousAt
  have hev_ray : ∀ᶠ s in nhdsWithin (1 : ℝ) (Iio 1),
      -(fderiv ℝ (fun x => tubeXi g (e.symm x)) (γ s) (uRel (γ s))) • tubeAxisDir g (e.symm (γ s)) +
        (1 - s ^ 2) ^ 2 • Rfun (γ s) = 0 := by
    have hmem_nhds : pRay ⁻¹' e.source ∈ nhds (1 : ℝ) :=
      (e.open_source.preimage hpRay_cont).mem_nhds (show pRay 1 ∈ e.source by rwa [hpRay_one])
    have hpos_nhds : Ioi (0 : ℝ) ∈ nhds (1 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, nhdsWithin_le_nhds hpos_nhds,
      self_mem_nhdsWithin] with s hs_src hs_pos hs_lt1
    exact boundaryTangency_ray_point g M v t θ s hs_pos hs_lt1 e he hsrc hV_cd hξ_cd hs_src
      (hHelmAll (γ s))
  have hγ_lim : Tendsto γ (nhdsWithin (1 : ℝ) (Iio 1)) (nhds yStar) := by
    rw [← hγ_one]
    exact hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hV_lim : Tendsto (fun s => tubeAxisDir g (e.symm (γ s))) (nhdsWithin (1 : ℝ) (Iio 1))
      (nhds (tubeAxisDir g (e.symm yStar))) :=
    (hV_cd.contDiffAt (e.open_target.mem_nhds hyStar_mem)).continuousAt.tendsto.comp hγ_lim
  have hDξ_lim : Tendsto (fun s => fderiv ℝ (fun x => tubeXi g (e.symm x)) (γ s) (uRel (γ s)))
      (nhdsWithin (1 : ℝ) (Iio 1))
      (nhds (fderiv ℝ (fun x => tubeXi g (e.symm x)) yStar (uRel yStar))) :=
    hDξ_contAt.tendsto.comp hγ_lim
  have hR_lim : Tendsto (fun s => (1 - s ^ 2) ^ 2 • Rfun (γ s))
      (nhdsWithin (1 : ℝ) (Iio 1)) (nhds (0 : E)) := by
    have hpoly : Tendsto (fun s : ℝ => (1 - s ^ 2) ^ 2) (nhdsWithin (1 : ℝ) (Iio 1))
        (nhds ((1 - (1 : ℝ) ^ 2) ^ 2)) :=
      (by fun_prop : Continuous fun s : ℝ => (1 - s ^ 2) ^ 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    norm_num at hpoly
    simpa using hpoly.smul (hR_contAt.tendsto.comp hγ_lim)
  have htot := (hDξ_lim.neg.smul hV_lim).add hR_lim
  have hzero_lim : Tendsto
      (fun s => -(fderiv ℝ (fun x => tubeXi g (e.symm x)) (γ s) (uRel (γ s))) •
        tubeAxisDir g (e.symm (γ s)) + (1 - s ^ 2) ^ 2 • Rfun (γ s))
      (nhdsWithin (1 : ℝ) (Iio 1)) (nhds (0 : E)) :=
    tendsto_const_nhds.congr' (hev_ray.mono fun _ hs => hs.symm)
  have hlim_eq : -(fderiv ℝ (fun x => tubeXi g (e.symm x)) yStar (uRel yStar)) •
      tubeAxisDir g (e.symm yStar) = 0 := by
    have := tendsto_nhds_unique htot hzero_lim
    simpa using this
  have hsymm_star : e.symm yStar = pStar := by
    have hl := e.left_inv hpStar_mem
    rwa [he] at hl
  have hVT : ⟪tubeAxisDir g pStar, rubanUnitTangent g.R0 g.b t⟫_ℝ = 1 := by
    have hJ : rubanFiniteCoreJ g.R0 g.b pStar ≠ 0 :=
      rubanFiniteCoreJ_ne_zero_of_mem_disk g.hR0 g.hb_lo g.hb_hi g.hadm hpStar
    have hα : ⟪rubanLongitudinal g.R0 g.b t uStar vStar, rubanUnitTangent g.R0 g.b t⟫_ℝ =
        rubanFiniteCoreJ g.R0 g.b pStar := by
      rw [real_inner_comm]
      exact inner_unitTangent_tubularLongitudinal_eq_jacobianAngular g.hR0 g.hb0 g.hb1
    simp only [tubeAxisDir, pStar, real_inner_smul_left, hα]
    exact inv_mul_cancel₀ hJ
  have hDξ_zero : fderiv ℝ (fun x => tubeXi g (e.symm x)) yStar (uRel yStar) = 0 := by
    have hproj := congrArg (fun x : E => ⟪x, rubanUnitTangent g.R0 g.b t⟫_ℝ) hlim_eq
    rw [hsymm_star, real_inner_smul_left, hVT, inner_zero_left] at hproj
    linarith
  rw [tubeXi_fderiv_boundary_eq g t θ e he hξ_cd hpStar_mem (uRel yStar)] at hDξ_zero
  exact (mul_eq_zero.mp hDξ_zero).resolve_left (div_ne_zero (by norm_num) g.haStar_pos.ne')

/-- Unit-normal form of the boundary tangency necessary condition. -/
theorem radialBoundaryTangency_of_pressure (M : EulerRigidMotion)
    (h : ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ)
    (t θ : ℝ) :
    ⟪radialUnit t θ,
      carrier.velocity (boundaryPoint t θ) - M.drift - M.spin (boundaryPoint t θ)⟫_ℝ = 0 :=
  boundaryTangency_aux geometry M carrier.velocity carrier.velocity_contDiff
    (helmholtz_eq_zero_of_pressure M h) t θ

/-- Global T064 closedness forces the relative velocity `v(y) - d - B y` to be
tangent to the support boundary torus `Σ` at every point `(t, θ)`. -/
theorem boundaryTangency_of_pressure (M : EulerRigidMotion)
    (h : ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ)
    (t θ : ℝ) :
    ⟪boundaryNormal t θ,
      carrier.velocity (boundaryPoint t θ) - M.drift - M.spin (boundaryPoint t θ)⟫_ℝ = 0 := by
  rw [boundaryNormal_eq_smul_radialUnit, real_inner_smul_left,
    radialBoundaryTangency_of_pressure M h t θ, mul_zero]

/-- Linear-system form of the boundary tangency necessary condition for arbitrary
`EulerRigidMotion` in `SE(3)`. -/
theorem boundaryTangency_linear_eq (M : EulerRigidMotion)
    (h : ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ)
    (t θ : ℝ) :
    ⟪boundaryNormal t θ, M.drift⟫_ℝ +
      ⟪ThinTube.cross (boundaryPoint t θ) (boundaryNormal t θ), spinVec M⟫_ℝ =
      ⟪boundaryNormal t θ, carrier.velocity (boundaryPoint t θ)⟫_ℝ := by
  have ht := boundaryTangency_of_pressure M h t θ
  have htriple : ⟪boundaryNormal t θ, ThinTube.cross (spinVec M) (boundaryPoint t θ)⟫_ℝ =
      ⟪ThinTube.cross (boundaryPoint t θ) (boundaryNormal t θ), spinVec M⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  rw [spin_eq_cross M, inner_sub_right, inner_sub_right, htriple] at ht
  linarith

/-- Antipodal two-point normal strain obstruction: a nonzero radial velocity difference
across any single antipodal pair `θ, θ + π` on the support boundary torus `Σ`
obstructs every `EulerRigidMotion` in `SE(3)` simultaneously (stationary, all uniform
translations, all `z`-axis rotations, and all arbitrary 3D rigid motions). -/
theorem no_rigidMotion_pressure_of_antipodal_strain (t θ : ℝ)
    (h : ⟪radialUnit t θ,
      carrier.velocity (boundaryPoint t θ) - carrier.velocity (boundaryPoint t (θ + Real.pi))⟫_ℝ ≠ 0) :
    ∀ M : EulerRigidMotion, ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ := by
  intro M hp
  have hp1 := radialBoundaryTangency_of_pressure M hp t θ
  have hp2 := radialBoundaryTangency_of_pressure M hp t (θ + Real.pi)
  set N0 := rubanTorusNormal t
  set B0 := rubanBinormal geometry.R0 geometry.b t
  set C0 := rubanCenterline geometry.R0 geometry.b t
  set aS := geometry.aStar
  set er := radialUnit t θ
  have hrad : radialUnit t (θ + Real.pi) = -er := by
    change Real.cos (θ + Real.pi) • N0 + Real.sin (θ + Real.pi) • B0 =
      -(Real.cos θ • N0 + Real.sin θ • B0)
    rw [Real.cos_add_pi, Real.sin_add_pi]
    module
  rw [hrad, inner_neg_left, neg_eq_zero] at hp2
  have hdiff_pt : boundaryPoint t θ - boundaryPoint t (θ + Real.pi) = (2 * aS) • er := by
    change (C0 + (aS * Real.cos θ) • N0 + (aS * Real.sin θ) • B0) -
      (C0 + (aS * Real.cos (θ + Real.pi)) • N0 + (aS * Real.sin (θ + Real.pi)) • B0) =
      (2 * aS) • (Real.cos θ • N0 + Real.sin θ • B0)
    rw [Real.cos_add_pi, Real.sin_add_pi]
    module
  have hspin_zero : ⟪er, M.spin er⟫_ℝ = 0 := by
    have hsk := spin_skew M er er
    have hc : ⟪er, M.spin er⟫_ℝ = ⟪M.spin er, er⟫_ℝ := real_inner_comm _ _
    linarith
  have hsub : ⟪er,
      (carrier.velocity (boundaryPoint t θ) - M.drift - M.spin (boundaryPoint t θ)) -
      (carrier.velocity (boundaryPoint t (θ + Real.pi)) - M.drift -
        M.spin (boundaryPoint t (θ + Real.pi)))⟫_ℝ = 0 := by
    rw [inner_sub_right, hp1, hp2, sub_self]
  have halg : (carrier.velocity (boundaryPoint t θ) - M.drift - M.spin (boundaryPoint t θ)) -
      (carrier.velocity (boundaryPoint t (θ + Real.pi)) - M.drift -
        M.spin (boundaryPoint t (θ + Real.pi))) =
      (carrier.velocity (boundaryPoint t θ) - carrier.velocity (boundaryPoint t (θ + Real.pi))) -
        M.spin (boundaryPoint t θ - boundaryPoint t (θ + Real.pi)) := by
    rw [map_sub]; abel
  rw [halg, hdiff_pt, map_smul, inner_sub_right, real_inner_smul_right, hspin_zero, mul_zero,
    sub_zero] at hsub
  exact h hsub

/-- Obstruction of stationary Euler equilibrium from a single boundary witness. -/
theorem no_stationary_pressure_of_boundary_witness (t θ : ℝ)
    (h : ⟪radialUnit t θ, carrier.velocity (boundaryPoint t θ)⟫_ℝ ≠ 0) :
    ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn ((EulerRigidMotion.translation 0).velocity carrier.velocity) p univ univ := by
  intro hp
  have ht := radialBoundaryTangency_of_pressure (EulerRigidMotion.translation 0) hp t θ
  simp [EulerRigidMotion.translation] at ht
  exact h ht

/-- Obstruction of every uniform translation `d ∈ ℝ³` from an infeasible boundary system. -/
theorem no_translation_pressure_of_boundary_infeasible {n : ℕ} (t θ : Fin n → ℝ)
    (h : ∀ d : E, ∃ k : Fin n,
      ⟪boundaryNormal (t k) (θ k), d⟫_ℝ ≠
        ⟪boundaryNormal (t k) (θ k), carrier.velocity (boundaryPoint (t k) (θ k))⟫_ℝ) :
    ∀ d : E, ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn ((EulerRigidMotion.translation d).velocity carrier.velocity) p univ univ := by
  intro d hp
  obtain ⟨k, hk⟩ := h d
  have ht := boundaryTangency_of_pressure (EulerRigidMotion.translation d) hp (t k) (θ k)
  simp only [EulerRigidMotion.translation, zero_apply, sub_zero, inner_sub_right] at ht
  exact hk (by linarith)

/-- Obstruction of every `z`-axis rotating/drifting rigid motion from an infeasible boundary system. -/
theorem no_zAxis_pressure_of_boundary_infeasible {n : ℕ} (t θ : Fin n → ℝ)
    (h : ∀ (d : E) (lam : ℝ), ∃ k : Fin n,
      ⟪boundaryNormal (t k) (θ k), d⟫_ℝ +
        lam * ⟪ThinTube.cross (boundaryPoint (t k) (θ k)) (boundaryNormal (t k) (θ k)), axis 2⟫_ℝ ≠
        ⟪boundaryNormal (t k) (θ k), carrier.velocity (boundaryPoint (t k) (θ k))⟫_ℝ) :
    ∀ (d : E) (lam : ℝ), ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn ((zAxisRigidMotion d lam).velocity carrier.velocity) p univ univ := by
  intro d lam hp
  obtain ⟨k, hk⟩ := h d lam
  have ht := boundaryTangency_of_pressure (zAxisRigidMotion d lam) hp (t k) (θ k)
  have htriple : ⟪boundaryNormal (t k) (θ k),
        lam • ThinTube.cross (axis 2) (boundaryPoint (t k) (θ k))⟫_ℝ =
      lam * ⟪ThinTube.cross (boundaryPoint (t k) (θ k)) (boundaryNormal (t k) (θ k)), axis 2⟫_ℝ := by
    rw [real_inner_smul_right]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  rw [zAxisRigidMotion_drift, zAxisRigidMotion_spin_apply, inner_sub_right, inner_sub_right,
    htriple] at ht
  exact hk (by linarith)

/-- Obstruction of every `EulerRigidMotion` in `SE(3)` from an infeasible boundary system. -/
theorem no_rigidMotion_pressure_of_boundary_infeasible {n : ℕ} (t θ : Fin n → ℝ)
    (h : ∀ (d Ω : E), ∃ k : Fin n,
      ⟪boundaryNormal (t k) (θ k), d⟫_ℝ +
        ⟪ThinTube.cross (boundaryPoint (t k) (θ k)) (boundaryNormal (t k) (θ k)), Ω⟫_ℝ ≠
        ⟪boundaryNormal (t k) (θ k), carrier.velocity (boundaryPoint (t k) (θ k))⟫_ℝ) :
    ∀ M : EulerRigidMotion, ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ := by
  intro M hp
  obtain ⟨k, hk⟩ := h M.drift (spinVec M)
  exact hk (boundaryTangency_linear_eq M hp (t k) (θ k))

/-! ### Support-tube integral representation of `carrier.velocity` -/

/-- Exact support-tube change-of-variables formula for every Cartesian coordinate
of `carrier.velocity y`. The positive tubular Jacobian cancels against the Piola pushforward. -/
theorem carrier_velocity_coord_eq_periodDisk_integral (y : E) (i : Fin 3) :
    carrier.velocity y i =
      (1 / (4 * Real.pi)) *
        ∫ p in rubanFiniteCorePeriodDisk geometry,
          rubanFiniteCoreG_uv 1 geometry.aStar p.2.1 p.2.2 *
            (‖y - rubanTubularLift geometry.R0 geometry.b p‖ ^ 3)⁻¹ *
            ThinTube.cross (rubanLongitudinal geometry.R0 geometry.b p.1 p.2.1 p.2.2)
              (y - rubanTubularLift geometry.R0 geometry.b p) i := by
  let f : E → E := fun x => (‖y - x‖ ^ 3)⁻¹ • ThinTube.cross (carrier.omega x) (y - x)
  have hf_int : Integrable f :=
    integrable_biotSavartIntegrand carrier.omega_contDiff.continuous carrier.omega_hasCompactSupport y
  have hcoord : carrier.velocity y i = (1 / (4 * Real.pi)) * ∫ x, f x i := by
    change ((1 / (4 * Real.pi)) • ∫ x, f x) i = _
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf_int).symm
  have hsupp : (∫ x, f x i) = ∫ x in rubanFiniteCoreSupportSet geometry, f x i := by
    rw [← integral_indicator (rubanFiniteCoreSupportSet_isClosed geometry).measurableSet]
    congr 1; funext x
    by_cases hx : x ∈ rubanFiniteCoreSupportSet geometry
    · simp [hx]
    · have hω0 : carrier.omega x = 0 :=
        rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_supportSet geometry 1 (fun _ => 0) hx
      simp [hx, f, hω0, ThinTube.cross, Helicity.fromCoordinates]
  rw [hcoord, hsupp, rubanFiniteCore_integral_support_eq geometry (fun x => f x i)]
  congr 1
  refine setIntegral_congr_fun
    (measurableSet_Ico.prod (closedDisk_isCompact geometry.haStar_pos.le).measurableSet) ?_
  intro p hp
  have hdisk : p.2 ∈ openDisk geometry.a :=
    lt_of_le_of_lt hp.2 ((sq_lt_sq₀ geometry.haStar_pos.le geometry.a_pos.le).2 geometry.haStar_lt_a)
  have hJne : rubanFiniteCoreJ geometry.R0 geometry.b p ≠ 0 :=
    rubanFiniteCoreJ_ne_zero_of_mem_disk geometry.hR0 geometry.hb_lo geometry.hb_hi geometry.hadm hdisk
  have hωp : carrier.omega (rubanTubularLift geometry.R0 geometry.b p) =
      (rubanFiniteCoreJ geometry.R0 geometry.b p)⁻¹ •
        (rubanFiniteCoreG_uv 1 geometry.aStar p.2.1 p.2.2 •
          rubanLongitudinal geometry.R0 geometry.b p.1 p.2.1 p.2.2) := by
    change rubanFiniteCoreOmegaGlobal geometry 1 (fun _ => 0)
      (rubanTubularMap geometry.R0 geometry.b p.1 p.2.1 p.2.2) = _
    rw [rubanFiniteCoreOmegaGlobal_eq_omegaParam_at_lift geometry rubanNativePhase_deriv_periodic
      p.1 p.2.1 p.2.2 hdisk, rubanFiniteCoreOmegaParam_apply]
    simp [rubanFiniteCoreW, rubanLongitudinal, rubanFiniteCoreJ, deriv_const]
  dsimp only [f]
  rw [hωp]
  have hcross : ThinTube.cross
      ((rubanFiniteCoreJ geometry.R0 geometry.b p)⁻¹ •
        (rubanFiniteCoreG_uv 1 geometry.aStar p.2.1 p.2.2 •
          rubanLongitudinal geometry.R0 geometry.b p.1 p.2.1 p.2.2))
      (y - rubanTubularLift geometry.R0 geometry.b p) =
      ((rubanFiniteCoreJ geometry.R0 geometry.b p)⁻¹ *
        rubanFiniteCoreG_uv 1 geometry.aStar p.2.1 p.2.2) •
      ThinTube.cross (rubanLongitudinal geometry.R0 geometry.b p.1 p.2.1 p.2.2)
        (y - rubanTubularLift geometry.R0 geometry.b p) := by
    change crossCLM _ _ = _
    rw [map_smul, map_smul, smul_apply, smul_apply, smul_smul]
    rfl
  rw [hcross, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp [hJne]

end

end SST.Verification.RubanPressureResidual
