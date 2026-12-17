import SST.FiniteCore.NewtonianKernel
import SST.FiniteCore.RubanFiniteCoreFieldCertificate
import SST.Vorticity.ThinTubeHelicity
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# RC8 Story 8: whole-space Biot–Savart velocity (A1–A7)

Locked definition, for a vorticity field `ω : ℝ³ → ℝ³`,

  `u(x) = (1/(4π)) ∫ ω(y) × (x - y) / ‖x - y‖³ dy`

over `EulerSpace3` with Lebesgue measure. It agrees with the filament kernel
`ThinTube.biotSavartKernel` and with the Mathlib convolution `K ⋆ ω` of the Newtonian kernel
`K(z) = z/(4π‖z‖³)` against `ω`, paired by the cross product.

Derivatives are always transferred to the compactly supported source through the convolution
(`HasCompactSupport.hasFDerivAt_convolution_right`); the singular kernel is never differentiated.
The remaining singular contributions are the two weak kernel identities of
`SST.FiniteCore.NewtonianKernel`.

* A1 `integrable_biotSavartIntegrand`, `integrable_biotSavartKernel_slice`
* A2 `biotSavartVelocity_contDiff`, `fderiv_biotSavartVelocity_apply`
* A3 `biotSavartVelocity_helicity_div_eq_zero`
* A4 `biotSavartVelocity_helicity_curl`, `biotSavartVelocity_curl_eq`,
  `biotSavartVelocity_vorticity` (requires `div ω = 0`)
* A5 `norm_biotSavartVelocity_le`, `norm_biotSavartVelocity_le_cube`,
  `integrable_norm_sq_biotSavartVelocity`, `integral_eq_zero_of_div_x_eq_zero`
* A6 flux side `RubanFiniteCoreFieldCertificate.velocity_vorticity_flux_eq_Gamma`; the boundary
  circulation is in `SST.FiniteCore.BiotSavartCirculation`
* A7 `biotSavartVelocity_smul`, `biotSavartVelocity_add`, `biotSavartVelocity_homothety`

Not claimed: compact support of `u`, Euler stationarity, helicity of the finite-core field.
-/

namespace SST.FiniteCore

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace Topology ContDiff Convolution

noncomputable section

local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### Cross product as a continuous bilinear map -/

/-- `ThinTube.cross` as a bilinear map. -/
def crossBilinear : EulerSpace3 →ₗ[ℝ] EulerSpace3 →ₗ[ℝ] EulerSpace3 :=
  LinearMap.mk₂ ℝ ThinTube.cross
    (fun a b c => by simp [ThinTube.cross, map_add, LinearMap.add_apply])
    (fun r a b => by simp [ThinTube.cross, map_smul, LinearMap.smul_apply])
    (fun a b c => by simp [ThinTube.cross, map_add])
    (fun r a b => by simp [ThinTube.cross, map_smul])

/-- `ThinTube.cross` as a continuous bilinear map. -/
def crossCLM : EulerSpace3 →L[ℝ] EulerSpace3 →L[ℝ] EulerSpace3 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (EulerSpace3 →ₗ[ℝ] EulerSpace3) ≃ₗ[ℝ] (EulerSpace3 →L[ℝ] EulerSpace3)).toLinearMap ∘ₗ
        crossBilinear)

@[simp] theorem crossCLM_apply (a b : EulerSpace3) : crossCLM a b = ThinTube.cross a b := rfl

theorem cross_apply_zero (a b : EulerSpace3) : ThinTube.cross a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [ThinTube.cross, Helicity.fromCoordinates, cross_apply]

theorem cross_apply_one (a b : EulerSpace3) : ThinTube.cross a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [ThinTube.cross, Helicity.fromCoordinates, cross_apply]

theorem cross_apply_two (a b : EulerSpace3) : ThinTube.cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [ThinTube.cross, Helicity.fromCoordinates, cross_apply]

/-! ### Locked definition and representations -/

/-- Whole-space Biot–Savart velocity `u(x) = (1/(4π)) ∫ ω(y) × (x - y) / ‖x - y‖³ dy`. -/
def biotSavartVelocity (omega : EulerSpace3 → EulerSpace3) (x : EulerSpace3) : EulerSpace3 :=
  (1 / (4 * Real.pi)) • ∫ y, (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (omega y) (x - y)

theorem cross_smul_right (v z : EulerSpace3) (c : ℝ) :
    ThinTube.cross v (c • z) = c • ThinTube.cross v z :=
  map_smul (crossCLM v) c z

theorem cross_newtonKernel (v z : EulerSpace3) :
    ThinTube.cross v (newtonKernel z) =
      (1 / (4 * Real.pi)) • ((‖z‖ ^ 3)⁻¹ • ThinTube.cross v z) := by
  rw [newtonKernel, cross_smul_right, smul_smul, mul_inv, one_div]

theorem biotSavartKernel_eq_cross_newtonKernel (x v y : EulerSpace3) :
    ThinTube.biotSavartKernel y v x = ThinTube.cross v (newtonKernel (x - y)) := by
  rw [ThinTube.biotSavartKernel, newtonKernel, cross_smul_right, one_div]

/-- Convolution form `u = K ⋆ ω` with the pairing `(k, w) ↦ w × k`. -/
theorem biotSavartVelocity_eq_convolution (omega : EulerSpace3 → EulerSpace3) :
    biotSavartVelocity omega = newtonKernel ⋆[crossCLM.flip, volume] omega := by
  funext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.flip_apply, crossCLM_apply]
  have h := integral_sub_left_eq_self
    (fun y => ThinTube.cross (omega y) (newtonKernel (x - y))) (volume : Measure EulerSpace3) x
  simp only [sub_sub_cancel] at h
  rw [h, biotSavartVelocity, ← integral_smul]
  simp_rw [cross_newtonKernel]

/-- Reuse of the T011 filament kernel: `u(x) = ∫ biotSavartKernel y (ω y) x dy`. -/
theorem biotSavartVelocity_eq_integral_biotSavartKernel (omega : EulerSpace3 → EulerSpace3)
    (x : EulerSpace3) :
    biotSavartVelocity omega x = ∫ y, ThinTube.biotSavartKernel y (omega y) x := by
  rw [biotSavartVelocity, ← integral_smul]
  simp_rw [biotSavartKernel_eq_cross_newtonKernel, cross_newtonKernel]

/-! ### A1. Absolute integrability -/

theorem integrable_cross_newtonKernel {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega)
    (hc : HasCompactSupport omega) (x : EulerSpace3) :
    Integrable (fun y => ThinTube.cross (omega y) (newtonKernel (x - y))) := by
  have h : Integrable (fun t => crossCLM.flip (newtonKernel t) (omega (x - t))) :=
    hc.convolutionExists_right crossCLM.flip locallyIntegrable_newtonKernel homega x
  refine (Integrable.comp_sub_left h x).congr (ae_of_all _ fun y => ?_)
  simp

/-- A1. The locked integrand is Bochner integrable for continuous compactly supported `ω`. -/
theorem integrable_biotSavartIntegrand {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega)
    (hc : HasCompactSupport omega) (x : EulerSpace3) :
    Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (omega y) (x - y)) := by
  refine ((integrable_cross_newtonKernel homega hc x).smul (4 * Real.pi)).congr
    (ae_of_all _ fun y => ?_)
  simp only [Pi.smul_apply, cross_newtonKernel, smul_smul]
  rw [← mul_assoc, show 4 * Real.pi * (1 / (4 * Real.pi)) = 1 by field_simp, one_mul]

theorem integrable_biotSavartKernel_slice {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega)
    (hc : HasCompactSupport omega) (x : EulerSpace3) :
    Integrable (fun y => ThinTube.biotSavartKernel y (omega y) x) := by
  simp_rw [biotSavartKernel_eq_cross_newtonKernel]
  exact integrable_cross_newtonKernel homega hc x

/-! ### A2. Regularity and the derivative formula -/

/-- A2. `u` is as smooth as `ω`. -/
theorem biotSavartVelocity_contDiff {n : ℕ∞} {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ n omega) (hc : HasCompactSupport omega) :
    ContDiff ℝ n (biotSavartVelocity omega) := by
  rw [biotSavartVelocity_eq_convolution]
  exact hc.contDiff_convolution_right crossCLM.flip locallyIntegrable_newtonKernel homega

theorem hasFDerivAt_biotSavartVelocity {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega)
    (hc : HasCompactSupport omega) (x : EulerSpace3) :
    HasFDerivAt (biotSavartVelocity omega)
      ((newtonKernel ⋆[crossCLM.flip.precompR EulerSpace3, volume] fderiv ℝ omega) x) x := by
  rw [biotSavartVelocity_eq_convolution]
  exact hc.hasFDerivAt_convolution_right crossCLM.flip locallyIntegrable_newtonKernel homega x

/-- `∂ᵥu(x) = ∫ ∂ᵥω(x - t) × K(t) dt`: the derivative falls on the smooth source. -/
theorem fderiv_biotSavartVelocity_apply {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega)
    (hc : HasCompactSupport omega) (x v : EulerSpace3) :
    fderiv ℝ (biotSavartVelocity omega) x v =
      ∫ t, ThinTube.cross (fderiv ℝ omega (x - t) v) (newtonKernel t) := by
  rw [(hasFDerivAt_biotSavartVelocity homega hc x).fderiv, convolution_def]
  have hint : Integrable (fun t => (crossCLM.flip.precompR EulerSpace3) (newtonKernel t)
      (fderiv ℝ omega (x - t))) :=
    (hc.fderiv ℝ).convolutionExists_right _ locallyIntegrable_newtonKernel
      (homega.continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply hint]
  simp [ContinuousLinearMap.precompR_apply]

/-! ### A3/A4. Coordinate coefficients and the kernel identities -/

theorem integrable_cross_fderiv_newtonKernel {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x v : EulerSpace3) :
    Integrable (fun t => ThinTube.cross (fderiv ℝ omega (x - t) v) (newtonKernel t)) := by
  have hint : Integrable (fun t => (crossCLM.flip.precompR EulerSpace3) (newtonKernel t)
      (fderiv ℝ omega (x - t))) :=
    (hc.fderiv ℝ).convolutionExists_right _ locallyIntegrable_newtonKernel
      (homega.continuous_fderiv one_ne_zero) x
  refine (hint.apply_continuousLinearMap v).congr (ae_of_all _ fun t => ?_)
  simp [ContinuousLinearMap.precompR_apply]

private theorem integral_coord {F : EulerSpace3 → EulerSpace3} (hF : Integrable F) (i : Fin 3) :
    (∫ t, F t) i = ∫ t, F t i := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).integral_comp_comm hF
  simpa using this.symm

/-- Scalar Biot–Savart coefficient `∫ Kₖ(t) ∂ⱼωᵢ(x - t) dt`. -/
def biotSavartCoeff (omega : EulerSpace3 → EulerSpace3) (x : EulerSpace3) (i j k : Fin 3) : ℝ :=
  ∫ t, ⟪e3 k, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 j) i

private theorem continuous_fderiv_reflect {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (x : EulerSpace3) (i j : Fin 3) :
    Continuous (fun t => fderiv ℝ omega (x - t) (e3 j) i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (((homega.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const)

private theorem hasCompactSupport_fderiv_reflect {omega : EulerSpace3 → EulerSpace3}
    (hc : HasCompactSupport omega) (x : EulerSpace3) (i j : Fin 3) :
    HasCompactSupport (fun t => fderiv ℝ omega (x - t) (e3 j) i) :=
  ((hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)).comp_left
    (g := fun L : EulerSpace3 →L[ℝ] EulerSpace3 => L (e3 j) i) (by simp)

theorem integrable_biotSavartCoeff {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x : EulerSpace3) (i j k : Fin 3) :
    Integrable (fun t => ⟪e3 k, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 j) i) :=
  integrable_inner_newtonKernel_mul (e3 k) (continuous_fderiv_reflect homega x i j)
    (hasCompactSupport_fderiv_reflect hc x i j)

private theorem integral_coord_mul {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x : EulerSpace3) (p j q : Fin 3) :
    Integrable (fun t => fderiv ℝ omega (x - t) (e3 j) p * newtonKernel t q) ∧
      ∫ t, fderiv ℝ omega (x - t) (e3 j) p * newtonKernel t q = biotSavartCoeff omega x p j q := by
  have heq (t : EulerSpace3) : fderiv ℝ omega (x - t) (e3 j) p * newtonKernel t q =
      ⟪e3 q, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 j) p := by
    rw [EuclideanSpace.basisFun_inner, mul_comm]
  simp_rw [heq]
  exact ⟨integrable_biotSavartCoeff homega hc x p j q, rfl⟩

theorem fderiv_biotSavartVelocity_coord_zero {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x : EulerSpace3) (j : Fin 3) :
    fderiv ℝ (biotSavartVelocity omega) x (e3 j) 0 =
      biotSavartCoeff omega x 1 j 2 - biotSavartCoeff omega x 2 j 1 := by
  rw [fderiv_biotSavartVelocity_apply homega hc,
    integral_coord (integrable_cross_fderiv_newtonKernel homega hc x _)]
  simp only [cross_apply_zero]
  rw [integral_sub (integral_coord_mul homega hc x 1 j 2).1
    (integral_coord_mul homega hc x 2 j 1).1,
    (integral_coord_mul homega hc x 1 j 2).2, (integral_coord_mul homega hc x 2 j 1).2]

theorem fderiv_biotSavartVelocity_coord_one {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x : EulerSpace3) (j : Fin 3) :
    fderiv ℝ (biotSavartVelocity omega) x (e3 j) 1 =
      biotSavartCoeff omega x 2 j 0 - biotSavartCoeff omega x 0 j 2 := by
  rw [fderiv_biotSavartVelocity_apply homega hc,
    integral_coord (integrable_cross_fderiv_newtonKernel homega hc x _)]
  simp only [cross_apply_one]
  rw [integral_sub (integral_coord_mul homega hc x 2 j 0).1
    (integral_coord_mul homega hc x 0 j 2).1,
    (integral_coord_mul homega hc x 2 j 0).2, (integral_coord_mul homega hc x 0 j 2).2]

theorem fderiv_biotSavartVelocity_coord_two {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x : EulerSpace3) (j : Fin 3) :
    fderiv ℝ (biotSavartVelocity omega) x (e3 j) 2 =
      biotSavartCoeff omega x 0 j 1 - biotSavartCoeff omega x 1 j 0 := by
  rw [fderiv_biotSavartVelocity_apply homega hc,
    integral_coord (integrable_cross_fderiv_newtonKernel homega hc x _)]
  simp only [cross_apply_two]
  rw [integral_sub (integral_coord_mul homega hc x 0 j 1).1
    (integral_coord_mul homega hc x 1 j 0).1,
    (integral_coord_mul homega hc x 0 j 1).2, (integral_coord_mul homega hc x 1 j 0).2]

/-- Reflected coordinate `ψᵢ(t) = ωᵢ(x - t)` used as the test function in the kernel identities. -/
def reflectCoord (omega : EulerSpace3 → EulerSpace3) (x : EulerSpace3) (i : Fin 3)
    (t : EulerSpace3) : ℝ :=
  omega (x - t) i

theorem reflectCoord_contDiff {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega)
    (x : EulerSpace3) (i : Fin 3) : ContDiff ℝ 1 (reflectCoord omega x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (homega.comp (contDiff_const.sub contDiff_id))

theorem reflectCoord_hasCompactSupport {omega : EulerSpace3 → EulerSpace3}
    (hc : HasCompactSupport omega) (x : EulerSpace3) (i : Fin 3) :
    HasCompactSupport (reflectCoord omega x i) :=
  (hc.comp_homeomorph (Homeomorph.subLeft x)).comp_left (g := fun z : EulerSpace3 => z i) (by simp)

theorem fderiv_reflectCoord {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega)
    (x t v : EulerSpace3) (i : Fin 3) :
    fderiv ℝ (reflectCoord omega x i) t v = -(fderiv ℝ omega (x - t) v i) := by
  have hω : HasFDerivAt omega (fderiv ℝ omega (x - t)) (x - t) :=
    ((homega.differentiable one_ne_zero) (x - t)).hasFDerivAt
  have hsub : HasFDerivAt (fun s : EulerSpace3 => x - s)
      (-(ContinuousLinearMap.id ℝ EulerSpace3)) t :=
    (hasFDerivAt_id t).const_sub x
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t (hω.comp t hsub)
  have hfun : reflectCoord omega x i =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ omega ∘ HSub.hSub x := rfl
  rw [hfun, h.fderiv]
  simp

/-- Weak `curl K = 0` applied to `ψᵢ(t) = ωᵢ(x - t)`. -/
theorem biotSavartCoeff_symm {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega)
    (hc : HasCompactSupport omega) (x : EulerSpace3) (i j k : Fin 3) :
    biotSavartCoeff omega x i j k = biotSavartCoeff omega x i k j := by
  have h := integral_inner_newtonKernel_mul_fderiv_symm (e3 j) (e3 k)
    (reflectCoord_contDiff homega x i) (reflectCoord_hasCompactSupport hc x i)
  simp only [fderiv_reflectCoord homega, mul_neg, integral_neg, neg_inj] at h
  exact h

/-- Weak `div K = δ₀` applied to `ψᵢ(t) = ωᵢ(x - t)`. -/
theorem biotSavartCoeff_trace {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega)
    (hc : HasCompactSupport omega) (x : EulerSpace3) (i : Fin 3) :
    biotSavartCoeff omega x i 0 0 + biotSavartCoeff omega x i 1 1 +
      biotSavartCoeff omega x i 2 2 = omega x i := by
  have h := integral_newtonKernel_fderiv_trace (reflectCoord_contDiff homega x i)
    (reflectCoord_hasCompactSupport hc x i)
  simp only [fderiv_reflectCoord homega, mul_neg, integral_neg] at h
  have h0 : reflectCoord omega x i 0 = omega x i := by simp [reflectCoord]
  rw [h0] at h
  unfold biotSavartCoeff
  linarith

/-- Pointwise `div ω = 0` integrated against `Kₖ`. -/
theorem biotSavartCoeff_div {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega)
    (hc : HasCompactSupport omega)
    (hdiv : ∀ y, fderiv ℝ omega y (e3 0) 0 + fderiv ℝ omega y (e3 1) 1 +
      fderiv ℝ omega y (e3 2) 2 = 0) (x : EulerSpace3) (k : Fin 3) :
    biotSavartCoeff omega x 0 0 k + biotSavartCoeff omega x 1 1 k +
      biotSavartCoeff omega x 2 2 k = 0 := by
  have hA (i : Fin 3) := integrable_biotSavartCoeff homega hc x i i k
  have h01 : Integrable (fun t => ⟪e3 k, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 0) 0 +
      ⟪e3 k, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 1) 1) := (hA 0).add (hA 1)
  have hsum := integral_add h01 (hA 2)
  rw [integral_add (hA 0) (hA 1)] at hsum
  have hzero : ∫ t, (⟪e3 k, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 0) 0 +
      ⟪e3 k, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 1) 1 +
      ⟪e3 k, newtonKernel t⟫_ℝ * fderiv ℝ omega (x - t) (e3 2) 2) = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans (integral_zero EulerSpace3 ℝ)
    dsimp only
    rw [← mul_add, ← mul_add, hdiv (x - t), mul_zero]
  unfold biotSavartCoeff
  linarith

/-- Spatial partials of a time-independent lift are the spatial Fréchet derivatives. -/
theorem spacePartial_timeIndependentLift {f : EulerSpace3 → EulerSpace3} {x : EulerSpace3}
    (t : ℝ) (hf : DifferentiableAt ℝ f x) (i j : Fin 3) :
    Helicity.spacePartial i
        (Helicity.components (rubanFiniteCoreTimeIndependentLift f) j) (t, x) =
      fderiv ℝ f x (e3 i) j := by
  let u := rubanFiniteCoreTimeIndependentLift f
  have hu : DifferentiableAt ℝ u (t, x) :=
    rubanFiniteCoreTimeIndependentLift_differentiableAt hf
  let L : EulerSpace3 →L[ℝ] Helicity.SpaceTime :=
    (0 : EulerSpace3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ EulerSpace3)
  have hLine : HasFDerivAt (fun y : EulerSpace3 => (t, y)) L x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hSlice : fderiv ℝ (fun y => u (t, y)) x = fderiv ℝ u (t, x) ∘L L :=
    (hu.hasFDerivAt.comp x hLine).fderiv
  have hComp : fderiv ℝ (Helicity.components u j) (t, x) =
      EuclideanSpace.proj j ∘L fderiv ℝ u (t, x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (t, x) hu.hasFDerivAt).fderiv
  have hslice : (fun y : EulerSpace3 => u (t, y)) = f := by
    funext y
    rfl
  calc Helicity.spacePartial i (Helicity.components u j) (t, x)
      = fderiv ℝ (fun y => u (t, y)) x (e3 i) j := by
        change fderiv ℝ (Helicity.components u j) (t, x) (Helicity.spaceDirection i) = _
        rw [hSlice, hComp]
        rfl
    _ = fderiv ℝ f x (e3 i) j := by rw [hslice]

/-- The RC7 Cartesian divergence in coordinates. -/
theorem fderiv_trace_coords_of_div_x {omega : EulerSpace3 → EulerSpace3} {y : EulerSpace3}
    (hd : DifferentiableAt ℝ omega y) (h : rubanFiniteCore_div_x omega y = 0) :
    fderiv ℝ omega y (e3 0) 0 + fderiv ℝ omega y (e3 1) 1 + fderiv ℝ omega y (e3 2) 2 = 0 := by
  have hdiv := helicity_div_eq_rubanFiniteCore_div_x (t := 0) hd
  simp only [Helicity.div, Pi.add_apply, spacePartial_timeIndependentLift 0 hd] at hdiv
  rw [hdiv, h]

theorem biotSavartVelocity_div_coords {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x : EulerSpace3) :
    fderiv ℝ (biotSavartVelocity omega) x (e3 0) 0 +
      fderiv ℝ (biotSavartVelocity omega) x (e3 1) 1 +
      fderiv ℝ (biotSavartVelocity omega) x (e3 2) 2 = 0 := by
  rw [fderiv_biotSavartVelocity_coord_zero homega hc, fderiv_biotSavartVelocity_coord_one homega hc,
    fderiv_biotSavartVelocity_coord_two homega hc]
  have s1 := biotSavartCoeff_symm homega hc x 1 0 2
  have s2 := biotSavartCoeff_symm homega hc x 2 0 1
  have s3 := biotSavartCoeff_symm homega hc x 0 1 2
  linarith

theorem biotSavartVelocity_curl_coords {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, fderiv ℝ omega y (e3 0) 0 + fderiv ℝ omega y (e3 1) 1 +
      fderiv ℝ omega y (e3 2) 2 = 0) (x : EulerSpace3) :
    fderiv ℝ (biotSavartVelocity omega) x (e3 1) 2 -
        fderiv ℝ (biotSavartVelocity omega) x (e3 2) 1 = omega x 0 ∧
      fderiv ℝ (biotSavartVelocity omega) x (e3 2) 0 -
        fderiv ℝ (biotSavartVelocity omega) x (e3 0) 2 = omega x 1 ∧
      fderiv ℝ (biotSavartVelocity omega) x (e3 0) 1 -
        fderiv ℝ (biotSavartVelocity omega) x (e3 1) 0 = omega x 2 := by
  simp only [fderiv_biotSavartVelocity_coord_zero homega hc,
    fderiv_biotSavartVelocity_coord_one homega hc, fderiv_biotSavartVelocity_coord_two homega hc]
  have d0 := biotSavartCoeff_div homega hc hdiv x 0
  have d1 := biotSavartCoeff_div homega hc hdiv x 1
  have d2 := biotSavartCoeff_div homega hc hdiv x 2
  have t0 := biotSavartCoeff_trace homega hc x 0
  have t1 := biotSavartCoeff_trace homega hc x 1
  have t2 := biotSavartCoeff_trace homega hc x 2
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem differentiableAt_biotSavartVelocity {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (x : EulerSpace3) :
    DifferentiableAt ℝ (biotSavartVelocity omega) x :=
  (hasFDerivAt_biotSavartVelocity homega hc x).differentiableAt

/-- A3. The Biot–Savart velocity is divergence-free (Helicity's Cartesian convention). -/
theorem biotSavartVelocity_helicity_div_eq_zero {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega) (t : ℝ) (x : EulerSpace3) :
    Helicity.div (Helicity.components
      (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity omega))) (t, x) = 0 := by
  simp only [Helicity.div, Pi.add_apply,
    spacePartial_timeIndependentLift t (differentiableAt_biotSavartVelocity homega hc x)]
  exact biotSavartVelocity_div_coords homega hc x

/-- A4. For divergence-free `ω ∈ C¹_c`, the Biot–Savart velocity recovers `ω` as its curl. -/
theorem biotSavartVelocity_helicity_curl {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) (t : ℝ) (x : EulerSpace3) (i : Fin 3) :
    Helicity.curl (Helicity.components
      (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity omega))) i (t, x) = omega x i := by
  have hdiv' (y : EulerSpace3) := fderiv_trace_coords_of_div_x
    ((homega.differentiable one_ne_zero) y) (hdiv y)
  obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords homega hc hdiv' x
  have hd := differentiableAt_biotSavartVelocity homega hc x
  fin_cases i <;>
    simp [Helicity.curl, spacePartial_timeIndependentLift t hd] at h0 h1 h2 ⊢ <;> linarith

theorem biotSavartVelocity_curl_eq {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) :
    Helicity.curl (Helicity.components
      (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity omega))) =
      Helicity.components (rubanFiniteCoreTimeIndependentLift omega) := by
  funext i q
  exact biotSavartVelocity_helicity_curl homega hc hdiv q.1 q.2 i

/-- A4 in the T015 interface: the vorticity of the Biot–Savart velocity is `ω`. -/
theorem biotSavartVelocity_vorticity {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) (t : ℝ) (x : EulerSpace3) :
    ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity omega)) (t, x) =
      omega x := by
  ext i
  simp only [ThinTube.vorticity, Helicity.fromCoordinates]
  simpa using biotSavartVelocity_helicity_curl homega hc hdiv t x i

/-! ### A7. Linearity and positive homothetic scaling -/

/-- A7. Homogeneity (unconditional). -/
theorem biotSavartVelocity_smul (r : ℝ) (omega : EulerSpace3 → EulerSpace3) :
    biotSavartVelocity (r • omega) = r • biotSavartVelocity omega := by
  rw [biotSavartVelocity_eq_convolution, biotSavartVelocity_eq_convolution, convolution_smul]

/-- A7. Additivity for continuous compactly supported sources. -/
theorem biotSavartVelocity_add {omega₁ omega₂ : EulerSpace3 → EulerSpace3}
    (h₁ : Continuous omega₁) (hc₁ : HasCompactSupport omega₁)
    (h₂ : Continuous omega₂) (hc₂ : HasCompactSupport omega₂) :
    biotSavartVelocity (omega₁ + omega₂) =
      biotSavartVelocity omega₁ + biotSavartVelocity omega₂ := by
  funext x
  simp only [biotSavartVelocity_eq_convolution, Pi.add_apply]
  exact (hc₁.convolutionExists_right crossCLM.flip locallyIntegrable_newtonKernel h₁ x).distrib_add
    (hc₂.convolutionExists_right crossCLM.flip locallyIntegrable_newtonKernel h₂ x)

/-- Homothety `ω_s(y) = ω(y/s)`, `s > 0`, gives `u_s(x) = s · u(x/s)`. -/
theorem biotSavartVelocity_homothety (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s)
    (x : EulerSpace3) :
    biotSavartVelocity (fun y => omega (s⁻¹ • y)) x = s • biotSavartVelocity omega (s⁻¹ • x) := by
  have h := Measure.integral_comp_smul volume
    (fun y => (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (omega (s⁻¹ • y)) (x - y)) s
  have hdim : Module.finrank ℝ EulerSpace3 = 3 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hs 3))] at h
  have hpt (z : EulerSpace3) :
      (‖x - s • z‖ ^ 3)⁻¹ • ThinTube.cross (omega (s⁻¹ • s • z)) (x - s • z) =
        (s ^ 2)⁻¹ • ((‖s⁻¹ • x - z‖ ^ 3)⁻¹ • ThinTube.cross (omega z) (s⁻¹ • x - z)) := by
    have hx : x - s • z = s • (s⁻¹ • x - z) := by rw [smul_sub, smul_inv_smul₀ hs.ne']
    rw [inv_smul_smul₀ hs.ne', hx, cross_smul_right, norm_smul, Real.norm_of_nonneg hs.le,
      smul_smul, smul_smul, mul_pow, mul_inv]
    congr 1
    generalize (‖s⁻¹ • x - z‖ ^ 3)⁻¹ = A
    field_simp
  simp_rw [hpt, integral_smul] at h
  have hf : ∫ y, (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (omega (s⁻¹ • y)) (x - y) =
      s • ∫ z, (‖s⁻¹ • x - z‖ ^ 3)⁻¹ • ThinTube.cross (omega z) (s⁻¹ • x - z) := by
    have h3 := congrArg (fun v => s ^ 3 • v) h
    simp only [smul_smul] at h3
    rw [mul_inv_cancel₀ (pow_ne_zero 3 hs.ne'), one_smul] at h3
    rw [← h3]
    congr 1
    field_simp
  rw [biotSavartVelocity, biotSavartVelocity, hf, smul_comm]

/-! ### A5. Far-field decay, finite kinetic energy and zero total vorticity -/

theorem biotSavartVelocity_continuous {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega) :
    Continuous (biotSavartVelocity omega) := by
  rw [biotSavartVelocity_eq_convolution]
  exact hc.continuous_convolution_right crossCLM.flip locallyIntegrable_newtonKernel homega

/-- Explicit `O(‖x‖⁻²)` far-field bound outside twice the support radius. -/
theorem norm_biotSavartVelocity_le {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega) {R : ℝ}
    (hsupp : ∀ y, omega y ≠ 0 → ‖y‖ ≤ R) {x : EulerSpace3} (hx : 2 * R ≤ ‖x‖) (hx0 : 0 < ‖x‖) :
    ‖biotSavartVelocity omega x‖ ≤ ‖crossCLM‖ / Real.pi * (∫ y, ‖omega y‖) / ‖x‖ ^ 2 := by
  have hint := integrable_biotSavartIntegrand homega hc x
  have hpt : ∀ y, ‖(‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (omega y) (x - y)‖ ≤
      (4 * ‖crossCLM‖ / ‖x‖ ^ 2) * ‖omega y‖ := by
    intro y
    by_cases hy : omega y = 0
    · have h0 : ThinTube.cross (omega y) (x - y) = 0 := by
        rw [hy, ← crossCLM_apply, map_zero]
        simp
      rw [h0, hy]
      simp
    have hyR := hsupp y hy
    have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have := norm_sub_norm_le x y
      linarith
    have hxy0 : 0 < ‖x - y‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (‖x - y‖ ^ 3)⁻¹ * ‖ThinTube.cross (omega y) (x - y)‖
        ≤ (‖x - y‖ ^ 3)⁻¹ * (‖crossCLM‖ * ‖omega y‖ * ‖x - y‖) := by
          gcongr
          exact crossCLM.le_opNorm₂ (omega y) (x - y)
      _ = ‖crossCLM‖ * ‖omega y‖ / ‖x - y‖ ^ 2 := by
          field_simp
      _ ≤ ‖crossCLM‖ * ‖omega y‖ / (‖x‖ / 2) ^ 2 := by
          gcongr
      _ = (4 * ‖crossCLM‖ / ‖x‖ ^ 2) * ‖omega y‖ := by
          field_simp
          ring
  have hnorm : Integrable (fun y => ‖omega y‖) :=
    homega.norm.integrable_of_hasCompactSupport hc.norm
  calc ‖biotSavartVelocity omega x‖
      = (1 / (4 * Real.pi)) *
          ‖∫ y, (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (omega y) (x - y)‖ := by
        rw [biotSavartVelocity, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / (4 * Real.pi)) *
          ∫ y, ‖(‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (omega y) (x - y)‖ := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ ≤ (1 / (4 * Real.pi)) * ∫ y, (4 * ‖crossCLM‖ / ‖x‖ ^ 2) * ‖omega y‖ :=
        mul_le_mul_of_nonneg_left (integral_mono hint.norm (hnorm.const_mul _) hpt)
          (by positivity)
    _ = ‖crossCLM‖ / Real.pi * (∫ y, ‖omega y‖) / ‖x‖ ^ 2 := by
        rw [integral_const_mul]
        field_simp

/-- A5. `u = O(‖x‖⁻²)` at infinity. -/
theorem biotSavartVelocity_decay {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega) :
    ∃ C R : ℝ, 0 < R ∧ ∀ x : EulerSpace3, R ≤ ‖x‖ →
      ‖biotSavartVelocity omega x‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ y, omega y ≠ 0 → ‖y‖ ≤ max R 1 := fun y hy => by
    have hmem := hR (subset_tsupport _ hy)
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left _ _)
  refine ⟨‖crossCLM‖ / Real.pi * ∫ y, ‖omega y‖, 2 * max R 1, by positivity, fun x hx => ?_⟩
  have h1 : (1 : ℝ) ≤ max R 1 := le_max_right _ _
  exact norm_biotSavartVelocity_le homega hc hsupp hx (by linarith)

/-- Finite kinetic energy: `‖u‖² ∈ L¹(ℝ³)`. -/
theorem integrable_norm_sq_biotSavartVelocity {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega) :
    Integrable (fun x => ‖biotSavartVelocity omega x‖ ^ 2) := by
  have hcont := biotSavartVelocity_continuous homega hc
  obtain ⟨C, R, hR, hdecay⟩ := biotSavartVelocity_decay homega hc
  set R₁ := max R 1 with hR₁
  have hR₁1 : (1 : ℝ) ≤ R₁ := le_max_right _ _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EulerSpace3) R₁).exists_bound_of_continuousOn
    hcont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by linarith)))
  set B := M ^ 2 * (1 + R₁) ^ 4 + 16 * C ^ 2
  have hpow (x : EulerSpace3) : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  have hbase : Integrable (fun x : EulerSpace3 => B * ((1 + ‖x‖) ^ 4)⁻¹) := by
    have h := integrable_one_add_norm (E := EulerSpace3) (μ := volume) (r := 4) (by simp; norm_num)
    simp_rw [hpow] at h
    exact h.const_mul B
  refine hbase.mono' (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < (1 + ‖x‖) ^ 4 := by positivity
  by_cases hx : ‖x‖ ≤ R₁
  · have hux := hM x (mem_closedBall_zero_iff.mpr hx)
    have h1 : ‖biotSavartVelocity omega x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hux 2
    have h2 : M ^ 2 ≤ M ^ 2 * (1 + R₁) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹ := by
      rw [mul_assoc]
      refine le_mul_of_one_le_right (sq_nonneg _) ?_
      rw [← div_eq_mul_inv, one_le_div hpos]
      gcongr
    have h3 : M ^ 2 * (1 + R₁) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹ ≤ B * ((1 + ‖x‖) ^ 4)⁻¹ := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    linarith
  · replace hx := not_le.mp hx
    have hxR : R ≤ ‖x‖ := (le_max_left R 1).trans hx.le
    have hx1 : 1 ≤ ‖x‖ := hR₁1.trans hx.le
    have hux := hdecay x hxR
    have hx0 : 0 < ‖x‖ := by linarith
    have h1 : ‖biotSavartVelocity omega x‖ ^ 2 ≤ (C / ‖x‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hux 2
    have h2 : (C / ‖x‖ ^ 2) ^ 2 ≤ 16 * C ^ 2 * ((1 + ‖x‖) ^ 4)⁻¹ := by
      have hle : (1 + ‖x‖) ^ 4 ≤ 16 * ‖x‖ ^ 4 := by
        have : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
        calc (1 + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 := by gcongr
          _ = 16 * ‖x‖ ^ 4 := by ring
      rw [div_pow, ← pow_mul, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hpos]
      calc C ^ 2 * (1 + ‖x‖) ^ 4 ≤ C ^ 2 * (16 * ‖x‖ ^ 4) := by gcongr
        _ = 16 * C ^ 2 * ‖x‖ ^ (2 * 2) := by ring
    have h3 : 16 * C ^ 2 * ((1 + ‖x‖) ^ 4)⁻¹ ≤ B * ((1 + ‖x‖) ^ 4)⁻¹ := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    linarith

/-- Zero total vorticity for divergence-free `ω ∈ C¹_c`: `∫ ωᵢ = -∫ xᵢ div ω = 0`. -/
theorem integral_eq_zero_of_div_x_eq_zero {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) :
    ∫ y, omega y = 0 := by
  have hdiv' (y : EulerSpace3) := fderiv_trace_coords_of_div_x
    ((homega.differentiable one_ne_zero) y) (hdiv y)
  have hcomp (j : Fin 3) : ContDiff ℝ 1 (fun y => omega y j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp homega
  have hcompc (j : Fin 3) : HasCompactSupport (fun y => omega y j) :=
    hc.comp_left (g := fun z : EulerSpace3 => z j) (by simp)
  have hfd (j : Fin 3) (y v : EulerSpace3) :
      fderiv ℝ (fun y => omega y j) y v = fderiv ℝ omega y v j := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y
      ((homega.differentiable one_ne_zero) y).hasFDerivAt
    rw [show (fun y => omega y j) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ omega from rfl, h.fderiv]
    simp
  have hcoordD (i : Fin 3) (y v : EulerSpace3) :
      fderiv ℝ (fun y : EulerSpace3 => y i) y v = v i := by
    rw [show (fun y : EulerSpace3 => y i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) from rfl,
      ContinuousLinearMap.fderiv]
    simp
  have hdcont (j : Fin 3) : Continuous (fun y => fderiv ℝ omega y (e3 j) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((homega.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hdcpt (j : Fin 3) : HasCompactSupport (fun y => fderiv ℝ omega y (e3 j) j) :=
    (hc.fderiv ℝ).comp_left (g := fun L : EulerSpace3 →L[ℝ] EulerSpace3 => L (e3 j) j) (by simp)
  have hxi (i : Fin 3) : Continuous (fun y : EulerSpace3 => y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have key (i j : Fin 3) :
      ∫ y, y i * fderiv ℝ omega y (e3 j) j = -∫ y, (e3 j) i * omega y j := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y : EulerSpace3 => y i) (g := fun y => omega y j) (v := e3 j)
      (by simp only [hcoordD]
          exact (continuous_const.mul (hcomp j).continuous).integrable_of_hasCompactSupport
            (hcompc j).mul_left)
      (by simp only [hfd]
          exact ((hxi i).mul (hdcont j)).integrable_of_hasCompactSupport (hdcpt j).mul_left)
      (((hxi i).mul (hcomp j).continuous).integrable_of_hasCompactSupport (hcompc j).mul_left)
      (fun y _ => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt)
      (fun y _ => ((hcomp j).differentiable one_ne_zero) y)
    simpa only [hfd, hcoordD] using h
  have hint (i j : Fin 3) : Integrable (fun y => y i * fderiv ℝ omega y (e3 j) j) :=
    ((hxi i).mul (hdcont j)).integrable_of_hasCompactSupport (hdcpt j).mul_left
  have hzero (i : Fin 3) :
      (∫ y, y i * fderiv ℝ omega y (e3 0) 0) + (∫ y, y i * fderiv ℝ omega y (e3 1) 1) +
        (∫ y, y i * fderiv ℝ omega y (e3 2) 2) = 0 := by
    have h01 : Integrable (fun y => y i * fderiv ℝ omega y (e3 0) 0 +
        y i * fderiv ℝ omega y (e3 1) 1) := (hint i 0).add (hint i 1)
    rw [← integral_add (hint i 0) (hint i 1), ← integral_add h01 (hint i 2)]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero EulerSpace3 ℝ)
    dsimp only
    rw [← mul_add, ← mul_add, hdiv' y, mul_zero]
  have hcoord (i : Fin 3) : ∫ y, omega y i = 0 := by
    have h := hzero i
    rw [key i 0, key i 1, key i 2] at h
    fin_cases i <;> simp at h ⊢ <;> linarith
  ext i
  rw [integral_coord (homega.continuous.integrable_of_hasCompactSupport hc)]
  simpa using hcoord i

private theorem norm_inv_cube_smul_sub_le {a b : EulerSpace3} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(‖a‖ ^ 3)⁻¹ • a - (‖b‖ ^ 3)⁻¹ • b‖ ≤
      ‖a - b‖ * ((‖a‖ ^ 3)⁻¹ + ‖b‖ * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) / (‖a‖ ^ 3 * ‖b‖ ^ 3)) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsplit : (‖a‖ ^ 3)⁻¹ • a - (‖b‖ ^ 3)⁻¹ • b =
      (‖a‖ ^ 3)⁻¹ • (a - b) + ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b := by
    rw [smul_sub, sub_smul]
    abel
  have hdiff : |(‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹| ≤
      ‖a - b‖ * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) / (‖a‖ ^ 3 * ‖b‖ ^ 3) := by
    have hfac : (‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹ =
        (‖b‖ - ‖a‖) * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) / (‖a‖ ^ 3 * ‖b‖ ^ 3) := by
      field_simp
      ring
    rw [hfac, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < ‖a‖ ^ 3 * ‖b‖ ^ 3)]
    gcongr
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le a b
  rw [hsplit]
  calc ‖(‖a‖ ^ 3)⁻¹ • (a - b) + ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b‖
      ≤ ‖(‖a‖ ^ 3)⁻¹ • (a - b)‖ + ‖((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b‖ := norm_add_le _ _
    _ = (‖a‖ ^ 3)⁻¹ * ‖a - b‖ + |(‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹| * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    _ ≤ (‖a‖ ^ 3)⁻¹ * ‖a - b‖ +
          ‖a - b‖ * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) / (‖a‖ ^ 3 * ‖b‖ ^ 3) * ‖b‖ := by
        gcongr
    _ = _ := by ring

/-- Far-field Lipschitz bound `‖K(x-y) - K(x)‖ ≤ 46‖y‖/(4π‖x‖³)` for `‖y‖ ≤ R ≤ ‖x‖/2`. -/
theorem norm_newtonKernel_sub_le {x y : EulerSpace3} {R : ℝ} (hy : ‖y‖ ≤ R)
    (hx : 2 * R ≤ ‖x‖) (hx0 : 0 < ‖x‖) :
    ‖newtonKernel (x - y) - newtonKernel x‖ ≤ (4 * Real.pi)⁻¹ * (46 * ‖y‖ / ‖x‖ ^ 3) := by
  have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  have hxy' : ‖x - y‖ ≤ 3 * ‖x‖ / 2 := by
    have := norm_sub_le x y
    linarith
  have ha : x - y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hb : x ≠ 0 := norm_pos_iff.mp hx0
  have hK : newtonKernel (x - y) - newtonKernel x =
      (4 * Real.pi)⁻¹ • ((‖x - y‖ ^ 3)⁻¹ • (x - y) - (‖x‖ ^ 3)⁻¹ • x) := by
    simp only [newtonKernel, smul_sub, smul_smul, mul_inv]
  rw [hK, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  have h1 : (‖x - y‖ ^ 3)⁻¹ ≤ 8 / ‖x‖ ^ 3 := by
    have hc : (‖x‖ / 2) ^ 3 ≤ ‖x - y‖ ^ 3 := by gcongr
    calc (‖x - y‖ ^ 3)⁻¹ ≤ ((‖x‖ / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) hc
      _ = 8 / ‖x‖ ^ 3 := by field_simp; ring
  have h2 : ‖x‖ * (‖x - y‖ ^ 2 + ‖x - y‖ * ‖x‖ + ‖x‖ ^ 2) / (‖x - y‖ ^ 3 * ‖x‖ ^ 3) ≤
      38 / ‖x‖ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : ‖x - y‖ ^ 2 + ‖x - y‖ * ‖x‖ + ‖x‖ ^ 2 ≤ 19 / 4 * ‖x‖ ^ 2 := by
      nlinarith [norm_nonneg (x - y)]
    have hd : ‖x‖ ^ 3 / 8 ≤ ‖x - y‖ ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hxy 3
      linarith [show (‖x‖ / 2) ^ 3 = ‖x‖ ^ 3 / 8 by ring]
    calc ‖x‖ * (‖x - y‖ ^ 2 + ‖x - y‖ * ‖x‖ + ‖x‖ ^ 2) * ‖x‖ ^ 3
        ≤ ‖x‖ * (19 / 4 * ‖x‖ ^ 2) * ‖x‖ ^ 3 := by gcongr
      _ = 38 * (‖x‖ ^ 3 / 8 * ‖x‖ ^ 3) := by ring
      _ ≤ 38 * (‖x - y‖ ^ 3 * ‖x‖ ^ 3) := by gcongr
  calc ‖(‖x - y‖ ^ 3)⁻¹ • (x - y) - (‖x‖ ^ 3)⁻¹ • x‖
      ≤ ‖x - y - x‖ * ((‖x - y‖ ^ 3)⁻¹ +
          ‖x‖ * (‖x - y‖ ^ 2 + ‖x - y‖ * ‖x‖ + ‖x‖ ^ 2) / (‖x - y‖ ^ 3 * ‖x‖ ^ 3)) :=
        norm_inv_cube_smul_sub_le ha hb
    _ ≤ ‖y‖ * (8 / ‖x‖ ^ 3 + 38 / ‖x‖ ^ 3) := by
        rw [show x - y - x = -y by abel, norm_neg]
        gcongr
    _ = 46 * ‖y‖ / ‖x‖ ^ 3 := by ring

/-- Sharpened `O(‖x‖⁻³)` decay for divergence-free `ω ∈ C¹_c`, using `∫ ω = 0`. -/
theorem norm_biotSavartVelocity_le_cube {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) {R : ℝ}
    (hsupp : ∀ y, omega y ≠ 0 → ‖y‖ ≤ R) {x : EulerSpace3} (hx : 2 * R ≤ ‖x‖) (hx0 : 0 < ‖x‖) :
    ‖biotSavartVelocity omega x‖ ≤
      (4 * Real.pi)⁻¹ * (46 * R * ‖crossCLM‖ * ∫ y, ‖omega y‖) / ‖x‖ ^ 3 := by
  have hcont := homega.continuous
  have hωint : Integrable omega := hcont.integrable_of_hasCompactSupport hc
  have hint1 := integrable_cross_newtonKernel hcont hc x
  have hint2 : Integrable (fun y => ThinTube.cross (omega y) (newtonKernel x)) :=
    (crossCLM.flip (newtonKernel x)).integrable_comp hωint
  have hmean : ∫ y, ThinTube.cross (omega y) (newtonKernel x) = 0 := by
    have h := (crossCLM.flip (newtonKernel x)).integral_comp_comm hωint
    simp only [ContinuousLinearMap.flip_apply, crossCLM_apply] at h
    rw [h, integral_eq_zero_of_div_x_eq_zero homega hc hdiv, ← crossCLM_apply, map_zero]
    simp
  have hrep : biotSavartVelocity omega x =
      ∫ y, ThinTube.cross (omega y) (newtonKernel (x - y) - newtonKernel x) := by
    rw [biotSavartVelocity_eq_integral_biotSavartKernel]
    simp_rw [biotSavartKernel_eq_cross_newtonKernel]
    have hsub : ∀ y, ThinTube.cross (omega y) (newtonKernel (x - y) - newtonKernel x) =
        ThinTube.cross (omega y) (newtonKernel (x - y)) -
          ThinTube.cross (omega y) (newtonKernel x) := fun y => by
      rw [← crossCLM_apply, map_sub]
      rfl
    simp_rw [hsub]
    rw [integral_sub hint1 hint2, hmean, sub_zero]
  have hnorm : Integrable (fun y => ‖omega y‖) :=
    hcont.norm.integrable_of_hasCompactSupport hc.norm
  have hpt : ∀ y, ‖ThinTube.cross (omega y) (newtonKernel (x - y) - newtonKernel x)‖ ≤
      ((4 * Real.pi)⁻¹ * (46 * R * ‖crossCLM‖) / ‖x‖ ^ 3) * ‖omega y‖ := by
    intro y
    by_cases hy : omega y = 0
    · have h0 : ThinTube.cross (omega y) (newtonKernel (x - y) - newtonKernel x) = 0 := by
        rw [hy, ← crossCLM_apply, map_zero]
        simp
      rw [h0, hy]
      simp
    have hyR := hsupp y hy
    calc ‖ThinTube.cross (omega y) (newtonKernel (x - y) - newtonKernel x)‖
        ≤ ‖crossCLM‖ * ‖omega y‖ * ‖newtonKernel (x - y) - newtonKernel x‖ :=
          crossCLM.le_opNorm₂ _ _
      _ ≤ ‖crossCLM‖ * ‖omega y‖ * ((4 * Real.pi)⁻¹ * (46 * R / ‖x‖ ^ 3)) := by
          gcongr
          calc ‖newtonKernel (x - y) - newtonKernel x‖
              ≤ (4 * Real.pi)⁻¹ * (46 * ‖y‖ / ‖x‖ ^ 3) := norm_newtonKernel_sub_le hyR hx hx0
            _ ≤ (4 * Real.pi)⁻¹ * (46 * R / ‖x‖ ^ 3) := by gcongr
      _ = ((4 * Real.pi)⁻¹ * (46 * R * ‖crossCLM‖) / ‖x‖ ^ 3) * ‖omega y‖ := by ring
  rw [hrep]
  calc ‖∫ y, ThinTube.cross (omega y) (newtonKernel (x - y) - newtonKernel x)‖
      ≤ ∫ y, ‖ThinTube.cross (omega y) (newtonKernel (x - y) - newtonKernel x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((4 * Real.pi)⁻¹ * (46 * R * ‖crossCLM‖) / ‖x‖ ^ 3) * ‖omega y‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hnorm.const_mul _)
          (ae_of_all _ hpt)
    _ = (4 * Real.pi)⁻¹ * (46 * R * ‖crossCLM‖ * ∫ y, ‖omega y‖) / ‖x‖ ^ 3 := by
        rw [integral_const_mul]
        ring

/-- A5. `u = O(‖x‖⁻³)` at infinity for divergence-free `ω`. -/
theorem biotSavartVelocity_decay_cube {omega : EulerSpace3 → EulerSpace3}
    (homega : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) :
    ∃ C R : ℝ, 0 < R ∧ ∀ x : EulerSpace3, R ≤ ‖x‖ →
      ‖biotSavartVelocity omega x‖ ≤ C / ‖x‖ ^ 3 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ y, omega y ≠ 0 → ‖y‖ ≤ max R 1 := fun y hy => by
    have hmem := hR (subset_tsupport _ hy)
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left _ _)
  refine ⟨(4 * Real.pi)⁻¹ * (46 * max R 1 * ‖crossCLM‖ * ∫ y, ‖omega y‖), 2 * max R 1,
    by positivity, fun x hx => ?_⟩
  have h1 : (1 : ℝ) ≤ max R 1 := le_max_right _ _
  exact norm_biotSavartVelocity_le_cube homega hc hdiv hsupp hx (by linarith)

/-! ### Application to the RC7 finite-core field certificate -/

namespace RubanFiniteCoreFieldCertificate

variable (c : RubanFiniteCoreFieldCertificate)

/-- Whole-space Biot–Savart velocity of the certified RC7 finite-core vorticity. -/
noncomputable def velocity : EulerSpace3 → EulerSpace3 := biotSavartVelocity c.omega

theorem omega_contDiff_one : ContDiff ℝ 1 c.omega :=
  c.omega_contDiff.of_le (by simp)

theorem velocity_integrand_integrable (x : EulerSpace3) :
    Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (c.omega y) (x - y)) :=
  integrable_biotSavartIntegrand c.omega_contDiff.continuous c.omega_hasCompactSupport x

theorem velocity_eq_integral_biotSavartKernel (x : EulerSpace3) :
    c.velocity x = ∫ y, ThinTube.biotSavartKernel y (c.omega y) x :=
  biotSavartVelocity_eq_integral_biotSavartKernel c.omega x

theorem velocity_contDiff : ContDiff ℝ ∞ c.velocity :=
  biotSavartVelocity_contDiff c.omega_contDiff c.omega_hasCompactSupport

theorem velocity_helicity_div_eq_zero (t : ℝ) (x : EulerSpace3) :
    Helicity.div (Helicity.components (rubanFiniteCoreTimeIndependentLift c.velocity)) (t, x) =
      0 :=
  biotSavartVelocity_helicity_div_eq_zero c.omega_contDiff_one c.omega_hasCompactSupport t x

theorem velocity_curl_eq_omega :
    Helicity.curl (Helicity.components (rubanFiniteCoreTimeIndependentLift c.velocity)) =
      Helicity.components (rubanFiniteCoreTimeIndependentLift c.omega) :=
  biotSavartVelocity_curl_eq c.omega_contDiff_one c.omega_hasCompactSupport c.omega_div_x_eq_zero

/-- A nonzero component of `curl(u × ω)` rules out a smooth stationary Euler
pressure for the actual Ruban finite-core velocity at that point. -/
theorem velocity_stationaryEuler_obstruction {p : Helicity.ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} (hTimes : IsOpen times)
    (hp : ContDiffOn ℝ 2 p (times ×ˢ domain)) {q : Helicity.SpaceTime}
    (hq : q ∈ times ×ˢ domain) (i : Fin 3)
    (hNonzero : Helicity.curl (Helicity.cross
      (Helicity.components (rubanFiniteCoreTimeIndependentLift c.velocity))
      (Helicity.components (rubanFiniteCoreTimeIndependentLift c.omega))) i q ≠ 0) :
    ¬ IncompressibleEulerOn (rubanFiniteCoreTimeIndependentLift c.velocity) p times domain := by
  intro hEuler
  apply hNonzero
  rw [← c.velocity_curl_eq_omega]
  exact Helicity.stationary_curl_cross_vorticity_eq_zero
    (c.velocity_contDiff.of_le (by simp)) hTimes hEuler hp hq i

theorem velocity_vorticity_eq_omega (t : ℝ) (x : EulerSpace3) :
    ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift c.velocity) (t, x) = c.omega x :=
  biotSavartVelocity_vorticity c.omega_contDiff_one c.omega_hasCompactSupport
    c.omega_div_x_eq_zero t x

theorem velocity_continuous : Continuous c.velocity :=
  biotSavartVelocity_continuous c.omega_contDiff.continuous c.omega_hasCompactSupport

theorem velocity_decay :
    ∃ C R : ℝ, 0 < R ∧ ∀ x : EulerSpace3, R ≤ ‖x‖ → ‖c.velocity x‖ ≤ C / ‖x‖ ^ 2 :=
  biotSavartVelocity_decay c.omega_contDiff.continuous c.omega_hasCompactSupport

theorem velocity_decay_cube :
    ∃ C R : ℝ, 0 < R ∧ ∀ x : EulerSpace3, R ≤ ‖x‖ → ‖c.velocity x‖ ≤ C / ‖x‖ ^ 3 :=
  biotSavartVelocity_decay_cube c.omega_contDiff_one c.omega_hasCompactSupport
    c.omega_div_x_eq_zero

theorem velocity_energy_integrable : Integrable (fun x => ‖c.velocity x‖ ^ 2) :=
  integrable_norm_sq_biotSavartVelocity c.omega_contDiff.continuous c.omega_hasCompactSupport

theorem omega_integral_eq_zero : ∫ y, c.omega y = 0 :=
  integral_eq_zero_of_div_x_eq_zero c.omega_contDiff_one c.omega_hasCompactSupport
    c.omega_div_x_eq_zero

/-- A6 (flux side). The flux of `curl u` through the V5 normal disk equals `Γ`. -/
theorem velocity_vorticity_flux_eq_Gamma (s t : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..c.g.aStar,
      ⟪ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift c.velocity)
          (s, rubanTubularMap c.g.R0 c.g.b t (r * Real.cos θ) (r * Real.sin θ)),
        rubanUnitTangent c.g.R0 c.g.b t⟫_ℝ * r) = c.Γ := by
  simp_rw [velocity_vorticity_eq_omega]
  exact c.circulation_eq_Gamma t

theorem velocity_homothety {s : ℝ} (hs : 0 < s) (x : EulerSpace3) :
    biotSavartVelocity (fun y => c.omega (s⁻¹ • y)) x = s • c.velocity (s⁻¹ • x) :=
  biotSavartVelocity_homothety c.omega hs x

theorem velocity_smul (r : ℝ) : biotSavartVelocity (r • c.omega) = r • c.velocity :=
  biotSavartVelocity_smul r c.omega

end RubanFiniteCoreFieldCertificate

end

end SST.FiniteCore
