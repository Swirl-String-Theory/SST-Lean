import SST.FiniteCore.RelativeEquilibrium
import SST.FiniteCore.BiotSavartKineticEnergy
import SST.FiniteCore.BiotSavartMoments

/-!
# RC10 P4B: Variational Euler Equilibrium Bridge (Arnold–Kelvin–Benjamin)

Establishes the exact bridge between constrained stationarity of the energy–impulse
functional under admissible compactly supported solenoidal (isovortical) variations
and the T064 relative Euler equilibrium criterion:

1. **Admissible solenoidal variation class** (`SolenoidalVariation`): compactly
   supported smooth divergence-free vector fields `η`, together with the infinitesimal
   isovortical Lie-transport vorticity variation `δω = Dη(ω) - Dω(η)`.
2. **Constrained energy–impulse functional** (`hydrodynamicImpulse`,
   `hydrodynamicAngularImpulse`, `constrainedEnergyImpulse`) built directly on
   `SST.FiniteCore.kineticEnergy` and `SST.FiniteCore.BiotSavartMoments`.
3. **Exact rotating-frame Lamb-vector identity** (`bodyAcceleration_eq_bernoulli_add_lamb`):
   for any smooth `v` with `curl v = ω` and any `M : EulerRigidMotion`,
   `⟪M.bodyAcceleration v y, w⟫ = D(½‖v‖² - ⟨v, d + By⟩)(y)[w] + ⟪ω(y) × (v(y) - d - By), w⟫`.
4. **Equivalence between T064 relative Euler pressure and Bernoulli-Lamb exactness**
   (`relativePressure_iff_lamb_is_gradient`): T064 relative equilibrium holds iff
   `ω × (v - d - By)` is a global smooth gradient `∇Φ`, which is equivalent to full
   Helmholtz/pressure residual vanishing (confirming that vanishing antipodal normal
   strain is necessary but strictly insufficient).

Existence of a global smooth critical point in the isovortical orbit remains an open
research obligation; relative periodic (breathing) solutions are tracked as a separate
research route without claiming their existence from T065 finite-time stability.
Candidate registry proposal only (no `SST_T…` ID allocated here).
-/

namespace SST.Verification.VariationalEulerBridge

open FiniteCore MeasureTheory Set
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

private def axis (i : Fin 3) : E := EuclideanSpace.single i 1

private theorem axis_coord (i j : Fin 3) : axis i j = if i = j then 1 else 0 := by
  simp [axis, eq_comm]

private theorem fromCoordinates_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    Helicity.fromCoordinates u i = u i := rfl

private theorem inner_axis_right (v : E) (i : Fin 3) : ⟪v, axis i⟫_ℝ = v i := by
  simp [axis, EuclideanSpace.inner_single_right]

/-- Exact curl coordinates of a smooth vector field `v : E → E`. -/
def spatialCurl (v : E → E) (y : E) : E :=
  Helicity.fromCoordinates
    ![fderiv ℝ v y (axis 1) 2 - fderiv ℝ v y (axis 2) 1,
      fderiv ℝ v y (axis 2) 0 - fderiv ℝ v y (axis 0) 2,
      fderiv ℝ v y (axis 0) 1 - fderiv ℝ v y (axis 1) 0]

/-! ### 1. Admissible isovortical solenoidal variations -/

/-- Smooth, compactly supported, divergence-free spatial variation field `η`. -/
structure SolenoidalVariation where
  eta : E → E
  smooth : ContDiff ℝ ∞ eta
  compactSupport : HasCompactSupport eta
  div_free : ∀ y, rubanFiniteCore_div_x eta y = 0

/-- Infinitesimal isovortical Lie-transport vorticity variation `δω = Dη(ω) - Dω(η)`. -/
def isovorticalVariation (omega eta : E → E) (y : E) : E :=
  fderiv ℝ eta y (omega y) - fderiv ℝ omega y (eta y)

/-- Infinitesimal isovortical variation preserves compact support. -/
theorem isovorticalVariation_hasCompactSupport {omega : E → E}
    (hω : HasCompactSupport omega) (η : SolenoidalVariation) :
    HasCompactSupport (isovorticalVariation omega η.eta) := by
  refine HasCompactSupport.of_support_subset_isCompact (hω.union η.compactSupport) ?_
  intro y hy
  by_contra hnot
  have hnot_ω : y ∉ tsupport omega := fun h => hnot (Or.inl h)
  have hnot_η : y ∉ tsupport η.eta := fun h => hnot (Or.inr h)
  have hω0 : omega y = 0 := image_eq_zero_of_notMem_tsupport hnot_ω
  have hη0 : η.eta y = 0 := image_eq_zero_of_notMem_tsupport hnot_η
  apply hy
  simp [isovorticalVariation, hω0, hη0]

/-! ### 2. Constrained energy–impulse functional -/

/-- Hydrodynamic linear impulse `P_hd(ω) = ½ ∫ x × ω(x) dx`. -/
def hydrodynamicImpulse (omega : E → E) : E :=
  (1 / 2 : ℝ) • ∫ x, ThinTube.cross x (omega x)

/-- Hydrodynamic angular impulse `J_hd(ω) = (-1/2) ∫ ‖x‖² ω(x) dx`
(equivalent to `(1/3) ∫ x × (x × ω)` for compactly supported solenoidal `ω` at unit density). -/
def hydrodynamicAngularImpulse (omega : E → E) : E :=
  (-(1 / 2 : ℝ)) • ∫ x, ‖x‖ ^ 2 • omega x

/-- Constrained energy–impulse functional `F(ω; d, Ω) = E(ω) - ⟨d, P_hd(ω)⟩ - ⟨Ω, J_hd(ω)⟩`. -/
def constrainedEnergyImpulse (omega : E → E) (d Ω : E) : ℝ :=
  kineticEnergy omega - ⟪d, hydrodynamicImpulse omega⟫_ℝ -
    ⟪Ω, hydrodynamicAngularImpulse omega⟫_ℝ

/-- Both hydrodynamic impulse integrands are integrable for any continuous compactly
supported vorticity (reusing `SST.FiniteCore.BiotSavartMoments`). -/
theorem constrainedEnergyImpulse_integrable {omega : E → E}
    (homega : Continuous omega) (hc : HasCompactSupport omega) :
    Integrable (fun x => ‖biotSavartVelocity omega x‖ ^ 2) ∧
    Integrable (fun x => ThinTube.cross x (omega x)) ∧
    Integrable (fun x => ‖x‖ ^ 2 • omega x) :=
  ⟨integrable_kineticEnergy_density homega hc,
   integrable_hydrodynamicImpulseDensity homega hc,
   integrable_hydrodynamicAngularImpulseDensity homega hc⟩

/-! ### 3. Exact rotating-frame Lamb-vector identity -/

private theorem spin_skew (M : EulerRigidMotion) (x y : E) :
    ⟪M.spin x, y⟫_ℝ + ⟪x, M.spin y⟫_ℝ = 0 := by
  let f : ℝ → E := fun t => M.rotation t x
  let g : ℝ → E := fun t => M.rotation t y
  have hf : HasDerivAt f (M.rotation 0 (M.spin x)) 0 := by
    simpa [f, ContinuousLinearMap.comp_apply] using
      (M.rotation_deriv 0).clm_apply (hasDerivAt_const (0 : ℝ) x)
  have hg : HasDerivAt g (M.rotation 0 (M.spin y)) 0 := by
    simpa [g, ContinuousLinearMap.comp_apply] using
      (M.rotation_deriv 0).clm_apply (hasDerivAt_const (0 : ℝ) y)
  have hfg := hf.inner ℝ hg
  have hconst : (fun t => ⟪f t, g t⟫_ℝ) = fun _ => ⟪x, y⟫_ℝ := funext fun t =>
    (M.rotation t).inner_map_map x y
  have h0 : HasDerivAt (fun t => ⟪f t, g t⟫_ℝ) 0 0 := by
    rw [hconst]; exact hasDerivAt_const (0 : ℝ) ⟪x, y⟫_ℝ
  have heq := hfg.unique h0
  simp only [f, g, LinearIsometryEquiv.inner_map_map] at heq
  linarith

/-- Rotating-frame kinetic potential `K_M(v)(y) = ½‖v(y)‖² - ⟨v(y), M.drift + M.spin y⟩`. -/
def kineticPotential (M : EulerRigidMotion) (v : E → E) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ‖v y‖ ^ 2 - ⟪v y, M.drift + M.spin y⟫_ℝ

theorem kineticPotential_contDiff (M : EulerRigidMotion) {v : E → E} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (kineticPotential M v) := by
  unfold kineticPotential
  have h1 : ContDiff ℝ ∞ (fun y => (1 / 2 : ℝ) * ⟪v y, v y⟫_ℝ) :=
    contDiff_const.mul (hv.inner ℝ hv)
  have h2 : ContDiff ℝ ∞ (fun y => ⟪v y, M.drift + M.spin y⟫_ℝ) :=
    hv.inner ℝ (contDiff_const.add M.spin.contDiff)
  convert h1.sub h2 using 1
  funext y
  rw [real_inner_self_eq_norm_sq]

/-- Relative Lamb vector `ω(y) × (v(y) - M.drift - M.spin y)`. -/
def relativeLambVector (M : EulerRigidMotion) (v omega : E → E) (y : E) : E :=
  ThinTube.cross (omega y) (v y - M.drift - M.spin y)

private theorem fderiv_kineticPotential (M : EulerRigidMotion) {v : E → E}
    (hv : ContDiff ℝ ∞ v) (y w : E) :
    fderiv ℝ (kineticPotential M v) y w =
      ⟪fderiv ℝ v y w, v y - M.drift - M.spin y⟫_ℝ - ⟪v y, M.spin w⟫_ℝ := by
  have hv_at : HasFDerivAt v (fderiv ℝ v y) y := (hv.differentiable (by simp) y).hasFDerivAt
  have hnorm_at : HasFDerivAt (fun x => (1 / 2 : ℝ) * ⟪v x, v x⟫_ℝ)
      ((innerSL ℝ (v y)).comp (fderiv ℝ v y)) y := by
    have hi := (hv_at.inner ℝ hv_at).const_mul (1 / 2 : ℝ)
    refine hi.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm (v y) (fderiv ℝ v y u)]
    ring
  have hlin_at : HasFDerivAt (fun x => M.drift + M.spin x) M.spin y :=
    M.spin.hasFDerivAt.const_add M.drift
  have hpair_at : HasFDerivAt (fun x => ⟪v x, M.drift + M.spin x⟫_ℝ)
      ((innerSL ℝ (M.drift + M.spin y)).comp (fderiv ℝ v y) +
        (innerSL ℝ (v y)).comp M.spin) y := by
    have hi := hv_at.inner ℝ hlin_at
    refine hi.congr_fderiv ?_
    ext u
    simp only [add_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, innerSL_apply_apply]
    rw [real_inner_comm (M.drift + M.spin y) (fderiv ℝ v y u), add_comm]
  have hK : HasFDerivAt (kineticPotential M v)
      (((innerSL ℝ (v y)).comp (fderiv ℝ v y)) -
        ((innerSL ℝ (M.drift + M.spin y)).comp (fderiv ℝ v y) +
          (innerSL ℝ (v y)).comp M.spin)) y := by
    refine (hnorm_at.sub hpair_at).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [kineticPotential]
  rw [hK.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_sub_right, inner_add_left]
  rw [real_inner_comm (v y) (fderiv ℝ v y w),
    real_inner_comm M.drift (fderiv ℝ v y w),
    real_inner_comm (M.spin y) (fderiv ℝ v y w)]
  ring

/-- **Exact rotating-frame Lamb-vector identity:**
`⟪M.bodyAcceleration v y, w⟫ = D(kineticPotential M v)(y)[w] + ⟪relativeLambVector M v omega y, w⟫`. -/
theorem bodyAcceleration_eq_bernoulli_add_lamb (M : EulerRigidMotion)
    {v omega : E → E} (hv : ContDiff ℝ ∞ v)
    (hcurl : spatialCurl v y = omega y) (w : E) :
    ⟪M.bodyAcceleration v y, w⟫_ℝ =
      fderiv ℝ (kineticPotential M v) y w +
        ⟪relativeLambVector M v omega y, w⟫_ℝ := by
  have hK := fderiv_kineticPotential M hv y w
  have hexpand : ∀ u : E, u = u 0 • axis 0 + u 1 • axis 1 + u 2 • axis 2 := by
    intro u; ext i; fin_cases i <;> simp [axis_coord]
  have hJ : ∀ u : E, fderiv ℝ v y u =
      u 0 • fderiv ℝ v y (axis 0) + u 1 • fderiv ℝ v y (axis 1) +
        u 2 • fderiv ℝ v y (axis 2) := fun u => by
    conv_lhs => rw [hexpand u]
    simp only [map_add, map_smul]
  have h0 := congrArg (fun u : E => u 0) hcurl
  have h1 := congrArg (fun u : E => u 1) hcurl
  have h2 := congrArg (fun u : E => u 2) hcurl
  simp only [spatialCurl, fromCoordinates_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hsk := spin_skew M (v y) w
  have hlamb : ⟪fderiv ℝ v y (v y - M.drift - M.spin y), w⟫_ℝ -
      ⟪fderiv ℝ v y w, v y - M.drift - M.spin y⟫_ℝ =
      ⟪relativeLambVector M v omega y, w⟫_ℝ := by
    unfold relativeLambVector
    set u := v y - M.drift - M.spin y
    rw [hJ u, hJ w]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero, cross_apply_one,
      cross_apply_two]
    rw [← h0, ← h1, ← h2]
    ring
  unfold EulerRigidMotion.bodyAcceleration
  rw [inner_add_left, hK]
  linarith

/-! ### 4. Equivalence between T064 pressure and Bernoulli–Lamb gradient condition -/

/-- **Variational–T064 equivalence:**
A smooth velocity `v` with `curl v = omega` admits a smooth body pressure `P`
satisfying `dP = M.pressureForm v` if and only if the relative Lamb vector
`ω × (v - d - By)` is a global smooth gradient `∇Φ` (with Bernoulli head
`Φ = -(P + kineticPotential M v)`).
In particular, vanishing antipodal normal strain is necessary (P1A) but strictly
insufficient: full global Bernoulli–Lamb exactness is required for equilibrium. -/
theorem bodyPressure_iff_lamb_is_gradient (M : EulerRigidMotion)
    {v omega : E → E} (hv : ContDiff ℝ ∞ v)
    (hcurl : ∀ y, spatialCurl v y = omega y) :
    (∃ P : E → ℝ, ContDiff ℝ ∞ P ∧ ∀ y, HasFDerivAt P (M.pressureForm v y) y) ↔
    (∃ Φ : E → ℝ, ContDiff ℝ ∞ Φ ∧
      ∀ y w, fderiv ℝ Φ y w = ⟪relativeLambVector M v omega y, w⟫_ℝ) := by
  constructor
  · rintro ⟨P, hP_cd, hP_der⟩
    refine ⟨fun y => -(P y + kineticPotential M v y),
      (hP_cd.add (kineticPotential_contDiff M hv)).neg, fun y w => ?_⟩
    have hK_at : HasFDerivAt (kineticPotential M v) (fderiv ℝ (kineticPotential M v) y) y :=
      ((kineticPotential_contDiff M hv).differentiable (by simp) y).hasFDerivAt
    have hΦ_at : HasFDerivAt (fun x => -(P x + kineticPotential M v x))
        (-(M.pressureForm v y + fderiv ℝ (kineticPotential M v) y)) y :=
      ((hP_der y).add hK_at).neg
    rw [hΦ_at.fderiv]
    simp only [neg_apply, add_apply, EulerRigidMotion.pressureForm, innerSL_apply_apply,
      inner_neg_left]
    linarith [bodyAcceleration_eq_bernoulli_add_lamb M hv (hcurl y) w]
  · rintro ⟨Φ, hΦ_cd, hΦ_der⟩
    refine ⟨fun y => -(Φ y + kineticPotential M v y),
      (hΦ_cd.add (kineticPotential_contDiff M hv)).neg, fun y => ?_⟩
    have hK_at : HasFDerivAt (kineticPotential M v) (fderiv ℝ (kineticPotential M v) y) y :=
      ((kineticPotential_contDiff M hv).differentiable (by simp) y).hasFDerivAt
    have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ y) y :=
      (hΦ_cd.differentiable (by simp) y).hasFDerivAt
    refine ((hΦ_at.add hK_at).neg).congr_fderiv ?_
    ext w
    simp only [neg_apply, add_apply, EulerRigidMotion.pressureForm, innerSL_apply_apply,
      inner_neg_left, hΦ_der y w]
    linarith [bodyAcceleration_eq_bernoulli_add_lamb M hv (hcurl y) w]

end

end SST.Verification.VariationalEulerBridge
