import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Verification.VariationalEulerBridge
import Verification.WindingEnergyBridge

/-! P4: differentiate the actual energy–impulse functional along an affine
curve with a prescribed infinitesimal isovortical tangent. -/

namespace SST.Verification.VariationalEulerBridge

open FiniteCore MeasureTheory WindingEnergyBridge
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

/-- Smoothness of the infinitesimal transport tangent. -/
theorem isovorticalVariation_contDiff {omega : E → E} (homega : ContDiff ℝ ∞ omega)
    (η : SolenoidalVariation) :
    ContDiff ℝ ∞ (isovorticalVariation omega η.eta) :=
  ((η.smooth.fderiv_right (by simp)).clm_apply homega).sub
    ((homega.fderiv_right (by simp)).clm_apply η.smooth)

private theorem impulse_affine {omega δ : E → E}
    (homega : Continuous omega) (hcomega : HasCompactSupport omega)
    (hδ : Continuous δ) (hcδ : HasCompactSupport δ) (s : ℝ) :
    hydrodynamicImpulse (omega + s • δ) = hydrodynamicImpulse omega + s • hydrodynamicImpulse δ := by
  have hpt : (fun x => ThinTube.cross x ((omega + s • δ) x)) =
      fun x => ThinTube.cross x (omega x) + s • ThinTube.cross x (δ x) := by
    funext x
    change crossCLM x (omega x + s • δ x) = _
    rw [map_add, map_smul, crossCLM_apply, crossCLM_apply]
  have hscaled : Integrable (fun x => s • ThinTube.cross x (δ x)) :=
    (integrable_hydrodynamicImpulseDensity hδ hcδ).smul s
  unfold hydrodynamicImpulse
  rw [hpt, integral_add (integrable_hydrodynamicImpulseDensity homega hcomega) hscaled,
    integral_smul, smul_add, smul_comm (1 / 2 : ℝ) s]

private theorem angularImpulse_affine {omega δ : E → E}
    (homega : Continuous omega) (hcomega : HasCompactSupport omega)
    (hδ : Continuous δ) (hcδ : HasCompactSupport δ) (s : ℝ) :
    hydrodynamicAngularImpulse (omega + s • δ) =
      hydrodynamicAngularImpulse omega + s • hydrodynamicAngularImpulse δ := by
  have hpt : (fun x => ‖x‖ ^ 2 • (omega + s • δ) x) =
      fun x => ‖x‖ ^ 2 • omega x + s • (‖x‖ ^ 2 • δ x) := by
    funext x
    change ‖x‖ ^ 2 • (omega x + s • δ x) = _
    rw [smul_add, smul_comm (‖x‖ ^ 2) s]
  have hscaled : Integrable (fun x => s • (‖x‖ ^ 2 • δ x)) :=
    (integrable_hydrodynamicAngularImpulseDensity hδ hcδ).smul s
  unfold hydrodynamicAngularImpulse
  rw [hpt, integral_add (integrable_hydrodynamicAngularImpulseDensity homega hcomega) hscaled,
    integral_smul, smul_add, smul_comm (-(1 / 2 : ℝ)) s]

/-- The first variation of the constrained functional on a compactly
supported direction is the cross-energy minus the two impulse pairings. -/
theorem constrainedEnergyImpulse_hasDerivAt_zero {omega δ : E → E}
    (homega : Continuous omega) (hcomega : HasCompactSupport omega)
    (hδ : Continuous δ) (hcδ : HasCompactSupport δ) (d Ω : E) :
    HasDerivAt (fun s : ℝ => constrainedEnergyImpulse (omega + s • δ) d Ω)
      (biotSavartCrossEnergy omega δ - ⟪d, hydrodynamicImpulse δ⟫_ℝ -
        ⟪Ω, hydrodynamicAngularImpulse δ⟫_ℝ) 0 := by
  let c := biotSavartCrossEnergy omega δ - ⟪d, hydrodynamicImpulse δ⟫_ℝ -
    ⟪Ω, hydrodynamicAngularImpulse δ⟫_ℝ
  have heq : (fun s : ℝ => constrainedEnergyImpulse (omega + s • δ) d Ω) =
      fun s => constrainedEnergyImpulse omega d Ω + s * c + s ^ 2 * kineticEnergy δ := by
    funext s
    simp only [constrainedEnergyImpulse, biotSavart_affine_kineticEnergy homega hcomega hδ hcδ,
      impulse_affine homega hcomega hδ hcδ, angularImpulse_affine homega hcomega hδ hcδ,
      inner_add_right, real_inner_smul_right, c]
    ring
  rw [heq]
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add
    (constrainedEnergyImpulse omega d Ω)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (kineticEnergy δ))
  change HasDerivAt
    (fun s : ℝ => constrainedEnergyImpulse omega d Ω + s * c + s ^ 2 * kineticEnergy δ) _ 0 at h
  simpa [c] using! h

/-- The exact derivative on the infinitesimal isovortical direction. The
affine test curve realizes its tangent at zero. -/
theorem constrainedEnergyImpulse_isovortical_hasDerivAt_zero
    {omega : E → E} (homega : ContDiff ℝ ∞ omega) (hcomega : HasCompactSupport omega)
    (η : SolenoidalVariation) (d Ω : E) :
    let δ := isovorticalVariation omega η.eta
    HasDerivAt (fun s : ℝ => constrainedEnergyImpulse (omega + s • δ) d Ω)
      (biotSavartCrossEnergy omega δ - ⟪d, hydrodynamicImpulse δ⟫_ℝ -
        ⟪Ω, hydrodynamicAngularImpulse δ⟫_ℝ) 0 :=
  constrainedEnergyImpulse_hasDerivAt_zero homega.continuous hcomega
    (isovorticalVariation_contDiff homega η).continuous
    (isovorticalVariation_hasCompactSupport hcomega η) d Ω

/-- Local minimality along the affine test forces the first variation to vanish. -/
theorem firstVariation_eq_zero_of_affine_localMin
    {omega : E → E} (homega : ContDiff ℝ ∞ omega) (hcomega : HasCompactSupport omega)
    (η : SolenoidalVariation) (d Ω : E)
    (hmin : IsLocalMin
      (fun s : ℝ => constrainedEnergyImpulse (omega + s • isovorticalVariation omega η.eta) d Ω) 0) :
    let δ := isovorticalVariation omega η.eta
    biotSavartCrossEnergy omega δ - ⟪d, hydrodynamicImpulse δ⟫_ℝ -
      ⟪Ω, hydrodynamicAngularImpulse δ⟫_ℝ = 0 :=
  hmin.hasDerivAt_eq_zero (constrainedEnergyImpulse_isovortical_hasDerivAt_zero homega hcomega η d Ω)

/-- A smooth gradient annihilates each compactly supported solenoidal test field.
Compact support removes the boundary term in whole-space integration by parts. -/
theorem integral_fderiv_solenoidal_eq_zero {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (η : SolenoidalVariation) :
    (∫ y, fderiv ℝ Φ y (η.eta y)) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let g (j : Fin 3) (y : E) := η.eta y j
  have hg (j : Fin 3) : ContDiff ℝ ∞ (g j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp η.smooth
  have hgc (j : Fin 3) : HasCompactSupport (g j) :=
    η.compactSupport.comp_left (g := fun z : E => z j) (by simp)
  have hcoord (j : Fin 3) (y : E) :
      fderiv ℝ (g j) y (e j) = fderiv ℝ η.eta y (e j) j := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y
      ((η.smooth.differentiable (by simp) y).hasFDerivAt)
    change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ η.eta) y (e j) = _
    rw [h.fderiv]
    rfl
  let a (j : Fin 3) (y : E) := fderiv ℝ Φ y (e j) * g j y
  let b (j : Fin 3) (y : E) := Φ y * fderiv ℝ (g j) y (e j)
  have ha (j : Fin 3) : Integrable (a j) :=
    (((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const).mul (hg j).continuous).integrable_of_hasCompactSupport (hgc j).mul_left
  have hb (j : Fin 3) : Integrable (b j) :=
    (hΦ.continuous.mul (((hg j).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (((hgc j).fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (e j)) (by simp)).mul_left
  have hibp (j : Fin 3) : (∫ y, b j y) = -(∫ y, a j y) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (ha j) (hb j) ((hΦ.continuous.mul (hg j).continuous).integrable_of_hasCompactSupport (hgc j).mul_left)
      (fun y _ => hΦ.differentiable (by simp) y)
      (fun y _ => (hg j).differentiable (by simp) y)
  have hsum (y : E) : fderiv ℝ Φ y (η.eta y) = ∑ j, a j y := by
    conv_lhs => rw [← e.sum_repr (η.eta y)]
    simp [e, a, g, smul_eq_mul, mul_comm]
  have hdiv (y : E) : (∑ j, b j y) = 0 := by
    simp only [b, ← Finset.mul_sum, hcoord, Fin.sum_univ_three]
    rw [fderiv_trace_coords_of_div_x (η.smooth.differentiable (by simp) y) (η.div_free y),
      mul_zero]
  have hzero : (∑ j : Fin 3, ∫ y, b j y) = 0 := by
    rw [← integral_finsetSum _ (fun j _ => hb j)]
    simp [hdiv]
  rw [show (fun y => fderiv ℝ Φ y (η.eta y)) = (fun y => ∑ j, a j y) from funext hsum,
    integral_finsetSum _ (fun j _ => ha j)]
  simp_rw [hibp, Finset.sum_neg_distrib, neg_eq_zero] at hzero
  exact hzero

/-- Existence of a T064 body pressure forces the weak relative Lamb residual
to vanish against every compactly supported solenoidal test. -/
theorem integral_relativeLambVector_eq_zero_of_bodyPressure
    (M : EulerRigidMotion) {v omega : E → E} (hv : ContDiff ℝ ∞ v)
    (hcurl : ∀ y, spatialCurl v y = omega y)
    (hp : ∃ P : E → ℝ, ContDiff ℝ ∞ P ∧ ∀ y, HasFDerivAt P (M.pressureForm v y) y)
    (η : SolenoidalVariation) :
    (∫ y, ⟪relativeLambVector M v omega y, η.eta y⟫_ℝ) = 0 := by
  obtain ⟨Φ, hΦ, hgrad⟩ := (bodyPressure_iff_lamb_is_gradient M hv hcurl).mp hp
  simpa only [← hgrad] using integral_fderiv_solenoidal_eq_zero hΦ η

end
end SST.Verification.VariationalEulerBridge
