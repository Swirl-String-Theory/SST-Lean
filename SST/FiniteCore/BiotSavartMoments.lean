import SST.FiniteCore.BiotSavartVelocity

/-!
# RC10 S4: spatial velocity moments and compact vorticity moments

The compact source gives integrable hydrodynamic impulse and angular impulse
densities. The corresponding whole-space velocity moments require stronger
decay estimates than the finite-energy bound alone supplies.
-/

namespace SST.FiniteCore

open MeasureTheory

private theorem continuous_cross_position {v : EulerSpace3 → EulerSpace3}
    (hv : Continuous v) : Continuous fun x => ThinTube.cross x (v x) := by
  change Continuous fun x => crossCLM x (v x)
  exact crossCLM.continuous.clm_apply hv

/-- Finite hydrodynamic impulse density `x × ω`, before the constant prefactor. -/
theorem integrable_hydrodynamicImpulseDensity {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega) :
    Integrable fun x => ThinTube.cross x (omega x) := by
  apply (continuous_cross_position homega).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  intro x hx
  apply subset_tsupport omega
  intro hzero
  change ThinTube.cross x (omega x) ≠ 0 at hx
  rw [hzero] at hx
  exact hx ((crossCLM x).map_zero)

/-- Finite angular hydrodynamic impulse density `‖x‖² ω`, before the signed
constant prefactor. -/
theorem integrable_hydrodynamicAngularImpulseDensity {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega) :
    Integrable fun x => ‖x‖ ^ 2 • omega x := by
  have hweight : Continuous fun x : EulerSpace3 => ‖x‖ ^ 2 := continuous_norm.pow 2
  exact (hweight.smul homega).integrable_of_hasCompactSupport (hc.smul_left
    (f := fun x : EulerSpace3 => ‖x‖ ^ 2))

private theorem integrable_inv_one_add_norm_pow (n : ℕ) (hn : 3 < n) :
    Integrable fun x : EulerSpace3 => ((1 + ‖x‖) ^ n)⁻¹ := by
  have h := integrable_one_add_norm (E := EulerSpace3) (μ := volume) (r := n) (by
    simp
    exact_mod_cast hn)
  have hpow (x : EulerSpace3) : (1 + ‖x‖) ^ (-(n : ℝ)) = ((1 + ‖x‖) ^ n)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simpa only [hpow] using h

/-- A global inverse-fourth-power bound suffices for the absolute linear
velocity moment. -/
theorem integrable_linearVelocity_of_decay {v : EulerSpace3 → EulerSpace3}
    (hv : Continuous v) (C : ℝ)
    (hdecay : ∀ x, ‖v x‖ ≤ C * ((1 + ‖x‖) ^ 4)⁻¹) : Integrable v :=
  ((integrable_inv_one_add_norm_pow 4 (by decide)).const_mul C).mono'
    hv.aestronglyMeasurable (ae_of_all _ hdecay)

/-- A global inverse-fifth-power bound suffices for the absolute angular
velocity moment. -/
theorem integrable_angularVelocity_of_decay {v : EulerSpace3 → EulerSpace3}
    (hv : Continuous v) (C : ℝ)
    (hdecay : ∀ x, ‖v x‖ ≤ C * ((1 + ‖x‖) ^ 5)⁻¹) :
    Integrable fun x => ThinTube.cross x (v x) := by
  refine ((integrable_inv_one_add_norm_pow 4 (by decide)).const_mul (‖crossCLM‖ * C)).mono'
    (continuous_cross_position hv).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖crossCLM x (v x)‖ ≤ ‖crossCLM‖ * C * ((1 + ‖x‖) ^ 4)⁻¹
  calc
    ‖crossCLM x (v x)‖ ≤ ‖crossCLM‖ * ‖x‖ * ‖v x‖ := crossCLM.le_opNorm₂ x (v x)
    _ ≤ ‖crossCLM‖ * (1 + ‖x‖) * (C * ((1 + ‖x‖) ^ 5)⁻¹) := by
      gcongr
      · linarith
      · exact hdecay x
    _ = ‖crossCLM‖ * C * ((1 + ‖x‖) ^ 4)⁻¹ := by
      have h : 0 < 1 + ‖x‖ := by positivity
      field_simp [h.ne']

end SST.FiniteCore
