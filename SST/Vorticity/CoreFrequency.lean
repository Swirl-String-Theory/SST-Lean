import SST.Vorticity.Circulation
import Mathlib.Tactic.FieldSimp

namespace SST

/-- Composing the circular path with an angle that depends on time gives tangential velocity. -/
theorem hasDerivAt_circleTrajectory (center : ℂ) {angle : ℝ → ℝ} {r_c ω_c t : ℝ}
    (hRadius : 0 < r_c) (hAngle : HasDerivAt angle ω_c t) :
    HasDerivAt (fun s => circleMap center r_c (angle s))
      ((ω_c * r_c) • circleUnitTangent center r_c (angle t)) t := by
  rw [circleUnitTangent, smul_smul, mul_assoc, mul_inv_cancel₀ hRadius.ne', mul_one]
  simpa only [Function.comp_def, deriv_circleMap] using
    (hasDerivAt_circleMap center r_c (angle t)).scomp t hAngle

/-- SST_T003. The signed angular rate is the signed tangential speed divided by the radius. -/
theorem coreFrequency_eq_speed_div_radius (center : ℂ) {angle : ℝ → ℝ} {r_c ω_c vStar t : ℝ}
    (hRadius : 0 < r_c) (hAngle : HasDerivAt angle ω_c t)
    (hVelocity : HasDerivAt (fun s => circleMap center r_c (angle s))
      (vStar • circleUnitTangent center r_c (angle t)) t) :
    ω_c = vStar / r_c := by
  have hTangent : circleUnitTangent center r_c (angle t) ≠ 0 := by
    intro hZero
    simpa [hZero] using circleUnitTangent_norm center hRadius (angle t)
  exact (eq_div_iff hRadius.ne').2
    (smul_left_injective ℝ hTangent ((hasDerivAt_circleTrajectory center hRadius hAngle).unique hVelocity))

/-- Combining T002 and T003 when the field along the full loop has the same constant speed. -/
theorem circulation_circle_of_coreFrequency (velocity : ℂ → ℂ) (center : ℂ)
    {angle : ℝ → ℝ} {r_c ω_c vStar t : ℝ}
    (hRadius : 0 < r_c) (hAngle : HasDerivAt angle ω_c t)
    (hVelocityAt : HasDerivAt (fun s => circleMap center r_c (angle s))
      (vStar • circleUnitTangent center r_c (angle t)) t)
    (hVelocityOnCircle : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      velocity (circleMap center r_c θ) = vStar • circleUnitTangent center r_c θ) :
    circulationAlong velocity (circleMap center r_c) 0 (2 * Real.pi) =
      2 * Real.pi * r_c ^ 2 * ω_c := by
  have hSpeed : ω_c * r_c = vStar :=
    (eq_div_iff hRadius.ne').1 (coreFrequency_eq_speed_div_radius center hRadius hAngle hVelocityAt)
  rw [circulation_circle_of_constant_tangent velocity center hRadius hVelocityOnCircle, ← hSpeed]
  ring

/-- Algebraic consistency of the Canon's calibrated speed and horn radius with its Compton rate. -/
theorem coreFrequency_compton_calibration {α c m_e hbar : ℝ}
    (hAlpha : α ≠ 0) (hC : c ≠ 0) (hMass : m_e ≠ 0) (hPlanck : hbar ≠ 0) :
    (α * c / 2) / (α * hbar / (2 * m_e * c)) = m_e * c ^ 2 / hbar := by
  field_simp [hAlpha, hC, hMass, hPlanck]

end SST
