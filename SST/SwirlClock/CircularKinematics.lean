import SST.Vorticity.CoreFrequency

namespace SST

/-- T003 supplies the clock input when the internal speed comes from the same circular path. -/
theorem swirlRatio_eq_of_coreFrequency (center : ℂ) (c : ℝ)
    {angle : ℝ → ℝ} {r_c ω_c vStar t : ℝ}
    (hRadius : 0 < r_c) (hAngle : HasDerivAt angle ω_c t)
    (hVelocity : HasDerivAt (fun s => circleMap center r_c (angle s))
      (vStar • circleUnitTangent center r_c (angle t)) t) :
    vStar / c = (ω_c * r_c) / c := by
  have hSpeed := (eq_div_iff hRadius.ne').1
    (coreFrequency_eq_speed_div_radius center hRadius hAngle hVelocity)
  rw [hSpeed]

/-- T002 supplies the clock input when the field has that speed along the whole circle. -/
theorem swirlRatio_eq_of_circleCirculation (velocity : ℂ → ℂ) (center : ℂ) (c : ℝ)
    {r_c vStar : ℝ} (hRadius : 0 < r_c)
    (hVelocity : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      velocity (circleMap center r_c θ) = vStar • circleUnitTangent center r_c θ) :
    vStar / c = circulationAlong velocity (circleMap center r_c) 0 (2 * Real.pi) /
      (2 * Real.pi * r_c * c) := by
  rw [circulation_circle_of_constant_tangent velocity center hRadius hVelocity, ← div_div,
    mul_div_cancel_left₀ vStar (mul_pos Real.two_pi_pos hRadius).ne']

end SST
