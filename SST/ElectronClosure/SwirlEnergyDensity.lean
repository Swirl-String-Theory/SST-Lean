import SST.ElectronClosure.HornMass
import SST.SwirlClock.WeakSwirl

namespace SST

private theorem massEquivalentDensity_of_swirlEnergy {energyDensity responseDensity v c : ℝ}
    (hc : c ≠ 0) (hEnergy : energyDensity = responseDensity * v ^ 2 / 2) :
    massEquivalentDensity energyDensity c = responseDensity * (v / c) ^ 2 / 2 := by
  symm
  apply (massEquivalentDensity_iff_energyDensity hc).2
  rw [hEnergy]
  field_simp [hc]

/-- The Canon's local kinetic energy assumption gives a density relation with the T004 clock. -/
theorem massEquivalentDensity_eq_of_swirlClock {energyDensity responseDensity v c : ℝ}
    (hc : 0 < c) (hvc : |v| ≤ c) (hEnergy : energyDensity = responseDensity * v ^ 2 / 2) :
    massEquivalentDensity energyDensity c = responseDensity * (1 - swirlClock v c ^ 2) / 2 := by
  have hSquare : swirlClock v c ^ 2 = 1 - (v / c) ^ 2 :=
    Real.sq_sqrt (swirlClock_bounds_of_abs_le hc hvc).1
  rw [massEquivalentDensity_of_swirlEnergy hc.ne' hEnergy, hSquare, sub_sub_cancel]

private theorem massEquivalentDensity_swirlClock_error_factor {energyDensity responseDensity v c : ℝ}
    (hc : c ≠ 0) (hEnergy : energyDensity = responseDensity * v ^ 2 / 2) :
    massEquivalentDensity energyDensity c - responseDensity * (1 - swirlClock v c) =
      responseDensity * (swirlClock v c - (1 - (v / c) ^ 2 / 2)) := by
  rw [massEquivalentDensity_of_swirlEnergy hc hEnergy]
  ring

/-- The T005 remainder gives the exact error of approximating the density by `ρ_eff (1 - S)`. -/
theorem massEquivalentDensity_swirlClock_remainder {energyDensity responseDensity v c : ℝ}
    (hc : 0 < c) (hvc : |v| ≤ c) (hEnergy : energyDensity = responseDensity * v ^ 2 / 2) :
    massEquivalentDensity energyDensity c - responseDensity * (1 - swirlClock v c) =
      responseDensity * (-((v / c) ^ 4) / (2 * (1 + swirlClock v c) ^ 2)) := by
  rw [massEquivalentDensity_swirlClock_error_factor hc.ne' hEnergy,
    swirlClock_quadratic_remainder hc hvc]

/-- The density approximation inherits a quartic absolute error bound on the T004 domain. -/
theorem massEquivalentDensity_swirlClock_error_bound {energyDensity responseDensity v c : ℝ}
    (hc : 0 < c) (hvc : |v| ≤ c) (hEnergy : energyDensity = responseDensity * v ^ 2 / 2) :
    |massEquivalentDensity energyDensity c - responseDensity * (1 - swirlClock v c)| ≤
      |responseDensity| * (v / c) ^ 4 / 2 := by
  obtain ⟨hLower, hUpper⟩ := swirlClock_quadratic_error_bounds hc hvc
  have hNonneg : 0 ≤ (v / c) ^ 4 / 8 := by positivity
  have hSign : swirlClock v c - (1 - (v / c) ^ 2 / 2) ≤ 0 := by linarith only [hNonneg, hLower]
  have hBound : -(swirlClock v c - (1 - (v / c) ^ 2 / 2)) ≤ (v / c) ^ 4 / 2 := by
    linarith only [hUpper]
  rw [massEquivalentDensity_swirlClock_error_factor hc.ne' hEnergy, abs_mul, abs_of_nonpos hSign,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hBound (abs_nonneg responseDensity)

end SST
