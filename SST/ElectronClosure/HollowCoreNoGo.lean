import Mathlib.Analysis.Real.Pi.Bounds

namespace SST

/-- The legacy horn case uses aspect ratio one and `χ = 4π² Ξ`. -/
theorem hollowCore_horn_cavitation_coefficient :
    4 * Real.pi ^ 2 * ((1 : ℝ) / 4) = Real.pi ^ 2 := by ring

/-- The normalized cavity work under the legacy pressure and horn-volume assumptions. -/
theorem hollowCore_cavitation_normalization {ρ v r : ℝ}
    (hρ : ρ ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0) :
    (ρ * v ^ 2 / 2) * (2 * Real.pi ^ 2 * r ^ 3) / (ρ * v ^ 2 * r ^ 3) = Real.pi ^ 2 := by
  field_simp

/-- Conditional exclusion of the value `2π` when the whole positive cavity work is included. -/
theorem hollowCore_cavitation_excludes_two_pi {χK χE : ℝ}
    (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2) :
    Real.pi ^ 2 ≤ χE ∧ 2 * Real.pi < χE ∧ χE ≠ 2 * Real.pi := by
  have hPi : 2 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have hLower : 2 * Real.pi < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
  rw [hEnergy]
  exact ⟨by linarith, by linarith, by linarith⟩

end SST
