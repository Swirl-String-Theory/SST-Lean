import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

namespace SST

/-- Canon's conversion from energy density to mass-equivalent density. -/
noncomputable def massEquivalentDensity (energyDensity c : ℝ) : ℝ := energyDensity / c ^ 2

/-- SST_T006: the defining conversion is reversible for nonzero `c`. -/
theorem massEquivalentDensity_iff {energyDensity density c : ℝ} (hc : c ≠ 0) :
    density = massEquivalentDensity energyDensity c ↔ density * c ^ 2 = energyDensity := by
  exact eq_div_iff (pow_ne_zero 2 hc)

/-- The speed and radius factor used in the horn-envelope normalization. -/
noncomputable def hornFactor (v r : ℝ) : ℝ := 2 * Real.pi * v ^ 2 * r ^ 3

/-- Canon eq:core_density, the electron-anchored horn-envelope normalization. -/
noncomputable def hornDensity (m v r c : ℝ) : ℝ := m * c ^ 2 / hornFactor v r

noncomputable def massFromHorn (density v r c : ℝ) : ℝ := density * hornFactor v r / c ^ 2

/-- SST_T007: the density closure and its rearrangement are equivalent. -/
theorem hornDensity_iff_mass {density m v r c : ℝ} (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    density = hornDensity m v r c ↔ m = massFromHorn density v r c := by
  have hfactor : hornFactor v r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (pow_ne_zero 2 hv)) (pow_ne_zero 3 hr)
  simp only [hornDensity, massFromHorn, eq_div_iff hfactor, eq_div_iff (pow_ne_zero 2 hc)]
  exact eq_comm

/-- Reusing the electron-anchored density recovers exactly the supplied mass. -/
theorem massFromHorn_hornDensity {m v r c : ℝ} (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    massFromHorn (hornDensity m v r c) v r c = m :=
  ((hornDensity_iff_mass hv hr hc).1 rfl).symm

/-- SST_T008: speed and radius can vary while a compensating density preserves the mass. -/
theorem massFromHorn_scale {density v r c speedScale radiusScale : ℝ}
    (hs : speedScale ≠ 0) (hr : radiusScale ≠ 0) :
    massFromHorn (density / (speedScale ^ 2 * radiusScale ^ 3))
      (speedScale * v) (radiusScale * r) c = massFromHorn density v r c := by
  unfold massFromHorn hornFactor
  have hscale : speedScale ^ 2 * radiusScale ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 3 hr)
  congr 1
  field_simp [hscale]

end SST
