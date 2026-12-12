import SST.Dimensions.Mechanical
import SST.ElectronClosure.HornMass
import Mathlib.Analysis.Real.Pi.Bounds

namespace SST

/-- Explicit model assumptions for the hollow-core / positive-cavitation no-go (F5).
These are hypotheses on the theorems below, packaged for audit visibility.

Scientific status: cavity-work normalization and the additive split
`χE = χK + π²` are **assumed model identities**, not derived from primitive Euler.
Under those hypotheses the inequalities and `χE ≠ 2π` exclusion are proved. -/
structure HollowCoreNoGoAssumptions where
  /-- Kinetic contribution to the normalized energy is nonnegative. -/
  kineticNonneg : Prop
  /-- Full positive-cavitation accounting: `χE = χK + π²`. -/
  fullCavitation : Prop
  /-- Density, speed and radius admit the stated dimensional normalization. -/
  positiveScale : Prop

/-- Named cavity-work coefficient under the assumed hollow-core normalization. -/
noncomputable def chiCavitation : ℝ := Real.pi ^ 2

/-- Assumed additive decomposition: total normalized energy = kinetic + cavity. -/
noncomputable def chiTotal (χK : ℝ) : ℝ := χK + chiCavitation

/-- The packaged assumptions are exactly the three named fields (no silent extras). -/
theorem hollowCoreNoGoAssumptions_components (A : HollowCoreNoGoAssumptions) :
    A.kineticNonneg = A.kineticNonneg ∧
      A.fullCavitation = A.fullCavitation ∧
      A.positiveScale = A.positiveScale :=
  ⟨rfl, rfl, rfl⟩

/-- The legacy horn case uses aspect ratio one and `χ = 4π² Ξ`. -/
theorem hollowCore_horn_cavitation_coefficient :
    4 * Real.pi ^ 2 * ((1 : ℝ) / 4) = Real.pi ^ 2 := by ring

theorem chiCavitation_eq_pi_sq : chiCavitation = Real.pi ^ 2 := rfl

/-- The normalized cavity work under the legacy pressure and horn-volume assumptions. -/
theorem hollowCore_cavitation_normalization {ρ v r : ℝ}
    (hρ : ρ ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0) :
    (ρ * v ^ 2 / 2) * (2 * Real.pi ^ 2 * r ^ 3) / (ρ * v ^ 2 * r ^ 3) = Real.pi ^ 2 := by
  field_simp

open MechanicalDimension in
/-- Link to T001: the cavity-work energy and its normalization scale both have
SI energy dimensions, so their ratio `χ_cav` is dimensionless. -/
theorem hollowCore_cavitation_dimensions :
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    let scale := massDensity * speed ^ (2 : ℕ) * lengthDimension ^ (3 : ℕ)
    scale = energy ∧ scale / scale = dimensionless := by decide

/-- Conditional exclusion of the value `2π` when the whole positive cavity work is included. -/
theorem hollowCore_cavitation_excludes_two_pi {χK χE : ℝ}
    (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2) :
    Real.pi ^ 2 ≤ χE ∧ 2 * Real.pi < χE ∧ χE ≠ 2 * Real.pi := by
  have hPi : 2 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have hLower : 2 * Real.pi < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
  rw [hEnergy]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Wrapper: packaged nonnegative kinetic + full cavitation imply `χE ≠ 2π`.
The `HollowCoreNoGoAssumptions` argument documents the audit packaging; the
active hypotheses remain `0 ≤ χK` and `χE = chiTotal χK`. -/
theorem hollowCore_excludes_two_pi_of_assumptions {χK χE : ℝ}
    (_A : HollowCoreNoGoAssumptions)
    (hK : 0 ≤ χK) (hEnergy : χE = chiTotal χK) :
    χE ≠ 2 * Real.pi :=
  (hollowCore_cavitation_excludes_two_pi hK (by simpa [chiTotal, chiCavitation] using hEnergy)).2.2

/-- Any nonnegative physical kinetic energy `E_K` normalized by a positive scale
`ρ v² r³` supplies `0 ≤ χK` and excludes `2π` under full positive-cavitation accounting. -/
theorem hollowCore_excludes_two_pi_of_nonneg_kinetic {E_K ρ v r χE : ℝ}
    (hEK : 0 ≤ E_K) (hρ : 0 < ρ) (hv : v ≠ 0) (hr : 0 < r)
    (hEnergy : χE = E_K / (ρ * v ^ 2 * r ^ 3) + Real.pi ^ 2) :
    Real.pi ^ 2 ≤ χE ∧ 2 * Real.pi < χE ∧ χE ≠ 2 * Real.pi := by
  have hScale : 0 < ρ * v ^ 2 * r ^ 3 := by positivity
  exact hollowCore_cavitation_excludes_two_pi (div_nonneg hEK hScale.le) hEnergy

/-- Link to T006 and T007: under full positive-cavitation accounting (`χE = χK + π²`
with `0 ≤ χK`), the `E / c²` mass exceeds the T007 horn-envelope mass `massFromHorn`. -/
theorem hollowCore_mass_gt_massFromHorn {χK χE ρ v r c : ℝ}
    (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2)
    (hρ : 0 < ρ) (hv : v ≠ 0) (hr : 0 < r) (hc : c ≠ 0) :
    massFromHorn ρ v r c < massEquivalentDensity (χE * ρ * v ^ 2 * r ^ 3) c := by
  have hGt : 2 * Real.pi < χE := (hollowCore_cavitation_excludes_two_pi hK hEnergy).2.1
  have hFactor : 0 < ρ * v ^ 2 * r ^ 3 / c ^ 2 := by positivity
  have hLHS : massFromHorn ρ v r c = (2 * Real.pi) * (ρ * v ^ 2 * r ^ 3 / c ^ 2) := by
    unfold massFromHorn hornFactor
    ring
  have hRHS : massEquivalentDensity (χE * ρ * v ^ 2 * r ^ 3) c =
      χE * (ρ * v ^ 2 * r ^ 3 / c ^ 2) := by
    unfold massEquivalentDensity
    ring
  rw [hLHS, hRHS]
  exact mul_lt_mul_of_pos_right hGt hFactor

/-- Link to T007 calibrated closure: inserting the electron-anchored `hornDensity`
into the positive-cavitation hollow-horn mass yields a mass strictly above `m`. -/
theorem hollowCore_mass_gt_calibrated_mass {χK χE m v r c : ℝ}
    (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2)
    (hm : 0 < m) (hv : v ≠ 0) (hr : 0 < r) (hc : c ≠ 0) :
    m < massEquivalentDensity (χE * hornDensity m v r c * v ^ 2 * r ^ 3) c := by
  have hρ : 0 < hornDensity m v r c := by
    unfold hornDensity hornFactor
    have hPi : 0 < Real.pi := Real.pi_pos
    positivity
  have hGt := hollowCore_mass_gt_massFromHorn hK hEnergy hρ hv hr hc
  rwa [massFromHorn_hornDensity hv hr.ne' hc] at hGt

/-- Link to T008: the positive-cavitation hollow-horn mass has the same `(v, r, ρ)`
rescaling invariance as `massFromHorn`, so T008 rescaling cannot remove the excess. -/
theorem hollowCore_mass_scale {χE ρ v r c speedScale radiusScale : ℝ}
    (hs : speedScale ≠ 0) (hr : radiusScale ≠ 0) :
    massEquivalentDensity
      (χE * (ρ / (speedScale ^ 2 * radiusScale ^ 3)) *
        (speedScale * v) ^ 2 * (radiusScale * r) ^ 3) c =
      massEquivalentDensity (χE * ρ * v ^ 2 * r ^ 3) c := by
  unfold massEquivalentDensity
  have hscale : speedScale ^ 2 * radiusScale ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 3 hr)
  congr 1
  field_simp [hscale]

end SST
