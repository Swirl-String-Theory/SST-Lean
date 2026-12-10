import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SST

/-- Canon's conversion from energy density to mass-equivalent density. -/
noncomputable def massEquivalentDensity (energyDensity c : ℝ) : ℝ := energyDensity / c ^ 2

/-- SST_T006: the defining conversion is reversible for nonzero `c`. -/
theorem massEquivalentDensity_iff {energyDensity density c : ℝ} (hc : c ≠ 0) :
    density = massEquivalentDensity energyDensity c ↔ density * c ^ 2 = energyDensity := by
  exact eq_div_iff (pow_ne_zero 2 hc)

/-- T006 in energy-first form. Reversibility only requires `c` to be nonzero. -/
theorem massEquivalentDensity_iff_energyDensity {energyDensity density c : ℝ} (hc : c ≠ 0) :
    density = energyDensity / c ^ 2 ↔ energyDensity = density * c ^ 2 :=
  (massEquivalentDensity_iff hc).trans eq_comm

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

/-- T007 with both sides written out in the Canon's horn-envelope normalization. -/
theorem hornDensityFormula_iff_massClosure {density m v r c : ℝ}
    (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    density = m * c ^ 2 / (2 * Real.pi * v ^ 2 * r ^ 3) ↔
      m = (2 * Real.pi * density * v ^ 2 * r ^ 3) / c ^ 2 := by
  have hNumerator : density * (2 * Real.pi * v ^ 2 * r ^ 3) =
      2 * Real.pi * density * v ^ 2 * r ^ 3 := by ring
  simpa only [hornDensity, massFromHorn, hornFactor, hNumerator] using
    hornDensity_iff_mass (density := density) (m := m) hv hr hc

/-- The horn mass equation is T006 for densities normalized by the cubic horn factor. -/
theorem hornMass_iff_massEquivalentDensity {density m v r c : ℝ} (hr : r ≠ 0) (hc : c ≠ 0) :
    m = massFromHorn density v r c ↔
      m / (2 * Real.pi * r ^ 3) = (density * v ^ 2) / c ^ 2 := by
  let volume := 2 * Real.pi * r ^ 3
  have hVolume : volume ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 3 hr)
  have hNumerator : density * hornFactor v r = (density * v ^ 2) * volume := by
    unfold hornFactor volume
    ring
  change (m = density * hornFactor v r / c ^ 2) ↔ (m / volume = (density * v ^ 2) / c ^ 2)
  rw [massEquivalentDensity_iff_energyDensity (density := m / volume)
    (energyDensity := density * v ^ 2) hc, hNumerator, eq_div_iff (pow_ne_zero 2 hc),
    div_mul_eq_mul_div, eq_div_iff hVolume]
  exact eq_comm

/-- Reusing the electron-anchored density recovers exactly the supplied mass. -/
theorem massFromHorn_hornDensity {m v r c : ℝ} (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    massFromHorn (hornDensity m v r c) v r c = m :=
  ((hornDensity_iff_mass hv hr hc).1 rfl).symm

/-- The Canon's speed and mass-dependent radius still recover the mass supplied to the density. -/
theorem massFromCalibratedHorn_eq_electronMass {m_e α hbar c : ℝ}
    (hMass : m_e ≠ 0) (hAlpha : α ≠ 0) (hPlanck : hbar ≠ 0) (hc : c ≠ 0) :
    let v := α * c / 2
    let r := α * hbar / (2 * m_e * c)
    massFromHorn (hornDensity m_e v r c) v r c = m_e := by
  dsimp only
  exact massFromHorn_hornDensity
    (div_ne_zero (mul_ne_zero hAlpha hc) two_ne_zero)
    (div_ne_zero (mul_ne_zero hAlpha hPlanck) (mul_ne_zero (mul_ne_zero two_ne_zero hMass) hc)) hc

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

/-- T007 transfers the T008 rescaling invariance to the horn-density equation. -/
theorem hornDensity_iff_rescale {density m v r c speedScale radiusScale : ℝ}
    (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) (hs : speedScale ≠ 0) (ht : radiusScale ≠ 0) :
    density = hornDensity m v r c ↔
      density / (speedScale ^ 2 * radiusScale ^ 3) =
        hornDensity m (speedScale * v) (radiusScale * r) c := by
  rw [hornDensity_iff_mass hv hr hc,
    hornDensity_iff_mass (mul_ne_zero hs hv) (mul_ne_zero ht hr) hc, massFromHorn_scale hs ht]

/-- At fixed nonzero `c`, the mass is equivalent to observing the product `ρ v² r³`. -/
theorem massFromHorn_eq_iff_product {density density' v v' r r' c : ℝ} (hc : c ≠ 0) :
    massFromHorn density v r c = massFromHorn density' v' r' c ↔
      density * v ^ 2 * r ^ 3 = density' * v' ^ 2 * r' ^ 3 := by
  have hFactor (d s t : ℝ) : d * hornFactor s t = (2 * Real.pi) * (d * s ^ 2 * t ^ 3) := by
    unfold hornFactor
    ring
  unfold massFromHorn
  rw [div_left_inj' (pow_ne_zero 2 hc), hFactor, hFactor,
    mul_right_inj' (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- For each nonzero candidate speed and radius, there is exactly one compensating density. -/
theorem massFromHorn_eq_iff_compensating_density {density density' v v' r r' c : ℝ}
    (hv' : v' ≠ 0) (hr' : r' ≠ 0) (hc : c ≠ 0) :
    massFromHorn density v r c = massFromHorn density' v' r' c ↔
      density' = density * v ^ 2 * r ^ 3 / (v' ^ 2 * r' ^ 3) := by
  rw [massFromHorn_eq_iff_product hc, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hv') (pow_ne_zero 3 hr')),
    ← mul_assoc]
  exact eq_comm

/-- Every positive, subluminal triple admits a distinct value of each parameter at the same mass. -/
theorem massFromHorn_not_identifiable {density v r c : ℝ}
    (hDensity : 0 < density) (hv : 0 < v) (hvc : v < c) (hr : 0 < r) :
    ∃ density' v' r', 0 < density' ∧ 0 < v' ∧ v' < c ∧ 0 < r' ∧
      density' ≠ density ∧ v' ≠ v ∧ r' ≠ r ∧
      massFromHorn density' v' r' c = massFromHorn density v r c := by
  refine ⟨density / 2, v / 2, 2 * r, by linarith, by linarith, by linarith, by linarith,
    ne_of_lt (by linarith), ne_of_lt (by linarith), ne_of_gt (by linarith), ?_⟩
  have hFactor : (1 / 2 : ℝ) ^ 2 * (2 : ℝ) ^ 3 = 2 := by norm_num
  have hSpeed : (1 / 2 : ℝ) * v = v / 2 := by ring
  simpa only [hFactor, hSpeed] using
    massFromHorn_scale (density := density) (v := v) (r := r) (c := c)
      (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)

end SST
