import SST.Constants.CanonV0836
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Conditional calibrated mass ratios and explicit benchmark kernels (SST_T097). -/

namespace SST.Particles

noncomputable section

def calibratedMassBaseline (rhoHorn radius wavelength ropelength : ℝ) : ℝ :=
  2 * Real.pi^3 * rhoHorn * radius^5 / wavelength^2 * ropelength

/-- Substitution of the horn normalization and Canon speed and wavelength
identities retains the measured electron mass as an input. -/
theorem calibratedMassBaseline_reduces {m c α r : ℝ}
    (hc : c ≠ 0) (hα : α ≠ 0) (hr : r ≠ 0) (L : ℝ) :
    calibratedMassBaseline (m*c^2/(2*Real.pi*(α*c/2)^2*r^3)) r
      (4*Real.pi*r/α) L = m/4 * L := by
  unfold calibratedMassBaseline
  field_simp [Real.pi_ne_zero, hc, hα, hr]
  ring

theorem calibratedMassBaseline_dimension :
    let M : SIDimension := ⟨⟨1, 0, 0⟩, 0, 0, 0, 0⟩
    let L : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let rhoHorn : SIDimension := M / L ^ (3 : ℕ)
    rhoHorn * L ^ (5 : ℕ) / L ^ (2 : ℕ) = M := by decide

/-- The Canon matching ansatz keeps the three coefficients and dressing explicit. -/
def invariantMassKernel (aL ab ag length referenceLength braid genus golden : ℝ)
    (layer : ℤ) : ℝ :=
  (aL * (length / referenceLength) + ab * (braid - 1) + ag * genus) *
    golden ^ (-2 * layer)

def masterMass (rhoMassEquivalent radius shape kernel clock : ℝ) : ℝ :=
  rhoMassEquivalent * radius^3 * shape * kernel * clock⁻¹^2

theorem masterMass_factorization (rho radius shape kernel clock : ℝ) :
    masterMass rho radius shape kernel clock = (rho * radius^3 * clock⁻¹^2) * (shape * kernel) := by
  unfold masterMass
  ring

/-- The shared dimensional prefactor cancels in a mass ratio. -/
theorem masterMass_ratio {rho r clock s₂ k₂ : ℝ}
    (hρ : rho ≠ 0) (hr : r ≠ 0) (hc : clock ≠ 0)
    (s₁ k₁ : ℝ) :
    masterMass rho r s₁ k₁ clock / masterMass rho r s₂ k₂ clock =
      (s₁*k₁)/(s₂*k₂) := by
  simp only [masterMass_factorization]
  have h : rho * r^3 * clock⁻¹^2 ≠ 0 := by positivity
  exact mul_div_mul_left _ _ h

/-- A common positive spatial homothety multiplies every normalized mass
by the same cubic factor, leaving the ratio unchanged. -/
theorem masterMass_ratio_scaleInvariant {rho r clock s₂ k₂ scale : ℝ}
    (hρ : rho ≠ 0) (hr : r ≠ 0) (hc : clock ≠ 0)
    (hscale : scale ≠ 0) (s₁ k₁ : ℝ) :
    masterMass rho (scale*r) s₁ k₁ clock / masterMass rho (scale*r) s₂ k₂ clock =
      masterMass rho r s₁ k₁ clock / masterMass rho r s₂ k₂ clock := by
  rw [masterMass_ratio hρ (mul_ne_zero hscale hr) hc, masterMass_ratio hρ hr hc]

/-- Koide's dimensionless ratio for three positive masses. -/
def koideRatio (m₁ m₂ m₃ : ℝ) : ℝ :=
  (m₁ + m₂ + m₃) / (Real.sqrt m₁ + Real.sqrt m₂ + Real.sqrt m₃)^2

theorem koideRatio_bounds {m₁ m₂ m₃ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    1/3 ≤ koideRatio m₁ m₂ m₃ ∧ koideRatio m₁ m₂ m₃ < 1 := by
  have hp₁ := Real.sqrt_pos.2 h₁
  have hp₂ := Real.sqrt_pos.2 h₂
  have hp₃ := Real.sqrt_pos.2 h₃
  have hpos : 0 < (Real.sqrt m₁ + Real.sqrt m₂ + Real.sqrt m₃)^2 := by positivity
  have hs₁ := Real.sq_sqrt h₁.le
  have hs₂ := Real.sq_sqrt h₂.le
  have hs₃ := Real.sq_sqrt h₃.le
  unfold koideRatio
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg (Real.sqrt m₁ - Real.sqrt m₂),
      sq_nonneg (Real.sqrt m₁ - Real.sqrt m₃), sq_nonneg (Real.sqrt m₂ - Real.sqrt m₃)]
  · rw [div_lt_iff₀ hpos, one_mul]
    nlinarith [mul_pos hp₁ hp₂, mul_pos hp₁ hp₃, mul_pos hp₂ hp₃]

/-- The two simple ladder ratios lie below even the conservative lower
edges of the observed mass-ratio intervals. -/
theorem leptonHierarchy_excludes_ladder {muOverElectron tauOverElectron : ℝ}
    (hmu : 200 < muOverElectron) (htau : 3000 < tauOverElectron) :
    muOverElectron ≠ 5/3 ∧ muOverElectron ≠ 25/9 ∧
      tauOverElectron ≠ 7/3 ∧ tauOverElectron ≠ 49/9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- Nominal MeV mass inputs listed in the pinned Canon hierarchy table. -/
theorem canonLeptonHierarchy_nominal_bounds :
    200 < (105.6583745 : ℝ) / 0.51099895 ∧
    3000 < (1776.86 : ℝ) / 0.51099895 := by
  norm_num

end
end SST.Particles
