import SST.FiniteCore.RadialGP
import SST.FiniteCore.ExteriorHarmonic
import SST.Dimensions.Mechanical

namespace SST.FiniteCore

open MeasureTheory Set
open Helicity (Coordinates fromCoordinates)

noncomputable section

/-- Kinetic energy of a density on a measurable region (T017-style). -/
def regionEnergy (ρ : Coordinates → ℝ) (Ω : Set Coordinates) : ℝ :=
  ∫ x in Ω, ρ x

/-- Additivity on a disjoint measurable partition. -/
theorem energy_add_of_partition {ρ : Coordinates → ℝ} {Ω_in Ω_out : Set Coordinates}
    (hOut : MeasurableSet Ω_out) (hDisj : Disjoint Ω_in Ω_out)
    (hIn : IntegrableOn ρ Ω_in) (hOutI : IntegrableOn ρ Ω_out) :
    regionEnergy ρ (Ω_in ∪ Ω_out) = regionEnergy ρ Ω_in + regionEnergy ρ Ω_out := by
  unfold regionEnergy
  exact setIntegral_union hDisj hOut hIn hOutI

/-- Interface compatibility: interior and exterior traces agree on the matching surface. -/
def compatibleTraces (u_in u_out : ℝ) : Prop := u_in = u_out

/-- Matched total energy with an explicit interface term. -/
def matchedEnergy (E_in E_out E_int : ℝ) : ℝ := E_in + E_out + E_int

theorem matched_energy_eq (E_in E_out E_int : ℝ) :
    matchedEnergy E_in E_out E_int = E_in + E_out + E_int := rfl

theorem matched_energy_no_double_count (E_in E_out : ℝ) :
    matchedEnergy E_in E_out 0 = E_in + E_out := by
  unfold matchedEnergy
  ring

/-- Surface independence up to order `δ`. -/
theorem matched_surface_independence {E_in₁ E_out₁ E_in₂ E_out₂ E_int C δ : ℝ}
    (hIn : |E_in₁ - E_in₂| ≤ C * δ)
    (hOut : |E_out₁ - E_out₂| ≤ C * δ)
    (hInt : E_int = 0) :
    |matchedEnergy E_in₁ E_out₁ E_int - matchedEnergy E_in₂ E_out₂ E_int| ≤ 2 * C * δ := by
  rw [hInt]
  unfold matchedEnergy
  have hEq : E_in₁ + E_out₁ + 0 - (E_in₂ + E_out₂ + 0) =
      (E_in₁ - E_in₂) + (E_out₁ - E_out₂) := by ring
  rw [hEq]
  calc
    |(E_in₁ - E_in₂) + (E_out₁ - E_out₂)|
        ≤ |E_in₁ - E_in₂| + |E_out₁ - E_out₂| := abs_add_le _ _
    _ ≤ C * δ + C * δ := add_le_add hIn hOut
    _ = 2 * C * δ := by ring

theorem matched_physical_split {ρ : Coordinates → ℝ} {Ω_in Ω_out : Set Coordinates}
    (hOut : MeasurableSet Ω_out) (hDisj : Disjoint Ω_in Ω_out)
    (hIn : IntegrableOn ρ Ω_in) (hOutI : IntegrableOn ρ Ω_out) :
    matchedEnergy (regionEnergy ρ Ω_in) (regionEnergy ρ Ω_out) 0 =
      regionEnergy ρ (Ω_in ∪ Ω_out) := by
  rw [matched_energy_no_double_count, energy_add_of_partition hOut hDisj hIn hOutI]

theorem matched_with_cut_domain (E_in ρ Γ Φ : ℝ) :
    matchedEnergy E_in ((1 / 2) * ρ * Γ * Φ) 0 = E_in + (1 / 2) * ρ * Γ * Φ := by
  unfold matchedEnergy
  ring

theorem matched_with_radialGP (κ lam : ℝ) (m : ℤ) (F F' r E_out : ℝ) :
    matchedEnergy (radialEnergy κ lam m F F' r) E_out 0 =
      radialEnergy κ lam m F F' r + E_out := by
  unfold matchedEnergy
  ring

open MechanicalDimension in
theorem matchedEnergy_dimensions :
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    massDensity * speed ^ (2 : ℕ) * lengthDimension ^ (3 : ℕ) = energy := by decide

end
end SST.FiniteCore
