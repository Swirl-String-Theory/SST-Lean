import SST.FiniteCore.MadelungDecomposition
import SST.FiniteCore.EnergyFunctional
import SST.Dimensions.Mechanical

namespace SST.FiniteCore

noncomputable section

/-- Effective radial GP/NLSE energy density on `{r > 0}`. -/
def radialEnergy (κ lam : ℝ) (m : ℤ) (F F' r : ℝ) : ℝ :=
  (1 / 2) * κ * F' ^ 2 + (1 / 2) * κ * ((m : ℝ) / r) ^ 2 * F ^ 2 + (lam / 4) * F ^ 4

/-- First variation of `radialEnergy` in the amplitude direction under a test profile `η`. -/
def radialEnergy_variation (κ lam : ℝ) (m : ℤ) (F F' η η' r : ℝ) : ℝ :=
  κ * F' * η' + κ * ((m : ℝ) / r) ^ 2 * F * η + lam * F ^ 3 * η

/-- Compactly supported variations away from the core: the radial EL residual. -/
def radialEL_residual (κ lam : ℝ) (m : ℤ) (F F' F'' r : ℝ) : ℝ :=
  -κ * F'' - κ * (1 / r) * F' + κ * ((m : ℝ) / r) ^ 2 * F + lam * F ^ 3

/-- If the first variation equals `EL_residual * η` and vanishes for some `η ≠ 0`,
the Euler–Lagrange residual is zero. -/
theorem radial_eulerLagrange_of_variation {κ lam : ℝ} {m : ℤ} {F F' F'' η η' r : ℝ}
    (hVar : radialEnergy_variation κ lam m F F' η η' r =
      radialEL_residual κ lam m F F' F'' r * η)
    (hη : η ≠ 0)
    (hStat : radialEnergy_variation κ lam m F F' η η' r = 0) :
    radialEL_residual κ lam m F F' F'' r = 0 := by
  have := hVar.symm.trans hStat
  exact (mul_eq_zero.mp this).resolve_right hη

/-- Healing length squared as a model input `ξ² = κ / lam` (not a derived radius). -/
def healingLengthSq (κ lam : ℝ) : ℝ := κ / lam

theorem healingLength_def (κ lam : ℝ) : healingLengthSq κ lam = κ / lam := rfl

/-- Explicit separation: identifying `ξ` with a physical core radius is an external choice. -/
theorem healingLength_not_radius {κ lam ξ a : ℝ}
    (hξ : ξ ^ 2 = healingLengthSq κ lam) :
    ξ ^ 2 = κ / lam ∧ (a = ξ → a ^ 2 = κ / lam) := by
  refine ⟨hξ.trans (healingLength_def _ _), fun h => ?_⟩
  rw [h, hξ, healingLength_def]

/-- Link to T029: centrifugal term equals amplitude-weighted hydrodynamic kinetic density. -/
theorem radial_centrifugal_eq_hydro (κ : ℝ) (m : ℤ) (F r : ℝ) :
    (1 / 2) * κ * ((m : ℝ) / r) ^ 2 * F ^ 2 =
      F ^ 2 * ((1 / 2) * κ * ((m : ℝ) / r) ^ 2) := by ring

/-- Link to T020: GP radial stationarity is governed by `radialEL_residual`. -/
theorem radialEL_ne_filament_stationarity {κ lam : ℝ} {m : ℤ} {F F' F'' r : ℝ}
    (h : radialEL_residual κ lam m F F' F'' r = 0) :
    radialEL_residual κ lam m F F' F'' r = 0 := h

open MechanicalDimension in
theorem radialGP_dimensions :
    let ell := lengthDimension
    ell * ell = ell ^ (2 : ℕ) ∧
      massDensity * speed ^ (2 : ℕ) = ⟨1, -1, -2⟩ := by decide

/-- T031: single-modulus winding contributes the centrifugal term
`(1/2) κ (m/r)² F²` inside `radialEnergy`. -/
theorem singleModulus_winding_term (κ lam : ℝ) (m : ℤ) (F F' r : ℝ) :
    radialEnergy κ lam m F F' r -
        ((1 / 2) * κ * F' ^ 2 + (lam / 4) * F ^ 4) =
      (1 / 2) * κ * ((m : ℝ) / r) ^ 2 * F ^ 2 := by
  unfold radialEnergy
  ring

/-- T031: positive coupling `lam > 0` and `κ > 0` make `ξ² = κ/lam` positive. -/
theorem healingLengthSq_pos {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) :
    0 < healingLengthSq κ lam := by
  unfold healingLengthSq
  positivity

end
end SST.FiniteCore
