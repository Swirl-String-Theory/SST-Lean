import SST.FiniteCore.ExteriorHarmonic
import SST.Dimensions.Mechanical
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SST.FiniteCore

open Complex

noncomputable section

/-- Madelung wavefunction represented by amplitude and phase (definitional pair). -/
def madelungWave (F θ : ℝ) : ℂ := F * (Real.cos θ + Real.sin θ * I)

/-- Hydrodynamic velocity from phase gradient and quantum of circulation `κ`. -/
def hydroVelocity (κ dθ : ℝ) : ℝ := κ * dθ

/-- Quantum-pressure amplitude term `(Δ F) / F` on `{F ≠ 0}`. -/
def quantumPressure_density (ΔF F : ℝ) : ℝ := ΔF / F

/-- Algebraic Madelung gradient-norm identity. -/
theorem madelung_norm_sq (F F' θ' : ℝ) :
    F' ^ 2 + F ^ 2 * θ' ^ 2 = F' ^ 2 + (F * θ') ^ 2 := by ring

/-- Complex modulus form recovers the Madelung splitting. -/
theorem madelung_norm_sq_complex (F F' θ' : ℝ) :
    Complex.normSq (F' + (F * θ') * I) = F' ^ 2 + F ^ 2 * θ' ^ 2 := by
  simp [Complex.normSq]
  ring

/-- Kinetic density from hydrodynamical velocity. -/
theorem hydroVelocity_energy (κ dθ : ℝ) :
    (1 / 2) * (hydroVelocity κ dθ) ^ 2 = (1 / 2) * κ ^ 2 * dθ ^ 2 := by
  unfold hydroVelocity
  ring

/-- Patch compatibility: shifting the phase by `2π n` leaves the wave invariant. -/
theorem phase_patch_compatible (F θ : ℝ) (n : ℤ) :
    madelungWave F (θ + 2 * Real.pi * n) = madelungWave F θ := by
  unfold madelungWave
  have hmul : (2 : ℝ) * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) := by ring
  have hc : Real.cos (θ + 2 * Real.pi * (n : ℝ)) = Real.cos θ := by
    rw [hmul]; exact Real.cos_add_int_mul_two_pi θ n
  have hs : Real.sin (θ + 2 * Real.pi * (n : ℝ)) = Real.sin θ := by
    rw [hmul]; exact Real.sin_add_int_mul_two_pi θ n
  rw [hc, hs]

/-- Nonzero winding produces a nonzero Madelung period. -/
theorem no_global_phase_of_nonzero_winding {κ period : ℝ} {n : ℤ}
    (hκ : κ ≠ 0) (hn : n ≠ 0)
    (hPer : period = κ * (2 * Real.pi * n)) :
    period ≠ 0 := by
  rw [hPer]
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  positivity

/-- Link to T026: a nonzero Madelung period implies no exact global scalar potential. -/
theorem no_global_potential_of_madelung_period {u : Helicity.SpaceTime → EulerSpace3}
    {t a b : ℝ} {γ : ℝ → EulerSpace3} (hClosed : γ a = γ b)
    (hγ : ∀ s ∈ Set.uIcc a b, DifferentiableAt ℝ γ s)
    (hInt : IntervalIntegrable (fun s => inner ℝ (u (t, γ s)) (deriv γ s))
      MeasureTheory.volume a b)
    (hPer : spatialCirculation u t γ a b ≠ 0) :
    ¬ ∃ φ : Helicity.ScalarField,
      (∀ s ∈ Set.uIcc a b, DifferentiableAt ℝ φ (t, γ s)) ∧
      (∀ s ∈ Set.uIcc a b, ∀ i,
        Helicity.components u i (t, γ s) = Helicity.grad φ i (t, γ s)) :=
  no_global_potential_of_nonzero_period hClosed hγ hInt hPer

open MechanicalDimension in
theorem madelung_dimensions :
    let energyDensity : MechanicalDimension := massDensity * speed ^ (2 : ℕ)
    energyDensity = ⟨1, -1, -2⟩ ∧
      lengthDimension * speed / lengthDimension = speed := by decide

end
end SST.FiniteCore
