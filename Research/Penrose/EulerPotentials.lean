import SST.ElectronClosure.ElectromagneticFieldBridge
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! # The potential dictionary and helicity boundaries for P07 -/

open scoped Matrix
open Set

namespace SST.Penrose.EulerPotentials

noncomputable section

def effectivePotential (κ : ℝ) (u : Helicity.SpaceTime → EulerSpace3) : Helicity.VectorField :=
  fun i q => κ * Helicity.components u i q

def effectiveScalar (κ : ℝ) (h : Helicity.ScalarField) : Helicity.ScalarField :=
  fun q => κ * h q

theorem potentialMap_homogeneousMaxwell (κ : ℝ) (u : Helicity.SpaceTime → EulerSpace3)
    (h : Helicity.ScalarField) (q : Helicity.SpaceTime)
    (hu : ∀ z i, ContDiffAt ℝ 2 (Helicity.components u i) z) (hh : ContDiffAt ℝ 2 h q) :
    let B := Helicity.curl (effectivePotential κ u)
    let E : Helicity.VectorField := fun i =>
      -Helicity.grad (effectiveScalar κ h) i - Helicity.timePartial (effectivePotential κ u i)
    Helicity.div B q = 0 ∧ ∀ i, Helicity.curl E i q = -Helicity.timePartial (B i) q := by
  have hA (z : Helicity.SpaceTime) (i : Fin 3) : ContDiffAt ℝ 2 (effectivePotential κ u i) z :=
    contDiffAt_const.mul (hu z i)
  have hφ : ContDiffAt ℝ 2 (effectiveScalar κ h) q := contDiffAt_const.mul hh
  have hpot := maxwell_magnetic_zero_box_flux_and_potentials
    (φ := effectiveScalar κ h) (A := effectivePotential κ u) (χ := fun _ => 0)
    (a := 0) (b := 0) (t := q.1) (q := q) le_rfl (fun x _ i => hA _ i)
    hφ (hA q) contDiffAt_const
  exact ⟨hpot.1,hpot.2.2.1⟩

theorem gaugeHelicity_divergence (χ : Helicity.ScalarField) (B : Helicity.VectorField)
    (q : Helicity.SpaceTime) (hχ : DifferentiableAt ℝ χ q)
    (hB : ∀ i, DifferentiableAt ℝ (B i) q) (hdiv : Helicity.div B q = 0) :
    Helicity.dot (Helicity.grad χ) B q = Helicity.div (fun i => χ * B i) q := by
  have h (i : Fin 3) : Helicity.spacePartial i (χ * B i) q =
      Helicity.spacePartial i χ q * B i q + χ q * Helicity.spacePartial i (B i) q := by
    simp [Helicity.directional, fderiv_mul hχ (hB i), mul_comm, add_comm]
  unfold Helicity.dot Helicity.grad Helicity.div at *
  simp only [Pi.add_apply] at hdiv
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [h 0,h 1,h 2]
  linear_combination -χ q * hdiv

theorem helicityMap_scaleSq {R : Type*} [CommRing R] (a : R) (u vorticity : Fin 3 → R) :
    (a • u) ⬝ᵥ (a • vorticity) = a^2 * (u ⬝ᵥ vorticity) := by
  simp [dotProduct,Fin.sum_univ_three]
  ring

theorem clebsch_helicity_pointwise {R : Type*} [CommRing R]
    (a : R) (gradLabel gradPartner gradGauge : Fin 3 → R) :
    (a • gradPartner + gradGauge) ⬝ᵥ (gradLabel ⨯₃ gradPartner) =
      gradGauge ⬝ᵥ (gradLabel ⨯₃ gradPartner) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

end
end SST.Penrose.EulerPotentials
