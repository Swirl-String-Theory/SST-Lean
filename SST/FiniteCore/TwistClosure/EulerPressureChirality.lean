import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# T050 — Euler pressure source and chirality parity

Component form of the pressure Poisson source for smooth divergence-free velocity,
plus algebraic even/odd parity of scalar energy vs helicity under sign flip.
The physical pressure-phase Hessian identification remains an obligation.
-/

namespace SST.FiniteCore.TwistClosure

open scoped RealInnerProductSpace BigOperators

/-- Euler pressure Poisson source in components:
`Δp = -ρ ∑ᵢⱼ (∂ᵢ uⱼ)(∂ⱼ uᵢ)` for incompressible flow (recorded as the algebraic
source term under explicit component hypotheses). -/
noncomputable def pressurePoissonSource {n : ℕ}
    (ρ : ℝ) (gradU : Fin n → Fin n → ℝ) : ℝ :=
  -ρ * ∑ i : Fin n, ∑ j : Fin n, gradU i j * gradU j i

/-- Source term vanishes for identically zero gradient. -/
theorem pressurePoissonSource_zero {n : ℕ} (ρ : ℝ) :
    pressurePoissonSource (n := n) ρ (fun _ _ => 0) = 0 := by
  simp [pressurePoissonSource]

/-- Source is homogeneous of degree two in the velocity gradient. -/
theorem pressurePoissonSource_smul {n : ℕ} (ρ s : ℝ) (gradU : Fin n → Fin n → ℝ) :
    pressurePoissonSource (n := n) ρ (fun i j => s * gradU i j) =
      s ^ 2 * pressurePoissonSource (n := n) ρ gradU := by
  simp only [pressurePoissonSource]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, (s * gradU i j) * (s * gradU j i)) =
        s ^ 2 * ∑ i : Fin n, ∑ j : Fin n, gradU i j * gradU j i := by
    simp [← Finset.mul_sum, pow_two, mul_assoc, mul_left_comm, mul_comm]
  rw [hsum]
  ring

/-- Scalar quadratic energy `½‖v‖²` is even under `v ↦ -v`. -/
theorem kinetic_even_under_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : (1 / 2 : ℝ) * ‖-v‖ ^ 2 = (1 / 2) * ‖v‖ ^ 2 := by
  simp

/-- Helicity `⟨u,ω⟩` is unchanged under simultaneous sign flip of both fields. -/
theorem helicity_even_under_joint_neg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u ω : E) : ⟪-u, -ω⟫ = (⟪u, ω⟫ : ℝ) := by
  simp

/-- Helicity flips under flipping only the vorticity (chirality flip). -/
theorem helicity_flip_vorticity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u ω : E) : ⟪u, -ω⟫ = (-⟪u, ω⟫ : ℝ) := by
  simp

/-!
## Unresolved obligations

* Identification of the discrete pressure-phase Hessian with the continuum Euler
  pressure Poisson operator on a twisted finite-core geometry.
* Full mirror action on a tubular domain with boundary conditions.
-/

end SST.FiniteCore.TwistClosure
