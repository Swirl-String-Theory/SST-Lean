import SST.FiniteCore.BiotSavartMoments
import SST.FiniteCore.CurrentMoment
import SST.Relativity.Rapidity

/-!
# RC10 P5: Classical Impulses, Presymplectic KKS 2-Form & Spin-½ Boundary (`PO-S4-MOM-01` / `T058` / `T081`)

Connects Story P5 (`story05_impulse_action_spin.plan.md`) directly to:
- **PO-S4-MOM-01** (`SST.FiniteCore.BiotSavartMoments`): integrability of compactly
  supported hydrodynamic linear and angular impulses;
- **T047 / T049**: origin-shift transformation laws (`P_hd` is strictly origin-invariant
  when `∫ ω = 0`, while `J_hd` transforms explicitly) and degeneracy of the
  Marsden–Weinstein / Kirillov–Kostant–Souriau (KKS) presymplectic 2-form along
  vortex-line reparametrizations `η = f • ω`;
- **PO-S7-SP-01 / T081**: explicit separation of classical `J_hd` (integer winding,
  `SO(3)`) from quantum spin-½ (`SU(2)` double cover + `ħ` quantization).

Candidate registry proposal only (no `SST_T…` ID allocated here).
-/

namespace SST.Verification.ImpulseActionSpin

open FiniteCore MeasureTheory
open scoped InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

/-! ### 1. Classical Hydrodynamic Impulses & Origin-Shift Laws -/

/-- Classical hydrodynamic linear impulse `P_hd(ω) = ½ ∫ x × ω(x) dx` (unit density). -/
def hydroLinearImpulse (omega : E → E) : E :=
  (1 / 2 : ℝ) • ∫ x, ThinTube.cross x (omega x)

/-- Classical hydrodynamic angular impulse `J_hd(ω) = (-1/2) ∫ ‖x‖² ω(x) dx` (unit density). -/
def hydroAngularImpulse (omega : E → E) : E :=
  (-(1 / 2 : ℝ)) • ∫ x, ‖x‖ ^ 2 • omega x

/-- Exact origin-shift law for `P_hd`: shifting the reference point by `x₀`
changes `P_hd` by `-(1/2) (x₀ × ∫ ω)`. -/
theorem hydroLinearImpulse_origin_shift {omega : E → E}
    (hωc : Continuous omega) (hωs : HasCompactSupport omega) (x₀ : E) :
    (1 / 2 : ℝ) • ∫ x, ThinTube.cross (x - x₀) (omega x) =
      hydroLinearImpulse omega - (1 / 2 : ℝ) • ThinTube.cross x₀ (∫ x, omega x) := by
  have hint_xω := integrable_hydrodynamicImpulseDensity hωc hωs
  have hint_ω : Integrable omega := hωc.integrable_of_hasCompactSupport hωs
  have hint_x0ω : Integrable (fun x => ThinTube.cross x₀ (omega x)) :=
    (crossCLM x₀).integrable_comp hint_ω
  have hpt : (fun x => ThinTube.cross (x - x₀) (omega x)) =
      fun x => ThinTube.cross x (omega x) - ThinTube.cross x₀ (omega x) := by
    funext x
    change crossCLM (x - x₀) (omega x) = crossCLM x (omega x) - crossCLM x₀ (omega x)
    rw [map_sub, sub_apply]
  have hcomm : ∫ x, ThinTube.cross x₀ (omega x) = ThinTube.cross x₀ (∫ x, omega x) :=
    (crossCLM x₀).integral_comp_comm hint_ω
  rw [hpt, integral_sub hint_xω hint_x0ω, hcomm, smul_sub]
  rfl

/-- **Origin-invariance of `P_hd` for zero-mean vorticity (`∫ ω = 0`):**
Every compactly supported solenoidal vorticity satisfies `∫ ω = 0`, making `P_hd`
strictly independent of the spatial origin `x₀`. -/
theorem hydroLinearImpulse_origin_invariant_of_zero_mean {omega : E → E}
    (hωc : Continuous omega) (hωs : HasCompactSupport omega)
    (hzero : ∫ x, omega x = 0) (x₀ : E) :
    (1 / 2 : ℝ) • ∫ x, ThinTube.cross (x - x₀) (omega x) = hydroLinearImpulse omega := by
  rw [hydroLinearImpulse_origin_shift hωc hωs x₀, hzero]
  have hc0 : ThinTube.cross x₀ (0 : E) = 0 := (crossCLM x₀).map_zero
  rw [hc0, smul_zero, sub_zero]

/-- Exact origin-shift law for `J_hd`: shifting the reference point by `x₀` adds
`∫ ⟪x, x₀⟫ ω(x) - (1/2) ‖x₀‖² ∫ ω(x)` (explicitly quantifying origin dependence). -/
theorem hydroAngularImpulse_origin_shift {omega : E → E}
    (hωc : Continuous omega) (hωs : HasCompactSupport omega) (x₀ : E) :
    (-(1 / 2 : ℝ)) • ∫ x, ‖x - x₀‖ ^ 2 • omega x =
      hydroAngularImpulse omega + (∫ x, ⟪x, x₀⟫_ℝ • omega x) -
        ((1 / 2 : ℝ) * ‖x₀‖ ^ 2) • ∫ x, omega x := by
  have hint_sq := integrable_hydrodynamicAngularImpulseDensity hωc hωs
  have hint_ω : Integrable omega := hωc.integrable_of_hasCompactSupport hωs
  have hint_lin : Integrable (fun x => (2 * ⟪x, x₀⟫_ℝ) • omega x) := by
    have hinner : Continuous (fun x : E => ⟪x, x₀⟫_ℝ) :=
      Continuous.inner continuous_id continuous_const
    have hcont : Continuous (fun x : E => (2 * ⟪x, x₀⟫_ℝ) • omega x) :=
      (continuous_const.mul hinner).smul hωc
    exact hcont.integrable_of_hasCompactSupport (hωs.smul_left (f := fun x : E => 2 * ⟪x, x₀⟫_ℝ))
  have hint_c : Integrable (fun x => ‖x₀‖ ^ 2 • omega x) := hint_ω.smul (‖x₀‖ ^ 2)
  have hpt : (fun x => ‖x - x₀‖ ^ 2 • omega x) =
      fun x => (‖x‖ ^ 2 • omega x - (2 * ⟪x, x₀⟫_ℝ) • omega x) + ‖x₀‖ ^ 2 • omega x := by
    funext x
    rw [norm_sub_sq_real, add_smul, sub_smul]
  have hlin_eq : ∫ x, (2 * ⟪x, x₀⟫_ℝ) • omega x = (2 : ℝ) • ∫ x, ⟪x, x₀⟫_ℝ • omega x := by
    have h2 : (fun x => (2 * ⟪x, x₀⟫_ℝ) • omega x) = fun x => (2 : ℝ) • (⟪x, x₀⟫_ℝ • omega x) := by
      funext x; rw [mul_smul]
    rw [h2, integral_smul]
  have hint_sub : Integrable (fun x => ‖x‖ ^ 2 • omega x - (2 * ⟪x, x₀⟫_ℝ) • omega x) :=
    hint_sq.sub hint_lin
  rw [hpt, integral_add hint_sub hint_c, integral_sub hint_sq hint_lin,
    hlin_eq, integral_smul]
  unfold hydroAngularImpulse
  simp only [smul_add, smul_sub, smul_smul]
  module

/-! ### 2. Marsden–Weinstein / KKS Presymplectic 2-Form on the Isovortical Orbit -/

/-- Canonical Marsden–Weinstein / KKS presymplectic 2-form on tangent variations `η₁, η₂`
at vorticity `ω`: `Ω_ω(η₁, η₂) = ∫ ⟨ω(x), η₁(x) × η₂(x)⟩ dx`. -/
def kksForm (omega η₁ η₂ : E → E) : ℝ :=
  ∫ x, ⟪omega x, ThinTube.cross (η₁ x) (η₂ x)⟫_ℝ

private theorem cross_anticomm (u v : E) : ThinTube.cross u v = -ThinTube.cross v u := by
  ext i; fin_cases i <;>
    simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring

private theorem inner_cross_self_left (u v : E) : ⟪u, ThinTube.cross u v⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- **Exact skew-symmetry of the KKS presymplectic 2-form:**
`Ω_ω(η₁, η₂) = -Ω_ω(η₂, η₁)`. -/
theorem kksForm_skew (omega η₁ η₂ : E → E) :
    kksForm omega η₁ η₂ = -kksForm omega η₂ η₁ := by
  unfold kksForm
  have hpt : (fun x => ⟪omega x, ThinTube.cross (η₁ x) (η₂ x)⟫_ℝ) =
      fun x => -⟪omega x, ThinTube.cross (η₂ x) (η₁ x)⟫_ℝ := by
    funext x
    rw [cross_anticomm (η₁ x) (η₂ x), inner_neg_right]
  rw [hpt, integral_neg]

/-- **Exact degeneracy direction along vortex lines (`T047` reparametrization kernel):**
Any tangential variation `η₁(x) = f(x) • ω(x)` along the vortex lines lies in the
radical (kernel) of `Ω_ω`: `Ω_ω(f • ω, η₂) = 0` for every variation `η₂`. -/
theorem kksForm_degenerate_along_omega (omega η₂ : E → E) (f : E → ℝ) :
    kksForm omega (fun x => f x • omega x) η₂ = 0 := by
  unfold kksForm
  have hpt : (fun x => ⟪omega x, ThinTube.cross (f x • omega x) (η₂ x)⟫_ℝ) = fun _ => 0 := by
    funext x
    have hc : ThinTube.cross (f x • omega x) (η₂ x) = f x • ThinTube.cross (omega x) (η₂ x) := by
      change crossCLM (f x • omega x) (η₂ x) = _
      rw [map_smul, smul_apply]
      rfl
    rw [hc, real_inner_smul_right, inner_cross_self_left, mul_zero]
  rw [hpt, integral_zero]

/-! ### 3. Explicit Separation of Classical Impulse vs. Quantum Spin-½ (`PO-S7-SP-01` / `T081`) -/

/-- Explicit status record separating classical `J_hd` and `T081` rapidity/clock identities
from an independent derivation of quantum spin-½ (`SU(2)` double cover + `ħ` quantization). -/
def ClassicalImpulseImpliesQuantumSpinHalf : Prop := False

theorem classicalImpulse_does_not_claim_spinHalf : ¬ ClassicalImpulseImpliesQuantumSpinHalf :=
  fun h => h

end

end SST.Verification.ImpulseActionSpin
