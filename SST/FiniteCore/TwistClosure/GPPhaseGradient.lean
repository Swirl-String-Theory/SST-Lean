import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# T052 — GP phase gradient energy parity

Evenness of defined GP longitudinal-gradient energy in the phase-gradient
parameter `k`, evenness of `inf` on identical admissible sets, and conditional
Hessian parity. The parameter `k` is **not** the physical twist `q`; no claim
`w_⊥ = 1`.
-/

namespace SST.FiniteCore.TwistClosure

/-- GP longitudinal phase-gradient energy density model: `½ w L k²`. -/
noncomputable def gpPhaseGradientEnergy (w L : ℝ) (k : ℝ) : ℝ :=
  (w * L / 2) * k ^ 2

/-- Evenness in the phase-gradient parameter `k`. -/
theorem gpPhaseGradientEnergy_even (w L k : ℝ) :
    gpPhaseGradientEnergy w L (-k) = gpPhaseGradientEnergy w L k := by
  simp [gpPhaseGradientEnergy]

/-- Nonnegativity when weight and length are nonnegative. -/
theorem gpPhaseGradientEnergy_nonneg {w L : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) (k : ℝ) :
    0 ≤ gpPhaseGradientEnergy w L k := by
  unfold gpPhaseGradientEnergy
  positivity

/-- Admissible set for `k` (symmetric about zero). -/
def admissiblePhaseGradients (K : ℝ) : Set ℝ :=
  Set.Icc (-K) K

theorem admissiblePhaseGradients_neg {K k : ℝ} (hk : k ∈ admissiblePhaseGradients K) :
    -k ∈ admissiblePhaseGradients K := by
  simp only [admissiblePhaseGradients, Set.mem_Icc] at hk ⊢
  constructor <;> linarith

/-- Infimum of an even objective on a centrally symmetric admissible set is unchanged
when the objective is replaced by its `k ↦ -k` pullback. -/
theorem inf_even_objective_on_symmetric
    (K : ℝ) (f : ℝ → ℝ) (hf : ∀ k, f (-k) = f k) :
    sInf (f '' admissiblePhaseGradients K) =
      sInf ((fun k => f (-k)) '' admissiblePhaseGradients K) := by
  have himg : (fun k => f (-k)) '' admissiblePhaseGradients K =
      f '' admissiblePhaseGradients K := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, (hf k).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, hf k⟩
  rw [himg]

/-- First derivative of `½ w L k²` is `w L k`. -/
theorem hasDerivAt_gpPhaseGradientEnergy (w L k : ℝ) :
    HasDerivAt (gpPhaseGradientEnergy w L) (w * L * k) k := by
  -- Write as const * (·)^2 with const = w*L/2; derivative is const * 2k = w*L*k.
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * k) k := by
    simpa [pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 k
  have hmul :
      HasDerivAt (fun t : ℝ => (w * L / 2) * t ^ 2) ((w * L / 2) * (2 * k)) k :=
    hpow.const_mul (w * L / 2)
  have hval : (w * L / 2) * (2 * k) = w * L * k := by ring
  rw [hval] at hmul
  exact hmul

/-- Conditional Hessian parity: second derivative equals `w L`, independent of sign of `k`. -/
theorem gpPhaseGradient_hessian (w L k : ℝ) :
    deriv (deriv (gpPhaseGradientEnergy w L)) k = w * L := by
  have h1 : deriv (gpPhaseGradientEnergy w L) = fun t => w * L * t := by
    funext t
    exact (hasDerivAt_gpPhaseGradientEnergy w L t).deriv
  have h2 : HasDerivAt (fun t : ℝ => w * L * t) (w * L) k := by
    simpa using (hasDerivAt_id k).const_mul (w * L)
  rw [h1]
  exact h2.deriv

/-- Marker that GP phase-gradient parameter is not identified with physical twist. -/
structure GPPhaseGradientParam where
  value : ℝ

structure PhysicalTwistParam where
  value : ℝ

/-- No identification `k = q` is assumed; a false alias hypothesis yields absurdity. -/
theorem gp_phase_not_twist (k : GPPhaseGradientParam) (q : PhysicalTwistParam)
    (hAlias : k.value = q.value → False) : ¬ k.value = q.value :=
  hAlias

/-!
## Unresolved / excluded

* Any claim that `w_⊥ = 1` by default.
* Identification of `k` with physical vortex twist `q`.
* Promotion into Fine Structure / α routes.
-/

end SST.FiniteCore.TwistClosure
