import SST.FiniteCore.BiotSavartAsymptotics
import SST.FiniteCore.TargetFreeRadius

/-!
# T035 — Continuum remainder absolute bound and conditional derivative package

The hard chord cutoff in `BSFilament.normalizedEnergy` is not automatically
differentiable in the radius. This module:

1. Names the T023 continuum log remainder and records its absolute bound.
2. Packages an **admissible** derivative hypothesis on a positive open interval
   (or on `(0, ∞)`) that is strong enough to feed `targetFree_continuum_shift`.
3. Does **not** claim to construct `|R'|` from the hard-cutoff Biot–Savart kernel.

Constructing a concrete `|R'| ≤ ε` for `BSFilament` (smoothed cutoff or free-boundary
analysis) remains an unresolved obligation.
-/

namespace SST.FiniteCore

open Set
open scoped NNReal

noncomputable section

variable {L : ℝ} {K : ℝ≥0}

namespace BSFilament

/-- Continuum exterior remainder relative to the Option B / T023 log law. -/
def continuumLogRemainder (G : BSFilament L K) (a : ℝ) : ℝ :=
  G.normalizedEnergy a - 1 / (4 * Real.pi) * Real.log (L / a)

/-- Absolute T023 remainder bound, restated on the named continuum remainder. -/
theorem continuumLogRemainder_abs_bound (G : BSFilament L K) {a h d : ℝ}
    (ha : 0 < a) (hah : 2 * a ≤ h) (hhL : h ≤ L / 2) (hd : 0 < d)
    (hK : (K : ℝ) * h ≤ 1 / 2) (hsep : G.Separated h d) :
    |G.continuumLogRemainder a| ≤ errorBound L K h d / (4 * Real.pi) := by
  simpa [continuumLogRemainder] using
    G.normalizedEnergy_log_remainder ha hah hhL hd hK hsep

/-- Uniform absolute remainder envelope on the admissible cutoff window
`0 < 2a ≤ h` (the T023 finite-cutoff regime). -/
def continuumRemainderEnvelope (L K h d : ℝ) : ℝ :=
  errorBound L K h d / (4 * Real.pi)

theorem continuumRemainderEnvelope_nonneg {L K h d : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hh : 0 < h) (hd : 0 < d) :
    0 ≤ continuumRemainderEnvelope L K h d := by
  unfold continuumRemainderEnvelope errorBound
  positivity

end BSFilament

/-- Hypothesis package for a radius-derivative bound on a normalized remainder.
This is the missing input to `targetFree_continuum_shift`; it is not discharged
for the hard-cutoff Biot–Savart energy in this tranche. -/
structure AdmissibleRemainderDerivative (R R' : ℝ → ℝ) (ε aLo aHi : ℝ) : Prop where
  pos_lo : 0 < aLo
  lo_lt_hi : aLo < aHi
  has_deriv : ∀ y, y ∈ Ioo aLo aHi → HasDerivAt R (R' y) y
  deriv_bound : ∀ y, y ∈ Ioo aLo aHi → |R' y| ≤ ε

/-- On the whole positive axis: differentiable remainder with uniform `|R'| ≤ ε`. -/
structure GlobalRemainderDerivative (R R' : ℝ → ℝ) (ε : ℝ) : Prop where
  has_deriv : ∀ y, 0 < y → HasDerivAt R (R' y) y
  deriv_bound : ∀ y, 0 < y → |R' y| ≤ ε

/-- T035→T024 bridge: a global derivative bound feeds the existing stationary-shift lemma. -/
theorem global_remainder_deriv_implies_stationary_shift {B ell ε : ℝ}
    {R R' : ℝ → ℝ} (hPack : GlobalRemainderDerivative R R' ε) {y : ℝ} (hy : 0 < y)
    (hStat : deriv (fun z => normalizedEnergy optionB_logCoefficient B ell z + R z) y = 0) :
    |y - 1 / (2 * Real.pi)| ≤ ε / Real.pi :=
  targetFree_continuum_shift hPack.has_deriv hPack.deriv_bound hy hStat

/-- Absolute-remainder + T034 route: the T023 envelope alone controls global
minimizers without needing `|R'|`. -/
theorem continuum_envelope_minimizer_shift {B ell δ : ℝ} (hδ : 0 ≤ δ) {R : ℝ → ℝ}
    (hR : ∀ z, 0 < z → |R z| ≤ δ) {y : ℝ} (hy : 0 < y)
    (hMin : IsMinOn (fun z => normalizedEnergy optionB_logCoefficient B ell z + R z)
      (Ioi 0) y) :
    |y - 1 / (2 * Real.pi)| ≤ 2 * Real.sqrt (δ / Real.pi) :=
  targetFree_global_minimizer_shift hδ hR hy hMin

/-- Combining an admissible local derivative package with a stationary point inside
the open interval yields the T024 shift bound. Uses only the local package at `y`
(no redundant global `|R'|` hypotheses). The package itself must still be supplied
by analysis of a smoothed or free-boundary Biot–Savart model — the hard chord cutoff
does **not** construct `|R'|`. -/
theorem admissible_remainder_deriv_implies_stationary_shift {B ell ε aLo aHi : ℝ}
    {R R' : ℝ → ℝ} (hPack : AdmissibleRemainderDerivative R R' ε aLo aHi)
    {y : ℝ} (hy : y ∈ Ioo aLo aHi)
    (hStat : deriv (fun z => normalizedEnergy optionB_logCoefficient B ell z + R z) y = 0) :
    |y - 1 / (2 * Real.pi)| ≤ ε / Real.pi :=
  targetFree_continuum_shift_at (lt_trans hPack.pos_lo hy.1)
    (hPack.has_deriv y hy) (hPack.deriv_bound y hy) hStat

end
end SST.FiniteCore
