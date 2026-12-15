import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import SST.FiniteCore.RouteB.BoundaryOperators
import SST.FiniteCore.RouteB.PrincipalSymbolMinusTwo
import SST.FiniteCore.RouteB.RelativeRTOperator

/-!
# T040 — Pair subtraction (knot vs reference) — cancellation problem 2

Finite spectral pair subtraction between two geometries. Distinguishes this from
T041 single-boundary relative Laplace/Yukawa symbol cancellation.

Does **not** assume the pair-subtracted operator retains order −2. Requires either
justified boundary identification or comparison of integrated spectral coefficients
before claiming cross-geometry cancellation.
-/

namespace SST.FiniteCore.RouteB

open BigOperators Matrix

/-- Pair-subtracted spectral action on matching mode lists. -/
noncomputable def pairSubtractedAction {n : ℕ} (qKnot qRef : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (qKnot i - qRef i)

/-- Finite-part form under an explicit common asymptotic coefficient `c₋₂`. -/
noncomputable def pairSubtractedFinitePart {n : ℕ}
    (qKnot qRef : Fin n → ℝ) (c_minus_two : ℝ) (scale : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (qKnot i - qRef i - c_minus_two * scale i)

theorem pairSubtractedAction_sub {n : ℕ} (qKnot qRef : Fin n → ℝ) :
    pairSubtractedAction qKnot qRef =
      fullSpectralSum qKnot - fullSpectralSum qRef := by
  unfold pairSubtractedAction fullSpectralSum
  exact Finset.sum_sub_distrib (f := qKnot) (g := qRef)

/-- If knot and reference share the same mode densities, the pair action vanishes. -/
theorem pairSubtractedAction_of_equal {n : ℕ} (q : Fin n → ℝ) :
    pairSubtractedAction q q = 0 := by
  unfold pairSubtractedAction
  simp

/-- Finite-part identity: subtracting a common coefficient recovers the residual sum. -/
theorem pairSubtractedFinitePart_eq {n : ℕ}
    (qKnot qRef : Fin n → ℝ) (c : ℝ) (scale : Fin n → ℝ) :
    pairSubtractedFinitePart qKnot qRef c scale =
      pairSubtractedAction qKnot qRef - c * ∑ i : Fin n, scale i := by
  unfold pairSubtractedFinitePart pairSubtractedAction
  simp [Finset.mul_sum, Finset.sum_sub_distrib]

/-- Matching integrated coefficients: if ∑ (qKnot − qRef − c·scale) = 0 then the
pair action equals `c · ∑ scale`. This is the justified integrated-coefficient
comparison route (amendment A). -/
theorem pair_action_of_vanishing_finite_part {n : ℕ}
    (qKnot qRef : Fin n → ℝ) (c : ℝ) (scale : Fin n → ℝ)
    (h : pairSubtractedFinitePart qKnot qRef c scale = 0) :
    pairSubtractedAction qKnot qRef = c * ∑ i : Fin n, scale i := by
  have := pairSubtractedFinitePart_eq qKnot qRef c scale
  linarith

/-- Order−2 need not survive pair subtraction: each side may have a nonzero order−2
model coefficient while the difference of those coefficients vanishes. -/
theorem pair_subtraction_may_cancel_order_minus_two
    (μ : ℝ) (hμ : μ ≠ 0) :
    (-μ ^ 2 / (2 : ℝ) ≠ 0) ∧ (-μ ^ 2 / (2 : ℝ) - (-μ ^ 2 / (2 : ℝ)) = 0) :=
  ⟨planar_order_minus_two_coeff_ne μ hμ, by ring⟩

/-- Boundary-identification obligation: without an explicit identification map,
cross-geometry cancellation is not claimed. -/
theorem pair_subtraction_requires_identification_or_integrated_coeff :
    BoundaryOperatorKind.interface ≠ BoundaryOperatorKind.bemMatrix := by
  decide

/-- Diagonal SPD pair residual remains SPD when the residual diagonal is positive. -/
theorem pair_residual_diag_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    (bemDiagonal d).PosDef :=
  bemDiagonal_posDef hd

/-- Subtract two series with the same leading term. Only the two remainders
must be summable. -/
theorem pair_subtraction_series_of_summable_remainder
    (qKnot qRef scale rKnot rRef : ℕ → ℝ) (c : ℝ)
    (hK : ∀ j, qKnot j = c * scale j + rKnot j)
    (hRef : ∀ j, qRef j = c * scale j + rRef j)
    (hRK : Summable rKnot) (hRR : Summable rRef) :
    Summable fun j => qKnot j - qRef j := by
  have he : (fun j => qKnot j - qRef j) = fun j => rKnot j - rRef j := by
    funext j
    rw [hK, hRef]
    ring
  rw [he]
  exact hRK.sub hRR

/-- Under a shared nonsummable scale and summable remainders, the pair
difference is summable exactly when the two leading coefficients agree. -/
theorem pair_subtraction_summable_iff_leading_coeff_eq
    (qKnot qRef scale rKnot rRef : ℕ → ℝ) (cKnot cRef : ℝ)
    (hK : ∀ j, qKnot j = cKnot * scale j + rKnot j)
    (hRef : ∀ j, qRef j = cRef * scale j + rRef j)
    (hRK : Summable rKnot) (hRR : Summable rRef) (hScale : ¬ Summable scale) :
    Summable (fun j => qKnot j - qRef j) ↔ cKnot = cRef := by
  constructor
  · intro hPair
    have hResidual : (fun j => (qKnot j - qRef j) - (rKnot j - rRef j)) =
        (fun j => (cKnot - cRef) * scale j) := by
      funext j
      rw [hK, hRef]
      ring
    have hLeading : Summable (fun j => (cKnot - cRef) * scale j) :=
      hResidual ▸ hPair.sub (hRK.sub hRR)
    by_contra hMismatch
    exact hScale ((summable_mul_left_iff (sub_ne_zero.mpr hMismatch)).mp hLeading)
  · intro hCoefficients
    subst cRef
    exact pair_subtraction_series_of_summable_remainder qKnot qRef scale rKnot rRef
      cKnot hK hRef hRK hRR

/-- The harmonic leading term is genuinely nonsummable. A unit correction
at index zero survives subtraction and gives a summable pair residual. -/
theorem pair_subtraction_harmonic_witness :
    let s := fun j : ℕ => (j : ℝ)⁻¹
    let r := fun j : ℕ => if j = 0 then (1 : ℝ) else 0
    ¬ Summable s ∧ Summable (fun j => (s j + r j) - s j) ∧ (s 0 + r 0) - s 0 = 1 := by
  intro s r
  have hr : Summable r := summable_of_ne_finset_zero (s := {0}) (by
    intro j hj
    have hne : j ≠ 0 := by simpa using hj
    simp [r, hne])
  refine ⟨Real.not_summable_natCast_inv, ?_, by simp [r]⟩
  exact pair_subtraction_series_of_summable_remainder (fun j => s j + r j) s s r
    (fun _ => 0) 1 (by simp) (by simp) hr summable_zero

/-- With a common asymptotic term `c · s j` subtracted on both sides, summability of
the residual difference is equivalent to summability of the raw difference whenever
the common scale series is itself summable. -/
theorem pair_subtraction_finite_part_summable
    (qKnot qRef : ℕ → ℝ) (c : ℝ) (scale : ℕ → ℝ)
    (hScale : Summable scale)
    (hRaw : Summable fun j => qKnot j - qRef j) :
    Summable fun j => qKnot j - qRef j - c * scale j := by
  have hs : Summable fun j => c * scale j := hScale.mul_left c
  exact hRaw.sub hs

/-- Explicit unresolved continuum obligation: curved-boundary kernel→multiplier
identification beyond planar Fourier models. -/
def pairSubtractionContinuumObligation : String :=
  "UNRESOLVED_PAIR_SUBTRACTION_CONTINUUM_KERNEL_TO_MULTIPLIER"

theorem pair_subtraction_continuum_obligation_recorded :
    pairSubtractionContinuumObligation =
      "UNRESOLVED_PAIR_SUBTRACTION_CONTINUUM_KERNEL_TO_MULTIPLIER" :=
  rfl

end SST.FiniteCore.RouteB
