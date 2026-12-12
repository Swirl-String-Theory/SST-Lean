import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import SST.FiniteCore.RouteB.BoundaryOperators

/-!
# T041 — Relative Laplace/Yukawa symbol / planar q₋₂ (cancellation problem 1)

Planar benchmark on a **single** boundary with

`q(r) = -½ log(1 + μ²/r²)`.

Proves the order−2 remainder

`0 ≤ q(r) + μ²/(2r²) ≤ μ⁴/(4r⁴)` (`r > 0`),

the scaled bound `|r² q + μ²/2| ≤ μ⁴/(4r²)`, and that `-μ²/2 ≠ 0` for `μ ≠ 0`.

Not a trefoil BEM spectrum; not geometry pair subtraction (T040).
-/

namespace SST.FiniteCore.RouteB

open Real Filter Topology

/-- Relative planar spectral density `q(r) = -½ log(1 + μ²/r²)`. -/
noncomputable def planarRelativeSymbol (μ r : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 + μ ^ 2 / r ^ 2)

/-- For `t ≥ 0`, `0 ≤ t - log(1+t) ≤ t²/2`. -/
theorem log_one_add_gap (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ t - Real.log (1 + t) ∧ t - Real.log (1 + t) ≤ t ^ 2 / 2 := by
  have h1t : 0 < 1 + t := by linarith
  have hlog_le : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos h1t
    linarith
  refine ⟨sub_nonneg.mpr hlog_le, ?_⟩
  have hlow : 2 * t / (t + 2) ≤ Real.log (1 + t) :=
    le_log_one_add_of_nonneg ht
  have hstep : t - Real.log (1 + t) ≤ t ^ 2 / (t + 2) := by
    have : t - 2 * t / (t + 2) = t ^ 2 / (t + 2) := by
      have hden : (t + 2 : ℝ) ≠ 0 := by linarith
      field_simp [hden]
      ring
    linarith [hlow]
  have hden : t ^ 2 / (t + 2) ≤ t ^ 2 / 2 := by
    refine div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num : (0 : ℝ) < 2) ?_
    linarith
  exact hstep.trans hden

/-- Explicit remainder: `0 ≤ q(r) + μ²/(2r²) ≤ μ⁴/(4r⁴)` for `r > 0`. -/
theorem planarRelativeSymbol_remainder (μ r : ℝ) (hr : 0 < r) :
    0 ≤ planarRelativeSymbol μ r + μ ^ 2 / (2 * r ^ 2) ∧
      planarRelativeSymbol μ r + μ ^ 2 / (2 * r ^ 2) ≤ μ ^ 4 / (4 * r ^ 4) := by
  unfold planarRelativeSymbol
  set t : ℝ := μ ^ 2 / r ^ 2
  have ht0 : 0 ≤ t := by positivity
  have hgap := log_one_add_gap t ht0
  have hrew :
      -(1 / 2) * Real.log (1 + t) + μ ^ 2 / (2 * r ^ 2) =
        (1 / 2) * (t - Real.log (1 + t)) := by
    have : μ ^ 2 / (2 * r ^ 2) = t / 2 := by
      change μ ^ 2 / (2 * r ^ 2) = μ ^ 2 / r ^ 2 / 2; ring
    rw [this]; ring
  have hμ4 : μ ^ 4 / (4 * r ^ 4) = t ^ 2 / 4 := by
    change μ ^ 4 / (4 * r ^ 4) = (μ ^ 2 / r ^ 2) ^ 2 / 4
    ring
  rw [hrew, hμ4]
  constructor
  · have := hgap.1; positivity
  · have := hgap.2; nlinarith

/-- Scaled remainder bound. -/
theorem planarRelativeSymbol_order_minus_two_bound (μ r : ℝ) (hr : 0 < r) :
    |r ^ 2 * planarRelativeSymbol μ r + μ ^ 2 / 2| ≤ μ ^ 4 / (4 * r ^ 2) := by
  have h := planarRelativeSymbol_remainder μ r hr
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  set s : ℝ := planarRelativeSymbol μ r + μ ^ 2 / (2 * r ^ 2)
  have hrew : r ^ 2 * planarRelativeSymbol μ r + μ ^ 2 / 2 = r ^ 2 * s := by
    unfold s; field_simp [hr2.ne']
  have hnonneg : 0 ≤ r ^ 2 * s := mul_nonneg hr2.le h.1
  rw [hrew, abs_of_nonneg hnonneg]
  have hs : s ≤ μ ^ 4 / (4 * r ^ 4) := h.2
  have := mul_le_mul_of_nonneg_left hs hr2.le
  refine this.trans_eq ?_
  field_simp [hr2.ne']

theorem planar_order_minus_two_coeff_ne (μ : ℝ) (hμ : μ ≠ 0) :
    -μ ^ 2 / (2 : ℝ) ≠ 0 := by
  intro h
  have : μ ^ 2 = 0 := by
    have h' : μ ^ 2 / 2 = 0 := by linarith
    exact (div_eq_zero_iff.mp h').resolve_right (by norm_num)
  exact hμ (sq_eq_zero_iff.mp this)

/-- Planar single-boundary symbol analysis is not geometry pair subtraction. -/
theorem planar_symbol_not_pair_subtraction :
    BoundaryOperatorKind.singleLayer ≠ BoundaryOperatorKind.bemMatrix := by
  decide

/-- Asymptotic limit: `r² q(r) → -μ²/2` as `r → ∞`. -/
theorem planarRelativeSymbol_tendsto_order_minus_two (μ : ℝ) :
    Tendsto (fun r : ℝ => r ^ 2 * planarRelativeSymbol μ r) atTop
      (nhds (-μ ^ 2 / 2)) := by
  have hclose :
      Tendsto (fun r : ℝ => r ^ 2 * planarRelativeSymbol μ r + μ ^ 2 / 2) atTop
        (nhds 0) := by
    have hle :
        (fun r : ℝ => |r ^ 2 * planarRelativeSymbol μ r + μ ^ 2 / 2|) ≤ᶠ[atTop]
          fun r : ℝ => μ ^ 4 / (4 * r ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact planarRelativeSymbol_order_minus_two_bound μ r hr
    have hinv : Tendsto (fun r : ℝ => (r : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have hsq : Tendsto (fun r : ℝ => ((r : ℝ)⁻¹) ^ 2) atTop (nhds 0) := by
      simpa [pow_two] using hinv.mul hinv
    have hupper : Tendsto (fun r : ℝ => μ ^ 4 / (4 * r ^ 2)) atTop (nhds 0) := by
      convert hsq.const_mul (μ ^ 4 / 4) using 1
      · ext r; ring
      · simp
    have habs :
        Tendsto (abs ∘ fun r : ℝ => r ^ 2 * planarRelativeSymbol μ r + μ ^ 2 / 2)
          atTop (nhds 0) := by
      change Tendsto (fun r => |r ^ 2 * planarRelativeSymbol μ r + μ ^ 2 / 2|)
        atTop (nhds 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hupper (Eventually.of_forall fun _ => abs_nonneg _) hle
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  -- f + μ²/2 → 0 iff f → -μ²/2
  have hsub :
      Tendsto (fun r : ℝ =>
        (r ^ 2 * planarRelativeSymbol μ r) - (-μ ^ 2 / 2)) atTop (nhds 0) := by
    convert hclose using 1
    ext r; ring
  exact tendsto_sub_nhds_zero_iff.1 hsub

/-- Connection to T038 multipliers:
`q(r) = log(Yukawa_SL(μ,r) / Laplace_SL(r))`. -/
theorem planarRelativeSymbol_eq_log_yukawa_over_laplace (μ r : ℝ) (hr : 0 < r) :
    planarRelativeSymbol μ r =
      Real.log (planarYukawaSL_multiplier μ r / planarLaplaceSL_multiplier r) := by
  unfold planarRelativeSymbol planarLaplaceSL_multiplier planarYukawaSL_multiplier
  have hr0 : r ≠ 0 := hr.ne'
  have hsqrt : 0 < Real.sqrt (r ^ 2 + μ ^ 2) := by positivity
  simp only [abs_of_pos hr]
  have hratio :
      (2 * Real.sqrt (r ^ 2 + μ ^ 2))⁻¹ / (2 * r)⁻¹ =
        r / Real.sqrt (r ^ 2 + μ ^ 2) := by
    field_simp [hr0, hsqrt.ne']
  rw [hratio]
  have hfactor : Real.sqrt (r ^ 2 + μ ^ 2) = r * Real.sqrt (1 + μ ^ 2 / r ^ 2) := by
    have : r ^ 2 + μ ^ 2 = r ^ 2 * (1 + μ ^ 2 / r ^ 2) := by field_simp [hr0]
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have : r / Real.sqrt (r ^ 2 + μ ^ 2) = (Real.sqrt (1 + μ ^ 2 / r ^ 2))⁻¹ := by
    rw [hfactor]
    field_simp [hr0, (by positivity : 0 < Real.sqrt (1 + μ ^ 2 / r ^ 2)).ne']
  rw [this, Real.log_inv, Real.log_sqrt (by positivity)]
  ring

end SST.FiniteCore.RouteB
