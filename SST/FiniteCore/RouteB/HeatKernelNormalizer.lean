import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import SST.FiniteCore.BEMScaleCovariance
import SST.FiniteCore.RouteB.BoundaryOperators
import SST.FiniteCore.RouteB.PrincipalSymbolMinusTwo

/-!
# T042 — Heat-kernel / normalizer law + abstract F_M telescoping counterexample

Dimensionless diagonal spectral benchmark:

- `r_j = √j`
- `q_j = -½ log(1 + 1/j)`
- `F_M = -∑_{j=1}^M q_j = ½ log(M+1)`

Order−2 asymptotics alone do **not** imply linear mode extensivity or `M·L²`.

Abstract spectral counterexample (not trefoil BEM). Historical
`FAIL_NOT_ENOUGH_KNOTS` vs five-knot ML³-over-ML² diagnostic remain narrative labels.
`routeB_normalizer` stays definitional; physical ID UNRESOLVED.
-/

namespace SST.FiniteCore.RouteB

open BigOperators Real Finset Filter Topology

/-- Abstract benchmark radii `r_j = √j`. -/
noncomputable def benchmarkRadius (j : ℕ) : ℝ := Real.sqrt (j : ℝ)

/-- Abstract benchmark densities `q_j = -½ log(1 + 1/j)` (meaningful for `j ≥ 1`). -/
noncomputable def benchmarkDensity (j : ℕ) : ℝ :=
  -(1 / 2) * Real.log (1 + (1 : ℝ) / j)

/-- Partial spectral action `F_M = -∑_{j=1}^M q_j`. -/
noncomputable def benchmarkAction (M : ℕ) : ℝ :=
  -∑ j ∈ Icc 1 M, benchmarkDensity j

theorem benchmarkDensity_telescoping_term (j : ℕ) (hj : 0 < j) :
    -benchmarkDensity j = (1 / 2) * (Real.log (j + 1 : ℝ) - Real.log (j : ℝ)) := by
  unfold benchmarkDensity
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have : (1 : ℝ) + 1 / j = (j + 1) / j := by field_simp [hj0]
  rw [this, Real.log_div (by positivity) hj0]
  ring

theorem sum_log_telescope (M : ℕ) :
    ∑ j ∈ Icc 1 M, (Real.log (j + 1 : ℝ) - Real.log (j : ℝ)) =
      Real.log (M + 1 : ℝ) - Real.log 1 := by
  induction M with
  | zero =>
    simp [Real.log_one]
  | succ M ih =>
    by_cases hM : M = 0
    · subst hM
      simp [Real.log_one]
    · have h1M : (1 : ℕ) ≤ M := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hM)
      rw [sum_Icc_succ_top (Nat.le_succ_of_le h1M), ih]
      simp [Nat.cast_succ]

/-- Exact telescoping identity `F_M = ½ log(M+1)`. -/
theorem benchmarkAction_eq (M : ℕ) :
    benchmarkAction M = (1 / 2) * Real.log ((M + 1 : ℕ) : ℝ) := by
  unfold benchmarkAction
  have hsum :
      -∑ j ∈ Icc 1 M, benchmarkDensity j =
        ∑ j ∈ Icc 1 M, -benchmarkDensity j := by
    simp [sum_neg_distrib]
  rw [hsum]
  have hterms :
      ∑ j ∈ Icc 1 M, -benchmarkDensity j =
        ∑ j ∈ Icc 1 M, (1 / 2) * (Real.log (j + 1 : ℝ) - Real.log (j : ℝ)) := by
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    exact benchmarkDensity_telescoping_term j (Nat.succ_le_iff.mp hj1)
  rw [hterms, ← mul_sum, sum_log_telescope, Real.log_one, sub_zero]
  simp [Nat.cast_add, Nat.cast_one]

/-- Order−2 asymptotics: `|j q_j + 1/2| ≤ 1/(4j)` for `j ≥ 1`. -/
theorem benchmarkDensity_order_minus_two (j : ℕ) (hj : 0 < j) :
    |(j : ℝ) * benchmarkDensity j + (1 : ℝ) / 2| ≤ (1 : ℝ) / (4 * j) := by
  have hr : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)
  have hq : benchmarkDensity j = planarRelativeSymbol 1 (Real.sqrt (j : ℝ)) := by
    unfold benchmarkDensity planarRelativeSymbol
    have : (1 : ℝ) ^ 2 / Real.sqrt (j : ℝ) ^ 2 = (1 : ℝ) / j := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [Nat.cast_ne_zero.mpr hj.ne']
    rw [this]
  rw [hq]
  have hbound := planarRelativeSymbol_order_minus_two_bound (1 : ℝ) (Real.sqrt (j : ℝ)) hr
  have hr2 : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  simpa [hr2, one_pow] using hbound

/-- Definitional Route-B normalizer is not derived from the abstract F_M law. -/
theorem routeB_normalizer_not_from_benchmark (M L : ℝ) :
    SST.FiniteCore.routeB_normalizer M L = M * L ^ 2 :=
  rfl

/-- Counterexample: `F_M` is logarithmic, not linear in `M`. -/
theorem benchmarkAction_not_linear_in_M :
    ¬ ∀ M : ℕ, benchmarkAction M = (M : ℝ) / 2 := by
  intro h
  have h1 := h 1
  have hExact : benchmarkAction 1 = (1 / 2) * Real.log 2 := by
    simpa using benchmarkAction_eq 1
  rw [hExact] at h1
  have : Real.log 2 = 1 := by
    have : (1 / 2 : ℝ) * Real.log 2 = (1 : ℝ) / 2 := by simpa using h1
    linarith
  have hExp := congrArg Real.exp this
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hExp
  have hne : Real.exp 1 ≠ 2 :=
    ne_of_gt (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
  exact hne hExp.symm

/-- Explicit sublinear bound: `|F_M| / M ≤ log(M+1)/(2M)` for `M ≥ 1`. -/
theorem benchmarkAction_div_M_bound (M : ℕ) (hM : 0 < M) :
    |benchmarkAction M / (M : ℝ)| ≤
      Real.log ((M + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpos : 0 ≤ benchmarkAction M := by
    rw [benchmarkAction_eq]
    positivity
  rw [abs_of_nonneg (div_nonneg hpos (Nat.cast_nonneg _)), benchmarkAction_eq]
  field_simp [hM0]
  ring_nf
  rfl

/-- Nonlinear counterexample excludes all constant-coefficient linear laws
`F_M = α M` for every fixed `α`. -/
theorem benchmarkAction_not_const_linear (α : ℝ) :
    ¬ ∀ M : ℕ, benchmarkAction M = α * (M : ℝ) := by
  intro h
  have h1 := h 1
  have h3 := h 3
  have e1 : benchmarkAction 1 = (1 / 2) * Real.log 2 := by
    simpa using benchmarkAction_eq 1
  have e3 : benchmarkAction 3 = (1 / 2) * Real.log 4 := by
    simpa using benchmarkAction_eq 3
  have hα : α = (1 / 2) * Real.log 2 := by
    have : (1 / 2 : ℝ) * Real.log 2 = α * (1 : ℝ) := by
      simpa [e1] using h1
    linarith
  have : (1 / 2 : ℝ) * Real.log 4 = α * (3 : ℝ) := by
    simpa [e3] using h3
  rw [hα] at this
  have hEq : Real.log 4 = 3 * Real.log 2 := by linarith
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    have : Real.log 4 = Real.log (2 * 2) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]; ring
  have : Real.log 2 = 0 := by linarith [hEq, hlog]
  have : (2 : ℝ) = 1 := by
    have hExp := congrArg Real.exp this
    rw [Real.exp_log (by norm_num), Real.exp_zero] at hExp
    exact hExp
  norm_num at this

/-- Sublinear asymptotics: `F_M / M → 0` as `M → ∞`. -/
theorem benchmarkAction_div_M_tendsto_zero :
    Tendsto (fun M : ℕ => benchmarkAction M / (M : ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogN : Tendsto (fun M : ℕ => Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))
      atTop (nhds 0) :=
    hlog.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  -- For M ≥ 1: |F_M/M| ≤ log(M+1)/(2M) ≤ log(M+1)/(M+1).
  have hform :
      (fun M : ℕ => |benchmarkAction M / (M : ℝ)|) ≤ᶠ[atTop]
        fun M : ℕ => Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : 0 < M := Nat.succ_le_iff.mp hM
    have hbound := benchmarkAction_div_M_bound M hMpos
    have hposlog : 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show (1 : ℕ) ≤ M + 1 by omega))
    have hden : (0 : ℝ) < (M + 1 : ℕ) := by exact_mod_cast Nat.succ_pos M
    have h2M' : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * M)
    have hratio : Real.log ((M + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) ≤
        Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hposlog hden h2M'
    exact le_trans hbound hratio
  have habs :
      Tendsto (abs ∘ fun M : ℕ => benchmarkAction M / (M : ℝ)) atTop (nhds 0) := by
    change Tendsto (fun M : ℕ => |benchmarkAction M / (M : ℝ)|) atTop (nhds 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlogN
      (Eventually.of_forall fun _ => abs_nonneg _) hform
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

/-- Historical diagnostic labels (narrative only; not Lean physical axioms). -/
def historicalInsufficientKnotFailure : String := "FAIL_NOT_ENOUGH_KNOTS"

def historicalFiveKnotML3Diagnostic : String := "FIVE_KNOT_ML3_OVER_ML2_DIAGNOSTIC"

theorem historical_diagnostics_distinct :
    historicalInsufficientKnotFailure ≠ historicalFiveKnotML3Diagnostic := by
  decide

/-- Physical length is distinct from dimensionless certified ropelength in the normalizer. -/
theorem physicalLength_ne_Lcert {aTube L_cert : ℝ} (ha : aTube ≠ 1 / 2)
    (hL : L_cert ≠ 0) :
    SST.FiniteCore.physicalLength aTube L_cert ≠ L_cert := by
  unfold SST.FiniteCore.physicalLength
  intro h
  have : (2 * aTube - 1) * L_cert = 0 := by linarith
  exact Or.elim (mul_eq_zero.mp this) (by intro; apply ha; linarith) hL

end SST.FiniteCore.RouteB
