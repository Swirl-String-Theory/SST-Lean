import SST.FiniteCore.CurrentMoment
import SST.FiniteCore.TorusAnomalyCoefficients

/-!
# RC10 P6: EM Coupling Independence Audit, `g = 1` No-Go & `T059` Anomaly Falsification

Connects Story P6 (`story06_independent_em_anomaly.plan.md`) directly to:
- **T058** (`SST.FiniteCore.CurrentMoment`): classical Bochner cross-moments, exact
  `g = 1` no-go for proportional currents, and exact correction-current criterion for `g ≠ 1`
  (including the `g = 2` Dirac benchmark);
- **T059 / T055** (`SST.FiniteCore.TorusAnomalyCoefficients`): exact rational falsification
  bound showing that under the target-calibrated `T059` identification `b² = (9/5)(α/π)`,
  the `(3,2)` scalar `O((α/π)²)` coefficient `-141/200` deviates from the QED benchmark
  `-0.328478965579` by more than `0.376` (`> 114%`);
- **T037 / T007 / T033**: explicit provenance classification distinguishing measured,
  geometrically assumed, independently derived, and target-calibrated inputs.

Candidate registry proposal only (no `SST_T…` ID allocated here).
-/

namespace SST.Verification.EmIndependenceAudit

open FiniteCore MeasureTheory

noncomputable section

local notation "E" => EulerSpace3

/-! ### 1. Provenance Classification (`T037` / `T007` / `T033` audit) -/

/-- Explicit input provenance tag for the P6 dependency-chain audit. -/
inductive InputProvenance
  | measured
  | geometricallyAssumed
  | independentlyDerived
  | targetCalibrated
  deriving DecidableEq, Repr

/-- Audit status for a candidate observable derivation. -/
inductive ClosureStatus
  | targetDependent
  | unresolved
  | falsified
  | independent
  deriving DecidableEq, Repr

/-- The `T059` leading-order identification `b² = (9/5)(α/π)` is `targetCalibrated`
whenever `α` is supplied as an external input rather than derived independently. -/
def t059LeadingIdentificationProvenance : InputProvenance := .targetCalibrated

def t059ClosureStatus : ClosureStatus := .targetDependent

/-! ### 2. `T058` Proportional-Current `g = 1` No-Go & `g = 2` Correction Criterion -/

/-- **No-go theorem for anomalous `g ≠ 1` under proportional current (`T058`):**
Any classical carrier with `M > 0`, `Q ≠ 0`, `L ≠ 0` and globally proportional charge
current `j = (Q / M) • p` a.e. cannot produce `g ≠ 1`. -/
theorem no_anomalous_g_of_proportional_current {μ : Measure E}
    {j p : E → E} {M Q g : ℝ}
    (hM : 0 < M) (hQ : Q ≠ 0) (hL : momentumAngularMoment μ p ≠ 0)
    (hProp : ∀ᵐ x ∂μ, j x = (Q / M) • p x)
    (hRelation : magneticCurrentMoment μ j = (g * Q / (2 * M)) • momentumAngularMoment μ p) :
    ¬ (g ≠ 1) := by
  intro hne
  exact hne (proportional_current_moment_g_eq_one hM hQ hL hProp hRelation)

/-- **Exact `g = 2` correction-current criterion (`T058`):**
Achieving the Dirac value `g = 2` requires the non-proportional correction current
`j_corr = j - (Q / M) • p` to carry a cross-moment equal to `(Q / M) • L` (matching the
orbital proportional current in magnitude and orientation). -/
theorem g_eq_two_iff_correction_moment_eq_orbital {μ : Measure E}
    {j p : E → E} {M Q : ℝ} (hM : 0 < M)
    (hj : Integrable (fun x => euclidCross x (j x)) μ)
    (hp : Integrable (fun x => euclidCross x (p x)) μ) :
    (magneticCurrentMoment μ j = (2 * Q / (2 * M)) • momentumAngularMoment μ p) ↔
      currentCrossMoment μ (fun x => j x - (Q / M) • p x) =
        (Q / M) • momentumAngularMoment μ p := by
  have h := currentCorrectionMoment_criterion (μ := μ) (j := j) (p := p) (M := M) (Q := Q)
    (g := 2) hM hj hp
  have h1 : (Q / M) * (2 - 1 : ℝ) = Q / M := by ring
  rwa [h1] at h

/-- **Necessary nonzero correction current for any `g ≠ 1` (`T058`):**
If `g ≠ 1`, `M > 0`, `Q ≠ 0`, `L ≠ 0`, and the moment relation holds, then the correction
current cross-moment must be strictly nonzero. -/
theorem correction_moment_ne_zero_of_g_ne_one {μ : Measure E}
    {j p : E → E} {M Q g : ℝ} (hM : 0 < M) (hQ : Q ≠ 0)
    (hL : momentumAngularMoment μ p ≠ 0) (hg : g ≠ 1)
    (hj : Integrable (fun x => euclidCross x (j x)) μ)
    (hp : Integrable (fun x => euclidCross x (p x)) μ)
    (hRel : magneticCurrentMoment μ j = (g * Q / (2 * M)) • momentumAngularMoment μ p) :
    currentCrossMoment μ (fun x => j x - (Q / M) • p x) ≠ 0 := by
  rw [(currentCorrectionMoment_criterion hM hj hp).mp hRel]
  have hcoef : (Q / M) * (g - 1) ≠ 0 :=
    mul_ne_zero (div_ne_zero hQ hM.ne') (sub_ne_zero.mpr hg)
  exact smul_ne_zero hcoef hL

/-! ### 3. Pre-Registered `T059` Second-Order Anomaly Falsification Bound -/

/-- Exact QED `C₂` rational benchmark pinned in `T059` (`-0.328478965579`). -/
def qedSecondOrderBenchmark : ℝ := -328478965579 / 1000000000000

/-- Exact `T059` conditional second-order coefficient (`-141/200 = -0.705`). -/
def t059SecondOrderCoeff : ℝ := -141 / 200

/-- **Kernel-verified falsification gap for the naive scalar `T059` `O((α/π)²)` coefficient:**
Under the target-calibrated `T059` identification `b² = (9/5)(α/π)`, the `(3,2)` scalar
coefficient `-141/200` misses the QED benchmark by strictly more than `376 / 1000`
(`> 114%` relative discrepancy), falsifying the standalone scalar `T059` ansatz at second order. -/
theorem t059_second_order_falsification_gap :
    (376 / 1000 : ℝ) < |t059SecondOrderCoeff - qedSecondOrderBenchmark| ∧
      (114 / 100 : ℝ) * |qedSecondOrderBenchmark| <
        |t059SecondOrderCoeff - qedSecondOrderBenchmark| := by
  unfold t059SecondOrderCoeff qedSecondOrderBenchmark
  norm_num

end

end SST.Verification.EmIndependenceAudit
