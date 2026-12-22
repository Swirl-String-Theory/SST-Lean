import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Exact checks for the draft-tube benchmark

Source: Gesla, Pitaval and Yim, arXiv:2612.21929v1. Decimal inputs
are exact rationals denoting the reported figures. An enclosure is
usable for sign certification only when a separate argument proves
that it contains the actual real observable.
-/

namespace Verification.DraftTubeBenchmark

structure Enclosure where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper

def Enclosure.Covers (bounds : Enclosure) (value : ℝ) : Prop :=
  (bounds.lower : ℝ) ≤ value ∧ value ≤ (bounds.upper : ℝ)

inductive GrowthSign where
  | growing
  | decaying
  | unresolved
  deriving DecidableEq

/-- This classifies the growth rate of one tracked mode. -/
def growthSign (bounds : Enclosure) : GrowthSign :=
  if 0 < bounds.lower then .growing
  else if bounds.upper < 0 then .decaying
  else .unresolved

theorem growthSign_growing_iff (bounds : Enclosure) :
    growthSign bounds = .growing ↔ 0 < bounds.lower := by
  by_cases hlo : 0 < bounds.lower
  · simp [growthSign, hlo]
  · by_cases hhi : bounds.upper < 0 <;> simp [growthSign, hlo, hhi]

theorem growing_sound {bounds : Enclosure} {σ : ℝ}
    (hcover : bounds.Covers σ) (h : growthSign bounds = .growing) : 0 < σ := by
  have hlo : (0 : ℝ) < (bounds.lower : ℝ) := by
    exact_mod_cast (growthSign_growing_iff bounds).mp h
  exact hlo.trans_le hcover.1

theorem decaying_sound {bounds : Enclosure} {σ : ℝ}
    (hcover : bounds.Covers σ) (h : growthSign bounds = .decaying) : σ < 0 := by
  have hhi : bounds.upper < 0 := by
    by_contra hn
    by_cases hlo : 0 < bounds.lower <;> simp [growthSign, hlo, hn] at h
  have hhi' : (bounds.upper : ℝ) < 0 := by exact_mod_cast hhi
  exact hcover.2.trans_lt hhi'

theorem growthSign_unresolved_iff (bounds : Enclosure) :
    growthSign bounds = .unresolved ↔ bounds.lower ≤ 0 ∧ 0 ≤ bounds.upper := by
  by_cases hlo : 0 < bounds.lower
  · simp [growthSign, hlo, not_le_of_gt hlo]
  · by_cases hhi : bounds.upper < 0
    · simp [growthSign, hlo, hhi, not_le_of_gt hhi]
    · simp [growthSign, hlo, hhi, le_of_not_gt hlo, le_of_not_gt hhi]

/-- Equation (30) excludes strictly smaller minimum outlet velocity. -/
def outletThreshold : ℚ := -0.02

def passesBackflowScreen (bounds : Enclosure) : Prop :=
  outletThreshold ≤ bounds.lower

def excludedByBackflow (bounds : Enclosure) : Prop :=
  bounds.upper < outletThreshold

theorem passesBackflowScreen_sound {bounds : Enclosure} {minimumOutletVelocity : ℝ}
    (hcover : bounds.Covers minimumOutletVelocity) (h : passesBackflowScreen bounds) :
    (outletThreshold : ℝ) ≤ minimumOutletVelocity := by
  have h' : (outletThreshold : ℝ) ≤ (bounds.lower : ℝ) := by
    exact_mod_cast (show outletThreshold ≤ bounds.lower from h)
  exact h'.trans hcover.1

theorem excludedByBackflow_sound {bounds : Enclosure} {minimumOutletVelocity : ℝ}
    (hcover : bounds.Covers minimumOutletVelocity) (h : excludedByBackflow bounds) :
    minimumOutletVelocity < (outletThreshold : ℝ) := by
  have h' : (bounds.upper : ℝ) < (outletThreshold : ℝ) := by
    exact_mod_cast (show bounds.upper < outletThreshold from h)
  exact hcover.2.trans_lt h'

/-- An enclosure crossing the screen threshold supports neither outlet decision. -/
theorem backflow_straddles_threshold (bounds : Enclosure)
    (hlo : bounds.lower < outletThreshold) (hhi : outletThreshold ≤ bounds.upper) :
    ¬ passesBackflowScreen bounds ∧ ¬ excludedByBackflow bounds :=
  ⟨not_le_of_gt hlo, not_lt_of_ge hhi⟩

namespace Reference

def reBelow : ℚ := 2340
def reAbove : ℚ := 2350
def growthBelow : ℚ := -0.00064353
def growthAbove : ℚ := 0.0018009
def reportedNeutralRe : ℚ := 2342.63

/-- Equation (20) evaluated with the published, rounded endpoint data. -/
def secantNeutralRe : ℚ :=
  reBelow - growthBelow * (reAbove - reBelow) / (growthAbove - growthBelow)

theorem reportedBracket :
    growthBelow < 0 ∧ 0 < growthAbove ∧ reBelow < secantNeutralRe ∧
      secantNeutralRe < reAbove := by
  norm_num [growthBelow, growthAbove, reBelow, reAbove, secantNeutralRe]

/-- Rounding consistency of the decimal printout, with half a unit in the last
printed place. It is not a bound on discretization error. -/
theorem reportedRounding :
    |secantNeutralRe - reportedNeutralRe| < 0.005 := by
  norm_num [secantNeutralRe, reportedNeutralRe, growthBelow, growthAbove, reBelow, reAbove]

end Reference

namespace FixedReScan

def scanRe : ℚ := 2500
def selectedNeutralRe : ℚ := 2303
def reportedMaximumGrowth : ℚ := 0.0546

theorem reportedOrdering :
    0 < reportedMaximumGrowth ∧ selectedNeutralRe < Reference.reportedNeutralRe ∧
      Reference.reportedNeutralRe < scanRe := by
  norm_num [reportedMaximumGrowth, selectedNeutralRe, Reference.reportedNeutralRe, scanRe]

end FixedReScan

namespace Transient

def steadyProbeRe : ℚ := 1500
def periodicProbeRe : ℚ := 1600
def frequencyComparisonRe : ℚ := 2000
def linearNeutralRe : ℚ := 1519.5
def fittedNeutralRe : ℚ := 1522.2
def fftAngularFrequency : ℚ := 0.9294
def linearAngularFrequency : ℚ := 0.9202
def timeStep : ℚ := 0.05
def sampleStride : ℕ := 10
def fftWindowLength : ℚ := 1000

theorem reportedThresholdOrdering :
    steadyProbeRe < linearNeutralRe ∧ linearNeutralRe < periodicProbeRe ∧
      periodicProbeRe < frequencyComparisonRe := by
  norm_num [steadyProbeRe, linearNeutralRe, periodicProbeRe, frequencyComparisonRe]

theorem reportedThresholdDifference : fittedNeutralRe - linearNeutralRe = 2.7 := by
  norm_num [fittedNeutralRe, linearNeutralRe]

theorem reportedFrequencyDifference :
    |fftAngularFrequency - linearAngularFrequency| = 0.0092 := by
  norm_num [fftAngularFrequency, linearAngularFrequency]

theorem fftSamplingArithmetic :
    (sampleStride : ℚ) * timeStep = 0.5 ∧
      fftWindowLength / ((sampleStride : ℚ) * timeStep) = 2000 := by
  norm_num [sampleStride, timeStep, fftWindowLength]

end Transient

end Verification.DraftTubeBenchmark
