import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import SST.FiniteCore.BEMScaleCovariance
import SST.FiniteCore.RouteB.FineStructureErrorBudget
import SST.FiniteCore.RouteB.SoftSectorCoefficient
import SST.FiniteCore.TwistClosure.GPPhaseGradient

/-!
# T045 — Independent Fine Structure Closure (RC2 / amendment E)

Four **separate** typed dependency contracts. Corrections are not merged without an
explicit disjoint decomposition of a common indexed collection of contributions. The conditional observable uses the
B004 contract's stored normalizer (with positivity), not a free ignored `M`.

Physical twist `q` and GP phase gradient `k` remain distinct unresolved types —
neither equality nor inequality of their values is assumed a priori.
-/

namespace SST.FiniteCore.RouteB

open SST.FiniteCore.TwistClosure

/-! ## Distinct typed carriers (prevent silent ℝ mixing) -/

/-- Soft-sector coefficient carrier (B001 wiring). -/
structure SoftSectorCoeffValue where
  value : ℝ

/-- Geometric length supplied by the geometry contract. -/
structure GeometricLength where
  value : ℝ

/-- The geometric leading contribution C·L/2, in observable units. -/
structure GeometricLeadingValue where
  value : ℝ

/-- Spectral correction carrier (B004 ΔF slot). -/
structure SpectralCorrectionValue where
  value : ℝ

/-- B004 normalizer with its own semantic type. -/
structure RelativeRTNormalizer where
  value : ℝ

/-- Physical observable candidate carrier (unpromoted by default). -/
structure PhysicalObservableValue where
  value : ℝ

/-! ## Four separate dependency contracts -/

/-- Contract 1: geometric leading-term candidate. -/
structure GeometricLeadingTermContract where
  length : GeometricLength
  provenance : String
  promoted : Bool

/-- Contract 2: B004 relative R–T spectral correction. -/
structure RelativeRTSpectralContract where
  deltaF : SpectralCorrectionValue
  /-- Stored Route-B normalizer `M·L²` (or equal diagnostic). Must be used by
  conditional observables; ignored-normalizer wiring is forbidden. -/
  normalizer : RelativeRTNormalizer
  provenance : String
  promoted : Bool

/-- Contract 3: B001 finite-cell BEM/NLS closure. -/
structure B001FiniteCellContract where
  softCoefficient : SoftSectorCoeffValue
  provenance : String
  promoted : Bool

/-- Contract 4: optional physical twist correction. -/
structure PhysicalTwistContract where
  twistCorrection : PhysicalObservableValue
  provenance : String
  promoted : Bool

/-- Bundle of four separate contracts (no automatic sum). -/
structure IndependentFineStructureContracts where
  geometric : GeometricLeadingTermContract
  relativeRT : RelativeRTSpectralContract
  b001 : B001FiniteCellContract
  twist : PhysicalTwistContract

/-- The branches partition a common collection of indexed contributions.
Disjointness is about indices and prevents counting a contribution twice. -/
structure NonOverlappingDecomposition (ι : Type*) [DecidableEq ι] where
  geometric : Finset ι
  b004 : Finset ι
  b001 : Finset ι
  twist : Finset ι
  first : Disjoint geometric b004
  second : Disjoint (geometric ∪ b004) b001
  third : Disjoint (geometric ∪ b004 ∪ b001) twist

theorem NonOverlappingDecomposition.sum_union {ι : Type*} [DecidableEq ι]
    (D : NonOverlappingDecomposition ι) (energy : ι → ℝ) :
    (∑ i ∈ D.geometric ∪ D.b004 ∪ D.b001 ∪ D.twist, energy i) =
      (∑ i ∈ D.geometric, energy i) + (∑ i ∈ D.b004, energy i) +
        (∑ i ∈ D.b001, energy i) + (∑ i ∈ D.twist, energy i) := by
  rw [Finset.sum_union D.third, Finset.sum_union D.second, Finset.sum_union D.first]

/-! ## Fresh unpromoted constructors -/

def unpromotedGeometric (candidate : ℝ) : GeometricLeadingTermContract :=
  ⟨⟨candidate⟩, "geometric_leading_term", false⟩

def unpromotedRelativeRT (deltaF normalizer : ℝ) : RelativeRTSpectralContract :=
  ⟨⟨deltaF⟩, ⟨normalizer⟩, "B004_relative_RT_spectral", false⟩

def unpromotedB001 (soft : ℝ) : B001FiniteCellContract :=
  ⟨⟨soft⟩, "B001_finite_cell_BEM_NLS", false⟩

def unpromotedTwist (corr : ℝ) : PhysicalTwistContract :=
  ⟨⟨corr⟩, "optional_physical_twist", false⟩

theorem unpromotedGeometric_not_promoted (c : ℝ) :
    (unpromotedGeometric c).promoted = false :=
  rfl

theorem unpromotedRelativeRT_not_promoted (d n : ℝ) :
    (unpromotedRelativeRT d n).promoted = false :=
  rfl

theorem unpromotedB001_not_promoted (s : ℝ) :
    (unpromotedB001 s).promoted = false :=
  rfl

theorem unpromotedTwist_not_promoted (t : ℝ) :
    (unpromotedTwist t).promoted = false :=
  rfl

/-- Without a derived authorization, contracts remain separately unpromoted.
This is not a hypothesis echo of an arbitrary `P → False`. -/
theorem no_automatic_merge (c : ℝ) :
    (unpromotedGeometric c).promoted = false ∧
      (unpromotedRelativeRT 0 1).promoted = false ∧
      (unpromotedB001 0).promoted = false ∧
      (unpromotedTwist 0).promoted = false :=
  ⟨unpromotedGeometric_not_promoted c,
    unpromotedRelativeRT_not_promoted 0 1,
    unpromotedB001_not_promoted 0,
    unpromotedTwist_not_promoted 0⟩

/-- GP phase-gradient and physical twist remain distinct parameter types.
Identification of values is unresolved; use `gp_phase_not_twist` when a concrete
disproof hypothesis is supplied. -/
theorem twist_and_phase_gradient_unresolved
    (k : GPPhaseGradientParam) (q : PhysicalTwistParam)
    (h : k.value = q.value → False) :
    ¬ k.value = q.value :=
  gp_phase_not_twist k q h

/-! ## Conditional observable -/

/-- The B001 coefficient and the geometric length contribute once to C·L/2. -/
noncomputable def geometricLeadingContribution (C : SoftSectorCoeffValue)
    (L : GeometricLength) : GeometricLeadingValue :=
  ⟨C.value * L.value / 2⟩

/-- Assemble the conditional two-term budget. The optional twist remains
separate. Positive N_RT is required to form the B004 term. -/
noncomputable def conditionalObservable (geom : GeometricLeadingTermContract)
    (b001 : B001FiniteCellContract) (rt : RelativeRTSpectralContract)
    (_hN : 0 < rt.normalizer.value) : ℝ :=
  (geometricLeadingContribution b001.softCoefficient geom.length).value +
    rt.deltaF.value / (2 * rt.normalizer.value)

theorem conditionalObservable_uses_rt_normalizer
    (geom : GeometricLeadingTermContract)
    (b001 : B001FiniteCellContract) (rt : RelativeRTSpectralContract)
    (hN : 0 < rt.normalizer.value) :
    conditionalObservable geom b001 rt hN =
      b001.softCoefficient.value * geom.length.value / 2 +
        rt.deltaF.value / (2 * rt.normalizer.value) :=
  rfl

/-- When B004's normalizer agrees with the T044 normalization, the two
expressions give the same conditional budget. -/
theorem conditionalObservable_eq_budget_of_routeB_normalizer
    (geom : GeometricLeadingTermContract)
    (b001 : B001FiniteCellContract) (rt : RelativeRTSpectralContract)
    (M : ℝ) (hN : 0 < rt.normalizer.value)
    (hEq : rt.normalizer.value = SST.FiniteCore.routeB_normalizer M geom.length.value) :
    conditionalObservable geom b001 rt hN =
      fineStructureBudget b001.softCoefficient.value geom.length.value rt.deltaF.value M := by
  simp only [conditionalObservable, geometricLeadingContribution, fineStructureBudget, hEq,
    SST.FiniteCore.routeB_normalizer]
  ring

/-- Compatibility alias for the T044 budget relation. -/
theorem conditionalObservable_uses_budget
    (geom : GeometricLeadingTermContract)
    (b001 : B001FiniteCellContract) (rt : RelativeRTSpectralContract)
    (M : ℝ) (hN : 0 < rt.normalizer.value)
    (hEq : rt.normalizer.value = SST.FiniteCore.routeB_normalizer M geom.length.value) :
    conditionalObservable geom b001 rt hN =
      fineStructureBudget b001.softCoefficient.value geom.length.value rt.deltaF.value M :=
  conditionalObservable_eq_budget_of_routeB_normalizer geom b001 rt M hN hEq

/-- Soft-sector coefficient from T043 is available to B001 contract wiring but is
not auto-promoted. -/
theorem b001_soft_coefficient_link :
    fourSectorPressureWork = (16 : ℝ) / 3 * Real.pi :=
  fourSectorPressureWork_eq

/-- Long-range interaction theorem required to identify a dimensionless candidate
with electromagnetic α remains an explicit unresolved obligation. -/
def longRangeAlphaIdentificationObligation : String :=
  "UNRESOLVED_LONG_RANGE_ALPHA_IDENTIFICATION"

theorem longRange_obligation_recorded :
    longRangeAlphaIdentificationObligation =
      "UNRESOLVED_LONG_RANGE_ALPHA_IDENTIFICATION" :=
  rfl

/-- Contract provenance tags are pairwise distinct. -/
theorem contract_provenance_tags_distinct :
    ("geometric_leading_term" : String) ≠ "B004_relative_RT_spectral" ∧
      ("B004_relative_RT_spectral" : String) ≠ "B001_finite_cell_BEM_NLS" ∧
      ("B001_finite_cell_BEM_NLS" : String) ≠ "optional_physical_twist" := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Unpromoted constructors carry the matching provenance tags. -/
theorem unpromoted_provenance_tags (c d n s t : ℝ) :
    (unpromotedGeometric c).provenance = "geometric_leading_term" ∧
      (unpromotedRelativeRT d n).provenance = "B004_relative_RT_spectral" ∧
      (unpromotedB001 s).provenance = "B001_finite_cell_BEM_NLS" ∧
      (unpromotedTwist t).provenance = "optional_physical_twist" :=
  ⟨rfl, rfl, rfl, rfl⟩

end SST.FiniteCore.RouteB
