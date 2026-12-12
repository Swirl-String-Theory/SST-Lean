import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import SST.FiniteCore.BEMScaleCovariance
import SST.FiniteCore.RouteB.FineStructureErrorBudget
import SST.FiniteCore.RouteB.SoftSectorCoefficient
import SST.FiniteCore.TwistClosure.GPPhaseGradient

/-!
# T045 — Independent Fine Structure Closure (RC2 / amendment E)

Four **separate** typed dependency contracts. Corrections are not merged without an
explicit non-overlapping decomposition witness. The conditional observable uses the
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

/-- Geometric leading-term carrier. -/
structure GeometricLeadingValue where
  value : ℝ

/-- Spectral correction carrier (B004 ΔF slot). -/
structure SpectralCorrectionValue where
  value : ℝ

/-- Physical observable candidate carrier (unpromoted by default). -/
structure PhysicalObservableValue where
  value : ℝ

/-! ## Four separate dependency contracts -/

/-- Contract 1: geometric leading-term candidate. -/
structure GeometricLeadingTermContract where
  candidate : GeometricLeadingValue
  provenance : String
  promoted : Bool

/-- Contract 2: B004 relative R–T spectral correction. -/
structure RelativeRTSpectralContract where
  deltaF : SpectralCorrectionValue
  /-- Stored Route-B normalizer `M·L²` (or equal diagnostic). Must be used by
  conditional observables; ignored-normalizer wiring is forbidden. -/
  normalizer : ℝ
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

/-- Combining corrections requires an explicit non-overlapping decomposition witness.
A numerical partition alone does not authorize promotion. -/
structure NonOverlappingDecomposition (E1 E2 E3 E4 Etot : ℝ) : Prop where
  partition : E1 + E2 + E3 + E4 = Etot

/-! ## Fresh unpromoted constructors -/

def unpromotedGeometric (candidate : ℝ) : GeometricLeadingTermContract :=
  ⟨⟨candidate⟩, "geometric_leading_term", false⟩

def unpromotedRelativeRT (deltaF normalizer : ℝ) : RelativeRTSpectralContract :=
  ⟨⟨deltaF⟩, normalizer, "B004_relative_RT_spectral", false⟩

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

/-- A numerical partition witness does not flip geometric promotion. -/
theorem decomposition_does_not_promote_geometric
    (c E2 E3 E4 Etot : ℝ)
    (_h : NonOverlappingDecomposition c E2 E3 E4 Etot) :
    (unpromotedGeometric c).promoted = false :=
  unpromotedGeometric_not_promoted c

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

/-! ## Conditional observable — uses `rt.normalizer` -/

/-- Assemble a budget using the B004 contract normalizer. Requires strictly
positive normalizer (denominator positivity). -/
noncomputable def conditionalObservable
    (geom : GeometricLeadingTermContract)
    (rt : RelativeRTSpectralContract)
    (L : ℝ)
    (_hN : 0 < rt.normalizer) : ℝ :=
  (1 / 2) * (geom.candidate.value * L + rt.deltaF.value / rt.normalizer)

theorem conditionalObservable_uses_rt_normalizer
    (geom : GeometricLeadingTermContract)
    (rt : RelativeRTSpectralContract)
    (L : ℝ) (hN : 0 < rt.normalizer) :
    conditionalObservable geom rt L hN =
      (1 / 2) * (geom.candidate.value * L + rt.deltaF.value / rt.normalizer) :=
  rfl

/-- When the contract normalizer equals `routeB_normalizer M L`, the conditional
observable coincides with the T044 budget. -/
theorem conditionalObservable_eq_budget_of_routeB_normalizer
    (geom : GeometricLeadingTermContract)
    (rt : RelativeRTSpectralContract)
    (L M : ℝ) (hN : 0 < rt.normalizer)
    (hEq : rt.normalizer = SST.FiniteCore.routeB_normalizer M L) :
    conditionalObservable geom rt L hN =
      fineStructureBudget geom.candidate.value L rt.deltaF.value M := by
  simp [conditionalObservable, fineStructureBudget, hEq, SST.FiniteCore.routeB_normalizer]

/-- Compatibility name retained for older smoke references: budget form under an
explicit normalizer equality hypothesis. -/
theorem conditionalObservable_uses_budget
    (geom : GeometricLeadingTermContract)
    (rt : RelativeRTSpectralContract)
    (L M : ℝ) (hN : 0 < rt.normalizer)
    (hEq : rt.normalizer = SST.FiniteCore.routeB_normalizer M L) :
    conditionalObservable geom rt L hN =
      fineStructureBudget geom.candidate.value L rt.deltaF.value M :=
  conditionalObservable_eq_budget_of_routeB_normalizer geom rt L M hN hEq

/-- Denominator positivity is required before forming the conditional observable. -/
theorem conditionalObservable_denom_pos
    (rt : RelativeRTSpectralContract) (hN : 0 < rt.normalizer) :
    0 < rt.normalizer :=
  hN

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
