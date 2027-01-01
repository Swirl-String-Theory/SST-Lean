import Research.Penrose.CarrierBoundary
import Research.Penrose.EulerPotentials
import Research.Penrose.MassiveKinematics

/-! # Massive and field responses plus the shared EG9 obligation interface -/

open scoped Matrix
open SST.Relativity

namespace SST.Penrose.PhysicalBridgeAssessment

noncomputable section

/-- Source signature (+---), with `momentum 0` equal to `E/c`. -/
structure MassiveReadout where
  lightSpeed : ℝ
  lightSpeed_pos : 0 < lightSpeed
  massKg : ℝ
  massKg_pos : 0 < massKg
  momentum : MinkowskiSpace
  future : 0 < momentum 0
  massShell : MassiveKinematics.sourceInner momentum momentum = (massKg * lightSpeed)^2
  rotationGenerator : Fin 3 → ℝ
  boostGenerator : Fin 3 → ℝ

def MassiveReadout.pauliLubanskiVector (matter : MassiveReadout) : MinkowskiSpace :=
  MassiveKinematics.pauliLubanski matter.momentum matter.rotationGenerator matter.boostGenerator

theorem massive_shell_excludes_null (matter : MassiveReadout) :
    0 < MassiveKinematics.sourceInner matter.momentum matter.momentum := by
  rw [matter.massShell]
  exact pow_pos (mul_pos matter.massKg_pos matter.lightSpeed_pos) _

theorem massive_angles_allow_distinct_mass_scales {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hne : a ≠ 1) (p q r : MinkowskiSpace) (hq : 0 < MassiveKinematics.wedgeMagnitude p q)
    (hr : 0 < MassiveKinematics.wedgeMagnitude p r) :
    MassiveKinematics.projectedAngleCosine (a • p) (a • q) (a • r) =
      MassiveKinematics.projectedAngleCosine p q r ∧ a*m ≠ m := by
  refine ⟨MassiveKinematics.projectedAngleCosine_dilation p q r ha hq hr,?_⟩
  intro h
  apply hne
  exact mul_right_cancel₀ hm.ne' (h.trans (one_mul m).symm)

/-- A hydrodynamic potential dictionary with a separately supplied coefficient in kg/C. -/
structure EffectiveEMMap where
  coefficient : ℝ
  backgroundVelocity : Helicity.SpaceTime → EulerSpace3
  head : Helicity.ScalarField

def EffectiveEMMap.magnetic (map : EffectiveEMMap) : Helicity.VectorField :=
  Helicity.curl (EulerPotentials.effectivePotential map.coefficient map.backgroundVelocity)

def EffectiveEMMap.electric (map : EffectiveEMMap) : Helicity.VectorField :=
  fun i => -Helicity.grad (EulerPotentials.effectiveScalar map.coefficient map.head) i -
    Helicity.timePartial (EulerPotentials.effectivePotential map.coefficient map.backgroundVelocity i)

/-- Energy transport data on a nonzero null patch. There is no fluid density in this type. -/
structure NullDustState where
  domain : Set Helicity.SpaceTime
  energyDensity : Helicity.ScalarField
  direction : Helicity.VectorField
  positive : ∀ q ∈ domain, 0 < energyDensity q
  unitDirection : ∀ q ∈ domain, Helicity.dot direction direction q = 1

/-- Solenoidal material initial data on a specified domain, in background coordinates. -/
structure InitialVortexRealization where
  domain : Set EulerSpace3
  velocity : EulerSpace3 → EulerSpace3
  solenoidal : ∀ x ∈ domain, Helicity.div (fun i q => velocity q.2 i) (0,x) = 0

def InitialVortexRealization.vorticity (initial : InitialVortexRealization) : Helicity.VectorField :=
  Helicity.curl (fun i q => initial.velocity q.2 i)

inductive BridgeRequirement where
  | materialCarrier | embeddingAndFraming | spinAndExchange | independentScale
  | hamiltonianEvolution | preparationAndReadout | causalMetrology | fieldAndSourceLaw
  | jointPrediction
  deriving DecidableEq, Repr

inductive BridgeEvidenceOrigin where
  | unresolved | conditional | calibrated | independentlySupplied | independentlyDerived
  deriving DecidableEq, Repr

/-- Provenance classification of proposed inputs. The record carries no physical proof. -/
structure SSTCarrierBridgeObligation where
  origin : BridgeRequirement → BridgeEvidenceOrigin

def HasIndependentBasis (obligations : SSTCarrierBridgeObligation) : Prop :=
  ∀ requirement, obligations.origin requirement = .independentlySupplied ∨
    obligations.origin requirement = .independentlyDerived

theorem unresolved_requirement_blocks_independent_basis (obligations : SSTCarrierBridgeObligation)
    (requirement : BridgeRequirement) (h : obligations.origin requirement = .unresolved) :
    ¬ HasIndependentBasis obligations := by
  intro checked
  simpa [h] using checked requirement

theorem calibrated_requirement_blocks_independent_basis (obligations : SSTCarrierBridgeObligation)
    (requirement : BridgeRequirement) (h : obligations.origin requirement = .calibrated) :
    ¬ HasIndependentBasis obligations := by
  intro checked
  simpa [h] using checked requirement

theorem conditional_requirement_blocks_independent_basis (obligations : SSTCarrierBridgeObligation)
    (requirement : BridgeRequirement) (h : obligations.origin requirement = .conditional) :
    ¬ HasIndependentBasis obligations := by
  intro checked
  simpa [h] using checked requirement

end
end SST.Penrose.PhysicalBridgeAssessment
