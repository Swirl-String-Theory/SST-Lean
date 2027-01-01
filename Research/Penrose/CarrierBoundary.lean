import Research.Penrose.Binor
import Research.Penrose.KnotInformationLoss
import Research.Penrose.OperationalGeometry
import SST.ElectronClosure.FermionicExchange
import SST.Quantum.HilbertStatesBornRule

/-! # Carrier, metrology and readout interfaces for P01–P05 -/

open scoped BigOperators Matrix
open SST.FiniteCore

namespace SST.Penrose.CarrierBoundary

noncomputable section

/-- Configurational data in background coordinates. Regularity, embedding, finite-core
realization and the interpretation of the supplied gauge are separate obligations. -/
structure FramedCoreConfiguration where
  centerline : ℝ → EulerSpace3
  normal : ℝ → EulerSpace3
  binormal : ℝ → EulerSpace3
  velocity : EulerSpace3 → EulerSpace3
  localCoreRadius : ℝ
  localCoreRadius_pos : 0 < localCoreRadius
  circulation : ℝ

abbrev CarrierState (gauge : Setoid FramedCoreConfiguration) := Quotient gauge

/-- Partial by design, allowing proofs restricted to a local smooth time interval. -/
structure CarrierEvolution (State : Type*) where
  atBackgroundTime : State → ℝ → Option State
  initial : ∀ s, atBackgroundTime s 0 = some s

/-- Action in J·s. The independent physical source is recorded outside this value type. -/
structure ActionScale where
  jouleSeconds : ℝ
  positive : 0 < jouleSeconds

def dimensionalEulerAction (density speed length : ℝ) : ℝ := density * speed * length^4

theorem action_unit_changes_under_Euler_similarity (density speed length s circulationFactor : ℝ)
    (hs : s ≠ 0) :
    dimensionalEulerAction density ((circulationFactor/s)*speed) (s*length) =
      circulationFactor*s^3*dimensionalEulerAction density speed length := by
  unfold dimensionalEulerAction
  field_simp [hs]

structure SpinorialReadout (State Basis : Type*) [Fintype Basis] where
  amplitude : State → Basis → ℂ
  normalized : ∀ s, ∑ i, Complex.normSq (amplitude s i) = 1
  unitSpinorAction : {q : Fin 4 → ℝ // spinorNormSq q = 1} → Matrix Basis Basis ℂ
  relativePhaseReadout : State → State → Option ℂ

/-- An exchange of two material states has its own path and endpoints. -/
structure ExchangePath {State : Type*} (left right : State) where
  materialPath : ℝ → State × State
  starts : materialPath 0 = (left,right)
  ends : materialPath 1 = (right,left)

theorem classical_rotation_has_two_lifts :
    spinorToSO3 (-spinorOne) = spinorToSO3 spinorOne ∧
      spinorNormSq spinorOne = 1 ∧ spinorNormSq (-spinorOne) = 1 ∧ -spinorOne ≠ spinorOne := by
  refine ⟨(spinorToSO3_double_cover_kernel _).1, ?_, ?_, ?_⟩
  · change (1 : ℝ)^2 + 0^2 + 0^2 + 0^2 = 1
    norm_num
  · change (-1 : ℝ)^2 + (-0)^2 + (-0)^2 + (-0)^2 = 1
    norm_num
  · intro h
    have h0 := congrFun h 0
    norm_num [spinorOne] at h0

theorem spin_half_tensor_allows_symmetric_exchange :
    twoCarrierSwap spinTripletUp = spinTripletUp ∧ twoCarrierSwap spinTripletUp ≠ -spinTripletUp := by
  have h : twoCarrierSwap spinTripletUp = spinTripletUp := by
    funext i j
    simp only [twoCarrierSwap,spinTripletUp,mul_comm]
  refine ⟨h,?_⟩
  rw [h]
  intro hneg
  have h00 := congrFun (congrFun hneg 0) 0
  norm_num [spinTripletUp,spinUp] at h00

structure PhysicalClockResponse (State : Type*) where
  lapse : State → ℝ
  lapse_pos : ∀ s, 0 < lapse s

structure PhysicalRodResponse (State : Type*) where
  measure : State → ℝ → OperationalGeometry.MaterialRodLength

structure TorsionalPropagationLaw (State : Type*) where
  principalSymbol : State → Relativity.MinkowskiSpace → ℝ
  hamiltonian : State → Relativity.MinkowskiSpace → Relativity.MinkowskiSpace → ℝ
  tidalTransfer : State → Matrix (Fin 2) (Fin 2) ℝ

/-- Independent inputs to the proposed metrology comparison, with no default relation. -/
structure MetricReadouts (State : Type*) where
  clock : PhysicalClockResponse State
  rod : PhysicalRodResponse State
  propagation : TorsionalPropagationLaw State

structure RayReductionComparison (Phase Tangent : Type*) where
  rayImage : Phase → Relativity.MinkowskiSpace × Relativity.MinkowskiSpace
  rayHamiltonian : (Relativity.MinkowskiSpace × Relativity.MinkowskiSpace) → ℝ
  materialHamiltonian : Phase → ℝ
  rayDerivative : Phase → Tangent → Relativity.MinkowskiSpace × Relativity.MinkowskiSpace
  rayForm : (Relativity.MinkowskiSpace × Relativity.MinkowskiSpace) →
    (Relativity.MinkowskiSpace × Relativity.MinkowskiSpace) →
    (Relativity.MinkowskiSpace × Relativity.MinkowskiSpace) → ℝ
  materialForm : Phase → Tangent → Tangent → ℝ
  rayTimeRate : Phase → ℝ
  independentlyReadClockRate : Phase → ℝ

def RayReductionMatches {Phase Tangent : Type*} (comparison : RayReductionComparison Phase Tangent) : Prop :=
  (∀ p, comparison.rayHamiltonian (comparison.rayImage p) = comparison.materialHamiltonian p) ∧
  (∀ p u v, comparison.rayForm (comparison.rayImage p) (comparison.rayDerivative p u)
    (comparison.rayDerivative p v) = comparison.materialForm p u v) ∧
  comparison.rayTimeRate = comparison.independentlyReadClockRate

theorem clock_alone_cannot_recover_isotropic_speed :
    ¬ ∃ decode : ℝ → ℝ, ∀ A B : ℝ, 0 < A → 0 < B →
      decode A = OperationalGeometry.coordinateLightSpeed 1 A B := by
  rintro ⟨decode,h⟩
  have h₁ := h (1/2) 1 (by norm_num) (by norm_num)
  have h₂ := h (1/2) (1/2) (by norm_num) (by norm_num)
  norm_num [OperationalGeometry.coordinateLightSpeed] at h₁ h₂
  linarith

structure AbstractLabelledGraph (Vertex Edge : Type*) where
  ends : Edge → Vertex × Vertex
  doubledLabel : Edge → ℕ

structure RibbonRotationSystem (HalfEdge : Type*) where
  cyclicSuccessor : Equiv.Perm HalfEdge
  oppositeHalfEdge : Equiv.Perm HalfEdge

structure EmbeddedGraph (Vertex Edge : Type*) where
  abstractGraph : AbstractLabelledGraph Vertex Edge
  position : Vertex → EulerSpace3

/-- A candidate relation between physical states and graph descriptions need not be total. -/
abbrev GraphExtraction (State Vertex Edge : Type*) := State → EmbeddedGraph Vertex Edge → Prop

def segment (length : ℝ) : EmbeddedGraph Bool Unit where
  abstractGraph := ⟨fun _ => (false,true),fun _ => 1⟩
  position := fun vertex => if vertex then vec3 length 0 0 else 0

theorem graph_evaluation_does_not_determine_edge_length
    {Value : Type*} (evaluate : AbstractLabelledGraph Bool Unit → Value) :
    evaluate (segment 1).abstractGraph = evaluate (segment 2).abstractGraph ∧
      (segment 1).position true 0 ≠ (segment 2).position true 0 := by
  constructor
  · rfl
  · norm_num [segment]

theorem signed_binor_loop_has_positive_carrier_dimension :
    (∑ i, ∑ j, binorCup i j * binorCap i j) = -2 ∧ Fintype.card (Fin 2) = 2 :=
  ⟨binor_loop,Fintype.card_fin 2⟩

theorem specialized_scalar_cannot_recover_distinct_mirror_labels {Label : Type*}
    (label : ℤ → Label) (distinct : label 3 ≠ label (-3)) :
    ¬ ∃ decode : ℤ → Label, ∀ k, decode (twoStrandBinor k) = label k :=
  not_factor_through_of_collision twoStrandBinor label binor_eval_mirror_trefoils_eq distinct

theorem projected_crossing_does_not_force_contact :
    (∀ i : Fin 2, (vec3 0 0 0) (Fin.castSucc i) = (vec3 0 0 1) (Fin.castSucc i)) ∧
      (∀ s t : ℝ, vec3 s 0 0 ≠ vec3 0 t 1) := by
  constructor
  · intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · change vec3 0 0 0 0 = vec3 0 0 1 0
      simp
    · change vec3 0 0 0 1 = vec3 0 0 1 1
      simp
  · intro s t h
    have h₂ := congrArg (fun v : EulerSpace3 => v 2) h
    norm_num at h₂

structure DirectionReadout (State Basis Setting : Type*) [Fintype Basis] where
  prepare : State → Quantum.DensityState Basis
  rotationOnState : (Matrix (Fin 3) (Fin 3) ℝ) → State → State
  rotationOnSetting : (Matrix (Fin 3) (Fin 3) ℝ) → Setting → Setting
  directionCosine : State → Setting → Setting → ℝ

def DirectionCovariant {State Basis Setting : Type*} [Fintype Basis]
    (readout : DirectionReadout State Basis Setting) : Prop :=
  ∀ R (s : State) (a b : Setting), Rᵀ * R = 1 → R.det = 1 →
    readout.directionCosine (readout.rotationOnState R s) (readout.rotationOnSetting R a)
      (readout.rotationOnSetting R b) = readout.directionCosine s a b

/-- The setting, outcome and physical post-measurement state are separate parameters. -/
structure SequentialReadout (State Setting Outcome : Type*) [Fintype Outcome] where
  weight : State → Setting → Outcome → ℝ
  weight_nonneg : ∀ s k o, 0 ≤ weight s k o
  complete : ∀ s k, ∑ o, weight s k o = 1
  postState : State → Setting → Outcome → Option State
  absent_iff_zero : ∀ s k o, postState s k o = none ↔ weight s k o = 0

def jointWeight {State Setting Outcome : Type*} [Fintype Outcome]
    (readout : SequentialReadout State Setting Outcome) (s : State) (first second : Setting)
    (o₁ o₂ : Outcome) : ℝ :=
  match readout.postState s first o₁ with
  | none => 0
  | some updated => readout.weight s first o₁ * readout.weight updated second o₂

theorem jointWeight_first_marginal {State Setting Outcome : Type*} [Fintype Outcome]
    (readout : SequentialReadout State Setting Outcome) (s : State) (first second : Setting) (o₁ : Outcome) :
    (∑ o₂, jointWeight readout s first second o₁ o₂) = readout.weight s first o₁ := by
  unfold jointWeight
  cases h : readout.postState s first o₁ with
  | none => simp [(readout.absent_iff_zero s first o₁).mp h]
  | some updated => rw [← Finset.mul_sum,readout.complete,mul_one]

end
end SST.Penrose.CarrierBoundary
