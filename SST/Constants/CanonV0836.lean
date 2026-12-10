import SST.Dimensions.SI

namespace SST.CanonV0836

/-- Named quantities in the main Canon's foundational chain and canonical normalization scales. -/
inductive Constant where
  | pi | lightSpeed | planck | reducedPlanck | elementaryCharge | electronMass
  | fineStructure | gravitation | boltzmann | vacuumPermittivity | vacuumPermeability
  | vacuumImpedance | comptonEnergy | comptonFrequency | comptonWavelength
  | classicalElectronRadius | swirlSpeed | swirlSpeedRatio | hornRadius | circulationQuantum
  | turnoverTime | hornDensity | substrateDensity | effectiveDensity | referenceDensity
  | rotationalMicroinertia | lineInertia | vamMicroinertia | swirlEnergyDensity | massEquivalentDensity
  | geometricGate | internalSwirlClock | legacyPressure | planckLength | planckTime
  | rydberg | swirlTension | gravitationalTension | gravitationalFineStructure | coulombForceAtHorn
  | springStiffness | springFrequency | springEnergy | softCoreCoupling | fluxQuantum
  | electronMassToCharge | qedField | swirlGravitation
  deriving Repr, DecidableEq, BEq

def inventory : List Constant := [
  .pi, .lightSpeed, .planck, .reducedPlanck, .elementaryCharge, .electronMass,
  .fineStructure, .gravitation, .boltzmann, .vacuumPermittivity, .vacuumPermeability,
  .vacuumImpedance, .comptonEnergy, .comptonFrequency, .comptonWavelength,
  .classicalElectronRadius, .swirlSpeed, .swirlSpeedRatio, .hornRadius, .circulationQuantum,
  .turnoverTime, .hornDensity, .substrateDensity, .effectiveDensity, .referenceDensity,
  .rotationalMicroinertia, .lineInertia, .vamMicroinertia, .swirlEnergyDensity, .massEquivalentDensity,
  .geometricGate, .internalSwirlClock, .legacyPressure, .planckLength, .planckTime,
  .rydberg, .swirlTension, .gravitationalTension, .gravitationalFineStructure, .coulombForceAtHorn,
  .springStiffness, .springFrequency, .springEnergy, .softCoreCoupling, .fluxQuantum,
  .electronMassToCharge, .qedField, .swirlGravitation]

theorem inventory_complete (id : Constant) : id ∈ inventory := by
  cases id <;> simp [inventory]

theorem inventory_unique : inventory.Nodup := by
  simp [inventory, List.nodup_cons]

inductive Origin where
  | mathematical | exactSI | externalMeasurement | conventionalDefinition
  | canonCalibrated | canonDefinition | conditionalModel | physicallyUnfixed
  | legacyInvalidated | legacyBenchmark | historicalCalculation
  deriving Repr, BEq

inductive SourceDocument where
  | mainCanon | researchTrack
  deriving Repr

structure Source where
  line : ℕ
  anchor : String
  document : SourceDocument

private def location (line : ℕ) (anchor : String := "")
    (document : SourceDocument := .mainCanon) : Source :=
  ⟨line, anchor, document⟩

/-- Only dimensional operations are evaluated. Literal coefficients are dimensionless. -/
inductive Formula where
  | ref (id : Constant)
  | scalar (value : String)
  | mul (left right : Formula)
  | div (numerator denominator : Formula)
  | pow (base : Formula) (exponent : ℕ)
  | sub (left right : Formula)
  | sqrt (radicand : Formula)

instance : Mul Formula := ⟨Formula.mul⟩
instance : Div Formula := ⟨Formula.div⟩
instance : Pow Formula ℕ := ⟨Formula.pow⟩
instance : Sub Formula := ⟨Formula.sub⟩

def Formula.references : Formula → List Constant
  | .ref id => [id]
  | .scalar _ => []
  | .mul a b | .div a b | .sub a b => a.references ++ b.references
  | .pow a _ | .sqrt a => a.references

private def si (m l t : ℤ) (i : ℤ := 0) (temp : ℤ := 0) : SIDimension :=
  ⟨⟨m, l, t⟩, i, temp, 0, 0⟩

def Formula.dimension (lookup : Constant → SIDimension) : Formula → Option SIDimension
  | .ref id => some (lookup id)
  | .scalar _ => some (si 0 0 0)
  | .mul a b => return (← a.dimension lookup) * (← b.dimension lookup)
  | .div a b => return (← a.dimension lookup) / (← b.dimension lookup)
  | .pow a n => return (← a.dimension lookup) ^ n
  | .sub a b => do
    let left ← a.dimension lookup
    let right ← b.dimension lookup
    if left = right then some left else none
  | .sqrt a => do (← a.dimension lookup).squareRoot

structure Entry where
  symbol : String
  dimension : SIDimension
  origin : Origin
  source : Source
  formula : Option Formula
  provenance : String
  /-- An equivalent expression in which the source route's electron-mass factors cancel. -/
  massFreeForm : Option Formula := none

open Formula (ref scalar sqrt)

private def declared (symbol : String) (dimension : SIDimension) (origin : Origin)
    (source : Source) (provenance : String) : Entry :=
  ⟨symbol, dimension, origin, source, none, provenance, none⟩

private def defined (symbol : String) (dimension : SIDimension) (origin : Origin)
    (source : Source) (formula : Formula) (provenance : String)
    (massFreeForm : Option Formula := none) : Entry :=
  ⟨symbol, dimension, origin, source, some formula, provenance, massFreeForm⟩

/-- The source locations resolve against the pinned files in CANON_MAPPING.json. -/
def entry : Constant → Entry
  | .pi => declared "π" (si 0 0 0) .mathematical (location 1571)
      "Mathematical circle constant in the circulation quantum."
  | .lightSpeed => declared "c" (si 0 1 (-1)) .exactSI (location 931)
      "Exact SI vacuum light speed. Used as input in the calibrated layer and as a comparison target in the zero-legacy programme."
  | .planck => declared "h" (si 1 2 (-1)) .exactSI (location 931)
      "Exact SI Planck constant."
  | .reducedPlanck => defined "ℏ" (si 1 2 (-1)) .conventionalDefinition (location 6680)
      (ref .planck / (scalar "2" * ref .pi)) "Reduction h/(2π), with exact SI h."
  | .elementaryCharge => declared "e" (si 0 0 1 1) .exactSI (location 931)
      "Exact SI elementary charge magnitude."
  | .electronMass => declared "m_e (M_e)" (si 1 0 0) .externalMeasurement (location 1346)
      "CODATA electron rest mass, used as an external calibration target/input. M_e denotes the same mass in the EM–gravity bridge."
  | .fineStructure => declared "α" (si 0 0 0) .externalMeasurement (location 1345)
      "Externally supplied electromagnetic fine-structure constant. The Canon's adopted α input is not a new α from the SST horn chain."
  | .gravitation => declared "G" (si (-1) 3 (-2)) .externalMeasurement (location 5394)
      "External Newtonian gravitational constant used in conventional Planck units."
  | .boltzmann => declared "k_B" (si 1 2 (-2) 0 (-1)) .exactSI (location 4295)
      "Exact SI Boltzmann constant used in the thermodynamic sector."
  | .vacuumPermittivity => defined "ε_0" (si (-1) (-3) 4 2) .conventionalDefinition (location 2393)
      (ref .elementaryCharge ^ 2 / (scalar "4" * ref .pi * ref .fineStructure *
        ref .reducedPlanck * ref .lightSpeed))
      "Vacuum permittivity via the orthodox electromagnetic identity, taking the adjusted α as external input."
  | .vacuumPermeability => defined "μ_0" (si 1 1 (-2) (-2)) .conventionalDefinition (location 931)
      (scalar "1" / (ref .vacuumPermittivity * ref .lightSpeed ^ 2))
      "Conventional SI vacuum permeability from ε_0 μ_0 c² = 1."
  | .vacuumImpedance => defined "Z_0" (si 1 2 (-3) (-2)) .conventionalDefinition (location 789 "eq:link_speed_impedance_pair")
      (ref .vacuumPermeability * ref .lightSpeed)
      "Orthodox vacuum reference for the link impedance, obtained by specializing the isotropic impedance formula to SI vacuum quantities."
  | .comptonEnergy => defined "E_C = m_e c²" (si 1 2 (-2)) .conventionalDefinition (location 1887)
      (ref .electronMass * ref .lightSpeed ^ 2) "Electron rest energy used as the Compton energy anchor."
  | .comptonFrequency => defined "ω_c (Ω_0 at the electron scale)" (si 0 0 (-1)) .canonCalibrated
      (location 1539 "eq:omega_c_compton") (ref .electronMass * ref .lightSpeed ^ 2 / ref .reducedPlanck)
      "Electron Compton angular frequency; the identification with an SST carrier phase is a separate postulate."
  | .comptonWavelength => defined "λ_c" (si 0 1 0) .conventionalDefinition (location 6676)
      (ref .planck / (ref .electronMass * ref .lightSpeed)) "Ordinary electron Compton wavelength h/(m_e c)."
  | .classicalElectronRadius => defined "r_e" (si 0 1 0) .conventionalDefinition (location 6636)
      (ref .fineStructure * ref .reducedPlanck / (ref .electronMass * ref .lightSpeed))
      "Classical electron radius used in r_c = r_e/2."
  | .swirlSpeed => defined "v_*" (si 0 1 (-1)) .canonCalibrated (location 1342 "eq:primitive_status_sets_v0832")
      ((ref .electronMass * ref .lightSpeed ^ 2 / ref .reducedPlanck) *
        (ref .fineStructure * ref .reducedPlanck / (scalar "2" * ref .electronMass * ref .lightSpeed)))
      "The Canon places v_* in its electron-anchored set. The Compton–horn product at lines 6642–6648 cancels m_e, leaving αc/2."
      (some (ref .fineStructure * ref .lightSpeed / scalar "2"))
  | .swirlSpeedRatio => defined "η_0" (si 0 0 0) .canonCalibrated (location 1899)
      (ref .swirlSpeed / ref .lightSpeed) "Characteristic speed ratio; equals α/2 within the Canon calibration."
  | .hornRadius => defined "r_c = R_horn" (si 0 1 0) .canonCalibrated (location 1534 "eq:rc_definition")
      (ref .swirlSpeed / ref .comptonFrequency)
      "Horn/circulation radius; m_e enters through ω_c, or explicitly in the expanded form αℏ/(2m_e c)."
  | .circulationQuantum => defined "Γ_0" (si 0 2 (-1)) .canonCalibrated (location 1572 "eq:gamma0")
      (scalar "2" * ref .pi * ref .hornRadius * ref .swirlSpeed)
      "Fundamental circulation scale in the adopted chain; inherits m_e through the horn radius."
  | .turnoverTime => defined "τ_circ,c" (si 0 0 1) .canonCalibrated (location 3994 "eq:compton_delay")
      (scalar "2" * ref .pi * ref .hornRadius / ref .swirlSpeed)
      "Minimal-loop circulation period; the Canon also expresses it as 2π/ω_c."
  | .hornDensity => defined "ρ_horn (= ρ_horn^eff; legacy ρ_core, ρ_calc)" (si 1 (-3) 0)
      .canonCalibrated (location 2053 "eq:core_density")
      (ref .electronMass * ref .lightSpeed ^ 2 /
        (scalar "2" * ref .pi * ref .swirlSpeed ^ 2 * ref .hornRadius ^ 3))
      "Horn-envelope density from the electron rest-energy normalization. The Canon retires ρ_calc at line 2391."
  | .substrateDensity => declared "ρ_sub" (si 1 (-3) 0) .physicallyUnfixed (location 1413)
      "Material substrate density posited by Axiom 1 (line 1480); its numerical value is open."
  | .effectiveDensity => declared "ρ_eff = ρ_f" (si 1 (-3) 0) .physicallyUnfixed
      (location 1503 "eq:rhof_quasistatic_response_limit")
      "Quasi-static isotropic effective response. The defining limit gives it meaning without fixing its numerical value."
  | .referenceDensity => declared "ρ_ref" (si 1 (-3) 0) .legacyInvalidated
      (location 1355 "eq:legacy_density_reference_v0832")
      "Legacy benchmark 7.0×10⁻⁷ kg m⁻³. Its rejected VAM-7 generating expression used m_e and has dimension kg m⁻¹ (Research Track line 10548)."
  | .rotationalMicroinertia => declared "J_ω" (si 1 (-1) 0) .physicallyUnfixed (location 1421)
      "Rotational microinertia per volume; the general constitutive coefficient has no fixed value."
  | .lineInertia => declared "μ_ℓ (line mass)" (si 1 (-1) 0) .physicallyUnfixed (location 1425)
      "Resolved or effective line inertia. The general coefficient requires a separate model or profile."
  | .vamMicroinertia => defined "J_ω^VAM" (si 1 (-1) 0) .historicalCalculation
      (location 10582 "eq:rt_vam7_historical_microinertia" .researchTrack)
      (scalar "2" * ref .electronMass * ref .lightSpeed ^ 2 /
        ((ref .fineStructure * ref .electronMass * ref .lightSpeed ^ 2 / ref .reducedPlanck) ^ 2 *
          (ref .classicalElectronRadius ^ 3 / scalar "3")))
      "Dimensionally valid interpretation of the electron-dependent VAM-7 expression originally presented as a density."
  | .swirlEnergyDensity => defined "ρ_E (background)" (si 1 (-1) (-2)) .canonDefinition (location 2020)
      (ref .effectiveDensity * ref .swirlSpeed ^ 2 / scalar "2")
      "Background energy density evaluated at v_*. Its numerical value remains conditional on the open response coefficient."
  | .massEquivalentDensity => defined "ρ_m (background)" (si 1 (-3) 0) .canonDefinition (location 2024)
      (ref .swirlEnergyDensity / ref .lightSpeed ^ 2)
      "Mass-equivalent density of the background energy. It inherits the open effective response."
  | .geometricGate => defined "λ_c/(π r_c)" (si 0 0 0) .canonCalibrated (location 6678)
      (ref .comptonWavelength / (ref .pi * ref .hornRadius))
      "Geometric shielding base. The electron-mass factors cancel in the displayed reduction at line 6684."
      (some (scalar "4" / ref .fineStructure))
  | .internalSwirlClock => defined "S_c" (si 0 0 0) .canonDefinition
      (location 1929 "eq:swirl_clock_canonical_internal_evaluation")
      (sqrt (scalar "1" - (ref .swirlSpeed / ref .lightSpeed) ^ 2))
      "The Swirl Clock evaluated at the characteristic internal speed."
  | .legacyPressure => defined "p_swirl,0" (si 1 (-1) (-2)) .legacyBenchmark (location 3925)
      (ref .referenceDensity * ref .swirlSpeed ^ 2 / scalar "2")
      "Legacy-reference pressure benchmark with the inherited invalidated density normalization."
  | .planckLength => defined "ℓ_P" (si 0 1 0) .conventionalDefinition (location 5410 "eq:orthodox_rs_planck_reparam")
      (sqrt (ref .reducedPlanck * ref .gravitation / ref .lightSpeed ^ 3))
      "Orthodox Planck length, importing G."
  | .planckTime => defined "t_p" (si 0 0 1) .conventionalDefinition (location 5394)
      (sqrt (ref .reducedPlanck * ref .gravitation / ref .lightSpeed ^ 5))
      "Orthodox Planck time, importing G."
  | .rydberg => defined "R_∞" (si 0 (-1) 0) .canonCalibrated (location 2401 "eq:Rydberg_SST")
      (ref .swirlSpeed ^ 3 / (ref .pi * ref .hornRadius * ref .lightSpeed ^ 3))
      "SST reconstruction of the external Rydberg benchmark. Substitution exposes m_e in the orthodox expression at line 2406."
  | .swirlTension => defined "F_swirl^max" (si 1 1 (-2)) .canonCalibrated (location 2365 "eq:Fmax_def")
      (ref .swirlSpeed * ref .reducedPlanck / (scalar "2" * ref .hornRadius ^ 2))
      "Maximal swirl tension. Its Compton form is ℏω_c/(2r_c) = m_e c²/(2r_c)."
  | .gravitationalTension => defined "F_gr^max" (si 1 1 (-2)) .conventionalDefinition (location 2435 "eq:Fgr")
      (ref .lightSpeed ^ 4 / (scalar "4" * ref .gravitation))
      "Orthodox maximum-tension scale c⁴/(4G), importing G."
  | .gravitationalFineStructure => defined "α_g" (si 0 0 0) .conventionalDefinition (location 2450)
      (ref .gravitation * ref .electronMass ^ 2 / (ref .reducedPlanck * ref .lightSpeed))
      "Gravitational fine-structure constant for the electron."
  | .coulombForceAtHorn => defined "F_pp(r_c)" (si 1 1 (-2)) .canonCalibrated (location 2462 "eq:Coulomb_core")
      (ref .elementaryCharge ^ 2 / (scalar "4" * ref .pi * ref .vacuumPermittivity * ref .hornRadius ^ 2))
      "Orthodox Coulomb force evaluated at the electron-calibrated horn radius."
  | .springStiffness => defined "K_e" (si 1 0 (-2)) .conditionalModel (location 2476 "eq:spring_K")
      (ref .swirlTension / (scalar "2" * ref .hornRadius))
      "Electron vortex-spring model with the segment count n = 2 posited."
  | .springFrequency => defined "ω_spring" (si 0 0 (-1)) .conditionalModel (location 2487 "eq:omega_spring")
      (sqrt (ref .springStiffness / ref .electronMass)) "Harmonic frequency in the same spring model."
  | .springEnergy => defined "E_spring" (si 1 2 (-2)) .conditionalModel (location 2500 "eq:Espring")
      (ref .springStiffness * ref .hornRadius ^ 2 / scalar "2")
      "Spring energy at a displacement of one horn radius, with n = 2."
  | .softCoreCoupling => defined "Λ_SST" (si 1 3 (-2)) .conditionalModel (location 4101 "eq:lambda_sst")
      (scalar "4" * ref .pi * ref .hornDensity * ref .swirlSpeed ^ 2 * ref .hornRadius ^ 4)
      "Retained soft-core bridge coupling. Substituting the horn density and radius cancels m_e, yielding αℏc."
      (some (ref .fineStructure * ref .reducedPlanck * ref .lightSpeed))
  | .fluxQuantum => defined "Φ_0" (si 1 2 (-2) (-1)) .canonDefinition
      (location 5260 "eq:canonical_em_flux_impulse_closure")
      (ref .planck / (scalar "2" * ref .elementaryCharge))
      "Conventional h/(2e) flux quantum used in the Canon electromagnetic impulse bridge."
  | .electronMassToCharge => defined "m_e/e" (si 1 0 (-1) (-1)) .canonCalibrated
      (location 5233 "eq:canonical_em_prefactor_guard") (ref .electronMass / ref .elementaryCharge)
      "SI normalization converting vorticity to magnetic flux density in the calibrated bridge."
  | .qedField => defined "B_core^SST = B_QED" (si 1 0 (-2) (-1)) .canonCalibrated
      (location 5244 "eq:canonical_qed_field_guard") (ref .electronMassToCharge * ref .comptonFrequency)
      "QED critical field scale recovered by the electron-normalized EM conversion."
  | .swirlGravitation => defined "G_swirl" (si (-1) 3 (-2)) .canonCalibrated
      (location 5378 "eq:canonical_gswirl_emg_closure")
      (ref .swirlSpeed * ref .lightSpeed ^ 3 * ref .planckTime ^ 2 /
        (ref .hornRadius * ref .electronMass))
      "The calibrated expression contains m_e. With orthodox t_p the m_e factors cancel and the result is the imported G (line 5396)."
      (some (ref .gravitation))

def dimensionOf (id : Constant) : SIDimension := (entry id).dimension

/-- A leaf has a declared SI dimension; every specified formula must infer that dimension. -/
def agrees (id : Constant) (formula : Option Formula) : Bool :=
  match formula with
  | none => true
  | some expr => decide (expr.dimension dimensionOf = some (dimensionOf id))

theorem canonicalFormula_dimensions (id : Constant) :
    agrees id (entry id).formula = true ∧ agrees id (entry id).massFreeForm = true := by
  cases id <;> decide

/-- T001 specialized to the right-hand side of the T002 circulation integral. -/
theorem circulationQuantum_dimension :
    Formula.dimension dimensionOf (scalar "2" * ref .pi * ref .hornRadius * ref .swirlSpeed) =
      some ⟨⟨0, 2, -1⟩, 0, 0, 0, 0⟩ :=
  of_decide_eq_true (canonicalFormula_dimensions .circulationQuantum).1

/-- T001 dimensions for circulation, its time derivative, and the kinetic and pressure terms. -/
theorem kelvinCirculation_dimensions :
    Formula.dimension dimensionOf (ref .swirlSpeed * ref .hornRadius) =
      some (dimensionOf .circulationQuantum) ∧
    Formula.dimension dimensionOf (ref .circulationQuantum / ref .turnoverTime) =
      some ⟨⟨0, 2, -2⟩, 0, 0, 0, 0⟩ ∧
    Formula.dimension dimensionOf (ref .swirlEnergyDensity / ref .substrateDensity) =
      some ⟨⟨0, 2, -2⟩, 0, 0, 0, 0⟩ ∧
    Formula.dimension dimensionOf (ref .swirlSpeed * ref .swirlSpeed) =
      some ⟨⟨0, 2, -2⟩, 0, 0, 0, 0⟩ := by decide

/-- T010 units for vorticity, helicity density, its flux and total helicity. -/
theorem helicity_dimensions :
    let vel := ref .swirlSpeed
    let len := ref .hornRadius
    let dur := ref .turnoverTime
    let vort := vel / len
    let h := vel * vort
    let j := h * vel
    let H := h * len ^ (3 : ℕ)
    Formula.dimension dimensionOf vort = some (si 0 0 (-1)) ∧
      Formula.dimension dimensionOf h = some (si 0 1 (-2)) ∧
      Formula.dimension dimensionOf j = some (si 0 2 (-3)) ∧
      Formula.dimension dimensionOf ((ref .swirlEnergyDensity / ref .substrateDensity) * vort) =
        Formula.dimension dimensionOf j ∧
      Formula.dimension dimensionOf (j / len) = Formula.dimension dimensionOf (h / dur) ∧
      Formula.dimension dimensionOf H = some (si 0 4 (-2)) ∧
      Formula.dimension dimensionOf H =
        Formula.dimension dimensionOf (ref .circulationQuantum ^ (2 : ℕ)) := by decide

/-- The T003 quotient has the T001 dimension of the Compton angular frequency. -/
theorem coreFrequency_dimension :
    Formula.dimension dimensionOf (ref .swirlSpeed / ref .hornRadius) =
      some (dimensionOf .comptonFrequency) := by decide

/-- The powers in T004 and T005 have the T001 dimension of the internal Swirl Clock rate. -/
theorem weakSwirlPowers_dimension :
    Formula.dimension dimensionOf ((ref .swirlSpeed / ref .lightSpeed) ^ (2 : ℕ)) =
      some (dimensionOf .internalSwirlClock) ∧
    Formula.dimension dimensionOf ((ref .swirlSpeed / ref .lightSpeed) ^ (4 : ℕ)) =
      some (dimensionOf .internalSwirlClock) := by decide

/-- The T006 conversion and its inverse preserve the T001 density dimensions. -/
theorem massEquivalentDensity_conversion_dimensions :
    Formula.dimension dimensionOf (ref .swirlEnergyDensity / ref .lightSpeed ^ (2 : ℕ)) =
      some (dimensionOf .massEquivalentDensity) ∧
    Formula.dimension dimensionOf (ref .massEquivalentDensity * ref .lightSpeed ^ (2 : ℕ)) =
      some (dimensionOf .swirlEnergyDensity) :=
  ⟨of_decide_eq_true (canonicalFormula_dimensions .massEquivalentDensity).1, by decide⟩

/-- T001 dimensions of the two written-out T007 formulas. -/
theorem hornClosure_conversion_dimensions :
    Formula.dimension dimensionOf (ref .electronMass * ref .lightSpeed ^ (2 : ℕ) /
      (scalar "2" * ref .pi * ref .swirlSpeed ^ (2 : ℕ) * ref .hornRadius ^ (3 : ℕ))) =
      some (dimensionOf .hornDensity) ∧
    Formula.dimension dimensionOf (scalar "2" * ref .pi * ref .hornDensity *
      ref .swirlSpeed ^ (2 : ℕ) * ref .hornRadius ^ (3 : ℕ) / ref .lightSpeed ^ (2 : ℕ)) =
      some (dimensionOf .electronMass) :=
  ⟨of_decide_eq_true (canonicalFormula_dimensions .hornDensity).1, by decide⟩

/-- Dimensionless scaling factors preserve the T001 units of the three T008 inputs. -/
theorem hornRescaling_dimensions :
    Formula.dimension dimensionOf (scalar "a" * ref .swirlSpeed) =
      some (dimensionOf .swirlSpeed) ∧
    Formula.dimension dimensionOf (scalar "b" * ref .hornRadius) =
      some (dimensionOf .hornRadius) ∧
    Formula.dimension dimensionOf (ref .hornDensity / (scalar "a" ^ (2 : ℕ) * scalar "b" ^ (3 : ℕ))) =
      some (dimensionOf .hornDensity) := by decide

/-- The invalid VAM-7 derivation cannot dimensionally produce the declared benchmark density. -/
theorem historicalDensity_dimension_mismatch :
    ((entry .vamMicroinertia).formula.bind (Formula.dimension dimensionOf)) ≠
      some (dimensionOf .referenceDensity) := by decide

private def inputs (formula : Option Formula) : List Constant :=
  (formula.map Formula.references).getD [] |>.eraseDups

def directInputs (id : Constant) : List Constant := inputs (entry id).formula

def reducedInputs (id : Constant) : List Constant :=
  let e := entry id
  inputs (e.massFreeForm.or e.formula)

private def closesWithin : ℕ → Constant → Bool
  | 0, _ => false
  | steps + 1, id => (directInputs id ++ reducedInputs id).all (closesWithin steps)

/-- Every selected formula route terminates at declared inputs, with no cycle. -/
theorem formulaDependencies_close (id : Constant) : closesWithin inventory.length id = true := by
  cases id <;> decide

private def reachesWithin (dependencies : Constant → List Constant) (isTarget : Constant → Bool) :
    ℕ → Constant → Bool
  | 0, _ => false
  | steps + 1, id => isTarget id || (dependencies id).any (reachesWithin dependencies isTarget steps)

def dependsOn (id input : Constant) : Bool :=
  reachesWithin reducedInputs (· == input) inventory.length id

def sourceDependsOn (id input : Constant) : Bool :=
  reachesWithin directInputs (· == input) inventory.length id

inductive ElectronMassUse where
  | externalTarget | direct | inherited | cancelsInReducedForm
  | absentFromDeclaredRoute | unfixedInput | invalidatedHistoricalLineage
  deriving Repr, DecidableEq

/-- Classification of the recorded Canon route. External input metrology has its own provenance. -/
def electronMassUse (id : Constant) : ElectronMassUse :=
  if id == .electronMass then .externalTarget
  else if dependsOn id .referenceDensity then .invalidatedHistoricalLineage
  else if (entry id).massFreeForm.isSome then .cancelsInReducedForm
  else if (directInputs id).contains .electronMass then .direct
  else if dependsOn id .electronMass then .inherited
  else if reachesWithin reducedInputs (fun input => (entry input).origin == .physicallyUnfixed)
      inventory.length id then .unfixedInput
  else .absentFromDeclaredRoute

/-- Electron-mass provenance of the inputs in the Canon horn closure. -/
theorem hornClosure_electronMassProvenance :
    electronMassUse .hornDensity = .direct ∧
    dependsOn .hornDensity .hornRadius = true ∧
    electronMassUse .hornRadius = .inherited ∧
    electronMassUse .swirlSpeed = .cancelsInReducedForm ∧
    dependsOn .swirlSpeed .electronMass = false := by decide

/-- A recorded reduction omits the electron mass throughout its declared input chain. -/
theorem reducedForm_massInputs (id : Constant) :
    ((entry id).massFreeForm.map (fun expr => sourceDependsOn id .electronMass &&
      !(expr.references.any (fun input => dependsOn input .electronMass)))).getD true = true := by
  cases id <;> decide

end SST.CanonV0836
