import SST.ElectronClosure.HornMass
import SST.FiniteCore.MatchedEnergy
import SST.FiniteCore.BEMScaleCovariance
import SST.FiniteCore.TargetFreeRadius
import SST.ElectronClosure.HollowCoreNoGo
import SST.Dimensions.Mechanical

namespace SST

noncomputable section

/-- Admissible inputs for an independent mass-scale route. No measured electron mass. -/
structure IndependentMassInputs where
  energyLo : ℝ
  energyHi : ℝ
  c : ℝ
  correctionLo : ℝ
  correctionHi : ℝ
  hasCirculation : Bool
  hasEnergy : Bool

/-- Mass interval from energy bounds via T006: `m = E / c²`. -/
def massInterval_of_energy (E_lo E_hi c : ℝ) : ℝ × ℝ :=
  (massEquivalentDensity E_lo c, massEquivalentDensity E_hi c)

theorem mass_interval_nonempty_of_bounds {E_lo E_hi c : ℝ}
    (hE : E_lo ≤ E_hi) :
    (massInterval_of_energy E_lo E_hi c).1 ≤ (massInterval_of_energy E_lo E_hi c).2 := by
  unfold massInterval_of_energy massEquivalentDensity
  exact div_le_div_of_nonneg_right hE (sq_nonneg _)

/-- Reject the route when a required energy/circulation flag is missing or `c = 0`. -/
def reject_missing_input (I : IndependentMassInputs) : Prop :=
  ¬ I.hasCirculation ∨ ¬ I.hasEnergy ∨ I.c = 0

theorem reject_missing_input_of_zero_c (I : IndependentMassInputs) (hc : I.c = 0) :
    reject_missing_input I :=
  Or.inr (Or.inr hc)

/-- Physical SI conversion forbids non-positive `c`; zero is already a missing input. -/
def reject_nonpositive_c (I : IndependentMassInputs) : Prop :=
  ¬ (0 < I.c)

theorem reject_nonpositive_c_of_nonpos {I : IndependentMassInputs} (hc : ¬ 0 < I.c) :
    reject_nonpositive_c I :=
  hc

theorem reject_nonpositive_c_of_neg {I : IndependentMassInputs} (hc : I.c < 0) :
    reject_nonpositive_c I :=
  not_lt.mpr hc.le

/-- Reject when the correction envelope is not ordered. -/
def reject_unbounded_correction (I : IndependentMassInputs) : Prop :=
  ¬ (I.correctionLo ≤ I.correctionHi)

theorem reject_unbounded_correction_of_rev {I : IndependentMassInputs}
    (h : I.correctionHi < I.correctionLo) : reject_unbounded_correction I :=
  not_le.mpr h

/-- Provenance vocabulary used by the dependency audit and registry (T033).
`INDEPENDENT_PROVENANCE_VERIFIED` is reserved and unreachable until Γ, v, E are
supplied; the family remains `UNRESOLVED` for RC2. -/
inductive MassProvenanceStatus
  | targetDependent
  | unresolved
  | noDeclaredTargetPath
  | independentProvenanceVerified
deriving DecidableEq, Repr

/-- RC2 gate: independent provenance is not verified while inventory inputs remain missing. -/
theorem independent_provenance_not_verified_while_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- Audit statuses `NO_DECLARED_TARGET_PATH` and `INDEPENDENT_PROVENANCE_VERIFIED` are distinct. -/
theorem no_declared_target_path_ne_independent_verified :
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- Independent interval including finite corrections. -/
def independentMassInterval (I : IndependentMassInputs) : ℝ × ℝ :=
  let base := massInterval_of_energy I.energyLo I.energyHi I.c
  (base.1 + I.correctionLo / I.c ^ 2, base.2 + I.correctionHi / I.c ^ 2)

/-- Physical conversion speed must be strictly positive for SI mass interpretation `m = E/c²`.
Zero speed is already rejected by `reject_missing_input`; negativity is excluded here. -/
theorem independent_requires_positive_c {I : IndependentMassInputs}
    (hc : 0 < I.c) : I.c ≠ 0 :=
  hc.ne'

/-- Contrast with T007: calibrated horn uses `m` as input; independent route forbids that. -/
theorem independent_vs_calibrated {m v r c : ℝ} (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    massFromHorn (hornDensity m v r c) v r c = m :=
  massFromHorn_hornDensity hv hr hc

/-- Link to T024: dimensionless target-free root does not close an absolute mass. -/
theorem independent_needs_Gamma_v {Γ v : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v) :
    FiniteCore.dimensionlessRadius Γ v
        (FiniteCore.stationaryRadius Γ FiniteCore.optionB_logCoefficient v) =
      1 / (2 * Real.pi) :=
  FiniteCore.dimensionlessRadius_targetFree hΓ hv

/-- Link to T025: full positive cavitation still excludes `2π`. -/
theorem independent_cavitation_excludes_two_pi {χK χE : ℝ}
    (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2) :
    χE ≠ 2 * Real.pi :=
  (hollowCore_cavitation_excludes_two_pi hK hEnergy).2.2

/-- Link to T032: matched energy may supply the independent energy bounds. -/
theorem independent_of_matched {E_in E_out c : ℝ} :
    massEquivalentDensity (FiniteCore.matchedEnergy E_in E_out 0) c =
      massEquivalentDensity (E_in + E_out) c := by
  rw [FiniteCore.matched_energy_no_double_count]

/-- Resolved independent interval requires ordered energies, ordered corrections.
Prefer `independentRouteResolved_gives_interval_pos_c` when a physical SI conversion
speed is intended (amendment F / F7). -/
theorem independentRouteResolved_gives_interval {I : IndependentMassInputs}
    (hCorr : I.correctionLo ≤ I.correctionHi)
    (hE : I.energyLo ≤ I.energyHi) :
    (independentMassInterval I).1 ≤ (independentMassInterval I).2 := by
  unfold independentMassInterval massInterval_of_energy massEquivalentDensity
  have hc2 : 0 ≤ I.c ^ 2 := sq_nonneg _
  have hBase : I.energyLo / I.c ^ 2 ≤ I.energyHi / I.c ^ 2 :=
    div_le_div_of_nonneg_right hE hc2
  have hC : I.correctionLo / I.c ^ 2 ≤ I.correctionHi / I.c ^ 2 :=
    div_le_div_of_nonneg_right hCorr hc2
  linarith

/-- Ordered independent mass interval under a strictly positive conversion speed.
The hypothesis `0 < I.c` is the physical SI gate (also implying `I.c ≠ 0`);
interval ordering itself uses only `c² ≥ 0`. -/
theorem independentRouteResolved_gives_interval_pos_c {I : IndependentMassInputs}
    (hc : 0 < I.c)
    (hCorr : I.correctionLo ≤ I.correctionHi)
    (hE : I.energyLo ≤ I.energyHi) :
    (independentMassInterval I).1 ≤ (independentMassInterval I).2 := by
  have _hcz : I.c ≠ 0 := independent_requires_positive_c (I := I) hc
  exact independentRouteResolved_gives_interval hCorr hE

/-- Link to T027: Route-B normalizer scaling does not by itself supply an independent mass. -/
theorem independent_not_from_normalizer_alone (M L lam : ℝ) :
    FiniteCore.routeB_normalizer M (lam * L) = lam ^ 2 * FiniteCore.routeB_normalizer M L :=
  FiniteCore.routeB_normalizer_scale M L lam

open MechanicalDimension in
theorem independentMass_dimensions :
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    let mass : MechanicalDimension := ⟨1, 0, 0⟩
    energy / speed ^ (2 : ℕ) = mass := by decide

end
end SST
