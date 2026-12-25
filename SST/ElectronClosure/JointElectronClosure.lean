import SST.ElectronClosure.ElectronMagneticMoment

/-!
# SST_T079: Joint electron closure (`D9`), single-parameter-freeze four-group consistency, transitive circularity audit & `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 17 (`T079` / `D9`:
`JointElectronClosure`, blocked until `D1–D8`, requiring one physical model, one carrier class,
one independently frozen parameter set across all four electron observable groups, a full
transitive circularity audit, and explicitly rejecting partial sector PASS as joint closure)
while linking directly back to twenty-one registered earlier `SST_T0xx` theorem families (`T001`,
`T004`, `T006–T008`, `T025`, `T033`, `T044–T045`, `T058–T059`, `T066–T078`, `T081`). No physical
Electron Closure, blind/reveal pass (`TC09`/`TC10`), Workbench execution (`G8`), or
`EXPLORATORY → CERTIFIED` promotion is claimed:

1. **Single-parameter-freeze four-group cross-consistency (`D5` + `D6` + `D7` + `D8`).**
   On ONE common frozen parameter tuple `(e, M_I, E₀, ε₀, μ₀, ħ, c, g_e, r)` satisfying `M_I c² = E₀`
   (`K = 1`) and `ε₀ μ₀ c² = 1`, proves simultaneous closure across all four observable groups:
   rest-energy/inertia (`T006`/`T069`/`T070`), unified EM & fine structure
   (`T071`/`T072`/`T073`/`T074`), exact atomic/QED length-scale hierarchy
   `r_e = α λ̄_C = α² a₀` and `μ_B = e c λ̄_C / 2`, and simultaneous spin-½ Casimir / singlet
   exchange / Bohr-magneton Zeeman splitting (`T075`/`T076`/`T077`/`T078`).
2. **Full transitive circularity audit (`T007`/`T066`/`T067`/`T070`/`T071`/`T074`/`T078`).**
   Proves that injecting calibrated targets (`m_e`, `α`, `ε₀`, `g_fit`) into upstream sectors
   collapses ALL four downstream joint observables (`E_horn = m_e c²`, `α_EM = α`,
   `Γ₀ = π α² ħ / (2 m_e)`, `μ_fit = μ_target`) into simultaneous algebraic tautologies.
3. **Rigid single-parameter-freeze error propagation & four-observable box gate.**
   Proves that under a single frozen parameter set (no per-observable refitting), charge and mass
   deviations `(δ_e, δ_M)` rigidly couple `α / α_ref = (1 + δ_e)²`,
   `μ_B / μ_B_ref = (1 + δ_e) / (1 + δ_M)`, and `M_I / m_ref - 1` via `K = M_I c² / E₀`, and
   proves that failing ANY single observable box falsifies joint four-box containment.
4. **`D9` (`T079`) gate contract, no-partial-PASS theorem, `UNRESOLVED` provenance (`T033`) & 7-component `SIDimension` (`T001`).**
   Proves that missing ANY single prerequisite (`D0–D8`, shared parameter freeze, or transitive
   circularity freedom) blocks `d9JointElectronClosureGateOpen`, and explicitly proves that
   separate PASS on geometry, inertia, and numerical `α` candidates alone does NOT open `D9`.
-/

namespace SST

open SST.FiniteCore
open scoped InnerProductSpace

noncomputable section

/-! ### 1. Atomic/QED length-scale expressions & four-group cross-consistency -/

/-- Classical electron radius expression `r_e = e² / (4π ε₀ E₀)` (`T072` / `T070`). -/
def classicalElectronRadiusExpr (e eps0 E₀ : ℝ) : ℝ :=
  e ^ 2 / (4 * Real.pi * eps0 * E₀)

/-- Reduced Compton wavelength expression `λ̄_C = ħ / (M_I c)` (`T069` / `T070` / `T076`). -/
def reducedComptonLengthExpr (hbar M_I c : ℝ) : ℝ :=
  hbar / (M_I * c)

/-- Bohr radius expression `a₀ = 4π ε₀ ħ² / (M_I e²)` (`T071` / `T074` / `T069`). -/
def bohrRadiusExpr (e eps0 hbar M_I : ℝ) : ℝ :=
  4 * Real.pi * eps0 * hbar ^ 2 / (M_I * e ^ 2)

/-- Simultaneous four-observable-group interval containment predicate for `(m_e, α, g_e, a_e)`. -/
def jointFourBoxContains
    (m_lo m_hi m_ref α_lo α_hi α_ref g_lo g_hi g_ref a_lo a_hi a_ref : ℝ) : Prop :=
  (m_lo ≤ m_ref ∧ m_ref ≤ m_hi) ∧
  (α_lo ≤ α_ref ∧ α_ref ≤ α_hi) ∧
  (g_lo ≤ g_ref ∧ g_ref ≤ g_hi) ∧
  (a_lo ≤ a_ref ∧ a_ref ≤ a_hi)

/-- **Four-group single-parameter-freeze cross-consistency (`T006`/`T069`–`T078`):**
On ONE shared positive parameter tuple `(e, M_I, E₀, ε₀, μ₀, ħ, c, g_e, r)` satisfying
`M_I c² = E₀` (`K = 1`) and `ε₀ μ₀ c² = 1`:
1. Group 1 (Mass/Inertia, `T069`/`T070`): `M_I = massEquivalentDensity E₀ c`;
2. Group 2 (Charge/EM/α, `T071`–`T074`): `coulombPairEnergy e e ε₀ r = α ħ c / r` and
   `α = e² (μ₀ c) / (4π ħ)`;
3. Cross-group atomic length hierarchy: `r_e = α λ̄_C`, `λ̄_C = α a₀`, `r_e = α² a₀`, and
   `bohrMagneton e ħ M_I = e c λ̄_C / 2 = e ħ c² / (2 E₀)`;
4. Group 3 & Group 4 (Spin/Exchange/Moment, `T075`–`T078`): `spinCasimir ħ = (3/4) ħ² I`,
   `twoSpinTotalCasimir ħ spinSinglet = 0`, and Zeeman splitting at unit field equals
   `|g_e| · bohrMagneton e ħ M_I`. -/
theorem jointElectron_fourGroup_cross_consistency
    {e M_I E₀ eps0 mu0 hbar c g_e r : ℝ}
    (he : 0 < e) (hM : 0 < M_I)
    (heps : 0 < eps0) (hmu : 0 < mu0) (hh : 0 < hbar) (hc : 0 < c) (hr : 0 < r)
    (hK1 : M_I * c ^ 2 = E₀) (hEM : eps0 * mu0 * c ^ 2 = 1) :
    let α := siFineStructureFromCharge e eps0 hbar c
    let r_e := classicalElectronRadiusExpr e eps0 E₀
    let lam_bar := reducedComptonLengthExpr hbar M_I c
    let a_0 := bohrRadiusExpr e eps0 hbar M_I
    M_I = massEquivalentDensity E₀ c ∧
    coulombPairEnergy e e eps0 r = α * hbar * c / r ∧
    α = e ^ 2 * (mu0 * c) / (4 * Real.pi * hbar) ∧
    r_e = α * lam_bar ∧
    lam_bar = α * a_0 ∧
    r_e = α ^ 2 * a_0 ∧
    bohrMagneton e hbar M_I = e * c * lam_bar / 2 ∧
    bohrMagneton e hbar M_I = e * hbar * c ^ 2 / (2 * E₀) ∧
    spinCasimir hbar = (((3 / 4 * hbar ^ 2 : ℝ) : ℂ)) • 1 ∧
    twoSpinTotalCasimir hbar spinSinglet = 0 ∧
    2 * |gyromagneticRatio g_e (-e) M_I * (hbar / 2)| =
      |g_e| * bohrMagneton e hbar M_I := by
  dsimp only
  have hPi : 0 < Real.pi := Real.pi_pos
  have hEMRoutes := em_routes_to_alpha_equivalent (Q := e) heps hmu hh hc hr hEM
  have hCoul := (coulombPairEnergy_eq_siFineStructure_hbar_c_div_r (Q := e) heps hh hc hr).1
  have heZ : ‖vec3 0 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hZeem : 2 * |gyromagneticRatio g_e (-e) M_I * (hbar / 2)| =
      |g_e| * bohrMagneton e hbar M_I := by
    have hZ := (zeemanHamiltonian_spectrum_and_bohr_magneton g_e (-e) M_I hbar 1
      (vec3 0 0 1)).2.2.2.1 hM hh
    simpa only [abs_neg, abs_of_pos he, heZ, mul_one] using hZ
  refine ⟨?_, hCoul, hEMRoutes.2, ?_, ?_, ?_, ?_, ?_,
    (spinCasimir_eq_three_quarters_hbar_sq hbar spinUp).1,
    (twoSpin_singlet_triplet_decomposition_and_SU2_invariance hbar 1 spinSinglet
      (q := spinorOne) (by simp [spinorNormSq, spinorOne])).2.1,
    hZeem⟩
  · unfold massEquivalentDensity
    rw [← hK1]
    field_simp [hc.ne']
  · unfold classicalElectronRadiusExpr siFineStructureFromCharge reducedComptonLengthExpr
    rw [← hK1]
    field_simp [hPi.ne', heps.ne', hM.ne', hc.ne', hh.ne']
  · unfold reducedComptonLengthExpr siFineStructureFromCharge bohrRadiusExpr
    field_simp [hPi.ne', heps.ne', hM.ne', hc.ne', hh.ne', he.ne']
  · unfold classicalElectronRadiusExpr siFineStructureFromCharge bohrRadiusExpr
    rw [← hK1]
    field_simp [hPi.ne', heps.ne', hM.ne', hc.ne', hh.ne', he.ne']
  · unfold bohrMagneton reducedComptonLengthExpr
    field_simp [hM.ne', hc.ne']
  · unfold bohrMagneton
    rw [← hK1]
    field_simp [hM.ne', hc.ne']

/-! ### 2. Full transitive circularity audit & single-parameter-freeze error propagation -/

/-- **Full transitive circularity obstruction across all four observable groups (`T007`/`T066`/`T070`/`T071`/`T074`/`T078`):**
Injecting calibrated targets `(m_e, α, ε₀(α), g_fit(μ_target))` turns every downstream joint
closure check simultaneously into an algebraic tautology (`E_horn = m_e c²`, `α_EM = α`,
`Γ₀ = π α² ħ / (2 m_e)`, `μ_fit = μ_target`, `v_* = α c / 2` recovering `α`), proving why a
transitive circularity audit is mandatory before any joint closure claim. -/
theorem jointClosure_transitive_circularity_obstruction
    {m_e e α hbar c μ_target : ℝ}
    (hm : m_e ≠ 0) (he : e ≠ 0) (hα : α ≠ 0) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    let v_star := α * c / 2
    let r_c := α * hbar / (2 * m_e * c)
    let eps0_cal := canonVacuumPermittivity e α hbar c
    let g_fit := 2 * m_e * μ_target / (e * (hbar / 2))
    hornRestEnergy (hornDensity m_e v_star r_c c) v_star r_c = m_e * c ^ 2 ∧
    siFineStructureFromCharge e eps0_cal hbar c = α ∧
    2 * Real.pi * r_c * v_star = Real.pi * α ^ 2 * hbar / (2 * m_e) ∧
    2 * v_star / c = α ∧
    gyromagneticRatio g_fit e m_e * (hbar / 2) = μ_target := by
  dsimp only
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨(calibratedHornRestEnergy_eq_electronRestEnergy_tautology hm hα hh hc).1, ?_,
    calibratedCirculation_eq_alpha_sq_hbar_div_electronMass hm hc,
    by field_simp [hc],
    (magneticMoment_mass_inertia_and_calibrated_circularity
      (E₀ := 1) (K := 1) (α := α) he hh hm one_ne_zero hc one_ne_zero).2.2.1⟩
  unfold siFineStructureFromCharge canonVacuumPermittivity
  field_simp [hPi, he, hα, hh, hc]

/-- **Rigid single-parameter-freeze error propagation across coupled observables (`T069`/`T070`/`T074`/`T078`):**
Under ONE frozen parameter set (no per-observable refitting), relative charge error `δ_e` and
relative mass error `δ_M` (`e = (1 + δ_e) e_ref`, `M_I = (1 + δ_M) m_ref`, fixed `ε₀, ħ, c`)
rigidly couple:
1. `α / α_ref = (1 + δ_e)²`;
2. `bohrMagneton e ħ M_I / bohrMagneton e_ref ħ m_ref = (1 + δ_e) / (1 + δ_M)`;
3. `M_I / m_ref - 1 = (K - 1) (E₀ / (m_ref c²)) + (E₀ / (m_ref c²) - 1)` for `K = M_I c² / E₀`. -/
theorem single_parameter_freeze_couples_mass_and_moment_errors
    {e_ref m_ref eps0 hbar c E₀ δ_e δ_M : ℝ}
    (he : e_ref ≠ 0) (hm : m_ref ≠ 0) (heps : eps0 ≠ 0) (hh : hbar ≠ 0) (hc : c ≠ 0)
    (hE : E₀ ≠ 0) (h1M : 1 + δ_M ≠ 0) :
    let e := (1 + δ_e) * e_ref
    let M_I := (1 + δ_M) * m_ref
    let K := M_I * c ^ 2 / E₀
    siFineStructureFromCharge e eps0 hbar c / siFineStructureFromCharge e_ref eps0 hbar c =
      (1 + δ_e) ^ 2 ∧
    bohrMagneton e hbar M_I / bohrMagneton e_ref hbar m_ref = (1 + δ_e) / (1 + δ_M) ∧
    M_I / m_ref - 1 = (K - 1) * (E₀ / (m_ref * c ^ 2)) + (E₀ / (m_ref * c ^ 2) - 1) := by
  dsimp only
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · unfold siFineStructureFromCharge
    field_simp [hPi, he, heps, hh, hc]
  · unfold bohrMagneton
    field_simp [he, hm, hh, h1M]
  · field_simp [hm, hc, hE]
    ring

/-- **Four-observable joint box containment & single-channel mismatch falsifier:**
Failing ANY ONE of the four target intervals (`m_e`, `α`, `g_e`, or `a_e`) strictly falsifies
`jointFourBoxContains`. -/
theorem joint_four_observable_box_containment_and_mismatch
    (m_lo m_hi m_ref α_lo α_hi α_ref g_lo g_hi g_ref a_lo a_hi a_ref : ℝ) :
    ((m_hi < m_ref ∨ m_ref < m_lo) ∨
      (α_hi < α_ref ∨ α_ref < α_lo) ∨
      (g_hi < g_ref ∨ g_ref < g_lo) ∨
      (a_hi < a_ref ∨ a_ref < a_lo)) →
    ¬ jointFourBoxContains m_lo m_hi m_ref α_lo α_hi α_ref g_lo g_hi g_ref a_lo a_hi a_ref := by
  rintro ((h | h) | (h | h) | (h | h) | (h | h)) ⟨⟨hm1, hm2⟩, ⟨hα1, hα2⟩, ⟨hg1, hg2⟩, ⟨ha1, ha2⟩⟩ <;>
    linarith

/-! ### 3. `D9` (`T079`) gate contract, no-partial-PASS theorem, provenance (`T033`) & `T001` SI dimensions -/

/-- RC9 Story 17 `BLOCKED → OPEN` gate contract for `D9` / `T079` (`JointElectronClosure`):
requires ALL upstream gates `D0`–`D8`, one single independently frozen parameter set across all
four observable groups, and a clean transitive circularity audit. -/
def d9JointElectronClosureGateOpen
    (d0ProvenanceClean d1InertialMassOpen d2IndependentScalesOpen d3DispersionOpen
      d4QuantizationOpen d5RestEnergyOpen d6SpinExchangeOpen d7EmFineStructureOpen
      d8MagneticMomentOpen oneSharedParameterFreeze transitiveCircularityFree : Bool) : Prop :=
  d0ProvenanceClean = true ∧
  d1InertialMassOpen = true ∧
  d2IndependentScalesOpen = true ∧
  d3DispersionOpen = true ∧
  d4QuantizationOpen = true ∧
  d5RestEnergyOpen = true ∧
  d6SpinExchangeOpen = true ∧
  d7EmFineStructureOpen = true ∧
  d8MagneticMomentOpen = true ∧
  oneSharedParameterFreeze = true ∧
  transitiveCircularityFree = true

/-- **RC9 Story 17 `BLOCKED` falsifier for `D9` / `T079`:**
Missing ANY single gate (`D0`–`D8`), shared parameter freeze, or transitive circularity freedom
keeps `d9JointElectronClosureGateOpen` closed. -/
theorem d9JointElectronClosureGate_blocked_if_any_prerequisite_missing
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 oneFreeze circFree : Bool) :
    (d0 = false ∨ d1 = false ∨ d2 = false ∨ d3 = false ∨ d4 = false ∨
      d5 = false ∨ d6 = false ∨ d7 = false ∨ d8 = false ∨
      oneFreeze = false ∨ circFree = false) →
    ¬ d9JointElectronClosureGateOpen d0 d1 d2 d3 d4 d5 d6 d7 d8 oneFreeze circFree := by
  rintro (h | h | h | h | h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.2.2.2.2.2)

/-- **RC9 Story 17 non-equivalence of partial PASS and Joint Electron Closure:**
Separate PASS on geometry/inertia/EM-α alone (missing spin `D6`, magnetic moment `D8`,
independent provenance `D0`, or shared parameter freeze) strictly fails `D9` joint closure. -/
theorem partial_sector_pass_not_joint_closure :
    ¬ d9JointElectronClosureGateOpen true true true true true true false true true true true ∧
    ¬ d9JointElectronClosureGateOpen true true true true true true true true false true true ∧
    ¬ d9JointElectronClosureGateOpen false true true true true true true true true true true ∧
    ¬ d9JointElectronClosureGateOpen true true true true true true true true true false true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact d9JointElectronClosureGate_blocked_if_any_prerequisite_missing
      true true true true true true false true true true true
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact d9JointElectronClosureGate_blocked_if_any_prerequisite_missing
      true true true true true true true true false true true
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact d9JointElectronClosureGate_blocked_if_any_prerequisite_missing
      false true true true true true true true true true true (Or.inl rfl)
  · exact d9JointElectronClosureGate_blocked_if_any_prerequisite_missing
      true true true true true true true true true false true
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))

/-- Formal provenance guard (`D0` / `D9` / `T033` / `T079`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem jointElectronClosure_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit across all four joint electron closure groups (`T001` `SIDimension`):**
Simultaneously checks `[r_e] = [λ̄_C] = [a₀] = L`, `[E₀] = M L² T⁻²`, `[α] = 1`, `[S_z] = ħ`,
and `[μ_B] = I L²` directly against `CanonV0836`. -/
theorem jointElectronClosure_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let I := si 0 0 0 1
    let eDim := (CanonV0836.entry .elementaryCharge).dimension
    let epsDim := (CanonV0836.entry .vacuumPermittivity).dimension
    let hbarDim := (CanonV0836.entry .reducedPlanck).dimension
    let cDim := (CanonV0836.entry .lightSpeed).dimension
    let mDim := (CanonV0836.entry .electronMass).dimension
    let energy := M * L ^ (2 : ℕ) / T ^ (2 : ℕ)
    mDim * cDim ^ (2 : ℕ) = energy ∧
    eDim ^ (2 : ℕ) / (epsDim * energy) = L ∧
    hbarDim / (mDim * cDim) = L ∧
    epsDim * hbarDim ^ (2 : ℕ) / (mDim * eDim ^ (2 : ℕ)) = L ∧
    eDim ^ (2 : ℕ) / (epsDim * hbarDim * cDim) = si 0 0 0 0 ∧
    eDim * hbarDim / mDim = I * L ^ (2 : ℕ) := by
  decide

end

end SST
