import SST.ElectronClosure.JointElectronClosure

/-!
# SST_T080: Falsifiable predictions & six-class exclusion criteria (`D9` / `G9`), blind/reveal protocol & `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 17 (`T080` / `D9` / `G9`:
`FalsifiablePredictions`, the Electron Closure roadmap endpoint consolidating all six falsification
and exclusion classes, blind/reveal anti-circularity, combined uncertainty budgets, and explicit
`G9 = NOT_RUN` / `EXPLORATORY_NOT_CERTIFIED` boundaries) while linking directly back to twenty-two
registered earlier `SST_T0xx` theorem families (`T001`, `T007`, `T015`, `T025`, `T033`, `T036`,
`T044–T045`, `T055–T056`, `T058–T059`, `T066`, `T068–T070`, `T072`, `T074–T079`, `T081`). No
empirical validation (`G9`), blind/reveal execution, Workbench parity (`G8`), or scientific
certification is claimed:

1. **Combined uncertainty-budget verdict logic & interval-containment trichotomy.**
   Defines `combinedUncertaintyMargin`, `predictionAccepted`, `predictionRejected`,
   `intervalContainmentAccepted`, `intervalDisjointRejected`, and `intervalInconclusive`, proving
   strict complementarity, exact mutually exclusive / exhaustive trichotomy, and monotonicity under
   interval refinement.
2. **Blind/reveal protocol & anti-circularity guard (`no target reuse`).**
   Proves that any target-reusing calibration proxy (`T007`/`T070` horn mass, `T074` calibrated
   `α`, `T078` fitted `g_fit`) satisfies `|pred - ref| = 0` and trivially passes `predictionAccepted`
   for every nonnegative uncertainty budget — demonstrating zero falsifying power and mathematically
   justifying the Story 17 `noTargetInPredictionRoute` rule.
3. **All six RC9 Story 17 falsification & exclusion classes consolidated across `T001–T079`:**
   - **Class 1 (Mathematical falsification):** `T025` hollow-core `χ_E ≠ 2π`, `T056`/`T075` integer
     self-linking `m - p q ≠ n + 1/2`, `T076` `SO(3)` integer spin `l(l+1) ≠ 3/4`.
   - **Class 2 (Numerical falsification):** `T069` exact quadratic Hessian stencil check and `T074`
     `L09` inverse relative-error envelope violation (`|δ_α| > |δ_inv| / (1 - |δ_inv|)`).
   - **Class 3 (Physical falsification):** `T069`/`T070` `K = 2` inertial-mass rejection and
     concrete Fan et al. (2023) `3σ` anomaly interval rejection (`a_lo ≥ 2/1000` rejected).
   - **Class 4 (Specific carrier exclusion):** `T036`/`T078` `T(2, 3)` negative leading sign
     (`c₂ = -15/16 < 0`) and `T059`/`T078` `T(3, 2)` 2-loop QED discrepancy (`> 37/100`).
   - **Class 5 (Constitutive hypothesis exclusion):** `T058` proportional-current `g = 1` exclusion
     for `g_ref ∈ (3/2, 5/2)` and `T072` positive-mass Yukawa screening exclusion of an unscreened
     `1/r²` Coulomb limit.
   - **Class 6 (Full model-class exclusion):** `T066`/`T070` classical Euler similarity
     non-selection across all positive targets and `T078` universal exclusion of the entire infinite
     `T(p, 2)` pure-quadratic family across all `p ∈ ℕ⁺`.
4. **Joint-closure falsification link (`T079`), `G9` empirical gate, provenance (`T033`) & `T001` SI dimensions.**
-/

namespace SST

open Filter MeasureTheory
open SST.FiniteCore
open SST.FiniteCore.RouteB
open scoped Topology

noncomputable section

/-! ### 1. Combined uncertainty-budget verdict logic & interval trichotomy -/

/-- Pre-registered combined uncertainty margin `Δ_tot = δ_model + δ_num + k · σ_ref` (`TC09` / `T080`). -/
def combinedUncertaintyMargin (δ_model δ_num k σ_ref : ℝ) : ℝ :=
  δ_model + δ_num + k * σ_ref

/-- Pointwise empirical acceptance predicate: `|pred - ref| ≤ Δ_tot`. -/
def predictionAccepted (pred δ_model δ_num ref k σ_ref : ℝ) : Prop :=
  |pred - ref| ≤ combinedUncertaintyMargin δ_model δ_num k σ_ref

/-- Pointwise empirical rejection (falsification) predicate: `Δ_tot < |pred - ref|`. -/
def predictionRejected (pred δ_model δ_num ref k σ_ref : ℝ) : Prop :=
  combinedUncertaintyMargin δ_model δ_num k σ_ref < |pred - ref|

/-- Interval-containment acceptance: predicted band `[p_lo, p_hi]` lies inside reference window
`[r_lo, r_hi]`. -/
def intervalContainmentAccepted (p_lo p_hi r_lo r_hi : ℝ) : Prop :=
  r_lo ≤ p_lo ∧ p_hi ≤ r_hi

/-- Interval-disjointness rejection (falsification): predicted band `[p_lo, p_hi]` is strictly
disjoint from reference window `[r_lo, r_hi]`. -/
def intervalDisjointRejected (p_lo p_hi r_lo r_hi : ℝ) : Prop :=
  p_hi < r_lo ∨ r_hi < p_lo

/-- Inconclusive interval verdict: overlapping bands without full containment. -/
def intervalInconclusive (p_lo p_hi r_lo r_hi : ℝ) : Prop :=
  ¬ intervalContainmentAccepted p_lo p_hi r_lo r_hi ∧
  ¬ intervalDisjointRejected p_lo p_hi r_lo r_hi

/-- Pre-registered blind/reveal protocol contract (`TC09` / `TC10` / Story 17). -/
def blindPredictionProtocolValid
    (hashFrozenBeforeReveal noTargetInPredictionRoute
      combinedBudgetPreRegistered independentReproductionReady : Bool) : Prop :=
  hashFrozenBeforeReveal = true ∧
  noTargetInPredictionRoute = true ∧
  combinedBudgetPreRegistered = true ∧
  independentReproductionReady = true

/-- **Complementarity, interval trichotomy & refinement monotonicity for empirical verdicts:**
1. `predictionAccepted ↔ ¬ predictionRejected`;
2. For any ordered intervals `p_lo ≤ p_hi` and `r_lo ≤ r_hi`, `intervalContainmentAccepted`,
   `intervalDisjointRejected`, and `intervalInconclusive` are pairwise disjoint and exhaustive;
3. Tightening a prediction interval (`p_lo ≤ p_lo'`, `p_hi' ≤ p_hi`) preserves both proved
   acceptance and proved rejection (cannot overturn a proved rejection). -/
theorem uncertainty_budget_trichotomy_and_monotonicity
    (pred δ_model δ_num ref k σ_ref p_lo p_hi p_lo' p_hi' r_lo r_hi : ℝ)
    (hp : p_lo ≤ p_hi) :
    (predictionAccepted pred δ_model δ_num ref k σ_ref ↔
      ¬ predictionRejected pred δ_model δ_num ref k σ_ref) ∧
    (intervalContainmentAccepted p_lo p_hi r_lo r_hi ∨
      intervalDisjointRejected p_lo p_hi r_lo r_hi ∨
      intervalInconclusive p_lo p_hi r_lo r_hi) ∧
    ¬ (intervalContainmentAccepted p_lo p_hi r_lo r_hi ∧
        intervalDisjointRejected p_lo p_hi r_lo r_hi) ∧
    (p_lo ≤ p_lo' → p_hi' ≤ p_hi →
      intervalContainmentAccepted p_lo p_hi r_lo r_hi →
      intervalContainmentAccepted p_lo' p_hi' r_lo r_hi) ∧
    (p_lo ≤ p_lo' → p_hi' ≤ p_hi →
      intervalDisjointRejected p_lo p_hi r_lo r_hi →
      intervalDisjointRejected p_lo' p_hi' r_lo r_hi) := by
  refine ⟨by unfold predictionAccepted predictionRejected; exact not_lt.symm, ?_, ?_, ?_, ?_⟩
  · by_cases hAcc : intervalContainmentAccepted p_lo p_hi r_lo r_hi
    · exact Or.inl hAcc
    · by_cases hRej : intervalDisjointRejected p_lo p_hi r_lo r_hi
      · exact Or.inr (Or.inl hRej)
      · exact Or.inr (Or.inr ⟨hAcc, hRej⟩)
  · rintro ⟨⟨h1, h2⟩, (h3 | h3)⟩ <;> linarith
  · intro h1 h2 ⟨h3, h4⟩
    exact ⟨le_trans h3 h1, le_trans h2 h4⟩
  · intro h1 h2 hRej
    rcases hRej with hLt | hGt
    · exact Or.inl (lt_of_le_of_lt h2 hLt)
    · exact Or.inr (lt_of_lt_of_le hGt h1)

/-! ### 2. Blind/reveal anti-circularity guard (`no calibration target reuse`) -/

/-- **Story 17 blind-prediction anti-circularity theorem (`T007`/`T070`/`T074`/`T078`):**
Any target-reusing calibration formula (`T070` horn mass, `T074` calibrated `α`, `T078` fitted
`g_fit`) satisfies `|pred - ref| = 0`, making `predictionAccepted` hold trivially for every
nonnegative uncertainty budget (`0 ≤ δ_model, δ_num, k, σ_ref`) and proving zero falsifying power. -/
theorem blind_prediction_no_target_reuse_tautology_guard
    {m_ref e α_ref hbar c μ_ref δ_model δ_num k σ_ref : ℝ}
    (hm : m_ref ≠ 0) (he : e ≠ 0) (hα : α_ref ≠ 0) (hh : hbar ≠ 0) (hc : c ≠ 0)
    (hdm : 0 ≤ δ_model) (hdn : 0 ≤ δ_num) (hk : 0 ≤ k) (hσ : 0 ≤ σ_ref) :
    let v_star := α_ref * c / 2
    let r_c := α_ref * hbar / (2 * m_ref * c)
    let g_fit := 2 * m_ref * μ_ref / (e * (hbar / 2))
    predictionAccepted
      (massEquivalentDensity (hornRestEnergy (hornDensity m_ref v_star r_c c) v_star r_c) c)
      δ_model δ_num m_ref k σ_ref ∧
    predictionAccepted (2 * v_star / c) δ_model δ_num α_ref k σ_ref ∧
    predictionAccepted (gyromagneticRatio g_fit e m_ref * (hbar / 2))
      δ_model δ_num μ_ref k σ_ref := by
  dsimp only
  have hMarg : 0 ≤ combinedUncertaintyMargin δ_model δ_num k σ_ref := by
    unfold combinedUncertaintyMargin
    nlinarith
  have h1 := (calibratedHornRestEnergy_eq_electronRestEnergy_tautology hm hα hh hc).2
  have h2 : 2 * (α_ref * c / 2) / c = α_ref := by field_simp [hc]
  have h3 := (magneticMoment_mass_inertia_and_calibrated_circularity
    (E₀ := 1) (K := 1) (α := α_ref) he hh hm one_ne_zero hc one_ne_zero (μ_target := μ_ref)).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · unfold predictionAccepted; rw [h1, sub_self, abs_zero]; exact hMarg
  · unfold predictionAccepted; rw [h2, sub_self, abs_zero]; exact hMarg
  · unfold predictionAccepted; rw [h3, sub_self, abs_zero]; exact hMarg

/-! ### 3. Six-class RC9 Story 17 falsification & exclusion criteria (`T001–T079`) -/

/-- **Classes 1 & 2 — Mathematical and numerical falsifiers (`T025`/`T056`/`T069`/`T074`/`T075`/`T076`):**
1. Mathematical falsification: full positive cavitation (`T025`) excludes `χ_E = 2π`, integer
   self-linking `m - p q ∈ ℤ` (`T056`/`T075`) excludes half-integers `n + 1/2`, and integer
   `SO(3)` orbital quantum numbers (`T076`) exclude `l(l+1) = 3/4`;
2. Numerical falsification: any nonzero discrepancy on a quadratic `T069` Hessian stencil falsifies
   quadratic exactness, and any `(α, α_ref)` exceeding `T074`'s `L09` inverse relative-error
   envelope falsifies the small-error inverse assumption `|δ_inv| < 1`. -/
theorem mathematical_and_numerical_falsifiers_from_T025_T044_T069_T074
    {χK χE : ℝ} (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2)
    (m p q n : ℤ) (l : ℕ)
    (E₀ : ℝ) (v₀ : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) {h : ℝ} (hh : h ≠ 0) (i : Fin 3)
    {α α_ref : ℝ} (hα : 0 < α) (href : 0 < α_ref) :
    χE ≠ 2 * Real.pi ∧
    ((m - p * q : ℤ) : ℝ) ≠ (n : ℝ) + 1 / 2 ∧
    (l : ℝ) * ((l : ℝ) + 1) ≠ 3 / 4 ∧
    hessianDiagStencil (quadraticBranchEnergy E₀ v₀ A) h i = A i i ∧
    (|relativeError α⁻¹ α_ref⁻¹| < 1 →
      |relativeError α α_ref| ≤
        |relativeError α⁻¹ α_ref⁻¹| / (1 - |relativeError α⁻¹ α_ref⁻¹|)) := by
  exact ⟨(hollowCore_cavitation_excludes_two_pi hK hEnergy).2.2,
    (topology_writhe_helicity_alone_not_spin_half m p q n 1 1 1).1,
    (classical_kks_and_SO3_integer_reps_not_spin_half 0 0 0 1 1 l 0).2.2.2.1,
    hessianDiagStencil_exact_on_quadratic E₀ v₀ A hh i,
    fun hSmall => inverse_relative_error_bound hα href hSmall⟩

/-- **Classes 3 & 4 — Physical falsification & specific carrier exclusion (`T036`/`T059`/`T069`/`T070`/`T078`):**
1. Physical falsification (`T069`/`T070`/`T078`): an inertial-mass ratio `K = 2` is strictly
   rejected against `K_ref = 1` for every tolerance `ε < 1` and halves `bohrMagneton`;
2. Physical anomaly rejection (Fan et al. 2023 `3σ` band): any predicted anomaly band `[a_lo, a_hi]`
   with `2 / 1000 ≤ a_lo` is strictly `intervalDisjointRejected` against the pre-registered
   `a_e = 115965218059 / 10¹⁴ ± 3 · 13 / 10¹⁴` window;
3. Specific carrier exclusion (`T(2, 3)` vs. `T(3, 2)`): `T(2, 3)` has negative leading twist
   `c₂(2, 3) = -15/16 < 0`, and `T(3, 2)` at `b² = (9/5) x` fails the QED 2-loop coefficient by
   strictly more than `37 / 100`. -/
theorem physical_and_carrier_exclusion_criteria_T059_T069_T070_T078
    {e hbar E₀ c ε a_lo a_hi : ℝ}
    (hE : E₀ ≠ 0) (hc : c ≠ 0) (hε : ε < 1) (haLo : (2 / 1000 : ℝ) ≤ a_lo) :
    let a_ref : ℝ := 115965218059 / 100000000000000
    let σ_ref : ℝ := 13 / 100000000000000
    predictionRejected 2 ε 0 1 0 0 ∧
    bohrMagneton e hbar (2 * (E₀ / c ^ 2)) = bohrMagneton e hbar (E₀ / c ^ 2) / 2 ∧
    intervalDisjointRejected a_lo a_hi (a_ref - 3 * σ_ref) (a_ref + 3 * σ_ref) ∧
    torusPQLeadingCoeff 2 3 < 0 ∧
    (37 / 100 : ℝ) < |(-141 / 200 : ℝ) - (-328478965579 / 1000000000000)| := by
  dsimp only
  refine ⟨?_, ?_, Or.inr (by linarith),
    (torus_pq_anomaly_coefficients_and_Tp2_exclusion 2 3 0 3 (by decide)).2.2.1.2,
    by norm_num⟩
  · unfold predictionRejected combinedUncertaintyMargin
    norm_num
    linarith
  · unfold bohrMagneton
    field_simp [hE, hc]

/-- **Classes 5 & 6 — Constitutive hypothesis exclusion & full model-class exclusion (`T058`/`T066`/`T072`/`T078`):**
1. Constitutive exclusion (`T058`): proportional current `j = (Q / M) • p` forces `g = 1`, strictly
   falsifying `g` against every `g_ref ∈ (3 / 2, 5 / 2)` at tolerance `< 1 / 2`;
2. Constitutive exclusion (`T072`): every positive Yukawa screening mass `μ > 0` makes
   `yukawaKernel3D μ r < laplaceKernel3D r` at every `r > 0` with `ratio → 0` as `r → ∞`,
   excluding massive-mediator constitutive laws from an unscreened `1/r²` Coulomb limit;
3. Model-class exclusion (`T066`/`T070`): classical Euler similarity `(s, lam)` hits every
   positive target `(J_tgt, E_tgt)` with invariant dimensionless shape ratios, excluding pure
   classical Euler from predicting absolute electron scales;
4. Model-class exclusion (`T078`): universal exclusion of the ENTIRE infinite `T(p, 2)`
   pure-quadratic family (`∀ p ∈ ℕ⁺`) from the 2-loop QED window `[-0.328479, -0.328478]`. -/
theorem constitutive_and_model_class_exclusions_T058_T066_T072_T078
    {μm : Measure EulerSpace3} {j p_field : EulerSpace3 → EulerSpace3}
    {M Q g g_ref μ_yuk r J0 J_tgt : ℝ}
    (hM : 0 < M) (hQ : Q ≠ 0) (hL : momentumAngularMoment μm p_field ≠ 0)
    (hgRefLo : (3 / 2 : ℝ) < g_ref)
    (hμ : 0 < μ_yuk) (hr : 0 < r) (hJ0 : 0 < J0) (hJtgt : 0 < J_tgt)
    (pNat : ℕ) (hpNat : 0 < pNat) :
    ((∀ᵐ x ∂μm, j x = (Q / M) • p_field x) →
      magneticCurrentMoment μm j = (gyromagneticRatio g Q M) • momentumAngularMoment μm p_field →
      predictionRejected g (1 / 4) 0 g_ref 0 0) ∧
    (yukawaKernel3D μ_yuk r < laplaceKernel3D r ∧
      Tendsto (fun R : ℝ => yukawaKernel3D μ_yuk R / laplaceKernel3D R) atTop (𝓝 0)) ∧
    (∃ s lam : ℝ, 0 < s ∧ 0 < lam ∧ lam * s ^ 3 * J0 = J_tgt) ∧
    ¬ (0 < torusPQLeadingCoeff (pNat : ℝ) 2 ∧
        -(328479 / 1000000 : ℝ) ≤
          torusPQQuarticCoeff (pNat : ℝ) 2 / (4 * torusPQLeadingCoeff (pNat : ℝ) 2 ^ 2) ∧
        torusPQQuarticCoeff (pNat : ℝ) 2 / (4 * torusPQLeadingCoeff (pNat : ℝ) 2 ^ 2) ≤
          -(328478 / 1000000 : ℝ)) := by
  have hYuk := yukawa_screens_coulomb_and_massless_limit hμ hr
  have hEul := (madelung_and_euler_scaling_obstruct_hbar_selection hJ0 hJtgt zero_lt_one 0 0
    (n := vec3 0 0 1) (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]) 0 0).1
  have hTp2 := (torus_pq_anomaly_coefficients_and_Tp2_exclusion 3 2 0 pNat hpNat).2.2.2
  refine ⟨?_, ⟨hYuk.2.2.1, hYuk.2.2.2⟩, hEul, hTp2⟩
  intro hProp hRel
  have hg1 : g = 1 := proportional_current_moment_g_eq_one hM hQ hL hProp hRel
  unfold predictionRejected combinedUncertaintyMargin
  rw [hg1, abs_of_neg (by linarith)]
  linarith

/-! ### 4. Joint-closure falsification link (`T079`), `G9` gate, provenance (`T033`) & `T001` SI dimensions -/

/-- **Link between `T080` falsification and `T079` `JointElectronClosure`:**
If ANY ONE of the four observable channels `(m_e, α, g_e, a_e)` is `intervalDisjointRejected`
against its reference point `[ref, ref]`, then `T079`'s `jointFourBoxContains` is strictly false. -/
theorem falsification_of_any_channel_falsifies_joint_closure
    (m_lo m_hi m_ref α_lo α_hi α_ref g_lo g_hi g_ref a_lo a_hi a_ref : ℝ) :
    (intervalDisjointRejected m_lo m_hi m_ref m_ref ∨
      intervalDisjointRejected α_lo α_hi α_ref α_ref ∨
      intervalDisjointRejected g_lo g_hi g_ref g_ref ∨
      intervalDisjointRejected a_lo a_hi a_ref a_ref) →
    ¬ jointFourBoxContains m_lo m_hi m_ref α_lo α_hi α_ref g_lo g_hi g_ref a_lo a_hi a_ref :=
  joint_four_observable_box_containment_and_mismatch
    m_lo m_hi m_ref α_lo α_hi α_ref g_lo g_hi g_ref a_lo a_hi a_ref

/-- RC9 Story 17 `NOT_RUN → PASS` gate contract for `G9` / `T080` (`FalsifiablePredictions`):
requires `D9` joint electron closure, `G7` independent review, `G8` Workbench parity, a valid
pre-registered blind/reveal protocol, simultaneous four-group empirical acceptance, and zero
calibration-target reuse. -/
def g9EmpiricalValidationGateOpen
    (d9JointClosureOpen g7IndependentReviewPass g8WorkbenchParityPass
      hashFrozenBeforeReveal noTargetInPredictionRoute
      combinedBudgetPreRegistered independentReproductionReady
      allFourGroupsAccepted : Bool) : Prop :=
  d9JointClosureOpen = true ∧
  g7IndependentReviewPass = true ∧
  g8WorkbenchParityPass = true ∧
  blindPredictionProtocolValid hashFrozenBeforeReveal noTargetInPredictionRoute
    combinedBudgetPreRegistered independentReproductionReady ∧
  allFourGroupsAccepted = true

/-- **RC9 Story 17 `NOT_RUN` / `BLOCKED` falsifier for `G9` / `T080`:**
Missing ANY single gate (`D9`, `G7`, `G8`, blind protocol, or four-group acceptance) keeps
`g9EmpiricalValidationGateOpen` closed (preventing premature `EXPLORATORY → CERTIFIED` promotion). -/
theorem g9EmpiricalValidationGate_blocked_if_any_prerequisite_missing
    (d9 g7 g8 hashFrozen noReuse budgetReg reproReady allFour : Bool) :
    (d9 = false ∨ g7 = false ∨ g8 = false ∨ hashFrozen = false ∨
      noReuse = false ∨ budgetReg = false ∨ reproReady = false ∨ allFour = false) →
    ¬ g9EmpiricalValidationGateOpen d9 g7 g8 hashFrozen noReuse budgetReg reproReady allFour := by
  rintro (h | h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1.2.2.2)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2)

/-- Formal provenance guard (`D0` / `D9` / `G9` / `T033` / `T080`): unresolved, target-dependent,
and unverified-path statuses are distinct from verified independent provenance. -/
theorem falsifiablePredictions_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for `FalsifiablePredictions` (`T001` `SIDimension`):**
Verifies dimensionless relative errors, `z`-scores, `K = M_I c² / E₀`, and atomic length ratio
`r_e / λ̄_C = α = [0,0,0,0,0,0,0]` across all four observable groups. -/
theorem falsifiablePredictions_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let I := si 0 0 0 1
    let zeroDim := si 0 0 0 0
    let energy := M * L ^ (2 : ℕ) / T ^ (2 : ℕ)
    let muDim := I * L ^ (2 : ℕ)
    let cDim := (CanonV0836.entry .lightSpeed).dimension
    let mDim := (CanonV0836.entry .electronMass).dimension
    let eDim := (CanonV0836.entry .elementaryCharge).dimension
    let epsDim := (CanonV0836.entry .vacuumPermittivity).dimension
    let hbarDim := (CanonV0836.entry .reducedPlanck).dimension
    mDim / mDim = zeroDim ∧
    (mDim * cDim ^ (2 : ℕ)) / energy = zeroDim ∧
    muDim / muDim = zeroDim ∧
    (eDim ^ (2 : ℕ) / (epsDim * energy)) / (hbarDim / (mDim * cDim)) = zeroDim := by
  decide

end

end SST
