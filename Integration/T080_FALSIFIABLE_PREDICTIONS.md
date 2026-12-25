# T080 · Falsifiable predictions & six-class exclusion criteria (`D9` / `G9`), blind/reveal protocol & `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/FalsifiablePredictions.lean` formalizes the mathematical
obligations of the RC9 Story 17 (`T080` / `D9` / `G9`:
`FalsifiablePredictions`, the Electron Closure roadmap endpoint consolidating
all six falsification and exclusion classes, blind/reveal anti-circularity,
combined uncertainty budgets, and explicit `G9 = NOT_RUN` /
`EXPLORATORY_NOT_CERTIFIED` boundaries) while linking directly back to
twenty-four registered earlier `SST_T0xx` theorem families (`T001`, `T007`,
`T015`, `T025`, `T033`, `T036`, `T044–T045`, `T055–T056`, `T058–T059`, `T066`,
`T068–T070`, `T072`, `T074–T079`, `T081`). Empirical validation (`G9`),
blind/reveal (`TC09`/`TC10`), and `G7–G8` remain `NOT_RUN`, and physical
provenance remains `UNRESOLVED`.

1. **Combined uncertainty-budget verdict logic & interval trichotomy.**
   - `combinedUncertaintyMargin`, `predictionAccepted`, `predictionRejected`,
     `intervalContainmentAccepted`, `intervalDisjointRejected`,
     `intervalInconclusive`, and `blindPredictionProtocolValid`.
   - `uncertainty_budget_trichotomy_and_monotonicity` proves exact
     acceptance/rejection complementarity, mutually exclusive / exhaustive
     interval trichotomy, and monotonicity under interval refinement.

2. **Blind/reveal anti-circularity guard (`no target reuse`).**
   - `blind_prediction_no_target_reuse_tautology_guard` proves that target-reusing
     calibration proxies (`T007`/`T070` horn mass, `T074` calibrated `α`,
     `T078` fitted `g_fit`) trivially pass `predictionAccepted` for every
     nonnegative uncertainty budget with zero falsifying power.

3. **All six RC9 Story 17 falsification & exclusion classes consolidated across `T001–T079`.**
   - `mathematical_and_numerical_falsifiers_from_T025_T044_T069_T074`
     (Classes 1 & 2): `T025` `χ_E ≠ 2π`, `T056`/`T075` integer self-linking,
     `T076` `SO(3)` integer spin `l(l+1) ≠ 3/4`, `T069` quadratic Hessian
     stencil exactness, and `T074` `L09` inverse relative-error envelope.
   - `physical_and_carrier_exclusion_criteria_T059_T069_T070_T078`
     (Classes 3 & 4): `K = 2` inertial-mass rejection and halved `μ_B`,
     Fan et al. (2023) `3σ` anomaly window rejection (`a_lo ≥ 2/1000`),
     `T(2, 3)` negative leading twist (`c₂ = -15/16 < 0`), and `T(3, 2)` 2-loop
     QED discrepancy (`> 37/100`).
   - `constitutive_and_model_class_exclusions_T058_T066_T072_T078`
     (Classes 5 & 6): `T058` proportional-current `g = 1` exclusion against
     `g_ref ∈ (3/2, 5/2)`, `T072` positive-mass Yukawa screening exclusion of
     an unscreened `1/r²` Coulomb limit, `T066`/`T070` classical Euler
     similarity scale non-selection, and `T078` universal exclusion of the
     entire infinite `T(p, 2)` pure-quadratic model class (`∀ p ∈ ℕ⁺`).

4. **Joint-closure falsification link (`T079`), `G9` gate, provenance (`T033`) & 7-component SI dimensions (`T001`).**
   - `falsification_of_any_channel_falsifies_joint_closure`,
     `g9EmpiricalValidationGateOpen`,
     `g9EmpiricalValidationGate_blocked_if_any_prerequisite_missing`,
     `falsifiablePredictions_provenance_unresolved`, and
     `falsifiablePredictions_si_dimensions`.

## Open obligations

- Supply independent predictions from a single `D9`-closed carrier state with
  hash-frozen `blind_prediction` artifacts and pre-registered uncertainty
  budgets.
- Execute `G7` independent review, `G8` Workbench parity, and `G9`
  `reveal_report` empirical validation.
