# T079 · Joint electron closure (`D9`), single-parameter-freeze four-group consistency, transitive circularity audit & `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/JointElectronClosure.lean` formalizes the mathematical
obligations of the RC9 Story 17 (`T079` / `D9`: `JointElectronClosure`, blocked
until `D1–D8`, requiring one physical model, one carrier class, one
independently frozen parameter set across all four electron observable groups,
a full transitive circularity audit, and explicitly rejecting partial sector
PASS as joint closure) while linking directly back to twenty-five registered
earlier `SST_T0xx` theorem families (`T001`, `T004`, `T006–T008`, `T025`,
`T033`, `T044–T045`, `T058–T059`, `T066–T078`, `T081`). Gate `D9` remains
`BLOCKED`, blind/reveal (`TC09`/`TC10`) and `G7–G9` remain `NOT_RUN`, and
physical joint-closure provenance remains `UNRESOLVED`.

1. **Single-parameter-freeze four-group cross-consistency (`D5`–`D8`).**
   - `classicalElectronRadiusExpr`, `reducedComptonLengthExpr`, and
     `bohrRadiusExpr` express `r_e`, `λ̄_C`, and `a₀` from one shared parameter
     tuple `(e, M_I, E₀, ε₀, μ₀, ħ, c, g_e, r)`.
   - `jointElectron_fourGroup_cross_consistency` proves simultaneous closure
     across all four groups under `M_I c² = E₀` (`K = 1`) and `ε₀ μ₀ c² = 1`:
     `M_I = E₀ / c²`, unified `T071`–`T074` Coulomb/impedance/`α`, the exact
     atomic length hierarchy `r_e = α λ̄_C = α² a₀` with `μ_B = e c λ̄_C / 2 = e ħ c² / (2 E₀)`,
     and simultaneous `T076`/`T077`/`T078` spin-½ Casimir, singlet exchange,
     and Bohr-magneton Zeeman splitting.

2. **Transitive circularity audit & rigid coupled error propagation.**
   - `jointClosure_transitive_circularity_obstruction` proves that calibrated
     upstream targets (`m_e`, `α`, `ε₀(α)`, `g_fit`) collapse all four
     downstream observables (`E_horn`, `α_EM`, `Γ₀`, `v_*`, `μ_fit`) into
     simultaneous algebraic tautologies.
   - `single_parameter_freeze_couples_mass_and_moment_errors` proves that under
     one frozen parameter set (no per-observable refitting), charge and mass
     errors `(δ_e, δ_M)` rigidly couple `α / α_ref = (1 + δ_e)²`,
     `μ_B / μ_B_ref = (1 + δ_e) / (1 + δ_M)`, and `M_I / m_ref - 1` via `K`.
   - `jointFourBoxContains` and
     `joint_four_observable_box_containment_and_mismatch` enforce simultaneous
     four-box agreement `(m_e, α, g_e, a_e)`.

3. **`D9` gate contract, partial-PASS exclusion, provenance (`T033`) & 7-component SI dimensions (`T001`).**
   - `d9JointElectronClosureGateOpen`,
     `d9JointElectronClosureGate_blocked_if_any_prerequisite_missing`, and
     `partial_sector_pass_not_joint_closure` certify that passing geometry,
     inertia, and numerical `α` candidates separately does not open `D9`.
   - `jointElectronClosure_provenance_unresolved` and
     `jointElectronClosure_si_dimensions`.

## Open obligations

- Construct one physical carrier state and one independently frozen parameter
  set closing `D0`–`D8` across all four observable groups without transitive
  circularity.
- Execute pre-registered blind/reveal comparison (`T080` / `TC09` / `TC10`) and
  `G7–G9` validation.
