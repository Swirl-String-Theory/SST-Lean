# T070 · Electron rest energy (`D5`), anti-circularity (`C1`), energy bounds, and `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/ElectronRestEnergy.lean` formalizes the mathematical
obligations of the RC9 Story 12 (`T070` / `D5`: `ElectronRestEnergy`) contract
while directly linking back to twenty-three earlier `SST_T0xx` theorem families
(`T001`, `T004–T008`, `T015`, `T018–T020`, `T024–T026`, `T032–T033`, `T036`,
`T046`, `T053`, `T061`, `T066–T069`, `T081`). No absolute electron-mass
prediction, Workbench numerical execution (`G8`), or physical closure is
claimed; `D5` remains `BLOCKED` and physical provenance remains `UNRESOLVED`.

1. **Circularity C1 formalization and rejection of horn-closure (`T006`/`T007`/`T008`/`T025`).**
   - `hornRestEnergy` (`ρ · 2π v² r³`) and `hornRestEnergy_eq_massFromHorn_mul_c_sq`
     connect Canon's horn rest energy directly to `T006` (`massEquivalentDensity`)
     and `T007` (`massFromHorn`).
   - `hornRestEnergy_circular_tautology` and
     `calibratedHornRestEnergy_eq_electronRestEnergy_tautology` prove that
     `E_horn = m c²` holds algebraically for **every** target mass `m`
     (including Canon's calibrated `v_* = α c / 2`, `r_c = α ħ / (2 m_e c)`),
     formally certifying the Story 12 rejection of horn-closure as an
     independent prediction.
   - `hornRestEnergy_scale_non_identifiable` transfers `T008` scale
     non-identifiability to `hornRestEnergy`, and
     `hollowCore_restEnergy_strictly_exceeds_horn` links `T025` to prove that
     full positive-cavitation energy strictly exceeds both `hornRestEnergy` and
     calibrated `m c²`.

2. **Euler/Biot–Savart non-selection, Ruban positivity, and topological/variational bounds
   (`T015`/`T018`/`T019`/`T020`/`T024`/`T026`/`T032`/`T036`/`T046`/`T053`/`T061`/`T066`/`T067`).**
   - `ruban_restEnergy_pos_and_similarity_unbounded` combines `T061`
     (`kineticEnergy_pos_iff_circulation_ne_zero`) and `T066` similarity to
     prove that every certified Ruban `T(2,3)` field with `Γ ≠ 0` has strictly
     positive Biot–Savart kinetic energy yet realizes **every** target rest
     energy `E_target > 0` at fixed geometry with invariant dimensionless
     helicity and energy shape factors.
   - `restEnergy_helicity_lower_bound` transfers `T018`'s curl-cap lower bound
     `ρ |H| / (2 Λ) ≤ ρ E` and Beltrami identity to physical rest energy.
   - `restEnergy_matched_cut_domain_and_interface_bound` connects `T026`/`T032`
     matched interior + cut-domain exterior energy, surface-independence
     `|E₁ - E₂| ≤ 2 C δ`, and additive `T006` mass-equivalent decomposition.
   - `equilibrium_restEnergy_at_stationaryRadius_and_gap` evaluates the exact
     `T019`/`T020`/`T024` equilibrium rest energy at `a_*` and proves the
     quadratic stability gap `(π / 2) ρ v² L (a - a_*)²`.
   - `twist_sector_restEnergy_minimality_and_excess` links `T046`/`T053`
     twist-sector excess `B (q_n - q_*)² ≥ 0` and strict lattice minimality.

3. **Dynamical `D1 ↔ D3 ↔ D5` rest-energy vs. inertial-mass bridge (`T004`/`T005`/`T006`/`T068`/`T069`/`T081`).**
   - `restEnergy_global_minimum_on_relativisticBranch` proves `E(p) = E₀ γ`
     (`T081`), `E₀ ≤ E(p)` with equality iff `p = 0`, and strictly positive
     moving kinetic excess for `p ≠ 0` on the constitutive D3 hyperbolic branch.
   - `swirlEnergy_restDensity_clock_bridge` links `T004`/`T005`/`T006` local
     swirl energy density to the Swirl Clock expansion and quartic bound.
   - `restEnergy_benchmark_vs_inertialMass_distinction` formalizes Story 12
     rule 1: `M_I - E₀ / c² = (K - 1) (E₀ / c²)`, so `E₀ / c²` is a benchmark
     and does not prove dynamical inertia (`M_alt = 2 E₀ / c²` witness).
   - `restEnergy_relative_error_from_K_and_mass_ratio` decomposes `M_I / m_e - 1`
     into `(K - 1)` and `(E₀ / (m_e c²) - 1)` terms and proves joint closure
     `M_I = m_e ∧ E₀ = m_e c² ↔ E₀ = m_e c² ∧ K = 1`.

4. **D5 `BLOCKED → OPEN` gate contract, combined error budget, and CODATA falsifier (`T033`/`T069`).**
   - `RestEnergyBudgetInputs`, `totalRestEnergyInterval`,
     `restEnergyMassBenchmarkInterval`, `d5GateOpen`, and
     `benchmarkComparisonCompatible` exclude measured `m_e` from the prediction
     inputs and expose comparison-only evaluation against an external reference.
   - `restEnergyBudget_matches_t033_independentMassInterval` proves exact
     identity with `T033`'s `independentMassInterval` and ordered intervals
     when `d5GateOpen` holds.
   - `d5Gate_blocked_if_any_prerequisite_missing` proves `D5` stays `BLOCKED`
     whenever `D1`, `D2`, `D3`, non-circular provenance, or `c > 0` fails.
   - `d5_inertia_energy_consistency_envelope` brackets `K = M_I c² / E` across
     the combined budget and detects inconsistency with `K = 1`.
   - `benchmarkComparison_falsifies_disjoint_reference` formalizes comparison-only
     CODATA falsification and bounds `|E - m_ref c²|` and `|M_I - m_ref|`.

5. **Provenance guard (`T033`) and SI dimensions (`T001`).**
   - `electronRestEnergy_provenance_unresolved` and `electronRestEnergy_dimensions`.

## Open obligations

- Supply independent non-circular physical sources for `(ρ, Γ, a_core, v)` (`D2`,
  `T066–T068`) and execute Workbench `D1a–D1d` inertial-mass lanes (`T069`)
  without importing `m_e`.
- Certify causal dispersion compatibility (`D3`) and a concrete pressure-admissible
  stationary equilibrium rest energy `E₀` with finite correction bounds
  `[Δ_lo, Δ_hi]`.
- Open the D5 comparison gate against CODATA `m_e` only after D1–D3 pass
  independently with full G7–G9 evidence.
