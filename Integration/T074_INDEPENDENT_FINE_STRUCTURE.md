# T074 · Independent fine-structure constant (`D7` / `D9` / `RC10 S8`), anti-circularity (`L03`), inverse error (`L09`), Route-B budget (`T043–T045`) & `T001–T073` back-mapping

## Mathematical summary

`SST/ElectronClosure/IndependentFineStructure.lean` formalizes the mathematical
obligations of the RC9 Story 14 (`T074` / `D7` / `D9`:
`IndependentFineStructure`, forbidding calibrated `α` injection as prediction),
Story 18 (`L03`, `L05`, `L09`), and RC10 Story 08 (`S8` geometric `α`-anomaly
audit vs. `T059`) contracts while linking directly back to nineteen registered
earlier `SST_T0xx` theorem families (`T001`, `T003–T004`, `T007`, `T024`,
`T027`, `T033`, `T037`, `T043–T045`, `T055`, `T059`, `T066–T068`, `T071–T073`).
Gates `D7` / `D9` remain `BLOCKED`, Workbench EM/`α` lanes (`G8`) remain
`NOT_RUN`, and independent physical `α` provenance remains `UNRESOLVED`.

1. **Anti-circularity of calibrated `α` proxies (`L03` / `T003` / `T004` / `T007` / `T024` / `T037` / `T066–T068`).**
   - `calibrated_alpha_proxies_tautological` proves that all four Canon
     calibrated routes (`v_* = α c / 2`, `r_c = α ħ / (2 m_e c)`,
     `Γ₀ = 2π r_c v_* = π α² ħ / (2 m_e)`, and `λ_c / (π r_c) = 4 / α`)
     return `α` (or `α²` / `4 / α`) tautologically for every nonzero input.
   - `calibrated_clock_and_optionB_inherit_alpha` proves that `T004` Swirl Clock
     (`1 - S_c² = (α / 2)²`) and `T024` Option-B stationary radius (`a_* = r_c`)
     inherit injected `α` directly.

2. **Exact inverse error relation (`L09`) and rigorous positive interval inversion.**
   - `relativeError`, `inverse_error_relation_exact`, and
     `inverse_relative_error_bound` prove `(1 + δ_α)(1 + δ_inv) = 1`,
     `δ_inv = -δ_α / (1 + δ_α)`, `|α - α_ref| = |α⁻¹ - α_ref⁻¹| / (α⁻¹ α_ref⁻¹)`,
     and `|δ_α| ≤ |δ_inv| / (1 - |δ_inv|)` whenever `|δ_inv| < 1`.
   - `positive_interval_inversion_bounds` proves exact two-sided interval
     inversion `[inv_lo, inv_hi] ↦ [inv_hi⁻¹, inv_lo⁻¹]` with width
     `(inv_hi - inv_lo) / (inv_lo * inv_hi)`.

3. **Geometric leading proxy (`L05`), Route-B budget (`T027` / `T043–T045`) & anti-promotion.**
   - `geometricLeadingAlphaInv L = (8π / 3) L` and
     `ropelength_leading_scale_and_routeB_link` prove scale invariance of
     ropelength `Length / a`, exact agreement with `T045`'s `conditionalObservable`
     at `T043`'s `fourSectorPressureWork = 16π / 3` and `ΔF = 0`, and explicit
     retention of `no_automatic_merge` and `longRangeAlphaIdentificationObligation`.
   - `routeB_rigorousBudget_encloses_alpha` propagates `T044`'s simultaneous
     four-variable `rigorousBudgetInterval` directly to a two-sided `α`
     enclosure; `routeB_normalizer_scaling_in_alpha_budget` links `T027`
     `routeB_normalizer_scale`.

4. **RC10 Story 08 geometric `α`-anomaly audit (`T055` / `T059`).**
   - `torus32_geometric_anomaly_not_alpha_forced` proves that for **any**
     `x ∈ (0, 5 / 9)`, choosing `b = √(9 x / 5)` reproduces `x / 2` at leading
     order with `T059`'s exact fourth-order remainder, while retaining the
     order-`x²` QED discrepancy `-141 / 200 < -328478965579 / 10¹²` (gap `> 0.37`).

5. **Unified `T071–T073` EM routes to `α`, unit-rescaling invariance, `D7`/`D9` gate & 7-component SI dimensions (`T001` / `T033`).**
   - `em_routes_to_alpha_equivalent` proves exact identity of `T071` charge,
     `T072` Coulomb-energy, and `T073` vacuum-impedance routes to `α` under
     `ε₀ μ₀ c² = 1`.
   - `em_unit_rescaling_preserves_alpha_and_wave_speed` proves `(Q, ε₀, μ₀) ↦ (λ Q, λ² ε₀, λ⁻² μ₀)`
     preserves both `ε₀ μ₀ c² = 1` and `α`.
   - `geometric_candidate_matches_em_alpha_iff` states the exact `D7` long-range
     matching condition `Q² / (4π ε₀) = ħ c / α_geom⁻¹`.
   - `d7d9FineStructureGateOpen`, `d7d9FineStructureGate_blocked_if_any_prerequisite_missing`,
     `codata_alpha_comparison_falsifier`, `canon_fineStructure_inventory_provenance_audit`,
     `independentFineStructure_provenance_unresolved`, and
     `independentFineStructure_si_dimensions` formalize the `D7`/`D9` gate,
     comparison-only CODATA falsifier, live `CanonV0836` audit, `UNRESOLVED`
     provenance, and full 7-component dimensionless `SIDimension` verification.

## Open obligations

- Derive a physical long-range EM coupling `α = Q² / (4π ε₀ ħ c)` from SST
  carrier dynamics (`T071–T073`) without importing calibrated `α`, `e`, `ε₀`, or
  tuned `b² = (9 / 5) (α / π)`.
- Prove a physical identification theorem linking any Route-B geometric/spectral
  observable (`T043–T045`) to the long-range electromagnetic fine-structure
  constant.
- Complete independent `G7–G9` review and blind CODATA comparison only after all
  `D7` prerequisites and non-overlapping decompositions are certified.
