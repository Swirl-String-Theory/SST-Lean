# T087 · Universality of Free Fall (UFF/WEP), `T069` `K`-Ratio Eötvös MICROSCOPE Falsifier & Canon `G_swirl` Anti-Circularity Audit

## Mathematical summary

`SST/Gravity/EquivalencePrinciple.lean` formalizes UFF/WEP, the Eötvös parameter from `T069`
inertia–energy ratios, MICROSCOPE falsification (`T080`), Canon v0.8.36 `G_swirl` and balance-angle
anti-circularity (`eq:canonical_gswirl_emg_closure`, `eq:canonical_gswirl_compton_reduction`,
`sec:rt_compton_horn_balance_angle`), and the Euler/Archimedes buoyancy UFF obstruction. Empirical
gates `G7–G9` remain `NOT_RUN` and first-principles derivation of `G` and `K = 1` remains `UNRESOLVED`.

1. **UFF / WEP & `T069` `K`-ratio Eötvös parameter.**
   - `uff_wep_iff_K_eq_one_and_eotvos_formula` proves `a_ff = (M_G / M_I) g = g / K`,
     `a_ff = g ↔ M_I = E₀ / c² ↔ K = 1`, exact Eötvös parameter
     `η(A, B) = 2 |K_B - K_A| / (K_A + K_B)`, and `η(A, B) = 0 ↔ K_A = K_B`.
2. **MICROSCOPE UFF falsifier (`T080`).**
   - `microscope_falsifies_K_mismatch_and_euler_K_two` proves that RC10 `S4`'s `K = 2` vs. `K = 1`
     gives `η = 2 / 3` (strictly rejected by MICROSCOPE's `3σ` window `σ_η = 1.5 × 10⁻¹⁵`),
     that every mismatch with `η > 10⁻¹⁴` is strictly rejected, and that `K_A = K_B` is accepted.
3. **Canon `G_swirl` / `tan² φ_G = 1` anti-circularity & Euler buoyancy obstruction.**
   - `canon_gswirl_circularity_balanceAngle_and_buoyancy_obstruction` proves `G_swirl` collapses
     identically to imported `G` under the calibrated Compton–Planck chain, proves
     `tan² φ_G = M_e c² / (ħ ω_c) = 1` identically, audits the live `CanonV0836.entry .swirlGravitation`
     record (`origin = .canonCalibrated`, `massFreeForm = some (.ref .gravitation)`), and proves
     Archimedes hydrostatic buoyancy `(1 - ρ_f / ρ_b) g` violates UFF for any `ρ₁ ≠ ρ₂`.
   - `equivalencePrinciple_provenance_unresolved` and `equivalencePrinciple_si_dimensions` complete
     the provenance and 7-component SI dimensional audits.
