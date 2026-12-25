# T071 · Effective electric charge (`D7`), conserved current, Gauss flux, anti-circularity (`C5`), and `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/EffectiveElectricCharge.lean` formalizes the mathematical
obligations of the RC9 Story 14 (`T071` / `D7`: `EffectiveElectricCharge`)
contract while linking directly back to nineteen registered earlier `SST_T0xx`
theorem families (`T001`, `T006`, `T009–T010`, `T015`, `T017`, `T026`, `T029`,
`T033`, `T036–T037`, `T045`, `T049–T050`, `T058`, `T066`, `T068–T070`). Gate
`D7` remains `BLOCKED`, Workbench EM lanes (`G8`) remain `NOT_RUN`, and
physical electric-charge provenance remains `UNRESOLVED`.

1. **Conserved 3D continuum charge current `∂t ρ_q + ∇·j = 0`, box conservation & curl invariance (`T010`/`T017`/`T049`).**
   - `ChargeContinuityOn` and `enclosedCharge` formalize 3D continuum charge
     continuity and box charge integrals in `SST.Helicity` spacetime calculus.
   - `hasDerivAt_enclosedCharge_box` and `enclosedCharge_conserved_on_box`
     prove `dQ_box/dt = -boxBoundaryFlux j a b t` and exact charge conservation
     `Q(t₁) = Q(t₀)` whenever net outward current flux vanishes.
   - `chargeContinuity_invariant_under_curl_current` links `T049` (`div_curl = 0`,
     `curl_zero_box_flux`) to prove that adding any `C²` magnetization/vortex
     curl current `∇ × M` preserves continuity and box flux identically.
   - `chargeConjugation_negates_charge_and_preserves_continuity` proves exact
     `C`-parity sign symmetry `(ρ_q, j) ↦ (-ρ_q, -j)`.

2. **Gauss flux law, surface independence & solenoidal/harmonic exclusion (`T010`/`T026`/`T049`).**
   - `GaussLawOn` and `gaussFlux_eq_enclosedCharge_div_eps0` prove
     `boxBoundaryFlux E a b t = Q_box / ε₀` and `Q_box = ε₀ · Φ_E` on any 3D
     Cartesian box (`ε₀ ≠ 0`).
   - `gaussFlux_invariant_under_sourceFree_enlargement` proves surface
     independence of Gauss flux across any charge-free enlargement shell.
   - `harmonic_and_curl_fields_carry_zero_gaussCharge` proves that both `T026`
     harmonic velocity fields (`HarmonicVelocityOn`) and `T049` curl fields
     (`curl A`) carry zero net box Gauss flux and zero monopolar charge.

3. **Chirality parity & Euler non-quantization vs. Madelung quantization (`T029`/`T050`/`T066`).**
   - `chirality_parity_energy_even_helicity_odd` transfers `T050` energy-even /
     helicity-odd parity to emergent charge sign reversal (`Q ↦ -Q`, `Q²` even).
   - `euler_circulation_scaling_fails_to_quantize_charge` proves that unquantized
     `T066` Euler circulation scaling produces a continuum of charges (no
     discrete elementary charge), whereas `T029`/`T066` Madelung phase-winding
     quantization `Γ = 2π n κ` produces discrete signed integer charge multiples
     `n (2π κ_Q κ)` obstructing global scalar potentials (`T026`).

4. **Current–moment `g`-factor bridge (`T058`) & charge-to-mass coupling (`T006`/`T069`/`T070`).**
   - `conservedCharge_currentMoment_g_factor_bridge` links `T058`'s `g = 1`
     no-go for proportional currents and proves that a compactly supported Ruban
     vorticity correction current `rubanVorticityCurrentCorrection c κ` is
     strictly divergence-free everywhere (`rubanFiniteCore_div_x = 0`, adding
     zero net charge) while shifting `g` via its cross moment.
   - `chargeToMass_ratio_links_T069_T070` proves `Q / M_I = (Q / (E₀ / c²)) / K`,
     tying dynamical charge-to-mass ratios directly to `T069`/`T070`'s `K = 1`.

5. **Conventional SI `α` comparison, anti-circularity `C5`, `D7` gate & 7-component SI dimensions (`T001`/`T033`/`T037`/`T045`).**
   - `siFineStructureFromCharge`, `canonVacuumPermittivity`, and
     `siFineStructure_comparison_reversible` record `α = Q² / (4π ε₀ ħ c)` as a
     reversible SI comparison identity (not an SST derivation).
   - `calibrated_permittivity_charge_circularity_C5` proves that Canon's
     `ε₀(e, α, ħ, c)` returns `Q² = e²` and `α` tautologically for every
     nonzero `(e, α, ħ, c)`.
   - `calibrated_permittivity_not_identifiable_from_alpha` proves `(Q, ε₀) ↦ (λ Q, λ² ε₀)`
     invariance, showing dimensionless `α` (or ropelength `L`) alone cannot fix `|Q|`.
   - `d7ChargeGateOpen`, `d7ChargeGate_blocked_if_any_prerequisite_missing`,
     `charge_comparison_falsifies_disjoint_reference`,
     `canon_em_inventory_provenance_audit`,
     `effectiveCharge_provenance_unresolved`, and `effectiveCharge_si_dimensions`
     formalize the `D7` `BLOCKED → OPEN` gate, comparison-only falsifier, live
     `CanonV0836` EM audit, `UNRESOLVED` provenance, and full 7-component
     `SIDimension` homogeneity (`C`, `C/m³`, `A/m²`, `A/m³`, `ε₀ E L² = Q`,
     `Q² / (ε₀ ħ c) = 1`, `j L⁴ = (Q / M) L_ang`).

## Open obligations

- Construct a physical conserved 4-current `(ρ_q, j)` (`A / m²`) on the Ruban
  carrier without importing `e` or calibrated `α`.
- Derive a nonzero monopolar Gauss flux (`div E = ρ_q / ε₀`) and independent EM
  normalization scale fixing emergent sign and magnitude of `Q`.
- Connect `T071` to long-range Coulomb interaction (`T072`), Maxwell field
  dynamics (`T073`), and independent fine-structure identification (`T074`) with
  `G7–G9` evidence.
