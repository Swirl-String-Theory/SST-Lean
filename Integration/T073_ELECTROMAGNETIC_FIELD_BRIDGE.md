# T073 · Electromagnetic field bridge (`D7` / `D3` / `L11`), Maxwell–Poynting balance, Lorentz covariance, vortex–EM map & `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/ElectromagneticFieldBridge.lean` formalizes the
mathematical obligations of the RC9 Story 14 (`T073` / `D7`:
`ElectromagneticFieldBridge`, requiring `D3` and `T071`) and Story 18 (`L11`
conditional `electromagnetic_bridge`) contracts while linking directly back to
twenty-one registered earlier `SST_T0xx` theorem families (`T001`, `T004`,
`T006`, `T009–T010`, `T015`, `T017`, `T026`, `T029`, `T033`, `T037`, `T045`,
`T049`, `T058`, `T066`, `T068–T072`, `T081`). Gate `D7` remains `BLOCKED`,
`L11` remains conditional/open, Workbench EM lanes (`G8`) remain `NOT_RUN`, and
physical EM-bridge provenance remains `UNRESOLVED`.

1. **3D continuum Maxwell equations, charge continuity & Poynting balance (`T010`/`T017`/`T049`/`T071`/`T072`).**
   - `MaxwellFieldsOn`, `emEnergyDensity`, and `poyntingFlux` formalize the four
     continuum Maxwell PDEs, EM energy density `u_EM`, and Poynting vector `S`.
   - `maxwell_implies_chargeContinuity` derives `T071`'s `ChargeContinuityOn`
     (`∂t ρ_q + ∇·j = 0`) directly from Ampère–Maxwell + Gauss via `div_curl = 0`
     and symmetry of mixed partials.
   - `maxwell_poynting_local_energy_balance` and
     `maxwell_poynting_box_energy_conservation` prove `∂t u_EM + ∇·S = -j·E` and
     integral 3D box EM energy conservation (exact `T017` parallel).
   - `maxwell_magnetic_zero_box_flux_and_potentials` proves `div B = 0`, zero
     magnetic box flux (`T049`), Faraday's law from `B = ∇ × A`,
     `E = -∇φ - ∂t A`, and full electrodynamic gauge invariance under
     `φ' = φ - ∂t χ`, `A' = A + ∇χ` (generalizing `T026`).

2. **Causal wave speed `c = (√(ε₀ μ₀))⁻¹`, impedance `Z₀`, Poynting ceiling & `T081` Lorentz covariance (`D3`/`T004`/`T068`/`T081`).**
   - `vacuum_em_speed_impedance_identities` proves `c = (√(ε₀ μ₀))⁻¹`,
     `Z₀ = μ₀ c = √(μ₀ / ε₀) = (ε₀ c)⁻¹`, plane-wave equipartition, and
     `‖S‖ = c u_EM = E² / Z₀`.
   - `em_poynting_and_field_momentum_density` proves the exact causal
     energy-transport ceiling `‖S‖ / c ≤ u_EM` and field momentum density
     `g_EM = S / c² = ε₀ (E × B)`.
   - `em_wave_null_dispersion_and_D3_bridge` links `T068` massless dispersion
     `ω = c ‖k‖` (`v_g = c`) to `T081` Minkowski null invariance `IsNull (L K₄)`.
   - `emLorentzBoostE`, `emLorentzBoostB`, `em_lorentz_boost_invariants`, and
     `emLorentzBoost_inverse` prove exact `T081` EM Lorentz boosts preserving
     both `‖E‖² - c² ‖B‖²` and `⟪E, B⟫`, with exact inverse `-β` and `T004`
     Swirl Clock bridge `γ(β) = (swirlClock (β c) c)⁻¹`.

3. **Conditional `L11` vortex–EM map, Lorentz force & Canon `m_e / e` / `Φ₀` / `B_QED` bridge (`T009`/`T010`/`T015`/`T029`/`T058`/`T066`/`T068`–`T071`).**
   - `vortex_euler_to_maxwell_kinematic_analogy` proves `div B_eff = 0` and
     Faraday's law under Lamb-form rotational Euler while explicitly recording
     the `T068` Galilean-boost obstruction (why classical Euler alone cannot
     supply Maxwell's finite causal speed `c`).
   - `lorentzForce_power_and_magnetic_zero_work` proves zero magnetic work,
     pure electric mechanical power `Q ⟪E, v⟫`, and `E × B` drift cancellation.
   - `electromagnetic_bridge_flux_quantum_and_circulation_mapping` and
     `vortex_em_bridge_scale_freedom_and_T058_coupling` expose Canon's calibrated
     `B = (m_e / e) ω` mapping to `Φ₀ = h / (2 e)` (`T029`/`T066`) and `B_QED`,
     together with scale freedom and `T058`/`T069`/`T070` coupling.

4. **Anti-circularity of `ε₀ μ₀ c² = 1` & `Z₀`, `D7` (`T073`) gate, live `CanonV0836` audit & 7-component SI dimensions (`T001`/`T033`/`T037`/`T045`).**
   - `em_bridge_calibrated_impedance_and_c_circularity` exposes tautological
     `ε₀ μ₀ c² = 1` and `Z₀ = 4π α ħ / e²` under calibrated `(ε₀, μ₀)`.
   - `d7EmBridgeGateOpen`, `d7EmBridgeGate_blocked_if_any_prerequisite_missing`,
     `em_bridge_wave_speed_falsifier`, `canon_em_bridge_inventory_provenance_audit`,
     `emBridge_provenance_unresolved`, and `emBridge_si_dimensions`.

## Open obligations

- Derive coupled Maxwell dynamics (including displacement current and causal
  wave speed `c_EM = c`) from SST carrier dynamics under `D3` without importing
  calibrated `μ₀ := 1 / (ε₀ c²)` or `m_e / e`.
- Establish physical Lorentz covariance of the emergent EM sector and connect
  `T073` to independent fine-structure identification (`T074`) with `G7–G9`
  evidence.
