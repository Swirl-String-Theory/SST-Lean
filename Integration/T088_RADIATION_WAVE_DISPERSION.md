# T088 · Propagating Radiation Excitations, Normalization No-Go, Dispersion Regimes & Energy-Cone Finite Propagation Speed

## Mathematical summary

`SST/Radiation/WavePropagation.lean` and `SST/Radiation/DispersionCausalCone.lean` formalize
transverse radiation excitations, dispersion regimes, and relativistic finite propagation speed
anchored in Canon v0.8.36 (`eq:rad_lagrangian`, `eq:vector_wave_Aeff`,
`eq:rad_normalization_invariance_v0832`, `eq:maxwell_like_identities`,
`eq:material_swirl_tonic_link_guard`) and `A044 v0.2.0`. Empirical gates `G7–G9` remain `NOT_RUN`
and physical determination of `ρ_eff` remains `UNRESOLVED`.

1. **Canon Radiation Lagrangian & Normalization No-Go (`eq:rad_normalization_invariance_v0832`).**
   - `radiation_normalization_nogo_and_speed_ratio` proves exact invariance of `L_rad` and `c_γ² = K_γ / ρ_eff`
     under `(A_eff, ρ_eff, K_γ) ↦ (s A_eff, s⁻² ρ_eff, s⁻² K_γ)`, realizing every `ρ_target > 0`.
2. **Exact 3D plane-wave Klein–Gordon & outgoing spherical-wave solutions.**
   - `planeWave_kleinGordon_and_dAlembert` and `sphericalWave_solves_3d_wave_equation` prove exact
     3D PDE solutions for monochromatic plane waves (`ω² = c² ‖k‖² + m₀²`) and outgoing spherical
     waves `A cos(ω(‖x‖/c - t)) / ‖x‖` off the origin.
   - `radiation_effective_faraday_and_material_link_separation` proves `div B_eff = 0`,
     `curl E_eff = -∂_t B_eff`, and the kinetic-energy separation between gauge-redundant `A_eff`
     and physical material velocity `v`.
3. **`A044` GRB dispersion, Kelvin bending obstruction & Energy-Cone Finite Propagation Speed.**
   - `a044_dispersion_groupSpeed_and_threshold` proves exact `v_g / c = √(1+x)/(1+(1+n/2)x) < 1`,
     `δ(E) > 0`, and upward pair-production threshold shift.
   - `kelvinBending_ir_phaseSpeed_vanishes_and_quad_superluminal` proves Kelvin IR phase speed
     `ω_K(k) / k → 0` as `k → 0⁺` while quadratic bending group speed `2 α k` exceeds every `c > 0`.
   - `energyCone_finite_propagation_speed` proves `E_cone'(t) ≤ 0` on the backward light cone
     `[x₀ - c(T - t), x₀ + c(T - t)]`, proving exact causal domain of dependence.
   - `radiationWave_provenance_unresolved` and `radiationWave_si_dimensions` complete provenance
     and 7-component SI dimensional audits.
