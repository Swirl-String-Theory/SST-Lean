# T089 · Symmetric Wave Stress–Energy–Momentum `T^{μν}`, Maxwell Stress Tensor, 3D EM Momentum Balance & Radiation Pressure

## Mathematical summary

`SST/Radiation/StressEnergyMomentum.lean` formalizes relativistic energy–momentum conservation
for scalar waves and full 3D continuum Maxwell electrodynamics (`T073` `MaxwellFieldsOn`),
linking directly to `T001`, `T010`, `T017`, `T033`, `T073`, and `T088`. Empirical gates `G7–G9`
remain `NOT_RUN` and physical derivation of `ε₀, μ₀` remains `UNRESOLVED`.

1. **Symmetric scalar-wave stress–energy tensor `T^{μν}`.**
   - `waveStressEnergy_conservation_and_dominantEnergy` proves spatial symmetry `T_{ij} = T_{ji}`,
     exact local energy conservation `∂_t u_w + ∇·S_w = 0`, exact local momentum conservation
     `(1/c²) ∂_t (S_w)_k + ∑_i ∂_i T_{ik} = 0` on `C²` solutions of `□_c u = 0`, and the dominant
     energy condition `‖S_w‖² ≤ c² u_w²`.
2. **Maxwell stress tensor `σ_{ij}`, isotropic/directed radiation pressure & 3D EM momentum balance.**
   - `maxwell_stressTensor_symmetry_trace_and_radiationPressure` proves symmetry `σ_{ij} = σ_{ji}`,
     exact trace `∑_i σ_{ii} = -u_EM` (`P_iso = u_EM / 3`), and plane-wave radiation pressure
     `-σ_{00} = u_EM` with `σ_{11} = σ_{22} = 0`.
   - `maxwell_local_momentum_balance` proves `∂_t (ε₀ (E × B))_k - ∑_i ∂_i σ_{ik} = -(ρ_q E_k + (j × B)_k)`
     pointwise directly from `T073`'s `MaxwellFieldsOn`.
   - `maxwell_box_momentum_balance` integrates the local law over any closed 3D box `[a, b]` via
     `Helicity.integral_time_derivative` and `Helicity.integral_div_eq_boxBoundaryFlux`.
   - `stressEnergyMomentum_provenance_unresolved` and `stressEnergyMomentum_si_dimensions` complete
     the provenance and 7-component SI dimensional audits.
