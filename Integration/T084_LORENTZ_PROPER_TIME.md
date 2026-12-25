# T084 · Full 3+1 Lorentz Group `O(1,3)` / `SO⁺(1,3)`, Worldline Proper Time & Operational Radar Monometricity

## Mathematical summary

`SST/Relativity/LorentzGroup.lean` and `SST/Relativity/WorldlineProperTime.lean` extend
`SST_T081` to the full `3+1` Lorentz group, general timelike worldline proper time, and the
Canon v0.8.36 Research Track Relativity Emergence Ladder (`sec:rt_relativity_emergence_ladder`),
linking directly to `T001`, `T004`, `T033`, `T075`, `T081`, and `T082`. Empirical gates `G7–G9`
remain `NOT_RUN` and physical derivation of universal infrared monometricity remains `UNRESOLVED`.

1. **Full `O(1,3)` and `SO⁺(1,3)` group structure & `SO(3)` spatial embedding (`T075`/`T081`).**
   - `lorentzGroup_closure_inverse_and_orthochronous` proves `IsLorentzMatrix Λ ↔ PreservesMinkowski (Λ.mulVec ·)`,
     group closure, exact two-sided inverse `η Λᵀ η`, `det(Λ)² = 1`, closure of `SO⁺(1,3)` via
     Cauchy–Schwarz on `Λ₀ₖ`, and embedding of `SO(3)` into `SO⁺(1,3)`.
2. **General 3D boost `boost3DMatrix β` & Thomas–Wigner non-commutativity.**
   - `boost3D_lorentz_reduces_to_t081_and_thomas_wigner` constructs the globally smooth boost matrix
     via `γ² / (γ + 1)`, proves membership in `SO⁺(1,3)`, exact inverse `boost3DMatrix (-β)`,
     exact reduction to `T081`'s `boost` along `x`, and constructive non-commutativity of orthogonal
     `x`- and `y`-boosts (`β = 3/5`).
3. **4-velocity, operational radar coordinates, monometricity & `A009` falsifier.**
   - `fourVelocity_minkowski_norm_and_lorentz_invariant` proves `u^μ u_μ = -c²` and `O(1,3)` invariance.
   - `operational_radar_monometricity_and_a009_falsifier` proves exact two-way radar speed `c`,
     Alice–Bob dimensionful interval invariance, conformal null-cone invariance (`g_A = Ω² g`),
     and the `A009` preferred-frame falsifier.
4. **Worldline proper time, strict Twin Inequality & de Broglie worldline-phase check.**
   - `worldlineProperTime_bounds_and_strict_twin_inequality` proves `0 ≤ τ ≤ t₁ - t₀`, inertial
     maximum `t₁ - t₀`, and strict inequality `τ < t₁ - t₀ ↔ ∃ t ∈ [t₀, t₁], x'(t) ≠ 0`.
   - `properTimeElement_lorentz_invariant`, `deBroglie_worldlinePhase_and_clock_bridge`,
     `relativityLorentz_provenance_unresolved`, and `relativityLorentz_si_dimensions` complete the
     invariance, phase-rate separation (`1/γ` vs. `γ`), provenance, and 7-component SI audits.
