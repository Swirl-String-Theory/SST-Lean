# T067 · Independent core radius, profile-shape freedom, and identifiability

## Mathematical summary

`SST/ElectronClosure/IndependentCoreRadius.lean` formalizes the mathematical
obligations of the RC9 Story 08 `T067` (`IndependentCoreRadius`) contract
without claiming physical closure, absolute electron mass (`T070`), or
electromagnetic fine-structure identification (`T074`).

1. **Classical Euler fixed-circulation dilation non-selection and slenderness invariance.**
   Holding circulation fixed (`λ = 1`) in T066's two-parameter Euler similarity,
   any classical whole-space Euler solution with reference core radius `a₀ > 0`
   dilates by `s = a / a₀` to realize every positive target core radius `a > 0`
   with identical loop circulation and identical slenderness ratio
   `slendernessRatio a L = a / L` (`euler_coreRadius_not_selected_by_scale_invariance`,
   `slendernessRatio_scale_invariant`). Applying this to any certified Ruban
   `T(2,3)` field (`c.Γ ≠ 0`) constructs smooth compactly supported
   divergence-free fields realizing arbitrary `a > 0` and `Γ ≠ 0` while
   preserving the certified slenderness ratio strictly below the reach-radius
   fraction, the helicity ratio, and the kinetic-energy shape factor
   (`ruban_realizes_arbitrary_coreRadius_with_same_slenderness`).

2. **Residual profile-shape freedom (`profileCoreFactor`).**
   Generalizing T019's cylindrical core shell kinetic integral to any radial
   core speed profile `r ↦ v f(r / a)` yields
   `shellKineticEnergy ρ L (fun r => (v * f (r / a)) ^ 2) 0 a = profileCoreFactor f * ρ * v² * a² * L`
   with `profileCoreFactor f = π ∫₀¹ r f(r)² dr` (`shellKineticEnergy_profile_scaling`).
   The profile-generalized normalized energy `A (log ell - log y) + B + α y²`
   has unique positive stationary point and unique global minimizer
   `y_* = √(A / (2 α))` (`profileNormalizedEnergy_unique_minimizer`).
   At uniform speed `f₁ ≡ 1`, `profileCoreFactor f₁ = π / 2` recovers T024's
   `a₁ = |Γ| / (2π v)` identically (`profileStationaryRadius_uniform_eq_t024`).
   For a linear/Rankine core profile `f₂(u) = u` with identical boundary speed
   `f₂(1) = 1`, `profileCoreFactor f₂ = π / 4`, shifting the stationary core
   radius strictly to `a₂ = √2 · a₁ > a₁` (`profile_shape_freedom_shifts_coreRadius`).
   This formally certifies the RC9 T067 residual freedom (`profile shape within class`).

3. **Explicit separation of horn, local core, reach, and healing radii + T021/T034/T035 enclosures.**
   - Tubular embedding inside reach fraction `η_reach R₀` bounds
     `slendernessRatio a_core R₀ < η_reach` and constrains Option-B
     `|Γ| / (2π v R₀) < η_reach` (`coreRadius_reach_upper_bound`).
   - Positive T021 contact penalty compresses any stationary core radius
     strictly below `|Γ| / (2π v)` (`contact_compresses_coreRadius_below_optionB`).
   - T034 uniform remainder `|R| ≤ δ` and T035 local derivative `|R'| ≤ ε` yield
     exact physical-radius error enclosures around `|Γ| / (2π v)`
     (`coreRadius_enclosure_of_uniform_remainder`, `coreRadius_enclosure_of_remainder_deriv`).
   - The T030/T031 GP/NLSE healing length `ξ = √(κ / lam)` satisfies
     `a_* / ξ = |n| √(κ lam) / v` and remains algebraically independent of `a_*`
     (`healingLength_coreRadius_ratio_freedom`).

4. **Full-rank D2 / TC07 recovery versus T008 mass–speed non-identifiability.**
   - `(E, H, v)` with known `(c_E, S, A, α)` uniquely recovers both `a_*` and
     `slendernessRatio a_* L` (`independentCoreRadius_of_energy_helicity_and_speed`).
   - `(P, J)` with known `(c_P, c_J)` (log-exponent determinant `-1 ≠ 0`) cancels
     `Γ` identically to recover `L = c_P J / (c_J P)`, `Γ = c_J² P³ / (c_P³ J²)`,
     and `a_core = η c_P J / (c_J P)` without energy `E` or speed `v`
     (`independentLengthAndCoreRadius_of_impulse_and_angularImpulse`).
   - Conversely, fixed `(m, v, c)` in T007/T008 leave `r_c` completely arbitrary
     via compensating density `ρ' = ρ (r / r')³`
     (`coreRadius_not_identifiable_from_mass_and_speed_alone`).

5. **Calibrated circularity tautology (C2/C4), provenance guard, and SI dimensions.**
   - Substituting Canon `Γ₀ = 2π r_c v_*` into T024 returns `r_c` tautologically
     for every `r_c > 0, v_* > 0` (`calibratedT024_recovers_input_radius`).
   - Canon's `r_c = α ħ / (2 m_e c) = (α / 2)(ħ / (m_e c))` exposes direct
     dependence on measured `α` and `m_e` (`calibratedCoreRadius_eq_half_alpha_compton`).
   - Provenance remains `UNRESOLVED` (`independentCoreRadius_provenance_unresolved`)
     with verified SI dimensions (`independentCoreRadius_dimensions`).

## Open obligations

- Supply an independent non-circular physical source for either `(Γ, v)` or a
  full-rank observable pair such as `(P, J)` or `(E, H, v)` together with a
  dynamically selected interior core vorticity profile `f`.
- Establish a physical scale-breaking mechanism beyond classical Euler
  similarity without importing measured `m_e` or `α`.
- Connect any local transverse tube radius `a_core` to a macroscopic
  horn-envelope radius `r_c` before attempting absolute mass closure (`T070`).
