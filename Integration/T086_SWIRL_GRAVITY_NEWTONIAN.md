# T086 · Swirl-Density / Clock-Gradient Poisson Gravity, Newton Shell Theorem, SST-73 No-Monopole/No-Dipole & Weak-Field Newtonian Limit

## Mathematical summary

`SST/Gravity/SwirlGradientPotential.lean` and `SST/Gravity/NewtonianLimit.lean` formalize
weak-field swirl-gradient / clock-potential gravity anchored in Canon v0.8.36
(`eq:poisson_clock`, `eq:effective_gravity_clock`, `eq:canonical_sst_grav_force_density`,
`eq:canonical_weak_gravity_closure`, `eq:swirl_pressure_law`) and `SST-73`
(*A Poisson-Type Gravity Program from Organized Swirl Transport*), linking directly to `T001`,
`T004`, `T005`, `T015`, `T033`, `T038`, `T050`, `T072`, and `T085`. Empirical gates `G7–G9`
remain `NOT_RUN` and derivation of a monopole-bearing source law from substrate Euler dynamics
remains `UNRESOLVED`.

1. **Newtonian point-mass gravity, weak Poisson law & `T005` Swirl-Clock bridge.**
   - `newtonianGravField_grad_weakPoisson_and_clockBridge` proves `g = -∇Φ` off the origin,
     weak distributional Poisson law `∫ ∇ψ · g = 4π G M ψ(0)` (`∇·g = -4π G M δ₀`), weak
     irrotationality `curl g = 0`, inverse-square inward attraction, and the exact `T005`
     Swirl-Clock potential bridge `S_t = 1 + Φ_clock / c² + O((v/c)⁴)`.
2. **Exact 3D Newton Shell Theorem.**
   - `newton_shell_theorem` evaluates the polar-angle spherical shell potential integral via FTC
     on `[-1, 1]`, proving exact point-mass equivalence `Φ_shell(r) = -G M / r` outside (`r > R`)
     and constant potential `-G M / R` (zero interior gravitational field) inside (`0 < r < R`).
3. **SST-73 Pressure-Equivalence Lemma & No-Monopole / No-Dipole Theorem (`T050`).**
   - `sst73_pressureEquivalence_and_noMonopole_noDipole` links `∂_i ∂_j (ρ_f u_i u_j)` to `T050`'s
     `-pressurePoissonSource`, proves harmonicity `Δ(Φ_tr + λ p) = 0`, and by exact whole-space
     integration by parts on `ℝ³` proves that every `C²` compactly supported stress tensor `Σ_{ij}`
     has identically vanishing monopole `∫ ∂_i ∂_j Σ_{ij} = 0` AND vanishing dipole
     `∫ x_k ∂_i ∂_j Σ_{ij} = 0`.
4. **Axisymmetric swirl-pressure `1/r³` obstruction, triadic response separation & `δp ≠ δρ_E` guard.**
   - `swirlPressure_cubic_decay_and_energyDensity_guard` proves `dp/dr = ρ_f Γ² / (4π² r³)` for
     irrotational swirl (decaying strictly faster than Newtonian `1/r²` as `r → ∞`) and proves
     `bernoulliPressureDrop ρ_f v = -localKineticEnergyDensity ρ_f v ≠ localKineticEnergyDensity ρ_f v`.
5. **Weak-field / low-velocity Newtonian action limit & conservation laws.**
   - `opticalLagrangian_newtonian_limit_and_pn_remainder` proves exact expansion of
     `-m c² √(1 + 2 Φ / c² - v²/c²)` to `-m c² + ½ m v² - m Φ` with exact positive post-Newtonian
     remainder `(m c² / 2) u² / (1 + √(1 - u))²` and uniform bound `≤ (2 / 9) m c² u²` on `u ≤ 3/4`.
   - `newtonianMotion_conserves_energy_and_angularMomentum`, `swirlGravityNewtonian_provenance_unresolved`,
     and `swirlGravityNewtonian_si_dimensions` prove mechanical energy conservation, central-force
     angular-momentum conservation, provenance guard, and 7-component SI homogeneity.
