# T082 · Canonical Symplectic Structure, Poisson Algebra, Action–Phase Mass-Shell & Kirchhoff Point-Vortex Hamiltonian

## Mathematical summary

`SST/Symplectic/CanonicalPoisson.lean` and `SST/Symplectic/PointVortexHamiltonian.lean`
formalize finite-dimensional symplectic mechanics, the Canon v0.8.36 action–phase mass-shell
Hamiltonian (`eq:action_phase_mass_shell_hamiltonian`, `eq:action_phase_shape_extremum_equivalence`,
Research Track §§`sec:rt_action_phase_mass_shell_clock`), and the 2D Kirchhoff–Routh
point-vortex Hamiltonian system, linking directly to `T001`, `T004`, `T033`, `T066`, `T076`,
and `T081`. Physical provenance of `ħ` (`D4`) remains `UNRESOLVED` and empirical gates
`G7–G9` remain `NOT_RUN`.

1. **Symplectic group `Sp(2n, ℝ)` & canonical Poisson algebra.**
   - `symplecticJ_skew_sq_and_group_closure` proves `Jᵀ = -J`, `J² = -I`, skew-symmetry of
     `symplecticForm`, group closure of `IsSymplecticMatrix` under identity, multiplication,
     and exact two-sided symplectic inverse `-J Mᵀ J`, plus volume preservation `(det M)² = 1`.
   - `poissonBracket_skew_bilinear_leibniz`, `poissonBracket_jacobi`, and
     `hamiltonianFlow_evolution_energy_and_noether` prove skew-symmetry, bilinearity, Leibniz
     rule, exact Jacobi identity on `C²` observables, Liouville evolution `d/dt (f ∘ γ) = {f, H}`,
     energy conservation, and the Symplectic Noether theorem.
2. **Canon Action–Phase Mass-Shell Hamiltonian & Fixed-Momentum Guard.**
   - `actionPhaseMassShell_hamilton_clock_and_fixedMomentum_guard` proves `V = ∂H/∂P = P c² / H`,
     `|V| < c`, `swirlClock V c = E₀ / H`, `lorentzGamma (V / c) = H / E₀`, canonical fixed-`P`
     internal clock rate `∂H/∂I|_P = Ω₀ / γ`, and proves the Fixed-Momentum Guard separating
     fixed-`P` (`Ω₀ / γ`) from fixed-`V` (`γ Ω₀`).
   - `actionPhaseMassShell_shape_extremum_and_hessian_equivalence` proves `∂H/∂q = 0 ↔ ∂E₀/∂q = 0`
     and positive-curvature preservation at rest-shape extrema.
3. **Kirchhoff–Routh 2D point-vortex Hamiltonian & `D4` obstruction.**
   - `vortexPoissonBracket_central_extension_and_angular_algebra` proves `{Q, P}_Γ = ∑ Γᵢ`,
     `{Q, L}_Γ = 2 P`, and `{P, L}_Γ = -2 Q`.
   - `kirchhoffHamiltonian_e2_invariance_and_conservation` proves `E(2)` invariance,
     `{H, Q}_Γ = {H, P}_Γ = {H, L}_Γ = 0`, and conservation of `H, Q, P, L` along collision-free
     Kirchhoff flows.
   - `kirchhoff_circulation_rescaling_d4_obstruction`, `symplecticCanonical_provenance_unresolved`,
     and `symplecticCanonical_si_dimensions` enforce the `D4` scale-freeness guard and 7-component
     `T001` SI dimensions.
