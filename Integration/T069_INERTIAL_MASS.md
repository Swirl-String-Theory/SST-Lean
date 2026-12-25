# T069 · Translational inertial mass, energy–momentum Hessian, density-rescaling audit, and `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/InertialMass.lean` formalizes the mathematical obligations
of the RC9 Story 09 (`T069` / `D1`) and RC10 Story 04 (`S4`) inertial-mass
contracts while directly linking back to fourteen earlier `SST_T0xx` theorem
families (`T001`, `T004–T008`, `T015`, `T025`, `T033`, `T048`, `T066–T068`,
`T081`). Workbench numerical lanes (`D1a–D1d`), absolute electron mass (`T070`),
and physical closure remain `NOT_RUN` / `UNRESOLVED`.

1. **D1a energy–momentum Hessian stencils and Legendre kinetic duality.**
   - `hessianDiagStencil` and `hessianMixedStencil` formalize the `0, ±h e_i`
     and mixed central-difference stencils on `E : (Fin 3 → ℝ) → ℝ`.
   - `hessianDiagStencil_exact_on_quadratic` and `hessianMixedStencil_exact_on_quadratic`
     prove exact recovery of any symmetric quadratic inverse-inertia matrix `A`
     for every `h ≠ 0`, independent of `E₀` and linear drift `v₀`.
   - `hessianDiagStencil_quartic_remainder_bound` proves exact `O(h²)` accuracy
     `|stencil - A i i| ≤ 2 C h²` under quartic remainders `|R(±h e_i)| ≤ C h⁴`.
   - `legendre_kinetic_duality` proves symmetry `(⅟A).IsSymm`, `(⅟A) v = P`, and
     `½ ⟨v, (⅟A) v⟩ = ½ ⟨P, A P⟩` for `v = A P` and symmetric invertible `A`.

2. **Euler-only density-rescaling audit (`λ = 0.1, 1, 10`) & `T066`/`T067`/`T068` similarity.**
   - `densityRescaled_inertia_and_K_invariant`: under constant fluid density
     rescaling `lam > 0`, `E ∝ lam`, `H = ∇²_P E ∝ lam⁻¹`, and `M_I = H⁻¹ ∝ lam`,
     while `dimensionlessInertiaRatio M_I v_ref E₀ = M_I v_ref² / E₀` is
     strictly invariant.
   - `similarityScaled_hydrodynamic_inertia_eq_fluid_mass_scaling`: under T066's
     two-parameter Biot–Savart vorticity similarity `(s, lam_Γ)`, hydrodynamic
     inertia `P_phys² / E_phys` cancels `lam_Γ` identically and scales purely
     as fluid mass `ρ s³`.
   - `euler_dimensionless_K_rel_scales_with_speed`: shows `K_hyd = M_I v_char² / E_phys = c_M / c_E`
     is pure geometry, whereas `K_rel = M_I c² / E_phys = (c_M / c_E)(c / v_char)²`
     cannot be fixed to `1` by Euler alone (`K_rel = 1 ↔ (v_char / c)² = c_M / c_E`).

3. **Exact `T006` / `T068` / `T004` / `T081` relativistic energy–momentum Hessian bridge.**
   - `inertialMass_eq_restEnergyMass_iff_K_eq_one` links `M_I = massEquivalentDensity E₀ c`
     directly to `K = 1`; `inertialMass_one_vs_two_energy_ratios_distinct`
     separates `K = 1` (`E₀ / c²`) from the RC10 S4 excluded claim `K = 2` (`2 E₀ / c²`).
   - For the explicit constitutive D3 hyperbolic branch `E(p) = √(c² p² + E₀²)`
     (`relativisticBranchEnergy`), `hasDerivAt_relativisticBranchEnergy`,
     `hasDerivAt_relativisticGroupSpeed`, and
     `relativisticBranch_rest_hessian_and_longitudinal_inertia` prove:
     - rest-frame inverse Hessian `H(0) = c² / E₀`, giving `M_I(0) = E₀ / c²` and `K = 1`;
     - moving inverse Hessian `H(p) = (c² / E₀) (swirlClock v_g c)³` (`T004`),
       giving longitudinal inertia `M_L(p) = (E₀ / c²) (lorentzGamma (v_g / c))³` (`T081`).

4. **Constrained block-Hessian compression (`T048` Schur complement) & axis invariance.**
   - `constrained_inertia_schur_compression` applies `T048` (`schur_inverse_compression`,
     `schur_isUnit_iff`) to show that eliminating coupled internal shape modes
     compresses the momentum inverse-inertia block to `schurComplement A B C D`.
   - `constrained_inertia_internal_softening` proves in the scalar case
     (`a > 0, d > 0, 0 < d - b² / a`) that internal relaxation reduces inverse
     inertia (`H_eff = d - b² / a ≤ d`) and increases effective inertial mass
     (`d⁻¹ ≤ H_eff⁻¹`, strictly when `b ≠ 0`).
   - `hessian_axis_permutation_det_invariant` applies `T048`'s
     `permutation_det_covariance` to coordinate relabelings of the 3×3 Hessian.

5. **`SO(3)` equivariance (`T015` / RC10 S4), collinear effective mass, circularity guard & `T001` dimensions.**
   - `hydrodynamicMoments_orthogonal_equivariance` proves equivariance of both
     `∫ x × ω` and `∫ ‖x‖² ω` under any orientation-preserving linear isometry `R`.
   - `collinear_effective_inertial_mass_law` and `collinear_effective_mass_circulation_invariant`
     prove `ρ • P_hd = m_eff • d`, linear scaling in `ρ`, and circulation-invariance
     `P_phys / d = (c_P / c_d) ρ L³`.
   - `calibrated_horn_inertia_circularity_guard` (`T007`/`T008`/`T025`),
     `inertialMass_provenance_unresolved` (`T033`), and `inertialMass_dimensions` (`T001`).

## Open obligations

- Construct a concrete pressure-admissible constrained Ruban trefoil rest branch
  and momentum-perturbed branches in Workbench (`D1a–D1d` dual CPU/GPU lanes)
  without importing `m_e` or an imposed Lorentz factor.
- Evaluate the dimensionless inertia–energy tensor `K = M_I c² / E₀` with full
  error budget on the physical equilibrium branch to route between `D2` and `D3`.
- Supply an independent physical fluid density `ρ` before promoting any absolute
  inertial-mass claim toward `T070`.
