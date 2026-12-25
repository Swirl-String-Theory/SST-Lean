# T072 · Coulomb interaction (`D7`), Newtonian potential–field calculus, screening & dipole separation, and `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/CoulombInteraction.lean` formalizes the mathematical
obligations of the RC9 Story 14 (`T072` / `D7`: `CoulombInteraction`, requiring
`T071`) contract while linking directly back to seventeen registered earlier
`SST_T0xx` theorem families (`T001`, `T006–T008`, `T015`, `T026`, `T033`,
`T037–T038`, `T041`, `T045`, `T066–T071`). Gate `D7` remains `BLOCKED`,
Workbench EM lanes (`G8`) remain `NOT_RUN`, and physical Coulomb-interaction
provenance remains `UNRESOLVED`.

1. **3D Coulomb potential, electric field & distributional Gauss/irrotationality (`T015`/`T026`/`T038`/`T071`).**
   - `coulombPotential` (`(Q / ε₀) · laplaceKernel3D r`) and `coulombField`
     (`(Q / ε₀) • newtonKernel z`) link directly to `T038` and `T015`.
   - `coulombField_eq_neg_fderiv_potential` proves the exact 3D Fréchet gradient
     identity `E(z) = -∇φ(z)` for every `z ≠ 0`.
   - `coulombField_weak_gauss_and_irrotational` lifts `T015`'s weak identities
     to distributional point-charge Gauss's law `∫ ∇ψ · E = -(Q / ε₀) ψ(0)` and
     weak electrostatic irrotationality `curl E = 0`.
   - `coulombField_norm_inverse_square_and_superposition` and
     `coulombField_spherical_gauss_shell_flux` prove inverse-square decay
     `‖E(z)‖ = |Q / ε₀| / (4π ‖z‖²)`, linear charge superposition, and
     radius-independent spherical Gauss shell flux `4π R² E_r(R) = Q / ε₀`.

2. **Pairwise Coulomb force, Newton's third law, polarity, work integral & far-field decay (`T015`/`T026`/`T071`).**
   - `coulombPairForce_newton_third_law_and_polarity` proves exact action–reaction
     `F₁₂(-z) = -F₂₁(z)`, radial repulsion for like charges (`Q₁ Q₂ > 0`),
     attraction for opposite charges (`Q₁ Q₂ < 0`), and vanishing force on
     neutral charges.
   - `hasDerivAt_coulombPairEnergy_eq_neg_radialForce` and
     `coulombEnergy_two_body_work_integral` prove `-dU/dr = Q₁ Q₂ / (4π ε₀ r²)`
     and the exact work–energy integral `∫_{r₁}^{r₂} F_r dr = U(r₁) - U(r₂)`.
   - `coulombPotential_gauge_shift_and_farField_decay` links `T026` to prove
     voltage-offset gauge invariance and far-field vanishing `φ(R), ‖E(R)‖ → 0`.

3. **Long-range `1/r²` Coulomb vs. Yukawa screening (`T038`/`T041`) and `1/r³` vortex dipoles (`T015`/`T066`/`T067`).**
   - `yukawa_screens_coulomb_and_massless_limit` proves
     `yukawaKernel3D 0 r = laplaceKernel3D r`, strict exponential screening
     `0 < yukawaKernel3D μ r < laplaceKernel3D r` for `μ > 0`, and
     `yukawaKernel3D μ r / laplaceKernel3D r → 0` as `r → ∞`.
   - `coulomb_inverse_square_dominates_dipole_far_field` proves asymptotic
     dominance of `1/r²` monopolar Coulomb forces over `1/r³` dipolar/vortex
     far-field decay.
   - `coulomb_vs_euler_scale_covariance` contrasts Coulomb's `s⁻¹` energy
     scaling (`s⁻²` force) with `T066` constant-circulation Biot–Savart `s⁺¹`
     energy scaling.

4. **Fine-structure `U = ±α ħ c / r`, Canon `F_pp(r_c)` & `Λ_SST` circularity (`C5`), and `T069`/`T070` coupling.**
   - `coulombPairEnergy_eq_siFineStructure_hbar_c_div_r` links pairwise Coulomb
     energy directly to `T071`'s `siFineStructureFromCharge`.
   - `canon_coulombForceAtHorn_and_softCoreCoupling_bridge` proves that Canon's
     calibrated `Λ_SST = 4π ρ_horn v_*² r_c⁴` equals `α ħ c`, `U_C(r_c) = 2 m_e c²`,
     and `F_pp(r_c) = 4 F_swirl^max` tautologically.
   - `calibrated_coulombForce_circularity_C5` proves `C5` circularity under
     `canonVacuumPermittivity` and exact `(Q₁, Q₂, ε₀) ↦ (λ Q₁, λ Q₂, λ² ε₀)`
     invariance of both `coulombPairEnergy` and `coulombPairForce`.
   - `coulomb_acceleration_links_T069_T070` couples Coulomb test-particle
     acceleration `F_r / M_I` to `T069`/`T070`'s `K = M_I c² / E₀`.

5. **`D7` (`T072`) gate contract, falsifier, live `CanonV0836` audit & 7-component SI dimensions (`T001`/`T033`).**
   - `d7CoulombGateOpen`, `d7CoulombGate_blocked_if_any_prerequisite_missing`,
     `coulomb_force_comparison_falsifier`, `canon_coulomb_inventory_provenance_audit`,
     `coulombInteraction_provenance_unresolved`, and `coulombInteraction_si_dimensions`.

## Open obligations

- Derive an unscreened (`μ = 0`) long-range `1/r²` electrostatic interaction
  between two compact Ruban vortex carriers from a conserved `T071` physical
  current without importing `e`, `ε₀`, or `α`.
- Demonstrate action–reaction and like-repel/unlike-attract polarity dynamically
  in a two-vortex solution rather than imposing a point-charge kernel.
- Connect `T072` to dynamical Maxwell field propagation (`T073`) and independent
  fine-structure identification (`T074`) with `G7–G9` evidence.
