# T078 · Electron magnetic moment (`D8`), `T058` current-moment no-go, Zeeman/Larmor response, `T059` anomaly exclusions & `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/ElectronMagneticMoment.lean` formalizes the mathematical
obligations of the RC9 Story 16 (`T078` / `D8`: `ElectronMagneticMoment`,
blocked on `D5–D7`, separating sign, leading `g ≈ 2`, and anomaly
`a_e = (g - 2) / 2` tests, forbidding fitted `μ_e` in independence claims, and
recording explicit non-claim from `T059`/`T060` diagnostics alone) while
linking directly back to nineteen registered earlier `SST_T0xx` theorem
families (`T001`, `T007`, `T015`, `T033`, `T036`, `T055`, `T058–T059`, `T066`,
`T069–T077`, `T081`). Gate `D8` remains `BLOCKED` on `D5–D7`, no physical
derivation of `μ_e`, `g_e`, or `a_e` is claimed, and physical provenance
remains `UNRESOLVED`.

1. **Current-moment integral, origin-shift invariance & `T058` `g = 1` no-go vs. `g = 2 (1 + a_e)`.**
   - `magneticCurrentMoment_origin_shift_and_invariance` proves the exact
     origin-shift law for `μ = ½ ∫ x × j dμ`, strict origin invariance when
     `∫ j dμ = 0`, and `C`-parity sign reversal (`T071`).
   - `t058_proportional_noGo_and_anomaly_split` integrates `T058`
     `proportional_current_moment_g_eq_one`, `currentCorrectionMoment_criterion`,
     and `rubanVorticityCurrentCorrection_criterion` (`T036`), proving
     proportional current forces `g = 1` (`a_e = -1/2`) while `g = 2(1 + a_e)`
     splits the correction cross moment cleanly into leading Dirac `(Q / M) • L`
     plus anomalous excess `(2 a_e Q / M) • L`.

2. **Weak-field Zeeman response, Bohr magneton & `T076`/`T073`/`T069`/`T081` Larmor precession.**
   - `bohrMagneton`, `gyromagneticRatio`, `magneticAnomaly`,
     `electronMagneticMomentOp`, and `zeemanHamiltonian H_Z = -μ · B`.
   - `zeemanHamiltonian_spectrum_and_bohr_magneton` proves Hermiticity, exact
     spectrum `E = ±(g Q ħ ‖B‖ / (4 M))`, Zeeman splitting `|g| μ_B ‖B‖`, and
     electron sign orientation (`E_down < E_up` for `Q < 0`, `g > 0`, `B_z > 0`).
   - `magneticMoment_larmor_precession_torque_and_T081` proves Heisenberg
     Larmor precession `[S_i, H_Z] = -i ħ γ_g (B × S)_i`, Casimir conservation,
     classical dipole torque orthogonality (`T069`), Cauchy–Schwarz Zeeman
     energy bounds, and `SU(2)` / `T081` `PreservesMinkowski` spatial covariance.

3. **Back-mapping to `T059`, `T055`, `T036` & `T074` (conditional anomaly diagnostics & universal `T(p, 2)` exclusion).**
   - `t059_conditional_anomaly_and_qed_discrepancy` lifts `T059`'s conditional
     fourth-order expansion, proves the 2-loop QED coefficient gap exceeds
     `37 / 100` (`-141/200` vs. `-0.328478965579`), and couples `T074`'s
     leading-order non-uniqueness across `x ∈ (0, 5/9)`.
   - `torus_pq_anomaly_coefficients_and_Tp2_exclusion` proves the general
     `T055` `(p, q)` leading/quartic coefficients, `T(2, 3)`'s negative leading
     sign (`c₂(2, 3) = -15/16 < 0`), and the universal exclusion showing NO
     `T(p, 2)` winding (`p ∈ ℕ⁺`) under pure quadratic scaling satisfies both
     `c₂(p, 2) > 0` and the QED 2-loop window `[-0.328479, -0.328478]`.

4. **Inertia/flux coupling (`T069`/`T070`/`T073`), anti-circularity (`T007`/`T074`) & Story 16 falsifiers.**
   - `magneticMoment_mass_inertia_and_calibrated_circularity` proves
     `μ_B(K E₀ / c²) = μ_B(E₀ / c²) / K`, `μ_B = ħ / (2 (m_e / e))`, fitted-`g`
     tautology, and Canon's calibrated `(α² / 4) μ_B` vs. `g = 1` Compton ring
     `(1 / 2) μ_B`.
   - `magneticMoment_separate_g_and_anomaly_falsifiers` formalizes separate
     sign, `g ≈ 2`, and `a_e` falsifiers with `|g - g_ref| = 2 |a_e - a_ref|`.

5. **`D8` (`T078`) gate contract, live `CanonV0836` audit, provenance (`T033`) & 7-component SI dimensions (`T001`).**
   - `d8MagneticMomentGateOpen`,
     `d8MagneticMomentGate_blocked_if_any_prerequisite_missing`,
     `canon_magneticMoment_inventory_provenance_audit`,
     `electronMagneticMoment_provenance_unresolved`, and
     `electronMagneticMoment_si_dimensions`.

## Open obligations

- Construct one common physical carrier state supplying independent `j_Q`,
  `p_mech`, `M_I`, and spin-½ `S` realizing `g = 2 (1 + a_e)` without fitting
  `μ_e` or `a_e`.
- Complete joint closure (`T079`), falsifiable predictions (`T080`), and
  `G7–G9` validation.
