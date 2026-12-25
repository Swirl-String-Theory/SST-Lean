# T076 · Spin-½ representation (`D6`), separate `S_z` vs. `S²` obligations, Bloch uncertainty & `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/SpinHalf.lean` formalizes the mathematical obligations of
the RC9 Story 15 (`T076` / `D6`: `SpinHalf`, blocked on `D4`, explicitly
forbidding imposed `ħ / 2` as a derivation) and RC10 Story 07 (`S7`) contracts
while linking directly back to eighteen registered earlier `SST_T0xx` theorem
families (`T001`, `T007`, `T014–T015`, `T029`, `T033`, `T036`, `T047`,
`T056–T058`, `T066`, `T069–T070`, `T073–T075`, `T081`). Gate `D6` remains
`BLOCKED` on `D4`, no physical derivation of `ħ / 2`, fermionic exchange
(`T077`), or magnetic moment closure (`T078`) is claimed, and physical
provenance remains `UNRESOLVED`.

1. **Pauli Clifford algebra, `su(2)` spin-½ generators & faithful `SU(2) ≅ S³` representation (`T075`).**
   - `pauliX`, `pauliY`, `pauliZ`, `pauliVec`, `spinOp hbar i = (ħ / 2) σ_i`,
     `spinCasimir hbar`, and `spinorToSU2` construct the concrete 2D complex
     spin-½ representation with explicit unimposed action scale `hbar : ℝ`.
   - `pauli_hermitian_traceless_det_and_clifford` and
     `spinOp_su2_commutation_and_hermitian` prove Hermiticity, tracelessness,
     determinant `-1`, Clifford anticommutation `{σ_i, σ_j} = 2 δ_{ij} I`,
     `su(2)` commutators `[S_i, S_j] = i ħ ε_{ijk} S_k`, and `S_i² = (ħ² / 4) I`.
   - `spinorToSU2_is_faithful_unitary_rep` and
     `spinorToSU2_adjoint_matches_T075_spinorToSO3` prove `S³ ≅ SU(2)` with
     `U(-q) = -U(q)`, unitarity and `det = 1` on `S³`, exact adjoint matching
     `U(q) (v · σ) U(q)ᴴ = (spinorToSO3 q v) · σ` linking directly to `T075`,
     and `-1` sign flip on `ℂ²` under `2π` rotations.

2. **Separate `S_z = ±ħ / 2` vs. `S² = 3 ħ² / 4` obligations, directional spectrum & Bloch uncertainty.**
   - `spinZ_eigenvalues_pm_hbar_half` proves exact orthonormality and complete
     `S_z` spectrum `{±ħ / 2}` on `spinUp`/`spinDown`.
   - `spinCasimir_eq_three_quarters_hbar_sq` proves `spinCasimir hbar = (3 / 4) ħ² I`
     and commutation with all three generators `S_i`.
   - `spinZ_spectrum_alone_does_not_imply_casimir` explicitly separates the two
     Story 15 obligations by proving `(ħ / 2)² < (3 / 4) ħ²`, `S² - S_z² = (1 / 2) ħ² I`,
     and constructing an explicit `(0, 0, S_z)` counterexample satisfying
     `S_z = ±ħ / 2` while failing `S² = (3 / 4) ħ² I`.
   - `spinProj_spectrum_and_su2_covariance` proves `(n · S)² = (ħ² / 4) I`,
     spectrum `{±ħ / 2}` along any unit axis `n`, `SU(2)` covariance, and full
     ladder algebra `[S_z, S_±] = ±ħ S_±`, `[S_+, S_-] = 2 ħ S_z`.
   - `spinHalf_bloch_expectation_and_robertson_uncertainty` proves Bloch-sphere
     purity `‖b‖² = 1`, `⟨S⟩ = (ħ / 2) b`, isotropic variance sum
     `Var(S_x) + Var(S_y) + Var(S_z) = ħ² / 2`, and exact Robertson uncertainty
     `Var(S_x) Var(S_y) ≥ (ħ² / 4) ⟨S_z⟩²`.

3. **Back-mapping to `T057`, `T036`, `T029`, `T066`, `T015`, `T056`, `T058`, `T070`, `T074`, `T069`, `T073` & `T081`.**
   - `spinorRotZ_SU2_vs_T057_and_T036_binary_lift` matches `U_z(θ)` to `T057`
     `torusRotateZ θ`, proves `exp(∓i θ / 2)` eigenphases on `spinUp`/`spinDown`,
     and proves `G³ = -1`, `G⁶ = 1` for `T057`/`T036`'s `q = 3` poloidal sector.
   - `madelung_and_euler_scaling_obstruct_hbar_selection` proves classical Euler
     `(s, λ)` angular-impulse scaling hits any `J_target > 0` with invariant
     `H / Γ²`, separates `T029` `2π` Madelung periodicity from `4π` `SU(2)`
     periodicity, and excludes half-integers from `T066`/`T029` integer winding.
   - `spinHalf_vs_T058_classical_g1_and_T070_compton_scale` links `T058`
     proportional-current `g = 1` vs. `g = 2` nonzero correction moment and
     exposes Canon's calibrated `m_e v_* r_c = (α² / 4) ħ` vs. tautological
     Compton `m_e c (ħ / (2 m_e c)) = ħ / 2` (`T007`/`T070`/`T074`).
   - `spinHalf_larmor_precession_and_T081_spatial_covariance` proves Heisenberg
     Larmor precession `[S_i, ω · S] = i ħ (ω × S)_i`, Casimir conservation,
     `T069` `ThinTube.cross` Bloch orthogonality, and `T081` `PreservesMinkowski`
     spatial covariance.

4. **KKS / `SO(3)` integer-rep boundary (`RC10 S7`), `D6` gate contract & 7-component SI dimensions (`T001`/`T033`).**
   - `classical_kks_and_SO3_integer_reps_not_spin_half` proves KKS skew-symmetry,
     `T047` vortex-line degeneracy, scale-freeness, and `l (l + 1) ≠ 3 / 4`,
     `m ≠ ±1 / 2` for all integer `SO(3)` representations.
   - `d6SpinHalfGateOpen`, `d6SpinHalfGate_blocked_if_any_prerequisite_missing`,
     `spinHalf_provenance_unresolved`, and `spinHalf_si_dimensions`.

## Open obligations

- Construct a physical carrier Hilbert space and rotation action under `D4`
  quantization whose spin operators satisfy both `S_z = ±ħ / 2` and
  `S² = 3 ħ² / 4` independently without imposing `ħ / 2`.
- Prove two-carrier fermionic exchange (`T077`), magnetic moment closure
  (`T078`), and `G7–G9` validation.
