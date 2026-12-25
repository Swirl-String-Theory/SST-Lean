# T075 · Spinor configuration space (`D6`), `SU(2) → SO(3)` double cover, `2π`/`4π` holonomy, Dirac belt null-homotopy & `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/SpinorConfigurationSpace.lean` formalizes the mathematical
obligations of the RC9 Story 15 (`T075` / `D6`: `SpinorConfigurationSpace`,
blocked on `D4`) and RC10 Story 07 (`S7`) contracts while linking directly back
to fourteen registered earlier `SST_T0xx` theorem families (`T001`,
`T014–T015`, `T029`, `T033`, `T036`, `T047–T048`, `T054`, `T056–T057`, `T066`,
`T069`, `T081`). Gate `D6` remains `BLOCKED` on `D4`, no physical spin-½
(`T076`) or fermionic exchange (`T077`) derivation is claimed, and physical
provenance remains `UNRESOLVED`.

1. **Exact `SU(2) ≅ S³ → SO(3)` universal double cover.**
   - `spinorOne`, `spinorNormSq`, `spinorMul`, `spinorConj`, and `spinorToSO3`
     define the unit-quaternion group structure on `S³ ⊂ ℝ⁴` and the
     homogeneous Cayley–Klein / Rodrigues map to `3 × 3` matrices.
   - `spinorMul_assoc_unit_and_normSq`, `spinorToSO3_mem_SO3`,
     `spinorToSO3_homomorphism`, and `spinorToSO3_double_cover_kernel` prove
     associativity, Euler's four-square norm multiplicativity, `Rᵀ R = 1`,
     `det R = 1`, exact homomorphism `R(q r) = R(q) R(r)`, and exact 2-to-1
     double-cover kernel `R(q) = 1 ↔ q = ±spinorOne`.

2. **`2π` vs. `4π` holonomy, Dirac belt null-homotopy & unique path lifting.**
   - `spinorRotAxis` and `spinorRotAxis_holonomy_twoPi_vs_fourPi` prove that a
     `2π` rotation closes to `1 ∈ SO(3)` while reaching `-spinorOne ≠ spinorOne`
     in `S³`, closing back to `+spinorOne` only at `4π`.
   - `diracBeltHomotopy` and `diracBeltHomotopy_contracts_fourPi_loop`
     construct an explicit jointly continuous basepoint-fixing null-homotopy on
     `S³` (projecting to `SO(3)`) contracting the `4π` loop to `spinorOne`.
   - `twoPi_rotation_loop_unique_lift_open` proves by unique continuous lifting
     and IVT on `[0, 1]` that every continuous `S³`-lift of the closed `2π`
     `SO(3)` loop starting at `spinorOne` ends at `-spinorOne ≠ spinorOne`
     (certifying nontrivial `2π` holonomy in `π₁(SO(3))`).

3. **Back-mapping to `T057`, `T047`, `T029`, `T048`, `T069` & `T081`.**
   - `spinorRotZ_matches_T057_torusRotateZ` proves exact agreement of
     `spinorToSO3 (spinorRotAxis e_z θ)` with `T057`'s `torusRotateZ θ`.
   - `torus_poloidal_sector_spinor_lift_order` proves the binary cyclic
     `2 C₃ ≅ ℤ/6ℤ` lift of `T057`/`T036`'s `q = 3` poloidal sector (`g³ = -1`,
     `g⁶ = 1`) and `h³ = +1` for the `T(2,3)` step `4π / 3`.
   - `spinorRotZ_matches_T047_frame_and_preserves_jacobian` matches `T047`'s
     `rotatedNormalCoords`, `tubularJacobian`, and `circularTubeSection`.
   - `madelung_twoPi_phase_vs_spinor_fourPi_phase` separates `T029`'s
     single-valued `2π`-periodic Madelung wave from double-valued `4π`-periodic
     spinor holonomy.
   - `spinorToSO3_embeds_in_T081_minkowski` embeds every `spinorToSO3 q` into
     `T081`'s `PreservesMinkowski` and light-cone invariance.
   - `spinorToSO3_preserves_T048_det_and_T069_cross` proves inner-product,
     cross-product (`T069`), and `T048` determinant covariance.

4. **Story 15 / RC10 S7 boundary guard, `D6` gate contract & 7-component SI dimensions (`T001`/`T033`).**
   - `topology_writhe_helicity_alone_not_spin_half` proves integer self-linking
     `m - p q ∈ ℤ` (`T056`) never equals a half-integer and `T015`/`T066`
     helicity scales continuously without selecting `ħ / 2`.
   - `d6SpinorConfigGateOpen`, `d6SpinorConfigGate_blocked_if_any_prerequisite_missing`,
     `spinorConfigSpace_provenance_unresolved`, and `spinorConfigSpace_si_dimensions`.

## Open obligations

- Construct a physical configuration space for the finite-core Ruban carrier
  under `D4` quantization whose nontrivial `2π` rotation paths acquire physical
  `-1` holonomy without imposing `ħ / 2`.
- Prove physical spin-½ operator algebra (`S_z = ±ħ / 2` and `S² = 3 ħ² / 4`
  separately in `T076`) and two-carrier fermionic exchange (`T077`) with
  `G7–G9` evidence.
