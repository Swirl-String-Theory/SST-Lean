# T077 · Fermionic exchange statistics (`D6`), Pauli exclusion, Dirac spin-exchange identity & `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/FermionicExchange.lean` formalizes the mathematical
obligations of the RC9 Story 15 (`T077` / `D6`: `FermionicExchange`, blocked on
`D4`, explicitly separating two-carrier exchange statistics from `T076`
single-carrier spin-½ Casimir and forbidding fermion claims from ribbon framing
alone) and RC10 Story 07 (`S7`) contracts while linking directly back to sixteen
registered earlier `SST_T0xx` theorem families (`T001`, `T011`, `T014–T016`,
`T029`, `T033`, `T036`, `T056–T057`, `T066`, `T071–T072`, `T075–T076`, `T081`).
Gate `D6` remains `BLOCKED` on `D4`, no physical derivation of fermionic
statistics or magnetic moment (`T078`) is claimed, and physical provenance
remains `UNRESOLVED`.

1. **Two-carrier exchange operator `P₁₂`, projectors, Pauli exclusion, Slater determinants & exchange path.**
   - `twoCarrierSwap`, `symProjector`, `antisymProjector`, `slaterTwoBody`, and
     `exchangePathHalf` define the two-body exchange algebra and rigid
     non-coincident exchange path on `EulerSpace3 \ {0}`.
   - `twoCarrierSwap_involutive_and_spectrum` proves `P₁₂² = Id`, exact
     `{+1, -1}` eigenvalue dichotomy, and orthogonal bosonic/fermionic projector
     decomposition.
   - `fermionic_pauli_exclusion_and_diagonal_vanishing` and
     `slaterTwoBody_antisymmetric_and_gl2_det` prove diagonal vanishing
     `Ψ x x = 0`, Pauli exclusion (`P₁₂ Ψ = -Ψ ∧ P₁₂ Ψ = Ψ → Ψ = 0`), linear
     dependence vanishing, and the exact `GL(2, ℂ)` determinant law
     `slaterTwoBody (a φ + b ψ) (c φ + d ψ) = (a d - b c) • slaterTwoBody φ ψ`.
   - `twoCarrier_exchange_path_on_configuration_space` proves `exchangePathHalf`
     preserves separation `‖r‖ > 0`, swaps `r ↦ -r` at `t = 1`, closes at
     `t = 2` while lifting to `-1 ∈ SU(2)` (`T075`/`T076`), and contracts at
     `4π` via `T075`'s `diracBeltHomotopy`.

2. **Two-spin-½ tensor space `ℂ² ⊗ ℂ²`, Dirac spin-exchange identity & singlet–triplet split (`T076`).**
   - `twoSpin_dirac_exchange_identity_and_casimir` proves the exact
     Heisenberg–Dirac spin-exchange identity
     `(S₁ · S₂) Ψ = (ħ² / 4) (2 P₁₂ Ψ - Ψ)`, the inverse `P₁₂ = ½ (I + (4 / ħ²) S₁ · S₂)`,
     and total Casimir `(S₁ + S₂)² Ψ = ħ² (Ψ + P₁₂ Ψ)` identically on all
     `Ψ : Fin 2 → Fin 2 → ℂ`.
   - `twoSpin_singlet_triplet_decomposition_and_SU2_invariance` proves the
     orthogonal decomposition into antisymmetric `SU(2)`-invariant singlet
     (`S_tot² = 0`) and symmetric triplet (`S_tot² = 2 ħ²`), plus commutation
     of `twoSpinAction U` with `twoCarrierSwap`.
   - `fermionic_spatial_spin_coupling_and_story15_separation` couples spatial
     and spin exchange symmetries and exhibits `spinTripletUp` as an explicit
     Story 15 counterexample separating single-carrier `T076` spin-½ Casimir
     from two-carrier `T077` fermionic exchange (`P₁₂ = +1 ≠ -1`).

3. **Back-mapping to `T011`/`T014–T016`/`T056`, `T071–T072`, `T029`/`T057`/`T075–T076`/`T081`.**
   - `vortex_mutual_helicity_symmetric_under_exchange` proves `T016` two-vortex
     helicity `Γ₁² SL₁ + Γ₂² SL₂ + 2 Γ₁ Γ₂ Lk` is strictly exchange-symmetric
     (`+1`, even multiple of `Γ²` for identical vortices) and uses
     `ThinTube.sum_square_eq_diag_add_pairs` on `{0, 1}`.
   - `twoCarrier_coulomb_exchange_symmetry_and_splitting` links `T072`
     repulsive `coulombPairEnergy` and Newton's third law `coulombPairForce` to
     `P₁₂` commutation and the exact symmetric-vs-antisymmetric exchange
     splitting `4 ∑ V(x,y) Re(conj(φ_x ψ_y) φ_y ψ_x)`.
   - `madelung_product_symmetric_vs_fermionic_and_T081_covariance` proves
     `T029` Madelung products are exchange-symmetric (`+1`) and `2π`-periodic
     while embedding simultaneous `SU(2)` singlet rotations into `T081`'s
     `PreservesMinkowski` and `IsNull`.

4. **`D6` (`T077`) gate contract, provenance guard (`T033`) & 7-component SI dimensions (`T001`).**
   - `d6FermionicExchangeGateOpen`,
     `d6FermionicExchangeGate_blocked_if_any_prerequisite_missing`,
     `fermionicExchange_provenance_unresolved`, and
     `fermionicExchange_si_dimensions`.

## Open obligations

- Construct a physical two-carrier Ruban configuration space and quantum
  exchange action under `D4` quantization establishing `P₁₂ Ψ = -Ψ` without
  inferring fermionic statistics from ribbon framing or writhe alone.
- Prove electron magnetic moment coupling (`T078`), joint closure (`T079`),
  falsifiable predictions (`T080`), and `G7–G9` validation.
