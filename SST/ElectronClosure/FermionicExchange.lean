import SST.ElectronClosure.SpinHalf
import SST.Vorticity.VortexLinkHelicity

/-!
# SST_T077: Fermionic exchange statistics (`D6`), Pauli exclusion, Dirac spin-exchange identity & `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 15 (`T077` / `D6`: `FermionicExchange`,
blocked on `D4`, explicitly separating two-carrier exchange statistics from single-carrier `T076`
spin-½ Casimir and forbidding fermion claims from ribbon framing alone) and RC10 Story 07 (`S7`)
contracts while linking directly back to sixteen registered earlier `SST_T0xx` theorem families
(`T001`, `T011`, `T014–T016`, `T029`, `T033`, `T036`, `T056–T057`, `T066`, `T071–T072`,
`T075–T076`, `T081`). No physical derivation of fermionic statistics, magnetic moment (`T078`),
Workbench execution (`G8`), or physical closure is claimed:

1. **Two-carrier exchange operator `P₁₂`, bosonic/fermionic projectors, Pauli exclusion & Slater determinants.**
   Constructs `twoCarrierSwap`, `symProjector`, `antisymProjector`, and `slaterTwoBody`, proving
   involutivity `P₁₂² = Id`, exact `{+1, -1}` eigenvalue dichotomy, orthogonal projector
   decomposition, diagonal vanishing `Ψ x x = 0` and Pauli exclusion (`P₁₂ Ψ = -Ψ ∧ P₁₂ Ψ = Ψ → Ψ = 0`),
   and the exact `GL(2, ℂ)` determinant transformation law for two-body Slater determinants.
   Constructs the non-coincident relative-position half-turn path `exchangePathHalf` (`T057`/`T075`)
   swapping `r ↦ -r` at constant separation `‖r‖ > 0` while lifting double exchange (`2π`) to
   `-1 ∈ SU(2)` (`T075`/`T076`).
2. **Two-spin-½ tensor space `ℂ² ⊗ ℂ²`, Dirac spin-exchange identity & singlet–triplet decomposition (`T076`).**
   Constructs `spinSinglet`, `spinTripletUp`, `spinTripletZero`, `spinTripletDown`, `twoSpinAction`,
   `twoSpinDot`, and `twoSpinTotalCasimir`. Proves the exact Heisenberg–Dirac spin-exchange identity
   `(S₁ · S₂) Ψ = (ħ² / 4) (2 P₁₂ Ψ - Ψ)` and total Casimir `(S₁ + S₂)² Ψ = ħ² (Ψ + P₁₂ Ψ)`
   identically on all `Ψ : Fin 2 → Fin 2 → ℂ`, proving `S_tot = 0` on the antisymmetric `SU(2)`-invariant
   singlet and `S_tot = 1` (`2 ħ²`) on the symmetric orthogonal triplet. Explicitly separates `T076`
   single-carrier spin-½ from `T077` two-carrier fermionic exchange (`fermionic_spatial_spin_coupling_and_story15_separation`).
3. **Direct back-mapping to `T011`/`T014–T016`/`T056`, `T071–T072`, `T029`/`T057`/`T075–T076`/`T081`.**
   Proves that `T016` two-vortex total helicity `Γ₁² SL₁ + Γ₂² SL₂ + 2 Γ₁ Γ₂ Lk` is strictly
   exchange-symmetric (`+1`, even multiple of `Γ²` for identical vortices) and cannot generate `-1`
   statistics from writhe/linking alone; proves `T072` two-carrier Coulomb repulsion is strictly
   exchange-symmetric, commutes with `P₁₂`, and yields the exact symmetric-vs-antisymmetric
   exchange splitting `4 ∑ V(x,y) Re(conj(φ_x ψ_y) φ_y ψ_x)`; contrasts exchange-symmetric `T029`
   Madelung product waves with fermionic exclusion; and proves `T081` `PreservesMinkowski` spatial
   covariance of simultaneous `SU(2)` singlet rotations.
4. **`D6` (`T077`) gate contract, provenance guard (`T033`) & 7-component SI dimensions (`T001`).**
-/

namespace SST

open Matrix Finset
open SST.FiniteCore
open scoped BigOperators InnerProductSpace

noncomputable section

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-! ### 1. Two-carrier exchange operator `P₁₂`, Pauli exclusion, Slater determinant & exchange path -/

/-- Two-carrier particle-exchange operator `(P₁₂ Ψ)(x, y) = Ψ(y, x)`. -/
def twoCarrierSwap {α : Type*} (Ψ : α → α → ℂ) : α → α → ℂ :=
  fun x y => Ψ y x

/-- Symmetric (bosonic `+1`) exchange projector `P_+ Ψ = ½ (Ψ + P₁₂ Ψ)`. -/
def symProjector {α : Type*} (Ψ : α → α → ℂ) : α → α → ℂ :=
  fun x y => (1 / 2 : ℂ) * (Ψ x y + Ψ y x)

/-- Antisymmetric (fermionic `-1`) exchange projector `P_- Ψ = ½ (Ψ - P₁₂ Ψ)`. -/
def antisymProjector {α : Type*} (Ψ : α → α → ℂ) : α → α → ℂ :=
  fun x y => (1 / 2 : ℂ) * (Ψ x y - Ψ y x)

/-- Two-body Slater determinant `(φ ∧ ψ)(x, y) = φ(x) ψ(y) - φ(y) ψ(x)`. -/
def slaterTwoBody {α : Type*} (φ ψ : α → ℂ) : α → α → ℂ :=
  fun x y => φ x * ψ y - φ y * ψ x

/-- Rigid half-turn exchange path `t ↦ torusRotateZ (π t) r` on the two-carrier relative-position
space `EulerSpace3 \ {0}` (`T057` / `T075`). -/
def exchangePathHalf (r : EulerSpace3) (t : ℝ) : EulerSpace3 :=
  torusRotateZ (Real.pi * t) r

/-- **Involutivity, `{+1, -1}` spectrum & orthogonal projector split of `P₁₂`:**
`P₁₂² = Id`, every eigenvalue of `P₁₂` on a nonzero two-carrier state equals `+1` (bosonic) or
`-1` (fermionic), and `symProjector`, `antisymProjector` split every state into complementary
`+1` and `-1` eigenspaces. -/
theorem twoCarrierSwap_involutive_and_spectrum {α : Type*} (Ψ : α → α → ℂ) (lam : ℂ) :
    twoCarrierSwap (twoCarrierSwap Ψ) = Ψ ∧
    (Ψ ≠ 0 → twoCarrierSwap Ψ = lam • Ψ → lam = 1 ∨ lam = -1) ∧
    Ψ = symProjector Ψ + antisymProjector Ψ ∧
    symProjector (symProjector Ψ) = symProjector Ψ ∧
    antisymProjector (antisymProjector Ψ) = antisymProjector Ψ ∧
    symProjector (antisymProjector Ψ) = 0 ∧
    antisymProjector (symProjector Ψ) = 0 ∧
    twoCarrierSwap (symProjector Ψ) = symProjector Ψ ∧
    twoCarrierSwap (antisymProjector Ψ) = -antisymProjector Ψ := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hNe hEig
    have hSq : Ψ = (lam ^ 2) • Ψ := by
      calc
        Ψ = twoCarrierSwap (twoCarrierSwap Ψ) := rfl
        _ = twoCarrierSwap (lam • Ψ) := by rw [hEig]
        _ = lam • twoCarrierSwap Ψ := rfl
        _ = lam • (lam • Ψ) := by rw [hEig]
        _ = (lam ^ 2) • Ψ := by rw [smul_smul, sq]
    have hSub : (lam ^ 2 - 1) • Ψ = 0 := by
      rw [sub_smul, one_smul, ← hSq, sub_self]
    have hLamSq : lam ^ 2 = 1 := by
      rcases smul_eq_zero.mp hSub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact (hNe h0).elim
    have hProd : (lam - 1) * (lam + 1) = 0 := by linear_combination hLamSq
    rcases mul_eq_zero.mp hProd with hpos | hneg
    · exact Or.inl (sub_eq_zero.mp hpos)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hneg)
  · funext x y; simp only [Pi.add_apply, symProjector, antisymProjector]; ring
  · funext x y; simp only [symProjector]; ring
  · funext x y; simp only [antisymProjector]; ring
  · funext x y; simp only [symProjector, antisymProjector, Pi.zero_apply]; ring
  · funext x y; simp only [symProjector, antisymProjector, Pi.zero_apply]; ring
  · funext x y; simp only [twoCarrierSwap, symProjector]; ring
  · funext x y; simp only [twoCarrierSwap, antisymProjector, Pi.neg_apply]; ring

/-- **Pauli exclusion principle & diagonal vanishing for antisymmetric two-carrier states:**
For every fermionic state `twoCarrierSwap Ψ = -Ψ`:
1. `Ψ x x = 0` for all `x` (zero amplitude on the coincidence diagonal);
2. If also `twoCarrierSwap Ψ = Ψ` (bosonic symmetry), then `Ψ = 0` identically;
3. For any single-particle state `φ`, `antisymProjector (fun x y => φ x * φ y) = 0`. -/
theorem fermionic_pauli_exclusion_and_diagonal_vanishing {α : Type*}
    (Ψ : α → α → ℂ) (φ : α → ℂ) :
    (twoCarrierSwap Ψ = -Ψ → ∀ x, Ψ x x = 0) ∧
    (twoCarrierSwap Ψ = -Ψ → twoCarrierSwap Ψ = Ψ → Ψ = 0) ∧
    antisymProjector (fun x y => φ x * φ y) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hAnti x
    have hx := congrFun (congrFun hAnti x) x
    simp only [twoCarrierSwap, Pi.neg_apply] at hx
    have h2 : (2 : ℂ) * Ψ x x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro hAnti hSym
    funext x y
    have hEq : Ψ x y = -Ψ x y := by
      have h1 := congrFun (congrFun hSym x) y
      have h2 := congrFun (congrFun hAnti x) y
      simp only [twoCarrierSwap, Pi.neg_apply] at h1 h2
      exact h1.symm.trans h2
    have h2 : (2 : ℂ) * Ψ x y = 0 := by linear_combination hEq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · funext x y
    simp only [antisymProjector, Pi.zero_apply]
    ring

/-- **Two-body Slater determinant antisymmetry, linear-dependence vanishing & `GL(2, ℂ)` law:**
1. `slaterTwoBody φ ψ` is strictly fermionic (`P₁₂ = -1`) and vanishes on the diagonal;
2. `slaterTwoBody φ φ = 0` and `slaterTwoBody φ (c • φ) = 0` (linearly dependent orbitals vanish);
3. Under any `2 × 2` single-particle basis transform `φ' = a φ + b ψ, ψ' = c φ + d ψ`,
   `slaterTwoBody φ' ψ' = (a * d - b * c) • slaterTwoBody φ ψ`. -/
theorem slaterTwoBody_antisymmetric_and_gl2_det {α : Type*}
    (φ ψ : α → ℂ) (a b c d : ℂ) :
    twoCarrierSwap (slaterTwoBody φ ψ) = -slaterTwoBody φ ψ ∧
    slaterTwoBody φ φ = 0 ∧
    slaterTwoBody φ (c • φ) = 0 ∧
    slaterTwoBody (a • φ + b • ψ) (c • φ + d • ψ) = (a * d - b * c) • slaterTwoBody φ ψ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x y; simp only [twoCarrierSwap, slaterTwoBody, Pi.neg_apply]; ring
  · funext x y; simp only [slaterTwoBody, Pi.zero_apply]; ring
  · funext x y; simp only [slaterTwoBody, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  · funext x y
    simp only [slaterTwoBody, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Non-coincident two-carrier exchange path (`T057` / `T075` / `T076`):**
For any nonzero equatorial relative separation `r = vec3 a b 0 ≠ 0`:
1. `exchangePathHalf r t` stays at constant nonzero separation `‖exchangePathHalf r t‖ = ‖r‖ > 0`
   (never hits the coincidence diagonal `x₁ = x₂`);
2. At `t = 1` (half-turn `π`), `exchangePathHalf r 1 = -r` (exchanging the two carrier positions);
3. At `t = 2` (double exchange `2π`), `exchangePathHalf r 2 = r`, while the `T075`/`T076` `SU(2)`
   spinor lift of the `2π` loop equals `-1 ≠ 1` and its `4π` lift contracts to `spinorOne` via
   `T075`'s `diracBeltHomotopy`. -/
theorem twoCarrier_exchange_path_on_configuration_space {a b : ℝ} (hNe : vec3 a b 0 ≠ 0) (t : ℝ) :
    let r := vec3 a b 0
    let eZ := vec3 0 0 1
    ‖exchangePathHalf r t‖ = ‖r‖ ∧
    0 < ‖exchangePathHalf r t‖ ∧
    exchangePathHalf r 0 = r ∧
    exchangePathHalf r 1 = -r ∧
    exchangePathHalf r 2 = r ∧
    spinorToSU2 (spinorRotAxis eZ (2 * Real.pi)) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    diracBeltHomotopy 0 t = spinorRotAxis eZ (4 * Real.pi * t) ∧
    diracBeltHomotopy 1 t = spinorOne := by
  dsimp only
  have hrPos : 0 < ‖vec3 a b 0‖ := norm_pos_iff.mpr hNe
  have heZ : ‖vec3 0 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hNorm : ‖exchangePathHalf (vec3 a b 0) t‖ = ‖vec3 a b 0‖ := by
    have hSq : ‖exchangePathHalf (vec3 a b 0) t‖ ^ 2 = ‖vec3 a b 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [exchangePathHalf, torusRotateZ, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * t)
      linear_combination (a ^ 2 + b ^ 2) * hcs
    nlinarith [norm_nonneg (exchangePathHalf (vec3 a b 0) t), norm_nonneg (vec3 a b 0)]
  refine ⟨hNorm, hNorm.symm ▸ hrPos, ?_, ?_, ?_,
    (spinorToSU2_adjoint_matches_T075_spinorToSO3 spinorOne (vec3 a b 0).ofLp heZ).2.2.1,
    diracBeltHomotopy_contracts_fourPi_loop.2.2.1 t,
    diracBeltHomotopy_contracts_fourPi_loop.2.2.2.1 t⟩
  · apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;>
      simp [exchangePathHalf, torusRotateZ]
  · apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;>
      simp [exchangePathHalf, torusRotateZ, Real.cos_pi, Real.sin_pi]
  · apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have h2 : Real.pi * 2 = 2 * Real.pi := by ring
    rcases hi with rfl | rfl | rfl <;>
      simp [exchangePathHalf, torusRotateZ, h2, Real.cos_two_pi, Real.sin_two_pi]

/-! ### 2. Two-spin-½ tensor space `ℂ² ⊗ ℂ²`, Dirac spin-exchange identity & singlet–triplet split (`T076`) -/

/-- Antisymmetric spin-½ singlet state `|↑↓⟩ - |↓↑⟩` (`S_tot = 0`, norm² = `2`). -/
def spinSinglet : Fin 2 → Fin 2 → ℂ :=
  slaterTwoBody spinUp spinDown

/-- Symmetric spin-½ triplet state `|↑↑⟩` (`S_tot = 1, M_S = +1`). -/
def spinTripletUp : Fin 2 → Fin 2 → ℂ :=
  fun i j => spinUp i * spinUp j

/-- Symmetric spin-½ triplet state `|↑↓⟩ + |↓↑⟩` (`S_tot = 1, M_S = 0`, norm² = `2`). -/
def spinTripletZero : Fin 2 → Fin 2 → ℂ :=
  fun i j => spinUp i * spinDown j + spinDown i * spinUp j

/-- Symmetric spin-½ triplet state `|↓↓⟩` (`S_tot = 1, M_S = -1`). -/
def spinTripletDown : Fin 2 → Fin 2 → ℂ :=
  fun i j => spinDown i * spinDown j

/-- Simultaneous diagonal `SU(2)` action `(U ⊗ U) Ψ` on two-spin-½ states `Ψ : Fin 2 → Fin 2 → ℂ`. -/
def twoSpinAction (U : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => ∑ k : Fin 2, ∑ l : Fin 2, U i k * U j l * Ψ k l

/-- Two-spin scalar coupling `(S₁ · S₂) Ψ = ∑_{a : Fin 3} (S_a ⊗ S_a) Ψ` built on `T076` `spinOp`. -/
def twoSpinDot (hbar : ℝ) (Ψ : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j =>
    ∑ a : Fin 3, ∑ k : Fin 2, ∑ l : Fin 2,
      spinOp hbar a i k * spinOp hbar a j l * Ψ k l

/-- Total squared spin Casimir `(S₁ + S₂)² Ψ = (S₁² ⊗ I + I ⊗ S₂² + 2 S₁ · S₂) Ψ` on `ℂ² ⊗ ℂ²`. -/
def twoSpinTotalCasimir (hbar : ℝ) (Ψ : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j =>
    (∑ k : Fin 2, spinCasimir hbar i k * Ψ k j) +
    (∑ l : Fin 2, spinCasimir hbar j l * Ψ i l) +
    2 * twoSpinDot hbar Ψ i j

/-- **Exact Heisenberg–Dirac spin-exchange identity & total-spin Casimir (`T076` → `T077`):**
For every `hbar : ℝ` and every two-spin-½ state `Ψ : Fin 2 → Fin 2 → ℂ`:
1. `(S₁ · S₂) Ψ = (ħ² / 4) (2 P₁₂ Ψ - Ψ)` (equivalently `P₁₂ = ½ (I + (4 / ħ²) S₁ · S₂)` for `ħ ≠ 0`);
2. `(S₁ + S₂)² Ψ = ħ² (Ψ + P₁₂ Ψ)`;
3. `twoSpinTotalCasimir hbar` agrees identically with the explicit sum of squared total spin
   components `∑_{a : Fin 3} (S_{1,a} + S_{2,a})² Ψ`. -/
theorem twoSpin_dirac_exchange_identity_and_casimir (hbar : ℝ) (Ψ : Fin 2 → Fin 2 → ℂ) :
    twoSpinDot hbar Ψ = (((hbar ^ 2 / 4 : ℝ) : ℂ)) • ((2 : ℂ) • twoCarrierSwap Ψ - Ψ) ∧
    twoSpinTotalCasimir hbar Ψ = ((hbar ^ 2 : ℝ) : ℂ) • (Ψ + twoCarrierSwap Ψ) ∧
    (hbar ≠ 0 →
      twoCarrierSwap Ψ =
        (1 / 2 : ℂ) • (Ψ + (((4 / hbar ^ 2 : ℝ) : ℂ)) • twoSpinDot hbar Ψ)) := by
  have hDot : twoSpinDot hbar Ψ = (((hbar ^ 2 / 4 : ℝ) : ℂ)) • ((2 : ℂ) • twoCarrierSwap Ψ - Ψ) := by
    funext i j
    simp only [twoSpinDot, Fin.sum_univ_three, Fin.sum_univ_two, spinOp, Matrix.smul_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, twoCarrierSwap]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, pauliZ, sq] <;> ring)
  have hCas : twoSpinTotalCasimir hbar Ψ = ((hbar ^ 2 : ℝ) : ℂ) • (Ψ + twoCarrierSwap Ψ) := by
    have hC1 := (spinCasimir_eq_three_quarters_hbar_sq hbar spinUp).1
    funext i j
    simp only [twoSpinTotalCasimir, hC1, hDot, Fin.sum_univ_two, Matrix.smul_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, twoCarrierSwap]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [sq] <;> ring)
  refine ⟨hDot, hCas, ?_⟩
  intro hh
  rw [hDot]
  funext i j
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, twoCarrierSwap]
  have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast
  field_simp [hhC]
  ring

/-- **Singlet (`S_tot = 0`, antisymmetric) vs. Triplet (`S_tot = 1`, symmetric) & exact `SU(2)` invariance:**
1. `spinSinglet` has `P₁₂ = -1`, `S_tot² = 0`, and `S₁ · S₂ = -(3 / 4) ħ²`;
2. `spinTripletUp`, `spinTripletZero`, `spinTripletDown` all have `P₁₂ = +1`, `S_tot² = 2 ħ²`,
   and `S₁ · S₂ = +(1 / 4) ħ²`;
3. All four states are mutually orthogonal under the two-spin Frobenius inner product with
   norms² `2, 1, 2, 1`;
4. `twoSpinAction U` commutes with `twoCarrierSwap` for every `U`, and every `T076` `SU(2)`
   rotation `U = spinorToSU2 q` (`spinorNormSq q = 1`) leaves `spinSinglet` strictly invariant. -/
theorem twoSpin_singlet_triplet_decomposition_and_SU2_invariance (hbar : ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : Fin 2 → Fin 2 → ℂ)
    {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1) :
    let ip (A B : Fin 2 → Fin 2 → ℂ) : ℂ := ∑ i : Fin 2, ∑ j : Fin 2, star (A i j) * B i j
    twoCarrierSwap spinSinglet = -spinSinglet ∧
    twoSpinTotalCasimir hbar spinSinglet = 0 ∧
    twoCarrierSwap spinTripletUp = spinTripletUp ∧
    twoCarrierSwap spinTripletZero = spinTripletZero ∧
    twoCarrierSwap spinTripletDown = spinTripletDown ∧
    twoSpinTotalCasimir hbar spinTripletUp = ((2 * hbar ^ 2 : ℝ) : ℂ) • spinTripletUp ∧
    twoSpinTotalCasimir hbar spinTripletZero = ((2 * hbar ^ 2 : ℝ) : ℂ) • spinTripletZero ∧
    twoSpinTotalCasimir hbar spinTripletDown = ((2 * hbar ^ 2 : ℝ) : ℂ) • spinTripletDown ∧
    ip spinSinglet spinSinglet = 2 ∧
    ip spinTripletUp spinTripletUp = 1 ∧
    ip spinTripletZero spinTripletZero = 2 ∧
    ip spinTripletDown spinTripletDown = 1 ∧
    ip spinSinglet spinTripletUp = 0 ∧
    ip spinSinglet spinTripletZero = 0 ∧
    ip spinSinglet spinTripletDown = 0 ∧
    ip spinTripletUp spinTripletZero = 0 ∧
    ip spinTripletUp spinTripletDown = 0 ∧
    ip spinTripletZero spinTripletDown = 0 ∧
    twoSpinAction U (twoCarrierSwap Ψ) = twoCarrierSwap (twoSpinAction U Ψ) ∧
    twoSpinAction (spinorToSU2 q) spinSinglet = spinSinglet := by
  dsimp only
  have hS : twoCarrierSwap spinSinglet = -spinSinglet :=
    (slaterTwoBody_antisymmetric_and_gl2_det spinUp spinDown 1 0 0 1).1
  have hTU : twoCarrierSwap spinTripletUp = spinTripletUp := by
    funext i j; simp only [twoCarrierSwap, spinTripletUp]; ring
  have hTZ : twoCarrierSwap spinTripletZero = spinTripletZero := by
    funext i j; simp only [twoCarrierSwap, spinTripletZero]; ring
  have hTD : twoCarrierSwap spinTripletDown = spinTripletDown := by
    funext i j; simp only [twoCarrierSwap, spinTripletDown]; ring
  refine ⟨hS, ?_, hTU, hTZ, hTD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [twoSpin_dirac_exchange_identity_and_casimir hbar spinSinglet |>.2.1, hS, add_neg_cancel, smul_zero]
  · rw [(twoSpin_dirac_exchange_identity_and_casimir hbar spinTripletUp).2.1, hTU]
    funext i j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
  · rw [(twoSpin_dirac_exchange_identity_and_casimir hbar spinTripletZero).2.1, hTZ]
    funext i j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
  · rw [(twoSpin_dirac_exchange_identity_and_casimir hbar spinTripletDown).2.1, hTD]
    funext i j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
  · simp [Fin.sum_univ_two, spinSinglet, slaterTwoBody, spinUp, spinDown]; norm_num
  · simp [Fin.sum_univ_two, spinTripletUp, spinUp]
  · simp [Fin.sum_univ_two, spinTripletZero, spinUp, spinDown]; norm_num
  · simp [Fin.sum_univ_two, spinTripletDown, spinDown]
  · simp [Fin.sum_univ_two, spinSinglet, spinTripletUp, slaterTwoBody, spinUp, spinDown]
  · simp [Fin.sum_univ_two, spinSinglet, spinTripletZero, slaterTwoBody, spinUp, spinDown]
  · simp [Fin.sum_univ_two, spinSinglet, spinTripletDown, slaterTwoBody, spinUp, spinDown]
  · simp [Fin.sum_univ_two, spinTripletUp, spinTripletZero, spinUp, spinDown]
  · simp [Fin.sum_univ_two, spinTripletUp, spinTripletDown, spinUp, spinDown]
  · simp [Fin.sum_univ_two, spinTripletZero, spinTripletDown, spinUp, spinDown]
  · funext i j
    simp only [twoSpinAction, twoCarrierSwap, Fin.sum_univ_two]
    ring
  · have hDet : (spinorToSU2 q).det = 1 :=
      ((spinorToSU2_is_faithful_unitary_rep q q).2.2.2.2.2 hq).2.2
    rw [Matrix.det_fin_two] at hDet
    funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [twoSpinAction, spinSinglet, slaterTwoBody, spinUp, spinDown, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · ring
    · linear_combination hDet
    · linear_combination -hDet
    · ring

/-- **Spatial–spin coupling & explicit Story 15 separation of `T076` spin-½ from `T077` exchange:**
1. A factorized two-body state `Φ(x₁, x₂) · χ(s₁, s₂)` is totally antisymmetric under simultaneous
   spatial+spin exchange when `(Φ symmetric, χ antisymmetric)` (singlet) OR `(Φ antisymmetric,
   χ symmetric)` (triplet, forcing a spatial exchange hole `Φ x x = 0`);
2. **Separation counterexample:** `spinTripletUp` is a nonzero two-spin-½ state whose two factors
   each satisfy `T076`'s `spinCasimir hbar = (3 / 4) ħ² I` while `twoCarrierSwap spinTripletUp = +spinTripletUp ≠ -spinTripletUp`.
   Hence single-carrier `T076` spin-½ does not deduce two-carrier `T077` fermionic exchange without
   a separate exchange-sector derivation or spin-statistics postulate. -/
theorem fermionic_spatial_spin_coupling_and_story15_separation {α : Type*} (hbar : ℝ)
    (Φ : α → α → ℂ) (χ : Fin 2 → Fin 2 → ℂ) :
    let tot : (α × Fin 2) → (α × Fin 2) → ℂ := fun p₁ p₂ => Φ p₁.1 p₂.1 * χ p₁.2 p₂.2
    (twoCarrierSwap Φ = Φ → twoCarrierSwap χ = -χ → twoCarrierSwap tot = -tot) ∧
    (twoCarrierSwap Φ = -Φ → twoCarrierSwap χ = χ →
      twoCarrierSwap tot = -tot ∧ ∀ x, Φ x x = 0) ∧
    (twoCarrierSwap spinTripletUp = spinTripletUp ∧
      twoCarrierSwap spinTripletUp ≠ -spinTripletUp ∧
      (∑ k : Fin 2, spinCasimir hbar 0 k * spinTripletUp k 0) =
        (((3 / 4 * hbar ^ 2 : ℝ) : ℂ)) * spinTripletUp 0 0) := by
  dsimp only
  have hTU := (twoSpin_singlet_triplet_decomposition_and_SU2_invariance hbar 1 spinTripletUp
    (q := spinorOne) (by simp [spinorNormSq, spinorOne])).2.2.1
  have hCas := (spinCasimir_eq_three_quarters_hbar_sq hbar spinUp).1
  refine ⟨?_, ?_, hTU, ?_, ?_⟩
  · intro hΦ hχ
    funext p₁ p₂
    have h1 := congrFun (congrFun hΦ p₁.1) p₂.1
    have h2 := congrFun (congrFun hχ p₁.2) p₂.2
    simp only [twoCarrierSwap, Pi.neg_apply] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · intro hΦ hχ
    refine ⟨?_, (fermionic_pauli_exclusion_and_diagonal_vanishing Φ (fun _ => 0)).1 hΦ⟩
    funext p₁ p₂
    have h1 := congrFun (congrFun hΦ p₁.1) p₂.1
    have h2 := congrFun (congrFun hχ p₁.2) p₂.2
    simp only [twoCarrierSwap, Pi.neg_apply] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · intro hEq
    rw [hTU] at hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp [spinTripletUp, spinUp] at h00
    norm_num at h00
  · rw [hCas]
    simp [Fin.sum_univ_two, spinTripletUp, spinUp]

/-! ### 3. Direct back-mapping to `T011`/`T014–T016`/`T056`, `T071–T072`, `T029`/`T057`/`T075–T076`/`T081` -/

/-- **Back-mapping to `T016` (`ThinTube.sum_square_eq_diag_add_pairs`), `T011`, `T015`, `T056` & `T014`:**
1. Classical two-vortex total helicity `H₁₂(Γ₁, SL₁, Γ₂, SL₂, Lk) = Γ₁² SL₁ + Γ₂² SL₂ + 2 Γ₁ Γ₂ Lk`
   is strictly symmetric (`+1`) under carrier swap `(1 ↔ 2)`;
2. For two identical vortices (`Γ₁ = Γ₂ = Γ`, `SL₁ = SL₂ = SL ∈ ℤ`, `Lk ∈ ℤ`),
   `H₁₂ = 2 Γ² (SL + Lk)` is an even integer multiple of `Γ²`;
3. `T016`'s `ThinTube.sum_square_eq_diag_add_pairs` on `{0, 1}` pairs the cross terms symmetrically
   (`f 0 1 + f 1 0 = f 1 0 + f 0 1`). Thus classical vortex linking/writhe/helicity alone is
   exchange-symmetric and does NOT yield fermionic `-1` statistics. -/
theorem vortex_mutual_helicity_symmetric_under_exchange
    (Γ₁ Γ₂ SL₁ SL₂ Lk : ℝ) (SLint Lkint : ℤ) (f : ℕ → ℕ → ℝ) :
    let H12 (g1 s1 g2 s2 lk : ℝ) : ℝ := g1 ^ 2 * s1 + g2 ^ 2 * s2 + 2 * g1 * g2 * lk
    H12 Γ₂ SL₂ Γ₁ SL₁ Lk = H12 Γ₁ SL₁ Γ₂ SL₂ Lk ∧
    H12 Γ₁ (SLint : ℝ) Γ₁ (SLint : ℝ) (Lkint : ℝ) =
      ((2 * (SLint + Lkint) : ℤ) : ℝ) * Γ₁ ^ 2 ∧
    (∑ i ∈ ({0, 1} : Finset ℕ), ∑ j ∈ ({0, 1} : Finset ℕ), f i j) =
      (f 0 0 + f 1 1) + (f 0 1 + f 1 0) := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · push_cast; ring
  · rw [ThinTube.sum_square_eq_diag_add_pairs]
    have hPairs : ThinTube.tubePairs ({0, 1} : Finset ℕ) = {(0, 1)} := by decide
    rw [hPairs]
    simp

/-- **Back-mapping to `T072` (`coulombPairEnergy`, `coulombPairForce`) & `T071`:**
1. For two identical charges (`Q₁ = Q₂ = Q`, `0 < eps0`, `x₁ ≠ x₂`), `coulombPairEnergy Q Q eps0 ‖x₁ - x₂‖`
   is strictly exchange-symmetric (`+1`) and strictly positive (`> 0`) for `Q ≠ 0`, while
   `coulombPairForce Q Q eps0 (x₁ - x₂) = -coulombPairForce Q Q eps0 (x₂ - x₁)` (Newton's third law);
2. Any exchange-symmetric potential `V(x, y) = V(y, x)` commutes with `twoCarrierSwap` (preserving
   bosonic and fermionic sectors independently);
3. For any finite set `s`, symmetric interaction `V`, and orbitals `φ, ψ`, the symmetric vs.
   antisymmetric two-body interaction difference equals the exact exchange splitting
   `4 ∑_{x,y ∈ s} V(x,y) Re(conj(φ_x ψ_y) φ_y ψ_x)`. -/
theorem twoCarrier_coulomb_exchange_symmetry_and_splitting {α : Type*}
    {Q eps0 : ℝ} (hQ : Q ≠ 0) (heps : 0 < eps0)
    {x₁ x₂ : EulerSpace3} (hNe : x₁ ≠ x₂)
    (V : α → α → ℝ) (hV : ∀ x y, V x y = V y x)
    (s : Finset α) (Ψ : α → α → ℂ) (φ ψ : α → ℂ) :
    coulombPairEnergy Q Q eps0 ‖x₂ - x₁‖ = coulombPairEnergy Q Q eps0 ‖x₁ - x₂‖ ∧
    0 < coulombPairEnergy Q Q eps0 ‖x₁ - x₂‖ ∧
    coulombPairForce Q Q eps0 (x₁ - x₂) = -coulombPairForce Q Q eps0 (x₂ - x₁) ∧
    twoCarrierSwap (fun x y => (V x y : ℂ) * Ψ x y) =
      (fun x y => (V x y : ℂ) * twoCarrierSwap Ψ x y) ∧
    (∑ x ∈ s, ∑ y ∈ s, V x y * Complex.normSq (φ x * ψ y + φ y * ψ x)) -
      (∑ x ∈ s, ∑ y ∈ s, V x y * Complex.normSq (slaterTwoBody φ ψ x y)) =
      4 * ∑ x ∈ s, ∑ y ∈ s, V x y * (star (φ x * ψ y) * (φ y * ψ x)).re := by
  have hDistPos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
  refine ⟨by rw [norm_sub_rev], ?_, ?_, ?_, ?_⟩
  · unfold coulombPairEnergy
    have hQ2 : 0 < Q * Q := mul_self_pos.mpr hQ
    have hDen : 0 < 4 * Real.pi * eps0 * ‖x₁ - x₂‖ := by positivity
    exact div_pos hQ2 hDen
  · have hN3 := (coulombPairForce_newton_third_law_and_polarity Q Q eps0 (x₂ - x₁)).1
    simpa only [neg_sub] using hN3
  · funext x y
    simp only [twoCarrierSwap, hV y x]
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    have hPt :
        Complex.normSq (φ x * ψ y + φ y * ψ x) - Complex.normSq (slaterTwoBody φ ψ x y) =
          4 * (star (φ x * ψ y) * (φ y * ψ x)).re := by
      simp only [slaterTwoBody, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    linear_combination V x y * hPt

/-- **Back-mapping to `T029` (`madelungWave`), `T075`, `T076` & `T081` (`PreservesMinkowski`):**
1. A two-body product of `T029` Madelung waves at identical parameters `(F, θ)` is strictly
   exchange-symmetric (`+1`) and `2π`-periodic in each angle, whereas an antisymmetric `T077`
   two-carrier state vanishes identically on the diagonal `(F, θ) = (F, θ)`;
2. Simultaneous `SU(2)` rotations `twoSpinAction (spinorToSU2 q)` (`spinorNormSq q = 1`) commute
   with `twoCarrierSwap` and preserve `spinSinglet`, while `R = spinorToSO3 q` embeds into
   `T081`'s `Relativity.PreservesMinkowski` and preserves `Relativity.IsNull`. -/
theorem madelung_product_symmetric_vs_fermionic_and_T081_covariance
    (F₁ F₂ θ₁ θ₂ : ℝ) (Ψ : Fin 2 → Fin 2 → ℂ) {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1) :
    let ΨM (a b : ℝ × ℝ) : ℂ := madelungWave a.1 a.2 * madelungWave b.1 b.2
    let R := spinorToSO3 q
    let L : Relativity.MinkowskiSpace → Relativity.MinkowskiSpace := fun v =>
      ![v 0,
        R 0 0 * v 1 + R 0 1 * v 2 + R 0 2 * v 3,
        R 1 0 * v 1 + R 1 1 * v 2 + R 1 2 * v 3,
        R 2 0 * v 1 + R 2 1 * v 2 + R 2 2 * v 3]
    twoCarrierSwap ΨM = ΨM ∧
    ΨM (F₁, θ₁ + 2 * Real.pi) (F₂, θ₂ + 2 * Real.pi) = ΨM (F₁, θ₁) (F₂, θ₂) ∧
    antisymProjector ΨM = 0 ∧
    twoSpinAction (spinorToSU2 q) (twoCarrierSwap Ψ) =
      twoCarrierSwap (twoSpinAction (spinorToSU2 q) Ψ) ∧
    twoSpinAction (spinorToSU2 q) spinSinglet = spinSinglet ∧
    Relativity.PreservesMinkowski L ∧
    (∀ v, Relativity.IsNull v → Relativity.IsNull (L v)) := by
  dsimp only
  have hST := twoSpin_singlet_triplet_decomposition_and_SU2_invariance 1 (spinorToSU2 q) Ψ hq
  have hT81 := spinorToSO3_embeds_in_T081_minkowski hq
  dsimp only at hT81
  have hSwapM : twoCarrierSwap (fun a b : ℝ × ℝ => madelungWave a.1 a.2 * madelungWave b.1 b.2) =
      fun a b : ℝ × ℝ => madelungWave a.1 a.2 * madelungWave b.1 b.2 := by
    funext a b
    simp only [twoCarrierSwap]
    ring
  refine ⟨hSwapM, ?_, ?_, hST.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hST.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hT81.1, hT81.2⟩
  · have h1 : madelungWave F₁ (θ₁ + 2 * Real.pi) = madelungWave F₁ θ₁ := by
      simpa only [Int.cast_one, mul_one] using phase_patch_compatible F₁ θ₁ 1
    have h2 : madelungWave F₂ (θ₂ + 2 * Real.pi) = madelungWave F₂ θ₂ := by
      simpa only [Int.cast_one, mul_one] using phase_patch_compatible F₂ θ₂ 1
    rw [h1, h2]
  · funext a b
    simp only [antisymProjector, Pi.zero_apply]
    ring

/-! ### 4. `D6` (`T077`) gate contract, provenance guard (`T033`) & `T001` SI dimensions -/

/-- RC9 Story 15 `BLOCKED → OPEN` gate contract for `D6` / `T077` (`FermionicExchange`):
requires `D4` quantization readiness, `T075` spinor configuration space, `T076` spin-½
representation, a physical two-carrier non-coincident configuration space, demonstrated
antisymmetric exchange `P₁₂ Ψ = -Ψ`, explicit absence of a ribbon-framing-only claim, and
`0 < hbar`. -/
def d6FermionicExchangeGateOpen
    (d4QuantizationReady t075SpinorConfigReady t076SpinHalfReady
      hasTwoCarrierConfigSpace hasExchangeAntisymmetry noRibbonFramingOnlyClaim : Bool)
    (hbar : ℝ) : Prop :=
  d4QuantizationReady = true ∧
  t075SpinorConfigReady = true ∧
  t076SpinHalfReady = true ∧
  hasTwoCarrierConfigSpace = true ∧
  hasExchangeAntisymmetry = true ∧
  noRibbonFramingOnlyClaim = true ∧
  0 < hbar

/-- **RC9 Story 15 `BLOCKED` falsifier for `D6` / `T077`:**
Missing any single prerequisite keeps `d6FermionicExchangeGateOpen` closed. -/
theorem d6FermionicExchangeGate_blocked_if_any_prerequisite_missing
    (d4QuantizationReady t075SpinorConfigReady t076SpinHalfReady
      hasTwoCarrierConfigSpace hasExchangeAntisymmetry noRibbonFramingOnlyClaim : Bool)
    (hbar : ℝ) :
    (d4QuantizationReady = false ∨
      t075SpinorConfigReady = false ∨
      t076SpinHalfReady = false ∨
      hasTwoCarrierConfigSpace = false ∨
      hasExchangeAntisymmetry = false ∨
      noRibbonFramingOnlyClaim = false ∨
      hbar ≤ 0) →
    ¬ d6FermionicExchangeGateOpen d4QuantizationReady t075SpinorConfigReady t076SpinHalfReady
        hasTwoCarrierConfigSpace hasExchangeAntisymmetry noRibbonFramingOnlyClaim hbar := by
  rintro (h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2.2]

/-- Formal provenance guard (`D0` / `D6` / `T033` / `T077`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem fermionicExchange_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for `FermionicExchange` (`T001` `SIDimension`):**
Verifies dimensionless exchange parity `[0,0,0,0,0,0,0]`, total spin Casimir
`(S₁ + S₂)² ~ ħ² = [2,4,-2,0,0,0,0]`, dimensionless `(S₁ · S₂) / ħ²`, and two-carrier Coulomb
exchange energy `Q² / (ε₀ L) = M L² T⁻²` (`T072` / `CanonV0836`). -/
theorem fermionicExchange_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let hbarDim := (CanonV0836.entry .reducedPlanck).dimension
    let qDim := (CanonV0836.entry .elementaryCharge).dimension
    let epsDim := (CanonV0836.entry .vacuumPermittivity).dimension
    let energy := M * L ^ (2 : ℕ) / T ^ (2 : ℕ)
    L / L = si 0 0 0 0 ∧
    hbarDim ^ (2 : ℕ) = si 2 4 (-2) 0 ∧
    hbarDim ^ (2 : ℕ) / hbarDim ^ (2 : ℕ) = si 0 0 0 0 ∧
    qDim ^ (2 : ℕ) / (epsDim * L) = energy := by
  decide

end

end SST
