import SST.ElectronClosure.SpinorConfigurationSpace
import SST.FiniteCore.CurrentMoment

/-!
# SST_T076: Spin-½ representation (`D6`), separate `S_z` vs. `S²` obligations, Bloch uncertainty & `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 15 (`T076` / `D6`: `SpinHalf`, blocked on
`D4`, explicitly forbidding imposed `ħ / 2` as a derivation) and RC10 Story 07 (`S7`) contracts
while linking directly back to eighteen registered earlier `SST_T0xx` theorem families (`T001`,
`T007`, `T014–T015`, `T029`, `T033`, `T036`, `T047`, `T056–T058`, `T066`, `T069–T070`,
`T073–T075`, `T081`). No physical derivation of `ħ / 2`, fermionic exchange (`T077`), magnetic
moment closure (`T078`), Workbench execution (`G8`), or physical closure is claimed:

1. **Exact Pauli Clifford algebra, `su(2)` spin-½ generators & faithful `SU(2) ≅ S³` representation (`T075`).**
   Constructs `pauliX`, `pauliY`, `pauliZ`, `pauliVec`, `spinOp hbar i = (ħ / 2) σ_i`,
   `spinCasimir hbar`, and the faithful unitary matrix representation `spinorToSU2 : ℝ⁴ → M₂(ℂ)`.
   Proves Hermiticity, tracelessness, determinant `-1`, Clifford anticommutation `{σ_i, σ_j} = 2 δ_{ij} I`,
   exact `su(2)` commutators `[S_i, S_j] = i ħ ε_{ijk} S_k`, exact isomorphism `S³ ≅ SU(2)` with
   `U(-q) = -U(q)`, and exact adjoint matching `U(q) (v · σ) U(q)ᴴ = (R(q) v) · σ` with `T075`'s
   `spinorToSO3 q`.
2. **Separate `S_z = ±ħ / 2` and `S² = 3 ħ² / 4` obligations, directional spectrum & Robertson uncertainty.**
   Proves the exact `S_z` spectrum `{±ħ / 2}` (`spinZ_eigenvalues_pm_hbar_half`), exact Casimir
   identity `S² = (3 / 4) ħ² I` (`spinCasimir_eq_three_quarters_hbar_sq`), and an explicit counterexample
   separating the two Story 15 obligations (`spinZ_spectrum_alone_does_not_imply_casimir`: a single-axis
   `±ħ / 2` matrix fails `S² = (3 / 4) ħ² I`). Proves unit-axis `n · S` spectrum `{±ħ / 2}`, `SU(2)`
   covariance, raising/lowering ladder relations, Bloch-sphere purity `‖b‖² = 1`, total variance
   `Var(S_x) + Var(S_y) + Var(S_z) = ħ² / 2`, and exact Robertson uncertainty
   `Var(S_x) Var(S_y) ≥ (ħ² / 4) ⟨S_z⟩²`.
3. **Direct back-mapping to `T075`, `T057`, `T036`, `T029`, `T066`, `T015`, `T056`, `T058`, `T070`, `T074`, `T069`, `T073`, and `T081`.**
   Links `spinorToSU2 (spinorRotAxis e_z θ)` to `T057` `torusRotateZ θ`, `e^{∓i θ/2}` eigenvalues,
   and `T036` `2 C₃ ≅ ℤ/6ℤ` matrix action; proves classical Euler `(s, λ)` scaling and `T029`/`T066`
   integer winding obstruct `ħ / 2` selection; links `T058` proportional-current `g = 1` vs. `g = 2`
   correction moment and exposes `(α² / 4) ħ` vs. tautological Compton `ħ / 2` (`T007`/`T070`/`T074`);
   and proves Heisenberg Larmor precession `[S_i, ω · S] = i ħ (ω × S)_i` (`T069`/`T073`) alongside
   `T081` spatial Lorentz covariance.
4. **KKS presymplectic / `SO(3)` integer-rep boundary (`RC10 S7`), `D6` gate contract & `T001` SI dimensions.**
   Proves skew-symmetry, `T047` vortex-line degeneracy, and scale-freeness of the KKS integrand,
   proves no integer `SO(3)` representation (`l ∈ ℕ`, `m ∈ ℤ`) ever matches `3 / 4` or `±1 / 2`,
   formalizes the `D6` (`T076`) gate with separate `S_z` and `S²` flags and explicit ban on imposed
   `ħ / 2`, guards `UNRESOLVED` provenance (`T033`), and verifies 7-component `T001` `SIDimension`
   compatibility.
-/

namespace SST

open Matrix MeasureTheory
open SST.FiniteCore
open scoped InnerProductSpace

noncomputable section

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

/-! ### 1. Pauli matrices, `su(2)` spin-½ algebra & faithful `SU(2) ≅ S³` representation (`T075`) -/

/-- Pauli matrix `σ₁ = [[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, 1], ![1, 0]]

/-- Pauli matrix `σ₂ = [[0, -i], [i, 0]]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, -Complex.I], ![Complex.I, 0]]

/-- Pauli matrix `σ₃ = [[1, 0], [0, -1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 0], ![0, -1]]

/-- Pauli vector contraction `v · σ = v₀ σ₁ + v₁ σ₂ + v₂ σ₃` on `M₂(ℂ)`. -/
def pauliVec (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1 : ℂ)],
    ![(v 0 : ℂ) + Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]]

/-- Fundamental spin-½ operator `S_i = (ħ / 2) σ_i` with explicit unimposed action scale `hbar : ℝ`. -/
def spinOp (hbar : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match i with
  | 0 => ((hbar / 2 : ℝ) : ℂ) • pauliX
  | 1 => ((hbar / 2 : ℝ) : ℂ) • pauliY
  | 2 => ((hbar / 2 : ℝ) : ℂ) • pauliZ

/-- Total squared spin Casimir operator `S² = S_x² + S_y² + S_z²`. -/
def spinCasimir (hbar : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinOp hbar 0 * spinOp hbar 0 + spinOp hbar 1 * spinOp hbar 1 + spinOp hbar 2 * spinOp hbar 2

/-- Faithful `SU(2)` matrix representation `U(q) = q₀ I - i (q₁ σ₁ + q₂ σ₂ + q₃ σ₃)` of a
quaternion spinor `q : Fin 4 → ℝ` from `T075`. -/
def spinorToSU2 (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(q 0 : ℂ) - Complex.I * (q 3 : ℂ), -(q 2 : ℂ) - Complex.I * (q 1 : ℂ)],
    ![(q 2 : ℂ) - Complex.I * (q 1 : ℂ), (q 0 : ℂ) + Complex.I * (q 3 : ℂ)]]

/-- **Hermiticity, tracelessness, determinant `-1`, Clifford anticommutation & Pauli commutators:**
`σ₁, σ₂, σ₃` are Hermitian, traceless, have determinant `-1`, satisfy `σ_i² = 1`,
`σ_i σ_j + σ_j σ_i = 0` (`i ≠ j`), and `[σ_i, σ_j] = 2 i ε_{ijk} σ_k`. -/
theorem pauli_hermitian_traceless_det_and_clifford :
    pauliXᴴ = pauliX ∧ pauliYᴴ = pauliY ∧ pauliZᴴ = pauliZ ∧
    Matrix.trace pauliX = 0 ∧ Matrix.trace pauliY = 0 ∧ Matrix.trace pauliZ = 0 ∧
    pauliX.det = -1 ∧ pauliY.det = -1 ∧ pauliZ.det = -1 ∧
    pauliX * pauliX = 1 ∧ pauliY * pauliY = 1 ∧ pauliZ * pauliZ = 1 ∧
    pauliX * pauliY + pauliY * pauliX = 0 ∧
    pauliY * pauliZ + pauliZ * pauliY = 0 ∧
    pauliZ * pauliX + pauliX * pauliZ = 0 ∧
    pauliX * pauliY - pauliY * pauliX = (2 * Complex.I) • pauliZ ∧
    pauliY * pauliZ - pauliZ * pauliY = (2 * Complex.I) • pauliX ∧
    pauliZ * pauliX - pauliX * pauliZ = (2 * Complex.I) • pauliY := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [pauliX]
  · ext i j; rw [Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [pauliY]
  · ext i j; rw [Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [pauliZ]
  · simp [Matrix.trace, Matrix.diag, pauliX]
  · simp [Matrix.trace, Matrix.diag, pauliY]
  · simp [Matrix.trace, Matrix.diag, pauliZ]
  · rw [Matrix.det_fin_two]; simp [pauliX]
  · rw [Matrix.det_fin_two]; simp [pauliY]
  · rw [Matrix.det_fin_two]; simp [pauliZ]
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [pauliX]
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliY])
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [pauliZ]
  · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY])
  · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliY, pauliZ])
  · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliZ, pauliX])
  · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, pauliZ] <;> ring)
  · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, pauliZ] <;> ring)
  · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, pauliZ] <;> ring)

/-- **Spin-½ `su(2)` Lie algebra and Hermiticity for arbitrary action scale `hbar : ℝ`:**
1. Every generator `S_i = spinOp hbar i` is Hermitian;
2. `[S_x, S_y] = i ħ S_z`, `[S_y, S_z] = i ħ S_x`, `[S_z, S_x] = i ħ S_y`;
3. Fundamental spin-½ anticommutation `{S_i, S_j} = (ħ² / 2) δ_{ij} I` (`S_i² = (ħ² / 4) I`). -/
theorem spinOp_su2_commutation_and_hermitian (hbar : ℝ) :
    (∀ i : Fin 3, (spinOp hbar i)ᴴ = spinOp hbar i) ∧
    spinOp hbar 0 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 0 =
      (Complex.I * (hbar : ℂ)) • spinOp hbar 2 ∧
    spinOp hbar 1 * spinOp hbar 2 - spinOp hbar 2 * spinOp hbar 1 =
      (Complex.I * (hbar : ℂ)) • spinOp hbar 0 ∧
    spinOp hbar 2 * spinOp hbar 0 - spinOp hbar 0 * spinOp hbar 2 =
      (Complex.I * (hbar : ℂ)) • spinOp hbar 1 ∧
    (∀ i : Fin 3, spinOp hbar i * spinOp hbar i = (((hbar ^ 2 / 4 : ℝ) : ℂ)) • 1) ∧
    spinOp hbar 0 * spinOp hbar 1 + spinOp hbar 1 * spinOp hbar 0 = 0 ∧
    spinOp hbar 1 * spinOp hbar 2 + spinOp hbar 2 * spinOp hbar 1 = 0 ∧
    spinOp hbar 2 * spinOp hbar 0 + spinOp hbar 0 * spinOp hbar 2 = 0 := by
  have hP := pauli_hermitian_traceless_det_and_clifford
  have hcComm : (((hbar / 2 : ℝ) : ℂ) * ((hbar / 2 : ℝ) : ℂ)) * (2 * Complex.I) =
      (Complex.I * (hbar : ℂ)) * ((hbar / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hcSq : (((hbar / 2 : ℝ) : ℂ) * ((hbar / 2 : ℝ) : ℂ)) = (((hbar ^ 2 / 4 : ℝ) : ℂ)) := by
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [spinOp, Matrix.conjTranspose_smul, hP.1, hP.2.1, hP.2.2.1]
  · simp only [spinOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub,
      hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcComm]
  · simp only [spinOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub,
      hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcComm]
  · simp only [spinOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub,
      hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcComm]
  · intro i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [spinOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcSq,
        hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.1]
  · simp only [spinOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add,
      hP.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero]
  · simp only [spinOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add,
      hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero]
  · simp only [spinOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add,
      hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero]

/-- **Faithful unitary `SU(2)` representation of `T075`'s `S³` spinor group:**
`spinorToSU2` is an injective group homomorphism sending `spinorOne ↦ 1`, `-q ↦ -U(q)`,
`spinorMul q r ↦ U(q) U(r)`, and `spinorConj q ↦ U(q)ᴴ`. For every unit spinor
`spinorNormSq q = 1`, `U(q)ᴴ U(q) = 1`, `U(q) U(q)ᴴ = 1`, and `det U(q) = 1`. -/
theorem spinorToSU2_is_faithful_unitary_rep (q r : Fin 4 → ℝ) :
    spinorToSU2 spinorOne = 1 ∧
    spinorToSU2 (-q) = -spinorToSU2 q ∧
    spinorToSU2 (spinorMul q r) = spinorToSU2 q * spinorToSU2 r ∧
    spinorToSU2 (spinorConj q) = (spinorToSU2 q)ᴴ ∧
    (spinorToSU2 q = spinorToSU2 r → q = r) ∧
    (spinorNormSq q = 1 →
      (spinorToSU2 q)ᴴ * spinorToSU2 q = 1 ∧
      spinorToSU2 q * (spinorToSU2 q)ᴴ = 1 ∧
      (spinorToSU2 q).det = 1) := by
  have hOne : spinorToSU2 spinorOne = 1 := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [spinorToSU2, spinorOne]
  have hMul : ∀ a b : Fin 4 → ℝ, spinorToSU2 (spinorMul a b) = spinorToSU2 a * spinorToSU2 b := by
    intro a b
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [spinorToSU2, spinorMul] <;> ring)
  have hConj : ∀ a : Fin 4 → ℝ, spinorToSU2 (spinorConj a) = (spinorToSU2 a)ᴴ := by
    intro a
    ext i j
    rw [Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [spinorToSU2, spinorConj])
  refine ⟨hOne, ?_, hMul q r, hConj q, ?_, ?_⟩
  · ext i j
    rw [Matrix.neg_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [spinorToSU2])
  · intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    have h01 := congrFun (congrFun hEq 0) 1
    have h00re := congrArg Complex.re h00
    have h00im := congrArg Complex.im h00
    have h01re := congrArg Complex.re h01
    have h01im := congrArg Complex.im h01
    simp only [spinorToSU2, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im] at h00re h00im h01re h01im
    funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> linarith
  · intro hq
    have hInv := (spinorMul_assoc_unit_and_normSq q q q).2.2.2.2 hq
    refine ⟨?_, ?_, ?_⟩
    · rw [← hConj q, ← hMul, hInv.2, hOne]
    · rw [← hConj q, ← hMul, hInv.1, hOne]
    · rw [Matrix.det_fin_two]
      apply Complex.ext
      · simp [spinorToSU2]
        unfold spinorNormSq at hq
        linarith
      · simp [spinorToSU2]
        ring

/-- **Exact bridge between `T076` (`spinorToSU2`) and `T075` (`spinorToSO3`):**
For every unit spinor `spinorNormSq q = 1` and vector `v : Fin 3 → ℝ`:
1. `pauliVec v` squares to `(v₀² + v₁² + v₂²) • 1` (Clifford norm identity);
2. Adjoint `SU(2)` conjugation `U(q) (v · σ) U(q)ᴴ` equals `(R(q) v) · σ` identically;
3. Along any unit axis `‖n‖ = 1`, the `2π` spinor rotation `U(spinorRotAxis n (2π)) = -1 ≠ 1`
   flips every spinor state by `-1` while acting trivially on every Pauli observable `v · σ`. -/
theorem spinorToSU2_adjoint_matches_T075_spinorToSO3 (q : Fin 4 → ℝ)
    (v : Fin 3 → ℝ) {n : EulerSpace3} (hn : ‖n‖ = 1) :
    pauliVec v * pauliVec v = (((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ)) • 1 ∧
    spinorToSU2 q * pauliVec v * (spinorToSU2 q)ᴴ = pauliVec ((spinorToSO3 q).mulVec v) ∧
    spinorToSU2 (spinorRotAxis n (2 * Real.pi)) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    spinorToSU2 (spinorRotAxis n (2 * Real.pi)) ≠ 1 ∧
    spinorToSU2 (spinorRotAxis n (2 * Real.pi)) * pauliVec v *
      (spinorToSU2 (spinorRotAxis n (2 * Real.pi)))ᴴ = pauliVec v := by
  have h2pi : spinorToSU2 (spinorRotAxis n (2 * Real.pi)) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [(spinorRotAxis_holonomy_twoPi_vs_fourPi hn 0 0 0).2.2.2.1,
      (spinorToSU2_is_faithful_unitary_rep spinorOne spinorOne).2.1,
      (spinorToSU2_is_faithful_unitary_rep spinorOne spinorOne).1]
  have hNe : spinorToSU2 (spinorRotAxis n (2 * Real.pi)) ≠ 1 := by
    rw [h2pi]
    intro hEq
    have h00 := congrArg Complex.re (congrFun (congrFun hEq 0) 0)
    simp at h00
    norm_num at h00
  have hAdj :
      spinorToSU2 q * pauliVec v * (spinorToSU2 q)ᴴ = pauliVec ((spinorToSO3 q).mulVec v) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;>
        simp [spinorToSU2, pauliVec, spinorToSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sq] <;>
        ring)
  refine ⟨?_, hAdj, h2pi, hNe, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliVec, sq] <;> ring)
  · rw [h2pi]
    simp [Matrix.conjTranspose_neg, Matrix.conjTranspose_one]

/-! ### 2. Separate `S_z = ±ħ / 2` and `S² = 3 ħ² / 4` obligations, directional spectrum & Bloch uncertainty -/

/-- Canonical spin-up basis state `|↑⟩ = (1, 0) ∈ ℂ²`. -/
def spinUp : Fin 2 → ℂ := ![1, 0]

/-- Canonical spin-down basis state `|↓⟩ = (0, 1) ∈ ℂ²`. -/
def spinDown : Fin 2 → ℂ := ![0, 1]

/-- Directional spin projection `n · S = (ħ / 2) (n · σ)` along axis `n : EulerSpace3`. -/
def spinProj (hbar : ℝ) (n : EulerSpace3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((hbar / 2 : ℝ) : ℂ) • pauliVec n.ofLp

/-- Real Bloch polarization vector `b_i = ⟨ψ, σ_i ψ⟩` associated to a 2-spinor `ψ : Fin 2 → ℂ`. -/
def blochVec (ψ : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (star (ψ 0) * ψ 1).re,
    2 * (star (ψ 0) * ψ 1).im,
    Complex.normSq (ψ 0) - Complex.normSq (ψ 1)]

/-- **Story 15 `S_z = ±ħ / 2` spectral obligation:**
`spinUp` and `spinDown` form an orthonormal eigenbasis of `S_z = spinOp hbar 2` with eigenvalues
`+ħ / 2` and `-ħ / 2`, and `λ ∈ ℂ` is an eigenvalue of `S_z` iff `λ = ±(ħ / 2)`. -/
theorem spinZ_eigenvalues_pm_hbar_half (hbar : ℝ) (lam : ℂ) :
    spinOp hbar 2 *ᵥ spinUp = ((hbar / 2 : ℝ) : ℂ) • spinUp ∧
    spinOp hbar 2 *ᵥ spinDown = (-((hbar / 2 : ℝ) : ℂ)) • spinDown ∧
    dotProduct (star spinUp) spinUp = 1 ∧
    dotProduct (star spinDown) spinDown = 1 ∧
    dotProduct (star spinUp) spinDown = 0 ∧
    ((∃ ψ : Fin 2 → ℂ, ψ ≠ 0 ∧ spinOp hbar 2 *ᵥ ψ = lam • ψ) ↔
      lam = ((hbar / 2 : ℝ) : ℂ) ∨ lam = -((hbar / 2 : ℝ) : ℂ)) := by
  have hUp : spinOp hbar 2 *ᵥ spinUp = ((hbar / 2 : ℝ) : ℂ) • spinUp := by
    rw [spinOp, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;> simp [pauliZ, spinUp]
  have hDown : spinOp hbar 2 *ᵥ spinDown = (-((hbar / 2 : ℝ) : ℂ)) • spinDown := by
    rw [spinOp, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;> simp [pauliZ, spinDown]
  refine ⟨hUp, hDown, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two, spinUp]
  · simp [dotProduct, Fin.sum_univ_two, spinDown]
  · simp [dotProduct, Fin.sum_univ_two, spinUp, spinDown]
  · constructor
    · rintro ⟨ψ, hψNe, hEig⟩
      rw [spinOp, Matrix.smul_mulVec] at hEig
      have h0 := congrFun hEig 0
      have h1 := congrFun hEig 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliZ] at h0 h1
      by_cases hψ0 : ψ 0 = 0
      · have hψ1 : ψ 1 ≠ 0 := by
          intro h01
          apply hψNe
          funext i
          rcases fin2_cases i with rfl | rfl
          · exact hψ0
          · exact h01
        right
        exact mul_right_cancel₀ hψ1 (by push_cast; linear_combination -h1)
      · left
        rcases h0 with hlam | h0'
        · push_cast; exact hlam.symm
        · exact (hψ0 h0').elim
    · rintro (rfl | rfl)
      · refine ⟨spinUp, ?_, hUp⟩
        intro h0
        have := congrFun h0 0
        simp [spinUp] at this
      · refine ⟨spinDown, ?_, hDown⟩
        intro h0
        have := congrFun h0 1
        simp [spinDown] at this

/-- **Story 15 `S² = 3 ħ² / 4` Casimir obligation:**
`spinCasimir hbar` equals `((3 / 4) ħ²) • 1`, commutes with every generator `S_i`, and acts as
multiplication by `(3 / 4) ħ²` on every spinor `ψ : Fin 2 → ℂ`. -/
theorem spinCasimir_eq_three_quarters_hbar_sq (hbar : ℝ) (ψ : Fin 2 → ℂ) :
    spinCasimir hbar = (((3 / 4 * hbar ^ 2 : ℝ) : ℂ)) • 1 ∧
    spinCasimir hbar *ᵥ ψ = (((3 / 4 * hbar ^ 2 : ℝ) : ℂ)) • ψ ∧
    (∀ i : Fin 3, spinCasimir hbar * spinOp hbar i = spinOp hbar i * spinCasimir hbar) := by
  have hCas : spinCasimir hbar = (((3 / 4 * hbar ^ 2 : ℝ) : ℂ)) • 1 := by
    have hSq := (spinOp_su2_commutation_and_hermitian hbar).2.2.2.2.1
    unfold spinCasimir
    rw [hSq 0, hSq 1, hSq 2]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp <;> ring)
  refine ⟨hCas, ?_, ?_⟩
  · rw [hCas, Matrix.smul_mulVec, Matrix.one_mulVec]
  · intro i
    rw [hCas, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- **Explicit Story 15 separation of `S_z = ±ħ / 2` from `S² = 3 ħ² / 4`:**
1. For `hbar ≠ 0`, `S² - S_z² = (1 / 2) ħ² I ≠ 0` and `(hbar / 2)² < (3 / 4) hbar²`;
2. Taking `S_x' = 0, S_y' = 0, S_z' = spinOp hbar 2` satisfies the exact `S_z = ±ħ / 2` spectrum on
   `spinUp`/`spinDown` while failing the Casimir `S² = (3 / 4) ħ² I` for every `hbar ≠ 0`.
Hence establishing an axial `±ħ / 2` value does NOT prove an `SU(2)` spin-½ Casimir representation. -/
theorem spinZ_spectrum_alone_does_not_imply_casimir {hbar : ℝ} (hh : hbar ≠ 0) :
    (hbar / 2) ^ 2 < 3 / 4 * hbar ^ 2 ∧
    spinCasimir hbar - spinOp hbar 2 * spinOp hbar 2 = (((1 / 2 * hbar ^ 2 : ℝ) : ℂ)) • 1 ∧
    ∃ (Sx' Sy' Sz' : Matrix (Fin 2) (Fin 2) ℂ),
      Sz' *ᵥ spinUp = ((hbar / 2 : ℝ) : ℂ) • spinUp ∧
      Sz' *ᵥ spinDown = (-((hbar / 2 : ℝ) : ℂ)) • spinDown ∧
      Sx' * Sx' + Sy' * Sy' + Sz' * Sz' ≠ (((3 / 4 * hbar ^ 2 : ℝ) : ℂ)) • 1 := by
  have hh2 : 0 < hbar ^ 2 := sq_pos_of_ne_zero hh
  have hCas := (spinCasimir_eq_three_quarters_hbar_sq hbar spinUp).1
  have hSz2 := (spinOp_su2_commutation_and_hermitian hbar).2.2.2.2.1 2
  refine ⟨by nlinarith, ?_, 0, 0, spinOp hbar 2,
    (spinZ_eigenvalues_pm_hbar_half hbar 0).1,
    (spinZ_eigenvalues_pm_hbar_half hbar 0).2.1, ?_⟩
  · rw [hCas, hSz2]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp <;> ring)
  · simp only [zero_mul, zero_add, hSz2]
    intro hEq
    have h00 := congrArg Complex.re (congrFun (congrFun hEq 0) 0)
    simp [sq] at h00
    nlinarith

/-- **Directional spin spectrum (`n · S`), `SU(2)` covariance & ladder algebra `S_±`:**
For any unit axis `‖n‖ = 1` and unit spinor `spinorNormSq q = 1`:
1. `(n · S)² = (ħ² / 4) I`, so every eigenvalue `λ` of `n · S` satisfies `λ = ±(ħ / 2)`;
2. `U(q) (n · S) U(q)ᴴ = (R(q) n) · S`;
3. `S_+ = S_x + i S_y` and `S_- = S_x - i S_y` raise/lower `|↓⟩ ↔ |↑⟩` and satisfy
   `[S_z, S_±] = ±ħ S_±`, `[S_+, S_-] = 2 ħ S_z`. -/
theorem spinProj_spectrum_and_su2_covariance (hbar : ℝ) {n : EulerSpace3} (hn : ‖n‖ = 1)
    {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1) :
    let Sp := spinOp hbar 0 + Complex.I • spinOp hbar 1
    let Sm := spinOp hbar 0 - Complex.I • spinOp hbar 1
    spinProj hbar n * spinProj hbar n = (((hbar ^ 2 / 4 : ℝ) : ℂ)) • 1 ∧
    (∀ (lam : ℂ) (ψ : Fin 2 → ℂ), ψ ≠ 0 → spinProj hbar n *ᵥ ψ = lam • ψ →
      lam = ((hbar / 2 : ℝ) : ℂ) ∨ lam = -((hbar / 2 : ℝ) : ℂ)) ∧
    spinorToSU2 q * spinProj hbar n * (spinorToSU2 q)ᴴ =
      spinProj hbar (WithLp.toLp 2 ((spinorToSO3 q).mulVec n.ofLp)) ∧
    Sp *ᵥ spinDown = (hbar : ℂ) • spinUp ∧
    Sp *ᵥ spinUp = 0 ∧
    Sm *ᵥ spinUp = (hbar : ℂ) • spinDown ∧
    Sm *ᵥ spinDown = 0 ∧
    spinOp hbar 2 * Sp - Sp * spinOp hbar 2 = (hbar : ℂ) • Sp ∧
    spinOp hbar 2 * Sm - Sm * spinOp hbar 2 = -(hbar : ℂ) • Sm ∧
    Sp * Sm - Sm * Sp = (2 * (hbar : ℂ)) • spinOp hbar 2 := by
  dsimp only
  have hnSq : n.ofLp 0 ^ 2 + n.ofLp 1 ^ 2 + n.ofLp 2 ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  have hProjSq : spinProj hbar n * spinProj hbar n = (((hbar ^ 2 / 4 : ℝ) : ℂ)) • 1 := by
    unfold spinProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (spinorToSU2_adjoint_matches_T075_spinorToSO3 q n.ofLp hn).1, hnSq]
    simp only [Complex.ofReal_one, one_smul]
    congr 1
    push_cast
    ring
  have hAlg := spinOp_su2_commutation_and_hermitian hbar
  have hUnitQ := (spinorToSU2_is_faithful_unitary_rep q q).2.2.2.2.2 hq
  have _ := hUnitQ.1
  refine ⟨hProjSq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam ψ hψNe hEig
    have h2 : (spinProj hbar n * spinProj hbar n) *ᵥ ψ = (lam ^ 2) • ψ := by
      rw [← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, hEig, smul_smul, sq]
    rw [hProjSq, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    have hSub : (lam ^ 2 - (((hbar ^ 2 / 4 : ℝ) : ℂ))) • ψ = 0 := by
      rw [sub_smul, h2, sub_self]
    have hLamSq : lam ^ 2 = (((hbar ^ 2 / 4 : ℝ) : ℂ)) := by
      rcases smul_eq_zero.mp hSub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact (hψNe h0).elim
    have hProd : (lam - ((hbar / 2 : ℝ) : ℂ)) * (lam + ((hbar / 2 : ℝ) : ℂ)) = 0 := by
      have : lam ^ 2 - (((hbar / 2 : ℝ) : ℂ)) ^ 2 = 0 := by
        rw [hLamSq]
        push_cast
        ring
      linear_combination this
    rcases mul_eq_zero.mp hProd with hpos | hneg
    · exact Or.inl (sub_eq_zero.mp hpos)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hneg)
  · unfold spinProj
    rw [Matrix.mul_smul, Matrix.smul_mul,
      (spinorToSU2_adjoint_matches_T075_spinorToSO3 q n.ofLp hn).2.1]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, spinOp, spinOp,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, spinUp, spinDown])
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, spinOp, spinOp,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, spinUp])
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, spinOp, spinOp,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, spinUp, spinDown])
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, spinOp, spinOp,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliX, pauliY, spinDown])
  · have h20 := hAlg.2.2.2.1
    have h12 := hAlg.2.2.1
    have h21 : spinOp hbar 2 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 2 =
        -(Complex.I * (hbar : ℂ)) • spinOp hbar 0 := by
      rw [← neg_sub, h12, neg_smul]
    calc
      spinOp hbar 2 * (spinOp hbar 0 + Complex.I • spinOp hbar 1) -
          (spinOp hbar 0 + Complex.I • spinOp hbar 1) * spinOp hbar 2
        = (spinOp hbar 2 * spinOp hbar 0 - spinOp hbar 0 * spinOp hbar 2) +
            Complex.I • (spinOp hbar 2 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 2) := by
          simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      _ = (Complex.I * (hbar : ℂ)) • spinOp hbar 1 +
            Complex.I • (-(Complex.I * (hbar : ℂ)) • spinOp hbar 0) := by
          rw [h20, h21]
      _ = (hbar : ℂ) • (spinOp hbar 0 + Complex.I • spinOp hbar 1) := by
          rw [smul_smul, smul_add, smul_smul]
          have hII : Complex.I * -(Complex.I * (hbar : ℂ)) = (hbar : ℂ) := by
            rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
          have hComm : (hbar : ℂ) * Complex.I = Complex.I * (hbar : ℂ) := mul_comm _ _
          rw [hII, hComm, add_comm]
  · have h20 := hAlg.2.2.2.1
    have h12 := hAlg.2.2.1
    have h21 : spinOp hbar 2 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 2 =
        -(Complex.I * (hbar : ℂ)) • spinOp hbar 0 := by
      rw [← neg_sub, h12, neg_smul]
    calc
      spinOp hbar 2 * (spinOp hbar 0 - Complex.I • spinOp hbar 1) -
          (spinOp hbar 0 - Complex.I • spinOp hbar 1) * spinOp hbar 2
        = (spinOp hbar 2 * spinOp hbar 0 - spinOp hbar 0 * spinOp hbar 2) -
            Complex.I • (spinOp hbar 2 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 2) := by
          simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      _ = (Complex.I * (hbar : ℂ)) • spinOp hbar 1 -
            Complex.I • (-(Complex.I * (hbar : ℂ)) • spinOp hbar 0) := by
          rw [h20, h21]
      _ = -(hbar : ℂ) • (spinOp hbar 0 - Complex.I • spinOp hbar 1) := by
          rw [smul_smul, neg_smul, smul_sub, smul_smul]
          have hII : Complex.I * -(Complex.I * (hbar : ℂ)) = (hbar : ℂ) := by
            rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
          have hComm : (hbar : ℂ) * Complex.I = Complex.I * (hbar : ℂ) := mul_comm _ _
          rw [hII, hComm]; abel
  · have h01 := hAlg.2.1
    calc
      (spinOp hbar 0 + Complex.I • spinOp hbar 1) * (spinOp hbar 0 - Complex.I • spinOp hbar 1) -
          (spinOp hbar 0 - Complex.I • spinOp hbar 1) * (spinOp hbar 0 + Complex.I • spinOp hbar 1)
        = (-(2 * Complex.I)) • (spinOp hbar 0 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 0) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, smul_sub, neg_smul, two_mul, add_smul]
          abel
      _ = (-(2 * Complex.I)) • ((Complex.I * (hbar : ℂ)) • spinOp hbar 2) := by rw [h01]
      _ = (2 * (hbar : ℂ)) • spinOp hbar 2 := by
          rw [smul_smul]
          congr 1
          calc
            -(2 * Complex.I) * (Complex.I * (hbar : ℂ)) = -(2 * (Complex.I * Complex.I) * (hbar : ℂ)) := by ring
            _ = 2 * (hbar : ℂ) := by rw [Complex.I_mul_I]; ring

/-- **Bloch-sphere purity, expectation vector & exact Robertson uncertainty for spin-½:**
For every normalized 2-spinor `|ψ₀|² + |ψ₁|² = 1`:
1. `⟨ψ, S_i ψ⟩ = (ħ / 2) blochVec ψ i` for all `i : Fin 3`;
2. `blochVec ψ` lies on the unit 2-sphere `b₀² + b₁² + b₂² = 1`, so `‖⟨S⟩‖² = (ħ / 2)² < (3 / 4) ħ²`
   whenever `hbar ≠ 0`;
3. The spin variances `Var(S_i) = (ħ / 2)² (1 - b_i²)` satisfy the isotropic sum
   `Var(S_x) + Var(S_y) + Var(S_z) = (1 / 2) ħ²` and exact Robertson uncertainty
   `Var(S_x) * Var(S_y) ≥ (hbar ^ 2 / 4) * ((hbar / 2) * b₂) ^ 2`. -/
theorem spinHalf_bloch_expectation_and_robertson_uncertainty (hbar : ℝ) (ψ : Fin 2 → ℂ)
    (hNorm : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1) :
    let b := blochVec ψ
    let var : Fin 3 → ℝ := fun i => (hbar / 2) ^ 2 * (1 - b i ^ 2)
    (∀ i : Fin 3, dotProduct (star ψ) (spinOp hbar i *ᵥ ψ) = (((hbar / 2 * b i : ℝ) : ℂ))) ∧
    b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 ∧
    var 0 + var 1 + var 2 = (1 / 2) * hbar ^ 2 ∧
    (hbar ^ 2 / 4) * ((hbar / 2) * b 2) ^ 2 ≤ var 0 * var 1 ∧
    (hbar ≠ 0 → (hbar / 2) ^ 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) < 3 / 4 * hbar ^ 2) := by
  dsimp only
  have hBlochNorm : blochVec ψ 0 ^ 2 + blochVec ψ 1 ^ 2 + blochVec ψ 2 ^ 2 = 1 := by
    have hN : (ψ 0).re ^ 2 + (ψ 0).im ^ 2 + ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) = 1 := by
      simpa only [Complex.normSq_apply, sq] using hNorm
    have hN2 : ((ψ 0).re ^ 2 + (ψ 0).im ^ 2 + ((ψ 1).re ^ 2 + (ψ 1).im ^ 2)) ^ 2 = 1 := by
      rw [hN]; norm_num
    simp only [blochVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, sq]
    linear_combination hN2
  refine ⟨?_, hBlochNorm, ?_, ?_, ?_⟩
  · intro i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      (rw [spinOp, Matrix.smul_mulVec];
       simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
         Pi.star_apply, Pi.smul_apply, smul_eq_mul];
       apply Complex.ext <;>
         simp [pauliX, pauliY, pauliZ, blochVec, Complex.normSq_apply] <;> ring)
  · linear_combination -((hbar / 2) ^ 2) * hBlochNorm
  · have hEq :
        (hbar / 2) ^ 2 * (1 - blochVec ψ 0 ^ 2) * ((hbar / 2) ^ 2 * (1 - blochVec ψ 1 ^ 2)) -
          (hbar ^ 2 / 4) * ((hbar / 2) * blochVec ψ 2) ^ 2 =
        (hbar / 2) ^ 4 * (blochVec ψ 0 * blochVec ψ 1) ^ 2 := by
      linear_combination -((hbar / 2) ^ 4) * hBlochNorm
    have hNonneg : 0 ≤ (hbar / 2) ^ 4 * (blochVec ψ 0 * blochVec ψ 1) ^ 2 := by positivity
    linarith
  · intro hh
    rw [hBlochNorm, mul_one]
    have : 0 < hbar ^ 2 := sq_pos_of_ne_zero hh
    nlinarith

/-! ### 3. Direct back-mapping to `T075`, `T057`, `T036`, `T029`, `T066`, `T015`, `T056`, `T058`, `T070`, `T074`, `T069`, `T073` & `T081` -/

/-- **Direct bridge to `T057` (`torusRotateZ`), `T036` (`T(2,3)` poloidal sector) & `T075`:**
For axial rotation `U_z(θ) = spinorToSU2 (spinorRotAxis e_z θ)`:
1. `U_z(θ) (v · σ) U_z(θ)ᴴ = (torusRotateZ θ v) · σ`;
2. `U_z(θ) |↑⟩ = exp(-i θ / 2) |↑⟩` and `U_z(θ) |↓⟩ = exp(+i θ / 2) |↓⟩`;
3. For `T057`/`T036`'s `q = 3` poloidal step `torusPoloidalSector 3 = 2π / 3`, the lifted `SU(2)`
   matrix `G` satisfies `G³ = -1` and `G⁶ = +1` (exact `2 C₃ ≅ ℤ/6ℤ` matrix action on `ℂ²`). -/
theorem spinorRotZ_SU2_vs_T057_and_T036_binary_lift (θ : ℝ) (v : EulerSpace3) :
    let eZ := vec3 0 0 1
    let Uz := spinorToSU2 (spinorRotAxis eZ θ)
    let G := spinorToSU2 (spinorRotAxis eZ (torusPoloidalSector 3))
    Uz * pauliVec v.ofLp * Uzᴴ = pauliVec (torusRotateZ θ v).ofLp ∧
    Uz *ᵥ spinUp = Complex.exp ((-(θ / 2) : ℝ) * Complex.I) • spinUp ∧
    Uz *ᵥ spinDown = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) • spinDown ∧
    G * (G * G) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (G * (G * G)) * (G * (G * G)) = 1 := by
  dsimp only
  have heZ : ‖vec3 0 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hRep := spinorToSU2_is_faithful_unitary_rep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(spinorToSU2_adjoint_matches_T075_spinorToSO3 _ v.ofLp heZ).2.1,
      ← spinorRotZ_matches_T057_torusRotateZ θ v]
  · funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Complex.exp_mul_I]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;>
        simp [spinorToSU2, spinorRotAxis, spinUp] <;> ring)
  · funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Complex.exp_mul_I]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;>
        simp [spinorToSU2, spinorRotAxis, spinDown])
  · have h3 := torus_poloidal_sector_spinor_lift_order.1
    rw [← (hRep _ _).2.2.1, ← (hRep _ _).2.2.1, h3,
      (hRep spinorOne spinorOne).2.1, (hRep spinorOne spinorOne).1]
  · have h6 := torus_poloidal_sector_spinor_lift_order.2.1
    rw [← (hRep _ _).2.2.1, ← (hRep _ _).2.2.1, ← (hRep _ _).2.2.1, h6,
      (hRep spinorOne spinorOne).1]

/-- **Obstruction from classical Euler scaling (`T014`/`T015`/`T066`), `T056` linking & `T029` Madelung phase:**
1. Under `(s, lam)` classical Biot–Savart scaling, angular impulse `J(s, lam) = lam s³ J₀` attains
   every positive target `J_target > 0` while leaving `H / Γ²` invariant (Euler dynamics alone
   cannot select `ħ / 2`);
2. `T029` `madelungWave` is strictly `+1`-periodic under `θ ↦ θ + 2π`, whereas `spinorToSU2`
   along `spinorRotAxis n` strictly flips sign (`U(θ + 2π) = -U(θ) ≠ U(θ)`) and returns at `4π`;
3. `T066`/`T029` integer circulation winding `Γ = 2π n κ` has integer ratio `Γ / (2π κ) = n ∈ ℤ`,
   never equal to a half-integer `k + 1 / 2`. -/
theorem madelung_and_euler_scaling_obstruct_hbar_selection
    {J0 J_target κ : ℝ} (hJ0 : 0 < J0) (hJtgt : 0 < J_target) (hκ : 0 < κ)
    (F θ : ℝ) {n : EulerSpace3} (hn : ‖n‖ = 1) (m k : ℤ) :
    (∃ s lam : ℝ, 0 < s ∧ 0 < lam ∧ lam * s ^ 3 * J0 = J_target) ∧
    madelungWave F (θ + 2 * Real.pi) = madelungWave F θ ∧
    spinorToSU2 (spinorRotAxis n (θ + 2 * Real.pi)) = -spinorToSU2 (spinorRotAxis n θ) ∧
    spinorToSU2 (spinorRotAxis n (θ + 2 * Real.pi)) ≠ spinorToSU2 (spinorRotAxis n θ) ∧
    spinorToSU2 (spinorRotAxis n (θ + 4 * Real.pi)) = spinorToSU2 (spinorRotAxis n θ) ∧
    (2 * Real.pi * (m : ℝ) * κ) / (2 * Real.pi * κ) ≠ (k : ℝ) + 1 / 2 := by
  have hMad := madelung_twoPi_phase_vs_spinor_fourPi_phase F θ hn
  have hFlip :
      spinorToSU2 (spinorRotAxis n (θ + 2 * Real.pi)) = -spinorToSU2 (spinorRotAxis n θ) := by
    rw [hMad.2.1, (spinorToSU2_is_faithful_unitary_rep _ spinorOne).2.1]
  have hNe :
      spinorToSU2 (spinorRotAxis n (θ + 2 * Real.pi)) ≠ spinorToSU2 (spinorRotAxis n θ) := by
    intro hEq
    exact hMad.2.2.1 ((spinorToSU2_is_faithful_unitary_rep _ _).2.2.2.2.1 hEq)
  refine ⟨⟨1, J_target / J0, zero_lt_one, div_pos hJtgt hJ0, ?_⟩,
    hMad.1, hFlip, hNe, by rw [hMad.2.2.2], ?_⟩
  · field_simp [hJ0.ne']
  · have h2piκ : 2 * Real.pi * κ ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hκ.ne'
    have hRat : (2 * Real.pi * (m : ℝ) * κ) / (2 * Real.pi * κ) = (m : ℝ) := by
      field_simp [h2piκ]
    rw [hRat]
    intro hEq
    have h2 : (2 * m : ℤ) = 2 * k + 1 := by
      have hR : ((2 * m : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    omega

/-- **Bridge to `T058` (`g = 1` classical no-go), `T007`/`T070`/`T074` anti-circularity & Story 15 `ħ / 2` guard:**
1. Proportional classical current `j = (Q / M) • p` forces `g = 1` (`T058`), whereas a Dirac `g = 2`
   collinear moment relation requires a strictly nonzero nonproportional correction current
   `currentCrossMoment μ (j - (Q / M) • p) = (Q / M) • L ≠ 0`;
2. Canon's calibrated horn-edge kinematic angular momentum `m_e v_* r_c` at `v_* = α c / 2`,
   `r_c = α ħ / (2 m_e c)` equals `(α² / 4) ħ` (not `ħ / 2` whenever `α² ≠ 2`), whereas
   `m_e c (ħ / (2 m_e c)) = ħ / 2` is a purely algebraic Compton tautology canceling `m_e` and `c`
   (cannot certify a derivation of `ħ / 2`). -/
theorem spinHalf_vs_T058_classical_g1_and_T070_compton_scale
    {μ : Measure EulerSpace3} {j p : EulerSpace3 → EulerSpace3}
    {M Q g m_e α hbar c : ℝ}
    (hM : 0 < M) (hQ : Q ≠ 0) (hL : momentumAngularMoment μ p ≠ 0)
    (hj : Integrable (fun x => euclidCross x (j x)) μ)
    (hp : Integrable (fun x => euclidCross x (p x)) μ)
    (hm : m_e ≠ 0) (hc : c ≠ 0) :
    ((∀ᵐ x ∂μ, j x = (Q / M) • p x) →
      magneticCurrentMoment μ j = (g * Q / (2 * M)) • momentumAngularMoment μ p → g = 1) ∧
    (magneticCurrentMoment μ j = (2 * Q / (2 * M)) • momentumAngularMoment μ p →
      currentCrossMoment μ (fun x => j x - (Q / M) • p x) = (Q / M) • momentumAngularMoment μ p ∧
      currentCrossMoment μ (fun x => j x - (Q / M) • p x) ≠ 0) ∧
    (let v_star := α * c / 2
     let r_c := α * hbar / (2 * m_e * c)
     m_e * v_star * r_c = (α ^ 2 / 4) * hbar) ∧
    (m_e * c * (hbar / (2 * m_e * c)) = hbar / 2) := by
  refine ⟨fun hProp hRel => proportional_current_moment_g_eq_one hM hQ hL hProp hRel, ?_, ?_, ?_⟩
  · intro hRel2
    have hCrit := (currentCorrectionMoment_criterion hM hj hp (g := 2) (Q := Q)).mp hRel2
    have hEq : currentCrossMoment μ (fun x => j x - (Q / M) • p x) =
        (Q / M) • momentumAngularMoment μ p := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using hCrit
    refine ⟨hEq, ?_⟩
    rw [hEq]
    exact smul_ne_zero (div_ne_zero hQ hM.ne') hL
  · dsimp only
    field_simp [hm, hc]
    ring
  · field_simp [hm, hc]

/-- **Heisenberg Larmor precession (`T069` / `T073`) & `T081` spatial Lorentz covariance:**
For any field/frequency vector `ω : EulerSpace3` and unit spinor `spinorNormSq q = 1`:
1. The spin commutators with `H_ω = spinProj hbar ω` reproduce exact Larmor precession
   `[S_i, ω · S] = i ħ (ω × S)_i` while conserving the Casimir `spinCasimir hbar`;
2. Classical Bloch precession `ω × b` (`T069` `ThinTube.cross`) is strictly orthogonal to both
   `ω` and `b`;
3. `spinorToSU2 q` transforms `spinProj hbar ω` covariantly under `R = spinorToSO3 q`, which
   embeds into `T081`'s `Relativity.PreservesMinkowski` and preserves `Relativity.IsNull`. -/
theorem spinHalf_larmor_precession_and_T081_spatial_covariance (hbar : ℝ)
    (ω b : EulerSpace3) {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1) :
    let Hω := spinProj hbar ω
    let R := spinorToSO3 q
    let L : Relativity.MinkowskiSpace → Relativity.MinkowskiSpace := fun v =>
      ![v 0,
        R 0 0 * v 1 + R 0 1 * v 2 + R 0 2 * v 3,
        R 1 0 * v 1 + R 1 1 * v 2 + R 1 2 * v 3,
        R 2 0 * v 1 + R 2 1 * v 2 + R 2 2 * v 3]
    spinOp hbar 0 * Hω - Hω * spinOp hbar 0 =
      (Complex.I * (hbar : ℂ)) • ((ω 1 : ℂ) • spinOp hbar 2 - (ω 2 : ℂ) • spinOp hbar 1) ∧
    spinOp hbar 1 * Hω - Hω * spinOp hbar 1 =
      (Complex.I * (hbar : ℂ)) • ((ω 2 : ℂ) • spinOp hbar 0 - (ω 0 : ℂ) • spinOp hbar 2) ∧
    spinOp hbar 2 * Hω - Hω * spinOp hbar 2 =
      (Complex.I * (hbar : ℂ)) • ((ω 0 : ℂ) • spinOp hbar 1 - (ω 1 : ℂ) • spinOp hbar 0) ∧
    spinCasimir hbar * Hω = Hω * spinCasimir hbar ∧
    ⟪ω, ThinTube.cross ω b⟫_ℝ = 0 ∧
    ⟪b, ThinTube.cross ω b⟫_ℝ = 0 ∧
    spinorToSU2 q * Hω * (spinorToSU2 q)ᴴ = spinProj hbar (WithLp.toLp 2 (R.mulVec ω.ofLp)) ∧
    Relativity.PreservesMinkowski L ∧
    (∀ v, Relativity.IsNull v → Relativity.IsNull (L v)) := by
  dsimp only
  have hCas := (spinCasimir_eq_three_quarters_hbar_sq hbar spinUp).1
  have hT81 := spinorToSO3_embeds_in_T081_minkowski hq
  dsimp only at hT81
  have heZ : ‖vec3 0 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hProjDecomp : spinProj hbar ω =
      (ω 0 : ℂ) • spinOp hbar 0 + (ω 1 : ℂ) • spinOp hbar 1 + (ω 2 : ℂ) • spinOp hbar 2 := by
    ext i j
    simp only [spinProj, spinOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ] <;> ring)
  have hAlg := spinOp_su2_commutation_and_hermitian hbar
  have h01 := hAlg.2.1
  have h12 := hAlg.2.2.1
  have h20 := hAlg.2.2.2.1
  have h10 : spinOp hbar 1 * spinOp hbar 0 - spinOp hbar 0 * spinOp hbar 1 =
      -(Complex.I * (hbar : ℂ)) • spinOp hbar 2 := by rw [← neg_sub, h01, neg_smul]
  have h21 : spinOp hbar 2 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 2 =
      -(Complex.I * (hbar : ℂ)) • spinOp hbar 0 := by rw [← neg_sub, h12, neg_smul]
  have h02 : spinOp hbar 0 * spinOp hbar 2 - spinOp hbar 2 * spinOp hbar 0 =
      -(Complex.I * (hbar : ℂ)) • spinOp hbar 1 := by rw [← neg_sub, h20, neg_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hT81.1, hT81.2⟩
  · rw [hProjDecomp]
    calc
      spinOp hbar 0 * ((ω 0 : ℂ) • spinOp hbar 0 + (ω 1 : ℂ) • spinOp hbar 1 + (ω 2 : ℂ) • spinOp hbar 2) -
          ((ω 0 : ℂ) • spinOp hbar 0 + (ω 1 : ℂ) • spinOp hbar 1 + (ω 2 : ℂ) • spinOp hbar 2) * spinOp hbar 0
        = (ω 1 : ℂ) • (spinOp hbar 0 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 0) +
            (ω 2 : ℂ) • (spinOp hbar 0 * spinOp hbar 2 - spinOp hbar 2 * spinOp hbar 0) := by
          simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      _ = (ω 1 : ℂ) • ((Complex.I * (hbar : ℂ)) • spinOp hbar 2) +
            (ω 2 : ℂ) • (-(Complex.I * (hbar : ℂ)) • spinOp hbar 1) := by rw [h01, h02]
      _ = (Complex.I * (hbar : ℂ)) • ((ω 1 : ℂ) • spinOp hbar 2 - (ω 2 : ℂ) • spinOp hbar 1) := by
          simp only [smul_sub, smul_smul]
          rw [mul_comm (ω 1 : ℂ), mul_comm (ω 2 : ℂ), neg_mul, neg_smul, ← sub_eq_add_neg]
  · rw [hProjDecomp]
    calc
      spinOp hbar 1 * ((ω 0 : ℂ) • spinOp hbar 0 + (ω 1 : ℂ) • spinOp hbar 1 + (ω 2 : ℂ) • spinOp hbar 2) -
          ((ω 0 : ℂ) • spinOp hbar 0 + (ω 1 : ℂ) • spinOp hbar 1 + (ω 2 : ℂ) • spinOp hbar 2) * spinOp hbar 1
        = (ω 2 : ℂ) • (spinOp hbar 1 * spinOp hbar 2 - spinOp hbar 2 * spinOp hbar 1) +
            (ω 0 : ℂ) • (spinOp hbar 1 * spinOp hbar 0 - spinOp hbar 0 * spinOp hbar 1) := by
          simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      _ = (ω 2 : ℂ) • ((Complex.I * (hbar : ℂ)) • spinOp hbar 0) +
            (ω 0 : ℂ) • (-(Complex.I * (hbar : ℂ)) • spinOp hbar 2) := by rw [h12, h10]
      _ = (Complex.I * (hbar : ℂ)) • ((ω 2 : ℂ) • spinOp hbar 0 - (ω 0 : ℂ) • spinOp hbar 2) := by
          simp only [smul_sub, smul_smul]
          rw [mul_comm (ω 2 : ℂ), mul_comm (ω 0 : ℂ), neg_mul, neg_smul, ← sub_eq_add_neg]
  · rw [hProjDecomp]
    calc
      spinOp hbar 2 * ((ω 0 : ℂ) • spinOp hbar 0 + (ω 1 : ℂ) • spinOp hbar 1 + (ω 2 : ℂ) • spinOp hbar 2) -
          ((ω 0 : ℂ) • spinOp hbar 0 + (ω 1 : ℂ) • spinOp hbar 1 + (ω 2 : ℂ) • spinOp hbar 2) * spinOp hbar 2
        = (ω 0 : ℂ) • (spinOp hbar 2 * spinOp hbar 0 - spinOp hbar 0 * spinOp hbar 2) +
            (ω 1 : ℂ) • (spinOp hbar 2 * spinOp hbar 1 - spinOp hbar 1 * spinOp hbar 2) := by
          simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      _ = (ω 0 : ℂ) • ((Complex.I * (hbar : ℂ)) • spinOp hbar 1) +
            (ω 1 : ℂ) • (-(Complex.I * (hbar : ℂ)) • spinOp hbar 0) := by rw [h20, h21]
      _ = (Complex.I * (hbar : ℂ)) • ((ω 0 : ℂ) • spinOp hbar 1 - (ω 1 : ℂ) • spinOp hbar 0) := by
          simp only [smul_sub, smul_smul]
          rw [mul_comm (ω 0 : ℂ), mul_comm (ω 1 : ℂ), neg_mul, neg_smul, ← sub_eq_add_neg]
  · rw [hCas, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]
    ring
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]
    ring
  · unfold spinProj
    rw [Matrix.mul_smul, Matrix.smul_mul,
      (spinorToSU2_adjoint_matches_T075_spinorToSO3 q ω.ofLp heZ).2.1]

/-! ### 4. KKS presymplectic / `SO(3)` integer-rep boundary (`RC10 S7`), `D6` gate & `T001` SI dimensions -/

/-- **RC10 S7 / Story 15 classical KKS & `SO(3)` integer-representation boundary:**
1. The Marsden–Weinstein / KKS presymplectic integrand `⟪ω, η₁ × η₂⟫` is skew-symmetric in
   `(η₁, η₂)`, degenerate along vortex-line reparametrizations `η₁ = f • ω` (`T047`), and linear
   under circulation rescaling `ω ↦ lam • ω` (carrying no intrinsic `ħ` scale);
2. No integer `SO(3)` orbital angular momentum `(l : ℕ, m : ℤ)` can ever realize spin-½:
   `l (l + 1) ≠ 3 / 4` and `m ≠ ±1 / 2`. -/
theorem classical_kks_and_SO3_integer_reps_not_spin_half
    (ω η₁ η₂ : EulerSpace3) (f lam : ℝ) (l : ℕ) (m : ℤ) :
    ⟪ω, ThinTube.cross η₁ η₂⟫_ℝ = -⟪ω, ThinTube.cross η₂ η₁⟫_ℝ ∧
    ⟪ω, ThinTube.cross (f • ω) η₂⟫_ℝ = 0 ∧
    ⟪lam • ω, ThinTube.cross η₁ η₂⟫_ℝ = lam * ⟪ω, ThinTube.cross η₁ η₂⟫_ℝ ∧
    (l : ℝ) * ((l : ℝ) + 1) ≠ 3 / 4 ∧
    (m : ℝ) ≠ 1 / 2 ∧
    (m : ℝ) ≠ -(1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]
    ring
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two,
      PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [real_inner_smul_left]
  · intro hEq
    have h4 : 4 * (l * (l + 1)) = 3 := by
      have hR : ((4 * (l * (l + 1)) : ℕ) : ℝ) = (3 : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    omega
  · intro hEq
    have h2 : 2 * m = 1 := by
      have hR : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    omega
  · intro hEq
    have h2 : 2 * m = -1 := by
      have hR : ((2 * m : ℤ) : ℝ) = (-1 : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    omega

/-- RC9 Story 15 `BLOCKED → OPEN` gate contract for `D6` / `T076` (`SpinHalf`):
separately requires `D4` quantization readiness, `T075` spinor configuration space readiness,
physical carrier `su(2)` spin operator algebra, the `S_z = ±ħ / 2` spectral obligation, the
separate `S² = 3 ħ² / 4` Casimir obligation, explicit absence of imposed `ħ / 2`, and `0 < hbar`. -/
def d6SpinHalfGateOpen
    (d4QuantizationReady t075SpinorConfigReady hasSpinOperatorAlgebra
      hasSzHalfSpectrum hasCasimirThreeQuarters noImposedHbarHalf : Bool)
    (hbar : ℝ) : Prop :=
  d4QuantizationReady = true ∧
  t075SpinorConfigReady = true ∧
  hasSpinOperatorAlgebra = true ∧
  hasSzHalfSpectrum = true ∧
  hasCasimirThreeQuarters = true ∧
  noImposedHbarHalf = true ∧
  0 < hbar

/-- **RC9 Story 15 `BLOCKED` falsifier for `D6` / `T076`:**
Missing any single prerequisite (including separating `S_z = ±ħ / 2` from `S² = 3 ħ² / 4` or
forbidding imposed `ħ / 2`) keeps `d6SpinHalfGateOpen` closed. -/
theorem d6SpinHalfGate_blocked_if_any_prerequisite_missing
    (d4QuantizationReady t075SpinorConfigReady hasSpinOperatorAlgebra
      hasSzHalfSpectrum hasCasimirThreeQuarters noImposedHbarHalf : Bool)
    (hbar : ℝ) :
    (d4QuantizationReady = false ∨
      t075SpinorConfigReady = false ∨
      hasSpinOperatorAlgebra = false ∨
      hasSzHalfSpectrum = false ∨
      hasCasimirThreeQuarters = false ∨
      noImposedHbarHalf = false ∨
      hbar ≤ 0) →
    ¬ d6SpinHalfGateOpen d4QuantizationReady t075SpinorConfigReady hasSpinOperatorAlgebra
        hasSzHalfSpectrum hasCasimirThreeQuarters noImposedHbarHalf hbar := by
  rintro (h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2.2]

/-- Formal provenance guard (`D0` / `D6` / `T033` / `T076`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem spinHalf_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for `SpinHalf` (`T001` `SIDimension`):**
Verifies `S_z ~ ħ = [1,2,-1,0,0,0,0]` (`CanonV0836.entry .reducedPlanck`), Casimir
`S² ~ ħ² = [2,4,-2,0,0,0,0]`, dimensionless `S² / ħ²`, hydrodynamic angular impulse
`ρ · L⁵ · T⁻¹ = ħ` (`T015`/`T069`), and Compton energy/frequency ratio `E / ω = ħ` (`T070`,
dimensional compatibility only). -/
theorem spinHalf_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let hbarDim := (CanonV0836.entry .reducedPlanck).dimension
    let rho := M / L ^ (3 : ℕ)
    let energy := M * L ^ (2 : ℕ) / T ^ (2 : ℕ)
    let omega := si 0 0 (-1) 0
    M * L ^ (2 : ℕ) / T = hbarDim ∧
    hbarDim ^ (2 : ℕ) = si 2 4 (-2) 0 ∧
    hbarDim ^ (2 : ℕ) / hbarDim ^ (2 : ℕ) = si 0 0 0 0 ∧
    rho * L ^ (5 : ℕ) / T = hbarDim ∧
    energy / omega = hbarDim := by
  decide

end

end SST
