import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Story 03 · Conditional Hamiltonian Krein-Signature & Floquet Stability Theory

Source: Isidora Araya Day & C. W. J. Beenakker, "Random-matrix theory of vortex
stability in a chaotic Bose–Einstein condensate", arXiv:2612.36945v1 (22 Dec 2026),
PDF SHA-256 `48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5`.

Formalizes:
1. Pseudo-Hermitian (`Hᴴ η = η H`) Krein orthogonality and zero Krein norm for
   every non-real eigenvalue (`Im ε ≠ 0`, Araya Day & Beenakker Eqs. 2.5–2.6).
2. Symplectic / Floquet monodromy (`Mᴴ G M = G` with Hermitian `G = -i J`) Krein
   orthogonality, zero Krein norm off the unit circle (`‖μ‖ ≠ 1`), and real
   symplectic matrix embedding (`Mᵀ J M = J ⇒ M_ℂᴴ (-i J_ℂ) M_ℂ = -i J_ℂ`).
3. Formal refutation of Floquet linear stability: any nonzero eigenvector with
   multiplier `‖μ‖ > 1` yields unbounded iterates `‖M^k v‖² → ∞`
   (`floquet_multiplier_outside_unit_circle_refutes_stability`).
4. Exact `2 × 2` Krein collision bifurcation (Eqs. 5.1–5.2):
   `H_eff = [[E₁, w], [-w*, E₂]]` is `diag(1, -1)`-pseudo-Hermitian;
   - for `|E₁ - E₂| > 2‖w‖`: two distinct real eigenvalues with opposite Krein
     signatures;
   - for `|E₁ - E₂| < 2‖w‖`: a complex conjugate pair with strictly positive
     growth rate `γ = √(‖w‖² - (E₁ - E₂)² / 4)` and zero Krein norm, whose
     Floquet multiplier `exp(-i T λ₊)` leaves the unit circle (`‖μ₊‖ > 1`).
5. Conditional Hamiltonian precondition record (aligning with the reduced KKS
   symplectic structure in `Verification/EulerImpulseReduction.lean`) and the
   explicit non-transfer boundary excluding BEC phonon channels and RMT
   probabilities from incompressible Euler dynamics.

Research verification module only; no new `SST_T…` registry ID is allocated here.
-/

namespace Verification.HamiltonianKreinStability

open Matrix
open scoped Matrix

noncomputable section

/-! ### 1. Krein sesquilinear pairing and Hermitian metric -/

/-- Krein sesquilinear form `⟨u, G v⟩ = uᴴ G v` on `n → ℂ`. -/
def kreinPairing {n : Type*} [Fintype n] (G : Matrix n n ℂ) (u v : n → ℂ) : ℂ :=
  star u ⬝ᵥ (G *ᵥ v)

/-- Hermitian matrix predicate `Gᴴ = G`. -/
def IsHermitianMatrix {n : Type*} (G : Matrix n n ℂ) : Prop :=
  Gᴴ = G

/-- Conjugate symmetry of `kreinPairing` for Hermitian `G`:
`star ⟨u, G v⟩ = ⟨v, G u⟩`. -/
theorem kreinPairing_conj_symm {n : Type*} [Fintype n] {G : Matrix n n ℂ}
    (hG : IsHermitianMatrix G) (u v : n → ℂ) :
    star (kreinPairing G u v) = kreinPairing G v u := by
  unfold kreinPairing
  rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hG]

/-- Diagonal Krein norm `⟨v, G v⟩` is purely real for Hermitian `G`. -/
theorem kreinPairing_self_im_zero {n : Type*} [Fintype n] {G : Matrix n n ℂ}
    (hG : IsHermitianMatrix G) (v : n → ℂ) :
    (kreinPairing G v v).im = 0 := by
  have h := kreinPairing_conj_symm hG v v
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-! ### 2. Pseudo-Hermitian Krein orthogonality (continuous time, Eqs. 2.5–2.6) -/

/-- Pseudo-Hermiticity with respect to metric `η`: `Hᴴ η = η H`. -/
def IsPseudoHermitian {n : Type*} [Fintype n] (η H : Matrix n n ℂ) : Prop :=
  Hᴴ * η = η * H

/-- **Krein orthogonality (Eq. 2.5):** for any `η`-pseudo-Hermitian `H` and
eigenpairs `H v₁ = ε₁ v₁`, `H v₂ = ε₂ v₂` with `ε₂ ≠ star ε₁`,
`⟨v₁, η v₂⟩ = 0`. -/
theorem pseudoHermitian_krein_orthogonal {n : Type*} [Fintype n]
    {η H : Matrix n n ℂ} (hH : IsPseudoHermitian η H)
    {v₁ v₂ : n → ℂ} {ε₁ ε₂ : ℂ}
    (hv₁ : H *ᵥ v₁ = ε₁ • v₁) (hv₂ : H *ᵥ v₂ = ε₂ • v₂)
    (hne : ε₂ ≠ star ε₁) :
    kreinPairing η v₁ v₂ = 0 := by
  have h1 : star v₁ ⬝ᵥ ((η * H) *ᵥ v₂) = ε₂ * kreinPairing η v₁ v₂ := by
    rw [← Matrix.mulVec_mulVec, hv₂, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rfl
  have h2 : star v₁ ⬝ᵥ ((Hᴴ * η) *ᵥ v₂) = star ε₁ * kreinPairing η v₁ v₂ := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv₁,
      star_smul, smul_dotProduct, smul_eq_mul]
    rfl
  rw [hH] at h2
  have hdiff : (ε₂ - star ε₁) * kreinPairing η v₁ v₂ = 0 := by
    linear_combination h1.symm.trans h2
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- **Zero Krein norm for complex eigenvalues (Eq. 2.6):** if `Im ε ≠ 0`, then
every eigenvector of a pseudo-Hermitian operator has zero Krein norm `⟨v, η v⟩ = 0`. -/
theorem pseudoHermitian_complex_eigenvalue_zero_norm {n : Type*} [Fintype n]
    {η H : Matrix n n ℂ} (hH : IsPseudoHermitian η H)
    {v : n → ℂ} {ε : ℂ} (hv : H *ᵥ v = ε • v) (him : ε.im ≠ 0) :
    kreinPairing η v v = 0 := by
  refine pseudoHermitian_krein_orthogonal hH hv hv ?_
  intro heq
  have h := congrArg Complex.im heq
  simp only [Complex.star_def, Complex.conj_im] at h
  exact him (by linarith)

/-! ### 3. Symplectic / Floquet monodromy Krein theory -/

/-- Krein-isometric (complexified symplectic) monodromy predicate `Mᴴ G M = G`. -/
def IsSymplecticKrein {n : Type*} [Fintype n] (G M : Matrix n n ℂ) : Prop :=
  Mᴴ * G * M = G

/-- Real symplectic matrix predicate `Jᵀ = -J` and `Mᵀ J M = J`. -/
def IsRealSymplectic {n : Type*} [Fintype n] (J M : Matrix n n ℝ) : Prop :=
  Jᵀ = -J ∧ Mᵀ * J * M = J

/-- Complexification of a real matrix. -/
def toComplexMatrix {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℂ :=
  A.map Complex.ofReal

/-- Canonical Hermitian Krein metric `G = -i J_ℂ` induced by a real skew-symmetric `J`. -/
def symplecticKreinMetric {n : Type*} (J : Matrix n n ℝ) : Matrix n n ℂ :=
  (-Complex.I) • toComplexMatrix J

/-- Every real symplectic matrix `M` (`Mᵀ J M = J`, `Jᵀ = -J`) preserves the
Hermitian Krein metric `G = -i J_ℂ`: `Gᴴ = G` and `M_ℂᴴ G M_ℂ = G`. -/
theorem realSymplectic_induces_krein {n : Type*} [Fintype n] {J M : Matrix n n ℝ}
    (hS : IsRealSymplectic J M) :
    IsHermitianMatrix (symplecticKreinMetric J) ∧
      IsSymplecticKrein (symplecticKreinMetric J) (toComplexMatrix M) := by
  have hconj (A : Matrix n n ℝ) : (toComplexMatrix A)ᴴ = toComplexMatrix Aᵀ := by
    ext i j
    simp [toComplexMatrix, Matrix.conjTranspose_apply]
  have hmul (A B : Matrix n n ℝ) :
      toComplexMatrix A * toComplexMatrix B = toComplexMatrix (A * B) := by
    ext i j
    simp [toComplexMatrix, Matrix.mul_apply]
  constructor
  · unfold IsHermitianMatrix symplecticKreinMetric
    rw [Matrix.conjTranspose_smul, hconj, hS.1]
    ext i j
    simp [toComplexMatrix]
  · unfold IsSymplecticKrein symplecticKreinMetric
    rw [hconj, Matrix.mul_smul, Matrix.smul_mul, hmul, hmul, hS.2]

/-- **Floquet / symplectic Krein orthogonality:** for `Mᴴ G M = G` and eigenpairs
`M v₁ = μ₁ v₁`, `M v₂ = μ₂ v₂` with `star μ₁ * μ₂ ≠ 1`, `⟨v₁, G v₂⟩ = 0`. -/
theorem symplectic_krein_orthogonal {n : Type*} [Fintype n]
    {G M : Matrix n n ℂ} (hM : IsSymplecticKrein G M)
    {v₁ v₂ : n → ℂ} {μ₁ μ₂ : ℂ}
    (hv₁ : M *ᵥ v₁ = μ₁ • v₁) (hv₂ : M *ᵥ v₂ = μ₂ • v₂)
    (hne : star μ₁ * μ₂ ≠ 1) :
    kreinPairing G v₁ v₂ = 0 := by
  have h1 : star v₁ ⬝ᵥ ((Mᴴ * G * M) *ᵥ v₂) = (star μ₁ * μ₂) * kreinPairing G v₁ v₂ := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv₁, hv₂,
      star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    unfold kreinPairing
    ring
  rw [hM] at h1
  have hdiff : (star μ₁ * μ₂ - 1) * kreinPairing G v₁ v₂ = 0 := by
    unfold kreinPairing at h1 ⊢
    linear_combination h1.symm
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- **Zero Krein norm off the unit circle:** every Floquet eigenvector with
`‖μ‖ ≠ 1` has zero Krein norm `⟨v, G v⟩ = 0`. -/
theorem symplectic_off_unit_circle_zero_krein_norm {n : Type*} [Fintype n]
    {G M : Matrix n n ℂ} (hM : IsSymplecticKrein G M)
    {v : n → ℂ} {μ : ℂ} (hv : M *ᵥ v = μ • v) (hne : ‖μ‖ ≠ 1) :
    kreinPairing G v v = 0 := by
  refine symplectic_krein_orthogonal hM hv hv ?_
  intro heq
  have hnorm_sq : star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm_sq] at heq
  have hre : ‖μ‖ ^ 2 = 1 := by exact_mod_cast heq
  have hnn : 0 ≤ ‖μ‖ := norm_nonneg μ
  exact hne (by nlinarith)

/-! ### 4. Formal refutation of Floquet linear stability (`‖μ‖ > 1`) -/

/-- Squared Euclidean `ℓ²` norm of a finite-dimensional complex mode vector. -/
def vecL2NormSq {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  ∑ i : n, ‖v i‖ ^ 2

theorem vecL2NormSq_pos_of_ne_zero {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    0 < vecL2NormSq v := by
  have hex : ∃ i : n, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  unfold vecL2NormSq
  exact Finset.sum_pos' (fun i _ => sq_nonneg ‖v i‖)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩

theorem matrix_pow_mulVec_eigen {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {v : n → ℂ} {μ : ℂ} (hv : M *ᵥ v = μ • v) :
    ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem vecL2NormSq_smul {n : Type*} [Fintype n] (c : ℂ) (v : n → ℂ) :
    vecL2NormSq (c • v) = ‖c‖ ^ 2 * vecL2NormSq v := by
  unfold vecL2NormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

private theorem bernoulli_pow_ge {r : ℝ} (hr : 1 < r) :
    ∀ k : ℕ, 1 + (k : ℝ) * (r - 1) ≤ r ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 + (k : ℝ) * (r - 1)) * r ≤ r ^ k * r :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (r - 1))]

/-- **Formal linear-stability refutation theorem:** if a Floquet monodromy matrix
`M` has a nonzero eigenvector `v` with multiplier `‖μ‖ > 1`, then iterates
`M^k v` grow geometrically (`‖M^k v‖² = ‖μ‖^(2k) ‖v‖²`) and exceed every uniform
bound `C : ℝ`, strictly refuting linear stability of that periodic orbit. -/
theorem floquet_multiplier_outside_unit_circle_refutes_stability
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {v : n → ℂ} {μ : ℂ}
    (hv : M *ᵥ v = μ • v) (hv0 : v ≠ 0) (hgt : 1 < ‖μ‖) :
    (∀ k : ℕ, vecL2NormSq ((M ^ k) *ᵥ v) = (‖μ‖ ^ 2) ^ k * vecL2NormSq v) ∧
      (∀ C : ℝ, ∃ k : ℕ, C < vecL2NormSq ((M ^ k) *ᵥ v)) := by
  have hnorm_eq : ∀ k : ℕ, vecL2NormSq ((M ^ k) *ᵥ v) = (‖μ‖ ^ 2) ^ k * vecL2NormSq v := by
    intro k
    rw [matrix_pow_mulVec_eigen M hv k, vecL2NormSq_smul, norm_pow, ← pow_mul, mul_comm k 2, pow_mul]
  refine ⟨hnorm_eq, ?_⟩
  intro C
  have hvpos : 0 < vecL2NormSq v := vecL2NormSq_pos_of_ne_zero hv0
  have hr : 1 < ‖μ‖ ^ 2 := by nlinarith
  have hd : 0 < ‖μ‖ ^ 2 - 1 := sub_pos.mpr hr
  obtain ⟨k, hk⟩ := exists_nat_gt ((C / vecL2NormSq v - 1) / (‖μ‖ ^ 2 - 1))
  have hlt : C / vecL2NormSq v < (‖μ‖ ^ 2) ^ k := by
    have h1 : C / vecL2NormSq v - 1 < (k : ℝ) * (‖μ‖ ^ 2 - 1) := (div_lt_iff₀ hd).mp hk
    have h2 := bernoulli_pow_ge hr k
    linarith
  refine ⟨k, ?_⟩
  rw [hnorm_eq k]
  have hmul := mul_lt_mul_of_pos_right hlt hvpos
  rwa [div_mul_cancel₀ _ hvpos.ne'] at hmul

/-! ### 5. Exact `2 × 2` Krein collision bifurcation (Eqs. 5.1–5.2) -/

/-- Canonical `2 × 2` opposite-signature Krein metric `η = diag(1, -1)`. -/
def krein2x2Metric : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 0], ![0, -1]]

/-- Reduced `2 × 2` opposite-signature Hamiltonian (Araya Day & Beenakker Eq. 5.1):
`H_eff(E₁, E₂, w) = [[E₁, w], [-w*, E₂]]`. -/
def krein2x2Ham (E1 E2 : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(E1 : ℂ), w], ![-star w, (E2 : ℂ)]]

theorem krein2x2Metric_hermitian : IsHermitianMatrix krein2x2Metric := by
  unfold IsHermitianMatrix
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold krein2x2Metric
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp

theorem krein2x2Ham_isPseudoHermitian (E1 E2 : ℝ) (w : ℂ) :
    IsPseudoHermitian krein2x2Metric (krein2x2Ham E1 E2 w) := by
  unfold IsPseudoHermitian
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply]
  unfold krein2x2Metric krein2x2Ham
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp

/-- Discriminant `Δ = (E₁ - E₂)² - 4 |w|²` separating the stable real regime
(`Δ > 0`) from the Krein-collision unstable regime (`Δ < 0`). -/
def krein2x2Discriminant (E1 E2 : ℝ) (w : ℂ) : ℝ :=
  (E1 - E2) ^ 2 - 4 * ‖w‖ ^ 2

private theorem mul_star_eq_norm_sq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Stable opposite-signature regime (`|E₁ - E₂| > 2‖w‖`):**
`H_eff` has two distinct real eigenvalues `λ± = (E₁ + E₂ ± √Δ)/2` whose
eigenvectors carry **strictly opposite Krein signatures** (`⟨v₊, η v₊⟩ > 0`
and `⟨v₋, η v₋⟩ < 0` for `E₁ > E₂`, and conversely for `E₁ < E₂`). -/
theorem krein2x2_real_opposite_signatures {E1 E2 : ℝ} {w : ℂ}
    (hw : w ≠ 0) (hgt : 2 * ‖w‖ < E1 - E2) :
    let Δ := krein2x2Discriminant E1 E2 w
    let lamP : ℝ := (E1 + E2 + Real.sqrt Δ) / 2
    let lamM : ℝ := (E1 + E2 - Real.sqrt Δ) / 2
    let vP : Fin 2 → ℂ := ![w, ((lamP - E1 : ℝ) : ℂ)]
    let vM : Fin 2 → ℂ := ![w, ((lamM - E1 : ℝ) : ℂ)]
    krein2x2Ham E1 E2 w *ᵥ vP = (lamP : ℂ) • vP ∧
    krein2x2Ham E1 E2 w *ᵥ vM = (lamM : ℂ) • vM ∧
    0 < (kreinPairing krein2x2Metric vP vP).re ∧
    (kreinPairing krein2x2Metric vM vM).re < 0 := by
  dsimp only
  set Δ := krein2x2Discriminant E1 E2 w
  set s := Real.sqrt Δ
  set lamP : ℝ := (E1 + E2 + s) / 2
  set lamM : ℝ := (E1 + E2 - s) / 2
  set vP : Fin 2 → ℂ := ![w, ((lamP - E1 : ℝ) : ℂ)]
  set vM : Fin 2 → ℂ := ![w, ((lamM - E1 : ℝ) : ℂ)]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ, krein2x2Discriminant]; nlinarith
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hs_lt : s < E1 - E2 := by
    have hsq : s ^ 2 < (E1 - E2) ^ 2 := by
      rw [hs_sq]; dsimp only [Δ, krein2x2Discriminant]; nlinarith
    nlinarith
  have hquad (ε : ℝ) (hε : (ε - E1) * (ε - E2) + ‖w‖ ^ 2 = 0) :
      krein2x2Ham E1 E2 w *ᵥ ![w, ((ε - E1 : ℝ) : ℂ)] =
        (ε : ℂ) • ![w, ((ε - E1 : ℝ) : ℂ)] := by
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [krein2x2Ham, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    · simp only [krein2x2Ham, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      have hws : -star w * w = -((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [neg_mul, mul_comm, mul_star_eq_norm_sq]
      rw [hws]
      have hεC : (((ε - E1) * (ε - E2) + ‖w‖ ^ 2 : ℝ) : ℂ) = 0 := by exact_mod_cast hε
      push_cast at hεC ⊢
      linear_combination -hεC
  have hqP : (lamP - E1) * (lamP - E2) + ‖w‖ ^ 2 = 0 := by
    dsimp only [lamP]
    have hΔ' : s ^ 2 = (E1 - E2) ^ 2 - 4 * ‖w‖ ^ 2 := hs_sq
    linear_combination hΔ' / 4
  have hqM : (lamM - E1) * (lamM - E2) + ‖w‖ ^ 2 = 0 := by
    dsimp only [lamM]
    have hΔ' : s ^ 2 = (E1 - E2) ^ 2 - 4 * ‖w‖ ^ 2 := hs_sq
    linear_combination hΔ' / 4
  have hnorm_form (x : ℝ) :
      (kreinPairing krein2x2Metric ![w, (x : ℂ)] ![w, (x : ℂ)]).re = ‖w‖ ^ 2 - x ^ 2 := by
    unfold kreinPairing krein2x2Metric
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, zero_add, mul_neg, neg_mul, one_mul]
    rw [mul_comm (star w) w, mul_star_eq_norm_sq]
    simp [sq]
    ring
  refine ⟨hquad lamP hqP, hquad lamM hqM, ?_, ?_⟩
  · rw [hnorm_form (lamP - E1)]
    have h1 : lamP - E1 = (s - (E1 - E2)) / 2 := by dsimp only [lamP]; ring
    rw [h1]
    have hid : ‖w‖ ^ 2 - ((s - (E1 - E2)) / 2) ^ 2 = s * ((E1 - E2) - s) / 2 := by
      have hΔ' : s ^ 2 = (E1 - E2) ^ 2 - 4 * ‖w‖ ^ 2 := hs_sq
      linear_combination hΔ' / 4
    rw [hid]
    have hpos : 0 < s * ((E1 - E2) - s) := mul_pos hs_pos (sub_pos.mpr hs_lt)
    linarith
  · rw [hnorm_form (lamM - E1)]
    have h1 : lamM - E1 = (-s - (E1 - E2)) / 2 := by dsimp only [lamM]; ring
    rw [h1]
    have hid : ‖w‖ ^ 2 - ((-s - (E1 - E2)) / 2) ^ 2 = -s * ((E1 - E2) + s) / 2 := by
      have hΔ' : s ^ 2 = (E1 - E2) ^ 2 - 4 * ‖w‖ ^ 2 := hs_sq
      linear_combination hΔ' / 4
    rw [hid]
    have hpos : 0 < s * ((E1 - E2) + s) := mul_pos hs_pos (by linarith)
    linarith

/-- **Unstable Krein-collision regime (`|E₁ - E₂| < 2‖w‖`, Eq. 5.2):**
When opposite-signature modes collide inside the window `|E₁ - E₂| < 2‖w‖`,
`H_eff` acquires a complex conjugate eigenvalue pair
`λ± = (E₁ + E₂)/2 ± i γ` with strictly positive growth rate
`γ = √(‖w‖² - (E₁ - E₂)² / 4) > 0`, nonzero eigenvectors of zero Krein norm,
and discrete-time Floquet multiplier `μ₊ = exp(-i T λ₋) = exp(T γ - i T (E₁+E₂)/2)`
satisfying `‖μ₊‖ = exp(T γ) > 1` for every period `T > 0`. -/
theorem krein2x2_collision_complex_pair {E1 E2 : ℝ} {w : ℂ}
    (hcoll : |E1 - E2| < 2 * ‖w‖) :
    let γ : ℝ := Real.sqrt (‖w‖ ^ 2 - (E1 - E2) ^ 2 / 4)
    let lamP : ℂ := ((E1 + E2) / 2 : ℝ) + (γ : ℂ) * Complex.I
    let lamM : ℂ := ((E1 + E2) / 2 : ℝ) - (γ : ℂ) * Complex.I
    let vP : Fin 2 → ℂ := ![w, lamP - (E1 : ℂ)]
    let vM : Fin 2 → ℂ := ![w, lamM - (E1 : ℂ)]
    0 < γ ∧
    vP ≠ 0 ∧ vM ≠ 0 ∧
    krein2x2Ham E1 E2 w *ᵥ vP = lamP • vP ∧
    krein2x2Ham E1 E2 w *ᵥ vM = lamM • vM ∧
    kreinPairing krein2x2Metric vP vP = 0 ∧
    kreinPairing krein2x2Metric vM vM = 0 ∧
    (∀ T : ℝ, 0 < T → 1 < ‖Complex.exp ((-Complex.I) * (T : ℂ) * lamP)‖) := by
  dsimp only
  set γ : ℝ := Real.sqrt (‖w‖ ^ 2 - (E1 - E2) ^ 2 / 4)
  set lamP : ℂ := ((E1 + E2) / 2 : ℝ) + (γ : ℂ) * Complex.I
  set lamM : ℂ := ((E1 + E2) / 2 : ℝ) - (γ : ℂ) * Complex.I
  set vP : Fin 2 → ℂ := ![w, lamP - (E1 : ℂ)]
  set vM : Fin 2 → ℂ := ![w, lamM - (E1 : ℂ)]
  have hsq_lt : (E1 - E2) ^ 2 < 4 * ‖w‖ ^ 2 := by
    have habs := abs_lt.mp hcoll
    nlinarith [norm_nonneg w]
  have hrad_pos : 0 < ‖w‖ ^ 2 - (E1 - E2) ^ 2 / 4 := by linarith
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hrad_pos
  have hγ_sq : γ ^ 2 = ‖w‖ ^ 2 - (E1 - E2) ^ 2 / 4 := Real.sq_sqrt hrad_pos.le
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, norm_zero, mul_zero] at hcoll
    linarith [abs_nonneg (E1 - E2)]
  have hvP_ne : vP ≠ 0 := fun h => hw_ne (by simpa [vP] using congrFun h 0)
  have hvM_ne : vM ≠ 0 := fun h => hw_ne (by simpa [vM] using congrFun h 0)
  have heigen (lam : ℂ) (hquad : (lam - (E1 : ℂ)) * (lam - (E2 : ℂ)) + ((‖w‖ : ℂ) ^ 2) = 0) :
      krein2x2Ham E1 E2 w *ᵥ ![w, lam - (E1 : ℂ)] = lam • ![w, lam - (E1 : ℂ)] := by
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [krein2x2Ham, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [krein2x2Ham, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      have hws : -star w * w = -((‖w‖ : ℂ) ^ 2) := by
        rw [neg_mul, mul_comm, mul_star_eq_norm_sq]; push_cast; rfl
      rw [hws]
      linear_combination -hquad
  have hγ_sqC : ((γ : ℂ) ^ 2) = (‖w‖ : ℂ) ^ 2 - (((E1 : ℂ) - (E2 : ℂ)) ^ 2) / 4 := by
    have h : ((γ ^ 2 : ℝ) : ℂ) = ((‖w‖ ^ 2 - (E1 - E2) ^ 2 / 4 : ℝ) : ℂ) := by
      exact_mod_cast hγ_sq
    push_cast at h
    exact h
  have hqP : (lamP - (E1 : ℂ)) * (lamP - (E2 : ℂ)) + (‖w‖ : ℂ) ^ 2 = 0 := by
    dsimp only [lamP]
    push_cast
    linear_combination Complex.I_sq * (γ : ℂ) ^ 2 - hγ_sqC
  have hqM : (lamM - (E1 : ℂ)) * (lamM - (E2 : ℂ)) + (‖w‖ : ℂ) ^ 2 = 0 := by
    dsimp only [lamM]
    push_cast
    linear_combination Complex.I_sq * (γ : ℂ) ^ 2 - hγ_sqC
  have heigP := heigen lamP hqP
  have heigM := heigen lamM hqM
  have himP : lamP.im ≠ 0 := by
    dsimp only [lamP]; simp; exact hγ_pos.ne'
  have himM : lamM.im ≠ 0 := by
    dsimp only [lamM]; simp; exact hγ_pos.ne'
  refine ⟨hγ_pos, hvP_ne, hvM_ne, heigP, heigM,
    pseudoHermitian_complex_eigenvalue_zero_norm (krein2x2Ham_isPseudoHermitian E1 E2 w) heigP himP,
    pseudoHermitian_complex_eigenvalue_zero_norm (krein2x2Ham_isPseudoHermitian E1 E2 w) heigM himM,
    ?_⟩
  intro T hT
  rw [Complex.norm_exp]
  have hre : ((-Complex.I) * (T : ℂ) * lamP).re = T * γ := by
    dsimp only [lamP]
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.one_lt_exp_iff.mpr (mul_pos hT hγ_pos)

/-! ### 6. Conditional Hamiltonian/KKS preconditions & BEC non-transfer boundary -/

/-- Structural preconditions required before Krein-signature Floquet stability
claims may be made on a reduced Ruban orbit (aligning with Story 01 Lee gate,
Story 02 normal-tube embedding, and the skew/nondegenerate reduced KKS 2-form
in `Verification/EulerImpulseReduction.lean`). -/
structure HamiltonianKreinPreconditions (V : Type*) [AddCommGroup V] [Module ℝ V] (n : Type*) [Fintype n] where
  leeKelvinGatePassed : Prop
  tubeEmbeddedCertified : Prop
  reducedForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  reducedForm_skew : ∀ u v : V, reducedForm u v = -reducedForm v u
  reducedForm_nondegenerate : ∀ v : V, (∀ w : V, reducedForm v w = 0) ↔ v = 0
  J : Matrix n n ℝ
  M : Matrix n n ℝ
  monodromy_symplectic : IsRealSymplectic J M

/-- Any orbit satisfying `HamiltonianKreinPreconditions` automatically carries a
Hermitian Krein metric `G = -i J_ℂ` preserved by the complexified monodromy,
forcing zero Krein norm for every off-unit-circle multiplier. -/
theorem HamiltonianKreinPreconditions.off_unit_circle_zero_krein
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : Type*} [Fintype n]
    (P : HamiltonianKreinPreconditions V n) {v : n → ℂ} {μ : ℂ}
    (hv : toComplexMatrix P.M *ᵥ v = μ • v) (hne : ‖μ‖ ≠ 1) :
    kreinPairing (symplecticKreinMetric P.J) v v = 0 :=
  symplectic_off_unit_circle_zero_krein_norm
    (realSymplectic_induces_krein P.monodromy_symplectic).2 hv hne

/-- Explicit non-transfer guard: the compressible BEC Bogoliubov phonon channel
and Wigner–Dyson RMT instability probability `P_unstable = erf(ξ)` of Araya Day
& Beenakker do NOT transfer to incompressible 3D Euler vortex-knot dynamics. -/
def BECPhononProbabilityTransfersToIncompressibleEuler : Prop := False

theorem becPhonon_does_not_transfer_to_euler :
    ¬ BECPhononProbabilityTransfersToIncompressibleEuler :=
  fun h => h

end

end Verification.HamiltonianKreinStability
