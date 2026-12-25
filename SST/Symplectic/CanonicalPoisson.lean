import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import SST.Relativity.Rapidity
import SST.ElectronClosure.IndependentMassScale

/-!
# SST_T082 (Part 1): Canonical Symplectic Structure, Poisson Algebra, Noether Theorem & Action–Phase Mass-Shell Hamiltonian

Formalizes finite-dimensional Hamiltonian mechanics and the Canon v0.8.36 action–phase mass-shell
route (`eq:action_phase_mass_shell_hamiltonian`, `eq:action_phase_shape_extremum_equivalence`,
Research Track §§`sec:rt_action_phase_mass_shell_clock`):

1. **Symplectic matrix `J_{2n}` and real symplectic group `Sp(2n, ℝ)`** on `Fin n ⊕ Fin n`:
   skew-symmetry `Jᵀ = -J`, `J² = -I`, skew-symmetric symplectic 2-form `ω(u, v) = uᵀ J v`,
   group closure under identity, multiplication, and exact symplectic inverse `-J Mᵀ J`, plus
   phase-space volume preservation `det(M)² = 1` (`|det M| = 1`).
2. **Canonical Poisson algebra on `PhaseSpace n = (Fin n → ℝ) × (Fin n → ℝ)`:**
   skew-symmetry, bilinearity, Leibniz derivation law, and exact Jacobi identity on `C²`
   observables via symmetry of second Fréchet derivatives.
3. **Hamiltonian flow, Liouville evolution, energy conservation & Symplectic Noether theorem:**
   along any Hamiltonian trajectory `q̇ = ∂_p H`, `ṗ = -∂_q H`, proves `d/dt (f ∘ γ) = {f, H}`,
   `H(γ t) = H(γ 0)`, and `{G, H} = 0 ⇒ G(γ t) = G(γ 0)`.
4. **Canon Action–Phase Mass-Shell Hamiltonian (`H(P, I, q) = √(P² c² + E₀(I, q)²)`):**
   proves exact translational velocity `V = P c² / H`, Swirl-Clock / Lorentz-factor back-mapping
   (`T004`/`T081`), canonical fixed-`P` internal clock rate `∂H/∂I|_P = Ω₀ / γ`, the Canon
   Fixed-Momentum Guard distinguishing fixed-`P` (`Ω₀ / γ`) from fixed-`V` (`γ Ω₀`), and
   shape-extremum / Hessian-signature preservation (`∂H/∂q = 0 ↔ ∂E₀/∂q = 0`).
-/

namespace SST.Symplectic

open Matrix Finset
open SST.Relativity
open scoped BigOperators ContDiff

noncomputable section

/-! ### 1. Standard symplectic matrix `J_{2n}` and real symplectic group `Sp(2n, ℝ)` -/

/-- Standard canonical `2n × 2n` symplectic matrix `J = [[0, I], [-I, 0]]` on `Fin n ⊕ Fin n`. -/
def symplecticJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Canonical bilinear symplectic 2-form `ω(u, v) = uᵀ J v` on `Fin n ⊕ Fin n → ℝ`. -/
def symplecticForm (n : ℕ) (u v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  dotProduct u ((symplecticJ n).mulVec v)

/-- Real symplectic group predicate `Mᵀ J M = J` (`Sp(2n, ℝ)`). -/
def IsSymplecticMatrix {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Mᵀ * symplecticJ n * M = symplecticJ n

/-- Explicit symplectic inverse candidate `M⁻¹_sp = -J Mᵀ J`. -/
def symplecticInverse {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  -(symplecticJ n * Mᵀ * symplecticJ n)

private theorem symplecticJ_transpose (n : ℕ) : (symplecticJ n)ᵀ = -symplecticJ n := by
  unfold symplecticJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

private theorem symplecticJ_sq (n : ℕ) : symplecticJ n * symplecticJ n = -1 := by
  unfold symplecticJ
  rw [Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

private theorem symplecticJ_det_ne_zero (n : ℕ) : (symplecticJ n).det ≠ 0 := by
  have hsq : (symplecticJ n).det * (symplecticJ n).det = (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det := by
    rw [← Matrix.det_mul, symplecticJ_sq]
  intro h0
  rw [h0, zero_mul] at hsq
  have hne : (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det ≠ 0 := by
    rw [Matrix.det_neg, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  exact hne hsq.symm

/-- **Symplectic form & `Sp(2n, ℝ)` group structure (`SST_T082`):**
1. `Jᵀ = -J` and `J² = -I`;
2. `ω(u, v) = -ω(v, u)` and `ω(u, u) = 0`;
3. `I ∈ Sp(2n, ℝ)` and `Sp(2n, ℝ)` is closed under matrix multiplication;
4. Every `M ∈ Sp(2n, ℝ)` has exact two-sided inverse `symplecticInverse M = -J Mᵀ J ∈ Sp(2n, ℝ)`;
5. Every `M ∈ Sp(2n, ℝ)` preserves phase-space volume (`(det M)² = 1`). -/
theorem symplecticJ_skew_sq_and_group_closure (n : ℕ)
    (u v : Fin n ⊕ Fin n → ℝ)
    (A B M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (symplecticJ n)ᵀ = -symplecticJ n ∧
    symplecticJ n * symplecticJ n = -1 ∧
    symplecticForm n u v = -symplecticForm n v u ∧
    symplecticForm n u u = 0 ∧
    IsSymplecticMatrix (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∧
    (IsSymplecticMatrix A → IsSymplecticMatrix B → IsSymplecticMatrix (A * B)) ∧
    (IsSymplecticMatrix M →
      symplecticInverse M * M = 1 ∧
      M * symplecticInverse M = 1 ∧
      IsSymplecticMatrix (symplecticInverse M) ∧
      M.det ^ 2 = 1) := by
  have hJt := symplecticJ_transpose n
  have hJ2 := symplecticJ_sq n
  have hSkew : ∀ a b : Fin n ⊕ Fin n → ℝ, symplecticForm n a b = -symplecticForm n b a := by
    intro a b
    unfold symplecticForm
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hJt,
      Matrix.neg_mulVec, dotProduct_neg]
  have hSelf : symplecticForm n u u = 0 := by
    have h := hSkew u u
    linarith
  refine ⟨hJt, hJ2, hSkew u v, hSelf, ?_, ?_, ?_⟩
  · unfold IsSymplecticMatrix; simp
  · intro hA hB
    unfold IsSymplecticMatrix at hA hB ⊢
    calc
      (A * B)ᵀ * symplecticJ n * (A * B)
          = Bᵀ * (Aᵀ * symplecticJ n * A) * B := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * symplecticJ n * B := by rw [hA]
      _ = symplecticJ n := hB
  · intro hM
    have hLeft : symplecticInverse M * M = 1 := by
      unfold symplecticInverse
      calc
        -(symplecticJ n * Mᵀ * symplecticJ n) * M
            = -(symplecticJ n * (Mᵀ * symplecticJ n * M)) := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(symplecticJ n * symplecticJ n) := by rw [hM]
        _ = 1 := by rw [hJ2, neg_neg]
    have hDet : M.det ^ 2 = 1 := by
      have hd := congrArg Matrix.det hM
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      have hne := symplecticJ_det_ne_zero n
      have : M.det ^ 2 * (symplecticJ n).det = 1 * (symplecticJ n).det := by
        linear_combination hd
      exact mul_right_cancel₀ hne this
    have hMdet_ne : M.det ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hDet; norm_num at hDet
    have hRight : M * symplecticInverse M = 1 := by
      have hInvEq : symplecticInverse M = M⁻¹ := by
        calc
          symplecticInverse M = symplecticInverse M * 1 := (Matrix.mul_one _).symm
          _ = symplecticInverse M * (M * M⁻¹) := by
                rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet_ne)]
          _ = (symplecticInverse M * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * M⁻¹ := by rw [hLeft]
          _ = M⁻¹ := Matrix.one_mul _
      rw [hInvEq, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet_ne)]
    have hInvSp : IsSymplecticMatrix (symplecticInverse M) := by
      unfold IsSymplecticMatrix
      have hT : (symplecticInverse M)ᵀ = -(symplecticJ n * M * symplecticJ n) := by
        unfold symplecticInverse
        rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hJt]
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [hT]
      unfold symplecticInverse
      calc
        -(symplecticJ n * M * symplecticJ n) * symplecticJ n *
            -(symplecticJ n * Mᵀ * symplecticJ n)
            = symplecticJ n * M * (symplecticJ n * symplecticJ n) *
                (symplecticJ n * Mᵀ * symplecticJ n) := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = -(symplecticJ n * (M * symplecticJ n * Mᵀ) * symplecticJ n) := by
              rw [hJ2]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = -(symplecticJ n * symplecticJ n * (symplecticInverse M * M) * symplecticJ n) := by
              have hMJMT : M * symplecticJ n * Mᵀ = symplecticJ n := by
                have h1 : M * symplecticJ n * Mᵀ =
                    M * (symplecticJ n * Mᵀ * symplecticJ n) * (-symplecticJ n) := by
                  simp only [Matrix.mul_neg, Matrix.mul_assoc, hJ2, Matrix.mul_one, neg_neg]
                have h2 : M * (symplecticJ n * Mᵀ * symplecticJ n) = -1 := by
                  have := hRight
                  unfold symplecticInverse at this
                  rw [Matrix.mul_neg] at this
                  exact neg_eq_iff_eq_neg.mp this
                rw [h1, h2]
                simp
              rw [hMJMT, hLeft]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = symplecticJ n := by
              rw [hLeft, hJ2]
              simp
    exact ⟨hLeft, hRight, hInvSp, hDet⟩

/-! ### 2. Canonical Poisson algebra on `PhaseSpace n` -/

/-- Canonical `2n`-dimensional phase space `(q, p) ∈ ℝⁿ × ℝⁿ`. -/
abbrev PhaseSpace (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

private def qBasis {n : ℕ} (i : Fin n) : PhaseSpace n := (Pi.single i 1, 0)
private def pBasis {n : ℕ} (i : Fin n) : PhaseSpace n := (0, Pi.single i 1)

/-- Partial derivative `∂f/∂qᵢ` on `PhaseSpace n`. -/
def qPartial {n : ℕ} (f : PhaseSpace n → ℝ) (i : Fin n) (z : PhaseSpace n) : ℝ :=
  fderiv ℝ f z (qBasis i)

/-- Partial derivative `∂f/∂pᵢ` on `PhaseSpace n`. -/
def pPartial {n : ℕ} (f : PhaseSpace n → ℝ) (i : Fin n) (z : PhaseSpace n) : ℝ :=
  fderiv ℝ f z (pBasis i)

/-- Canonical Poisson bracket `{f, g}(q, p) = ∑ᵢ (∂f/∂qᵢ ∂g/∂pᵢ - ∂f/∂pᵢ ∂g/∂qᵢ)`. -/
def poissonBracket {n : ℕ} (f g : PhaseSpace n → ℝ) (z : PhaseSpace n) : ℝ :=
  ∑ i : Fin n, (qPartial f i z * pPartial g i z - pPartial f i z * qPartial g i z)

/-- A `C¹` trajectory `γ : ℝ → PhaseSpace n` satisfies Hamilton's equations for `H`. -/
def IsHamiltonianFlow {n : ℕ} (H : PhaseSpace n → ℝ) (γ : ℝ → PhaseSpace n) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s => (γ s).1) (fun i => pPartial H i (γ t)) t ∧
    HasDerivAt (fun s => (γ s).2) (fun i => -qPartial H i (γ t)) t

private theorem fderiv_phaseSpace_expand {n : ℕ} {f : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (v : PhaseSpace n) :
    fderiv ℝ f z v =
      ∑ i : Fin n, (v.1 i * qPartial f i z + v.2 i * pPartial f i z) := by
  have hv : v = ∑ i : Fin n, (v.1 i • qBasis i + v.2 i • pBasis i) := by
    apply Prod.ext
    · funext j
      rw [Prod.fst_sum]
      simp [qBasis, pBasis, Finset.sum_apply, Pi.single_apply]
    · funext j
      rw [Prod.snd_sum]
      simp [qBasis, pBasis, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private theorem dir_add {n : ℕ} {f g : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (d : PhaseSpace n) :
    fderiv ℝ (f + g) z d = fderiv ℝ f z d + fderiv ℝ g z d := by
  rw [fderiv_add hf hg, _root_.add_apply]

private theorem dir_smul {n : ℕ} {f : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : DifferentiableAt ℝ f z) (a : ℝ) (d : PhaseSpace n) :
    fderiv ℝ (fun x => a * f x) z d = a * fderiv ℝ f z d := by
  rw [fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

private theorem dir_mul {n : ℕ} {f g : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (d : PhaseSpace n) :
    fderiv ℝ (f * g) z d = fderiv ℝ f z d * g z + f z * fderiv ℝ g z d := by
  rw [fderiv_mul hf hg, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

private theorem dir_commute {n : ℕ} {f : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : ContDiffAt ℝ 2 f z) (d e : PhaseSpace n) :
    fderiv ℝ (fun y => fderiv ℝ f y e) z d = fderiv ℝ (fun y => fderiv ℝ f y d) z e := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (v : PhaseSpace n) :
      HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  rw [(hp e).fderiv, (hp d).fderiv]
  exact hf.isSymmSndFDerivAt (by simp) d e

private theorem dir_differentiableAt {n : ℕ} {f : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : ContDiffAt ℝ 2 f z) (d : PhaseSpace n) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y d) z :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const d)

/-- **Canonical Poisson algebra axioms (skew-symmetry, bilinearity & Leibniz law, `SST_T082`):**
At any point `z` where `f, g, h` are differentiable, `poissonBracket` is skew-symmetric,
bilinear in both slots, and satisfies the Leibniz product rule `{f g, h} = f {g, h} + g {f, h}`. -/
theorem poissonBracket_skew_bilinear_leibniz {n : ℕ}
    {f g h : PhaseSpace n → ℝ} {z : PhaseSpace n} (a : ℝ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    poissonBracket f g z = -poissonBracket g f z ∧
    poissonBracket f f z = 0 ∧
    poissonBracket (f + g) h z = poissonBracket f h z + poissonBracket g h z ∧
    poissonBracket (fun x => a * f x) h z = a * poissonBracket f h z ∧
    poissonBracket (f * g) h z = f z * poissonBracket g h z + g z * poissonBracket f h z := by
  have hSkew : poissonBracket f g z = -poissonBracket g f z := by
    unfold poissonBracket
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hSelf : poissonBracket f f z = 0 := by
    unfold poissonBracket
    refine Finset.sum_eq_zero fun i _ => by ring
  refine ⟨hSkew, hSelf, ?_, ?_, ?_⟩
  · unfold poissonBracket qPartial pPartial
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dir_add hf hg (qBasis i), dir_add hf hg (pBasis i)]
    ring
  · unfold poissonBracket qPartial pPartial
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dir_smul hf a (qBasis i), dir_smul hf a (pBasis i)]
    ring
  · unfold poissonBracket qPartial pPartial
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dir_mul hf hg (qBasis i), dir_mul hf hg (pBasis i)]
    have _ := hh
    ring

private theorem dir_poissonBracket {n : ℕ} {f g : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (d : PhaseSpace n) :
    fderiv ℝ (poissonBracket f g) z d =
      ∑ j : Fin n,
        (fderiv ℝ (qPartial f j) z d * pPartial g j z +
         qPartial f j z * fderiv ℝ (pPartial g j) z d -
         fderiv ℝ (pPartial f j) z d * qPartial g j z -
         pPartial f j z * fderiv ℝ (qPartial g j) z d) := by
  have hterm (j : Fin n) :
      HasFDerivAt (fun y => qPartial f j y * pPartial g j y - pPartial f j y * qPartial g j y)
        ((qPartial f j z • fderiv ℝ (pPartial g j) z + pPartial g j z • fderiv ℝ (qPartial f j) z) -
         (pPartial f j z • fderiv ℝ (qPartial g j) z + qPartial g j z • fderiv ℝ (pPartial f j) z)) z := by
    have hfq : DifferentiableAt ℝ (qPartial f j) z := dir_differentiableAt hf (qBasis j)
    have hfp : DifferentiableAt ℝ (pPartial f j) z := dir_differentiableAt hf (pBasis j)
    have hgq : DifferentiableAt ℝ (qPartial g j) z := dir_differentiableAt hg (qBasis j)
    have hgp : DifferentiableAt ℝ (pPartial g j) z := dir_differentiableAt hg (pBasis j)
    exact (hfq.hasFDerivAt.mul hgp.hasFDerivAt).sub (hfp.hasFDerivAt.mul hgq.hasFDerivAt)
  have hsum : HasFDerivAt (poissonBracket f g)
      (∑ j : Fin n,
        ((qPartial f j z • fderiv ℝ (pPartial g j) z + pPartial g j z • fderiv ℝ (qPartial f j) z) -
         (pPartial f j z • fderiv ℝ (qPartial g j) z + qPartial g j z • fderiv ℝ (pPartial f j) z))) z :=
    HasFDerivAt.fun_sum fun j _ => hterm j
  rw [hsum.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- **Exact Jacobi identity for the canonical Poisson bracket (`SST_T082`):**
For any three `C²` observables `f, g, h` on `PhaseSpace n`,
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`. -/
theorem poissonBracket_jacobi {n : ℕ} {f g h : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    poissonBracket f (poissonBracket g h) z +
    poissonBracket g (poissonBracket h f) z +
    poissonBracket h (poissonBracket f g) z = 0 := by
  have hexpand (u v w : PhaseSpace n → ℝ)
      (hv : ContDiffAt ℝ 2 v z) (hw : ContDiffAt ℝ 2 w z) :
      poissonBracket u (poissonBracket v w) z =
        ∑ i : Fin n, ∑ j : Fin n,
          (qPartial u i z * (fderiv ℝ (qPartial v j) z (pBasis i) * pPartial w j z +
             qPartial v j z * fderiv ℝ (pPartial w j) z (pBasis i) -
             fderiv ℝ (pPartial v j) z (pBasis i) * qPartial w j z -
             pPartial v j z * fderiv ℝ (qPartial w j) z (pBasis i)) -
           pPartial u i z * (fderiv ℝ (qPartial v j) z (qBasis i) * pPartial w j z +
             qPartial v j z * fderiv ℝ (pPartial w j) z (qBasis i) -
             fderiv ℝ (pPartial v j) z (qBasis i) * qPartial w j z -
             pPartial v j z * fderiv ℝ (qPartial w j) z (qBasis i))) := by
    unfold poissonBracket
    refine Finset.sum_congr rfl fun i _ => ?_
    change qPartial u i z * fderiv ℝ (poissonBracket v w) z (pBasis i) -
      pPartial u i z * fderiv ℝ (poissonBracket v w) z (qBasis i) = _
    rw [dir_poissonBracket hv hw (pBasis i), dir_poissonBracket hv hw (qBasis i),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Helper: symmetric sum of second-derivative terms in `(i, j)`
  rw [hexpand f g h hg hh, hexpand g h f hh hf, hexpand h f g hf hg]
  -- Group into three double sums, one for second derivatives of each of `f`, `g`, `h`
  have hcf (i j : Fin n) :
      fderiv ℝ (qPartial f j) z (pBasis i) = fderiv ℝ (pPartial f i) z (qBasis j) ∧
      fderiv ℝ (pPartial f j) z (pBasis i) = fderiv ℝ (pPartial f i) z (pBasis j) ∧
      fderiv ℝ (qPartial f j) z (qBasis i) = fderiv ℝ (qPartial f i) z (qBasis j) :=
    ⟨dir_commute hf (pBasis i) (qBasis j),
     dir_commute hf (pBasis i) (pBasis j),
     dir_commute hf (qBasis i) (qBasis j)⟩
  have hcg (i j : Fin n) :
      fderiv ℝ (qPartial g j) z (pBasis i) = fderiv ℝ (pPartial g i) z (qBasis j) ∧
      fderiv ℝ (pPartial g j) z (pBasis i) = fderiv ℝ (pPartial g i) z (pBasis j) ∧
      fderiv ℝ (qPartial g j) z (qBasis i) = fderiv ℝ (qPartial g i) z (qBasis j) :=
    ⟨dir_commute hg (pBasis i) (qBasis j),
     dir_commute hg (pBasis i) (pBasis j),
     dir_commute hg (qBasis i) (qBasis j)⟩
  have hch (i j : Fin n) :
      fderiv ℝ (qPartial h j) z (pBasis i) = fderiv ℝ (pPartial h i) z (qBasis j) ∧
      fderiv ℝ (pPartial h j) z (pBasis i) = fderiv ℝ (pPartial h i) z (pBasis j) ∧
      fderiv ℝ (qPartial h j) z (qBasis i) = fderiv ℝ (qPartial h i) z (qBasis j) :=
    ⟨dir_commute hh (pBasis i) (qBasis j),
     dir_commute hh (pBasis i) (pBasis j),
     dir_commute hh (qBasis i) (qBasis j)⟩
  -- Split each outer double sum into its two constituent double sums (one per differentiated factor)
  let S (a b c : PhaseSpace n → ℝ) : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n,
      (qPartial a i z * (fderiv ℝ (qPartial b j) z (pBasis i) * pPartial c j z -
         fderiv ℝ (pPartial b j) z (pBasis i) * qPartial c j z) -
       pPartial a i z * (fderiv ℝ (qPartial b j) z (qBasis i) * pPartial c j z -
         fderiv ℝ (pPartial b j) z (qBasis i) * qPartial c j z))
  let T (a b c : PhaseSpace n → ℝ) : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n,
      (qPartial a i z * (qPartial b j z * fderiv ℝ (pPartial c j) z (pBasis i) -
         pPartial b j z * fderiv ℝ (qPartial c j) z (pBasis i)) -
       pPartial a i z * (qPartial b j z * fderiv ℝ (pPartial c j) z (qBasis i) -
         pPartial b j z * fderiv ℝ (qPartial c j) z (qBasis i)))
  have hsplit (a b c : PhaseSpace n → ℝ) :
      (∑ i : Fin n, ∑ j : Fin n,
          (qPartial a i z * (fderiv ℝ (qPartial b j) z (pBasis i) * pPartial c j z +
             qPartial b j z * fderiv ℝ (pPartial c j) z (pBasis i) -
             fderiv ℝ (pPartial b j) z (pBasis i) * qPartial c j z -
             pPartial b j z * fderiv ℝ (qPartial c j) z (pBasis i)) -
           pPartial a i z * (fderiv ℝ (qPartial b j) z (qBasis i) * pPartial c j z +
             qPartial b j z * fderiv ℝ (pPartial c j) z (qBasis i) -
             fderiv ℝ (pPartial b j) z (qBasis i) * qPartial c j z -
             pPartial b j z * fderiv ℝ (qPartial c j) z (qBasis i)))) =
        S a b c + T a b c := by
    simp only [S, T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcancel (a b c : PhaseSpace n → ℝ) (hc : ContDiffAt ℝ 2 c z) :
      T a b c + S b c a = 0 := by
    dsimp only [T, S]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j =>
        qPartial b i z * (fderiv ℝ (qPartial c j) z (pBasis i) * pPartial a j z -
          fderiv ℝ (pPartial c j) z (pBasis i) * qPartial a j z) -
        pPartial b i z * (fderiv ℝ (qPartial c j) z (qBasis i) * pPartial a j z -
          fderiv ℝ (pPartial c j) z (qBasis i) * qPartial a j z))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : fderiv ℝ (qPartial c i) z (pBasis j) = fderiv ℝ (pPartial c j) z (qBasis i) :=
      dir_commute hc (pBasis j) (qBasis i)
    have h2 : fderiv ℝ (pPartial c i) z (pBasis j) = fderiv ℝ (pPartial c j) z (pBasis i) :=
      dir_commute hc (pBasis j) (pBasis i)
    have h3 : fderiv ℝ (qPartial c i) z (qBasis j) = fderiv ℝ (qPartial c j) z (qBasis i) :=
      dir_commute hc (qBasis j) (qBasis i)
    have h4 : fderiv ℝ (pPartial c i) z (qBasis j) = fderiv ℝ (qPartial c j) z (pBasis i) :=
      dir_commute hc (qBasis j) (pBasis i)
    rw [h1, h2, h3, h4]
    ring
  rw [hsplit f g h, hsplit g h f, hsplit h f g]
  have hF := hcancel g h f hf
  have hG := hcancel h f g hg
  have hH := hcancel f g h hh
  linarith

/-! ### 3. Hamiltonian flow, Liouville evolution, energy conservation & Symplectic Noether -/

/-- **Liouville–Hamilton evolution, energy conservation & Symplectic Noether theorem (`SST_T082`):**
Along any Hamiltonian flow `γ` of `H`:
1. Every differentiable observable evolves via `d/dt (f ∘ γ) = {f, H} ∘ γ`;
2. Energy `H(γ t) = H(γ 0)` is conserved identically;
3. Every symmetry generator `G` satisfying `{G, H} ∘ γ = 0` is conserved (`G(γ t) = G(γ 0)`). -/
theorem hamiltonianFlow_evolution_energy_and_noether {n : ℕ}
    {H : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n}
    (hFlow : IsHamiltonianFlow H γ) :
    (∀ (f : PhaseSpace n → ℝ) (t : ℝ), DifferentiableAt ℝ f (γ t) →
      HasDerivAt (fun s => f (γ s)) (poissonBracket f H (γ t)) t) ∧
    ((∀ t, DifferentiableAt ℝ H (γ t)) → ∀ t, H (γ t) = H (γ 0)) ∧
    (∀ (G : PhaseSpace n → ℝ), (∀ t, DifferentiableAt ℝ G (γ t)) →
      (∀ t, poissonBracket G H (γ t) = 0) → ∀ t, G (γ t) = G (γ 0)) := by
  have hEvol : ∀ (f : PhaseSpace n → ℝ) (t : ℝ), DifferentiableAt ℝ f (γ t) →
      HasDerivAt (fun s => f (γ s)) (poissonBracket f H (γ t)) t := by
    intro f t hf
    obtain ⟨hq, hp⟩ := hFlow t
    have hγ : HasDerivAt γ (fun i => pPartial H i (γ t), fun i => -qPartial H i (γ t)) t :=
      hq.prodMk hp
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hγ
    have hval : fderiv ℝ f (γ t) (fun i => pPartial H i (γ t), fun i => -qPartial H i (γ t)) =
        poissonBracket f H (γ t) := by
      rw [fderiv_phaseSpace_expand]
      unfold poissonBracket
      refine Finset.sum_congr rfl fun i _ => by ring
    simpa [Function.comp_def, hval] using hcomp
  refine ⟨hEvol, ?_, ?_⟩
  · intro hH t
    have hzero (s : ℝ) : HasDerivAt (fun u => H (γ u)) 0 s := by
      have h1 := hEvol H s (hH s)
      have hself : poissonBracket H H (γ s) = 0 := by
        unfold poissonBracket; exact Finset.sum_eq_zero fun i _ => by ring
      rwa [hself] at h1
    exact is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
      (fun s => (hzero s).deriv) t 0
  · intro G hG hComm t
    have hzero (s : ℝ) : HasDerivAt (fun u => G (γ u)) 0 s := by
      have h1 := hEvol G s (hG s)
      rwa [hComm s] at h1
    exact is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
      (fun s => (hzero s).deriv) t 0

/-! ### 4. Canon Action–Phase Mass-Shell Hamiltonian (`eq:action_phase_mass_shell_hamiltonian`) -/

/-- Canon v0.8.36 relativistic action–phase mass-shell Hamiltonian `H(P, E₀) = √(P² c² + E₀²)`. -/
def actionPhaseMassShell (c P E₀ : ℝ) : ℝ :=
  Real.sqrt (P ^ 2 * c ^ 2 + E₀ ^ 2)

/-- **Canon Action–Phase Mass-Shell Hamiltonian, Swirl-Clock dilation & Fixed-Momentum Guard
(`eq:action_phase_mass_shell_hamiltonian`, RT L9926–9980, `T004`/`T081`):**
For `c > 0`, `E₀(I) > 0`, and rest frequency `Ω₀ = dE₀/dI`:
1. `V = ∂H/∂P = P c² / H` with `|V| < c`;
2. `swirlClock V c = E₀(I) / H` and `lorentzGamma (V / c) = H / E₀(I)`;
3. Canonical fixed-`P` angle rate is `∂H/∂I|_P = Ω₀ · swirlClock V c = Ω₀ / γ(V)`;
4. **Fixed-Momentum Guard:** differentiating `γ(V) E₀(I)` at fixed `V` produces `γ(V) Ω₀`,
   which strictly differs from the canonical rate `Ω₀ / γ(V)` whenever `P ≠ 0` and `Ω₀ ≠ 0`. -/
theorem actionPhaseMassShell_hamilton_clock_and_fixedMomentum_guard
    {c P I Ω₀ : ℝ} {E₀ : ℝ → ℝ}
    (hc : 0 < c) (hE₀pos : 0 < E₀ I) (hE₀deriv : HasDerivAt E₀ Ω₀ I) :
    let H := actionPhaseMassShell c P (E₀ I)
    let V := P * c ^ 2 / H
    0 < H ∧
    HasDerivAt (fun P' => actionPhaseMassShell c P' (E₀ I)) V P ∧
    |V| < c ∧
    swirlClock V c = E₀ I / H ∧
    lorentzGamma (V / c) = H / E₀ I ∧
    HasDerivAt (fun I' => actionPhaseMassShell c P (E₀ I')) (Ω₀ * swirlClock V c) I ∧
    HasDerivAt (fun I' => lorentzGamma (V / c) * E₀ I') (lorentzGamma (V / c) * Ω₀) I ∧
    (P ≠ 0 → Ω₀ ≠ 0 → lorentzGamma (V / c) * Ω₀ ≠ Ω₀ * swirlClock V c) := by
  intro H V
  have hRad : 0 < P ^ 2 * c ^ 2 + E₀ I ^ 2 := by positivity
  have hHpos : 0 < H := Real.sqrt_pos.mpr hRad
  have hHsq : H ^ 2 = P ^ 2 * c ^ 2 + E₀ I ^ 2 := Real.sq_sqrt hRad.le
  have hHP : HasDerivAt (fun P' => actionPhaseMassShell c P' (E₀ I)) V P := by
    have h1 : HasDerivAt (fun P' => P' ^ 2 * c ^ 2 + E₀ I ^ 2) (2 * P * c ^ 2) P := by
      have hsq : HasDerivAt (fun P' : ℝ => P' ^ 2) (2 * P) P := by
        simpa using hasDerivAt_pow 2 P
      simpa [mul_assoc] using (hsq.mul_const (c ^ 2)).add_const (E₀ I ^ 2)
    have h2 := h1.sqrt hRad.ne'
    have hval : 2 * P * c ^ 2 / (2 * Real.sqrt (P ^ 2 * c ^ 2 + E₀ I ^ 2)) = V := by
      dsimp only [V, H, actionPhaseMassShell]; field_simp [hHpos.ne']
    exact h2.congr_deriv hval
  have hVlt : |V| < c := by
    have hsq : V ^ 2 < c ^ 2 := by
      dsimp only [V]
      have hnum : (P * c ^ 2) ^ 2 < c ^ 2 * H ^ 2 := by nlinarith [hHsq, sq_pos_of_pos hE₀pos, sq_pos_of_pos hc]
      rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hHpos)]
      exact hnum
    have habs : |V| ^ 2 < |c| ^ 2 := by simpa [sq_abs] using hsq
    have hlt := (sq_lt_sq₀ (abs_nonneg V) (abs_nonneg c)).mp habs
    rwa [abs_of_pos hc] at hlt
  have hClock : swirlClock V c = E₀ I / H := by
    unfold swirlClock
    have hrad : 1 - (V / c) ^ 2 = (E₀ I / H) ^ 2 := by
      dsimp only [V]
      field_simp [hc.ne', hHpos.ne']
      nlinarith [hHsq]
    rw [hrad, Real.sqrt_sq (div_pos hE₀pos hHpos).le]
  have hGamma : lorentzGamma (V / c) = H / E₀ I := by
    have hrec := lorentzGamma_mul_swirlClock hc hVlt
    rw [hClock] at hrec
    have hne : E₀ I / H ≠ 0 := (div_pos hE₀pos hHpos).ne'
    apply mul_right_cancel₀ hne
    rw [hrec]
    field_simp [hE₀pos.ne', hHpos.ne']
  have hHI : HasDerivAt (fun I' => actionPhaseMassShell c P (E₀ I')) (Ω₀ * swirlClock V c) I := by
    have h1 : HasDerivAt (fun I' => P ^ 2 * c ^ 2 + E₀ I' ^ 2) (2 * E₀ I * Ω₀) I := by
      have hsq := (hasDerivAt_pow 2 (E₀ I)).comp I hE₀deriv
      simpa [mul_assoc, mul_comm, mul_left_comm] using hsq.const_add (P ^ 2 * c ^ 2)
    have h2 := h1.sqrt hRad.ne'
    have hval : 2 * E₀ I * Ω₀ / (2 * Real.sqrt (P ^ 2 * c ^ 2 + E₀ I ^ 2)) = Ω₀ * swirlClock V c := by
      rw [hClock]; dsimp only [H, actionPhaseMassShell]; field_simp [hHpos.ne']
    exact h2.congr_deriv hval
  have hFixedV : HasDerivAt (fun I' => lorentzGamma (V / c) * E₀ I') (lorentzGamma (V / c) * Ω₀) I :=
    hE₀deriv.const_mul (lorentzGamma (V / c))
  refine ⟨hHpos, hHP, hVlt, hClock, hGamma, hHI, hFixedV, ?_⟩
  intro hP hΩ heq
  rw [hGamma, hClock] at heq
  have hEq' : H / E₀ I = E₀ I / H := mul_right_cancel₀ hΩ (by linarith)
  have hHsqEq : H ^ 2 = E₀ I ^ 2 := by
    have := (div_eq_div_iff hE₀pos.ne' hHpos.ne').mp hEq'
    nlinarith
  have hPc0 : P ^ 2 * c ^ 2 = 0 := by linarith [hHsq]
  have : P ^ 2 = 0 := (mul_eq_zero.mp hPc0).resolve_right (sq_pos_of_pos hc).ne'
  exact hP (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp this)

/-- **Canon Shape-Extremum & Hessian-Signature Equivalence (`eq:action_phase_shape_extremum_equivalence`):**
For a separable mass-shell Hamiltonian `H(P, q) = √(P² c² + E₀(q)²)` with `E₀(q) > 0`:
1. `∂H/∂q = (E₀/H) ∂E₀/∂q`, so `∂H/∂q = 0 ↔ ∂E₀/∂q = 0`;
2. At any rest-shape extremum `E₀'(q) = 0`, the second derivative equals `(E₀/H) E₀''(q)`,
   strictly preserving positive curvature (`0 < E₀'' ↔ 0 < ∂²H/∂q²`). -/
theorem actionPhaseMassShell_shape_extremum_and_hessian_equivalence
    {c P q E₀' E₀'' : ℝ} {E₀ dE₀ : ℝ → ℝ}
    (hE₀pos : 0 < E₀ q)
    (hd1 : ∀ x, HasDerivAt E₀ (dE₀ x) x)
    (hd1q : dE₀ q = E₀')
    (hd2 : HasDerivAt dE₀ E₀'' q) :
    let H := actionPhaseMassShell c P (E₀ q)
    HasDerivAt (fun x => actionPhaseMassShell c P (E₀ x)) ((E₀ q / H) * E₀') q ∧
    (((E₀ q / H) * E₀' = 0) ↔ E₀' = 0) ∧
    (E₀' = 0 →
      HasDerivAt (fun x => (E₀ x / actionPhaseMassShell c P (E₀ x)) * dE₀ x)
        ((E₀ q / H) * E₀'') q ∧
      (0 < E₀'' ↔ 0 < (E₀ q / H) * E₀'')) := by
  intro H
  have hRad : 0 < P ^ 2 * c ^ 2 + E₀ q ^ 2 := by positivity
  have hHpos : 0 < H := Real.sqrt_pos.mpr hRad
  have hRatioPos : 0 < E₀ q / H := div_pos hE₀pos hHpos
  have hderivAt (x : ℝ) (hx : 0 < P ^ 2 * c ^ 2 + E₀ x ^ 2) :
      HasDerivAt (fun y => actionPhaseMassShell c P (E₀ y))
        ((E₀ x / actionPhaseMassShell c P (E₀ x)) * dE₀ x) x := by
    have h1 : HasDerivAt (fun y => P ^ 2 * c ^ 2 + E₀ y ^ 2) (2 * E₀ x * dE₀ x) x := by
      have hsq := (hasDerivAt_pow 2 (E₀ x)).comp x (hd1 x)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hsq.const_add (P ^ 2 * c ^ 2)
    have h2 := h1.sqrt hx.ne'
    have hHne : Real.sqrt (P ^ 2 * c ^ 2 + E₀ x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hval : 2 * E₀ x * dE₀ x / (2 * Real.sqrt (P ^ 2 * c ^ 2 + E₀ x ^ 2)) =
        (E₀ x / actionPhaseMassShell c P (E₀ x)) * dE₀ x := by
      dsimp only [actionPhaseMassShell]; field_simp [hHne]
    exact h2.congr_deriv hval
  refine ⟨by simpa [hd1q, H] using hderivAt q hRad, ?_, ?_⟩
  · exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hRatioPos.ne', fun h => by rw [h, mul_zero]⟩
  · intro hZero
    have hHq := hderivAt q hRad
    have hRatioDeriv : DifferentiableAt ℝ (fun x => E₀ x / actionPhaseMassShell c P (E₀ x)) q :=
      (hd1 q).differentiableAt.div hHq.differentiableAt hHpos.ne'
    have hprod := hRatioDeriv.hasDerivAt.mul hd2
    have hsimpl :
        deriv (fun x => E₀ x / actionPhaseMassShell c P (E₀ x)) q * dE₀ q +
          (E₀ q / actionPhaseMassShell c P (E₀ q)) * E₀'' = (E₀ q / H) * E₀'' := by
      rw [hd1q, hZero, mul_zero, zero_add]
    refine ⟨hprod.congr_deriv hsimpl, ?_⟩
    constructor
    · intro hpos; exact mul_pos hRatioPos hpos
    · intro hpos; exact pos_of_mul_pos_right hpos hRatioPos.le

end
end SST.Symplectic
