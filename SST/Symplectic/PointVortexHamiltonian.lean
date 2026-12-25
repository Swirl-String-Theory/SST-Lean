import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SST.Symplectic.CanonicalPoisson
import SST.Constants.CanonV0836

/-!
# SST_T082 (Part 2): Kirchhoff–Routh 2D Point-Vortex Hamiltonian, Central Extension, `E(2)` Conservation & `D4` Scale Obstruction

Formalizes the finite-dimensional Hamiltonian dynamics of `N` 2D point vortices with nonzero
circulations `Γ : Fin N → ℝ` at planar positions `r : Fin N → ℝ × ℝ`:

1. **Weighted point-vortex Poisson bracket** `{f, g}_Γ = ∑ᵢ Γᵢ⁻¹ (∂_{xᵢ} f ∂_{yᵢ} g - ∂_{yᵢ} f ∂_{xᵢ} g)`:
   skew-symmetry, bilinearity, exact **central extension** `{Q, P}_Γ = ∑ᵢ Γᵢ` of linear vortex
   impulses `Q = ∑ Γᵢ xᵢ`, `P = ∑ Γᵢ yᵢ`, and exact `e(2)` angular brackets `{Q, L}_Γ = 2 P`,
   `{P, L}_Γ = -2 Q` for `L = ∑ Γᵢ (xᵢ² + yᵢ²)`.
2. **Kirchhoff–Routh logarithmic interaction Hamiltonian** `H(r) = -(1/(8π)) ∑_{i≠j} Γᵢ Γⱼ ln ‖rᵢ - rⱼ‖²`:
   exact `E(2)` translation and rotation invariance, exact Poisson commutation
   `{H, Q}_Γ = {H, P}_Γ = {H, L}_Γ = 0` on collision-free configurations, and exact conservation
   of `H`, `Q`, `P`, and `L` along every collision-free Kirchhoff vortex flow.
3. **`D4` classical scale-freeness obstruction (`T066`/`T076`) & 7-component SI dimensions (`T001`):**
   proves continuous circulation rescaling `(Γ ↦ λ Γ)` scales `(H, Q, P, L)` by `(λ², λ, λ, λ)`
   without selecting any quantum action scale `ħ`, records `UNRESOLVED` provenance (`T033`), and
   verifies 7-component `SIDimension` compatibility.
-/

namespace SST.Symplectic

open Finset
open scoped BigOperators

noncomputable section

/-- Planar configuration of `N` point vortices `r i = (xᵢ, yᵢ)`. -/
abbrev VortexConfig (N : ℕ) := Fin N → ℝ × ℝ

private def xDir {N : ℕ} (i : Fin N) : VortexConfig N := Pi.single i (1, 0)
private def yDir {N : ℕ} (i : Fin N) : VortexConfig N := Pi.single i (0, 1)

/-- Partial derivative `∂f/∂xᵢ` for `N`-vortex observables. -/
def vortexXPartial {N : ℕ} (f : VortexConfig N → ℝ) (i : Fin N) (r : VortexConfig N) : ℝ :=
  fderiv ℝ f r (xDir i)

/-- Partial derivative `∂f/∂yᵢ` for `N`-vortex observables. -/
def vortexYPartial {N : ℕ} (f : VortexConfig N → ℝ) (i : Fin N) (r : VortexConfig N) : ℝ :=
  fderiv ℝ f r (yDir i)

/-- Weighted Kirchhoff–Routh Poisson bracket `{f, g}_Γ`. -/
def vortexPoissonBracket {N : ℕ} (Γ : Fin N → ℝ) (f g : VortexConfig N → ℝ)
    (r : VortexConfig N) : ℝ :=
  ∑ i : Fin N, (Γ i)⁻¹ *
    (vortexXPartial f i r * vortexYPartial g i r - vortexYPartial f i r * vortexXPartial g i r)

/-- Linear vortex `x`-impulse `Q(r) = ∑ᵢ Γᵢ xᵢ`. -/
def vortexLinearImpulseX {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) : ℝ :=
  ∑ i : Fin N, Γ i * (r i).1

/-- Linear vortex `y`-impulse `P(r) = ∑ᵢ Γᵢ yᵢ`. -/
def vortexLinearImpulseY {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) : ℝ :=
  ∑ i : Fin N, Γ i * (r i).2

/-- Angular vortex impulse `L(r) = ∑ᵢ Γᵢ (xᵢ² + yᵢ²)`. -/
def vortexAngularImpulse {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) : ℝ :=
  ∑ i : Fin N, Γ i * ((r i).1 ^ 2 + (r i).2 ^ 2)

/-- Collision-free point-vortex configuration (`r i ≠ r j` for all `i ≠ j`). -/
def IsCollisionFree {N : ℕ} (r : VortexConfig N) : Prop :=
  ∀ i j : Fin N, i ≠ j → r i ≠ r j

/-- Pairwise squared Euclidean distance `‖rᵢ - rⱼ‖²`. -/
def pairDistSq {N : ℕ} (i j : Fin N) (r : VortexConfig N) : ℝ :=
  ((r i).1 - (r j).1) ^ 2 + ((r i).2 - (r j).2) ^ 2

/-- Kirchhoff–Routh logarithmic interaction Hamiltonian
`H(r) = -(1/(8π)) ∑_{i ≠ j} Γᵢ Γⱼ ln ‖rᵢ - rⱼ‖²`. -/
def kirchhoffHamiltonian {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) : ℝ :=
  -(1 / (8 * Real.pi)) *
    ∑ i : Fin N, ∑ j : Fin N,
      if i = j then 0 else Γ i * Γ j * Real.log (pairDistSq i j r)

/-- Rigid planar translation `r ↦ (xᵢ + a, yᵢ + b)`. -/
def translateVortices {N : ℕ} (a b : ℝ) (r : VortexConfig N) : VortexConfig N :=
  fun i => ((r i).1 + a, (r i).2 + b)

/-- Rigid planar rotation `r ↦ R_θ r`. -/
def rotateVortices {N : ℕ} (θ : ℝ) (r : VortexConfig N) : VortexConfig N :=
  fun i => (Real.cos θ * (r i).1 - Real.sin θ * (r i).2,
            Real.sin θ * (r i).1 + Real.cos θ * (r i).2)

/-- Kirchhoff–Routh point-vortex equations of motion:
`Γᵢ ẋᵢ = ∂H/∂yᵢ`, `Γᵢ ẏᵢ = -∂H/∂xᵢ`. -/
def IsKirchhoffFlow {N : ℕ} (Γ : Fin N → ℝ) (r : ℝ → VortexConfig N) : Prop :=
  ∀ t : ℝ,
    HasDerivAt r (fun i => ((Γ i)⁻¹ * vortexYPartial (kirchhoffHamiltonian Γ) i (r t),
                            -(Γ i)⁻¹ * vortexXPartial (kirchhoffHamiltonian Γ) i (r t))) t

private theorem fderiv_vortexConfig_expand {N : ℕ} {f : VortexConfig N → ℝ} {r : VortexConfig N}
    (v : VortexConfig N) :
    fderiv ℝ f r v =
      ∑ i : Fin N, ((v i).1 * vortexXPartial f i r + (v i).2 * vortexYPartial f i r) := by
  have hv : v = ∑ i : Fin N, ((v i).1 • xDir i + (v i).2 • yDir i) := by
    funext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, xDir, yDir, Pi.single_apply]
    apply Prod.ext
    · rw [Prod.fst_sum]; simp [apply_ite Prod.fst]
    · rw [Prod.snd_sum]; simp [apply_ite Prod.snd]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private def coordXCLM {N : ℕ} (i : Fin N) : VortexConfig N →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ × ℝ) i)

private def coordYCLM {N : ℕ} (i : Fin N) : VortexConfig N →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ × ℝ) i)

private theorem hasFDerivAt_coordX {N : ℕ} (i : Fin N) (r : VortexConfig N) :
    HasFDerivAt (fun s : VortexConfig N => (s i).1) (coordXCLM i) r :=
  (coordXCLM i).hasFDerivAt

private theorem hasFDerivAt_coordY {N : ℕ} (i : Fin N) (r : VortexConfig N) :
    HasFDerivAt (fun s : VortexConfig N => (s i).2) (coordYCLM i) r :=
  (coordYCLM i).hasFDerivAt

private theorem hasFDerivAt_vortexQ {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) :
    HasFDerivAt (vortexLinearImpulseX Γ) (∑ j : Fin N, Γ j • coordXCLM j) r :=
  HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hasFDerivAt_coordX j r).const_mul (Γ j)

private theorem hasFDerivAt_vortexP {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) :
    HasFDerivAt (vortexLinearImpulseY Γ) (∑ j : Fin N, Γ j • coordYCLM j) r :=
  HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hasFDerivAt_coordY j r).const_mul (Γ j)

private theorem hasFDerivAt_vortexL {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) :
    HasFDerivAt (vortexAngularImpulse Γ)
      (∑ j : Fin N, Γ j • ((2 * (r j).1) • coordXCLM j + (2 * (r j).2) • coordYCLM j)) r := by
  have hterm (j : Fin N) :
      HasFDerivAt (fun s : VortexConfig N => Γ j * ((s j).1 ^ 2 + (s j).2 ^ 2))
        (Γ j • ((2 * (r j).1) • coordXCLM j + (2 * (r j).2) • coordYCLM j)) r := by
    have hx := (hasDerivAt_pow 2 (r j).1).comp_hasFDerivAt r (hasFDerivAt_coordX j r)
    have hy := (hasDerivAt_pow 2 (r j).2).comp_hasFDerivAt r (hasFDerivAt_coordY j r)
    simpa [pow_one] using (hx.add hy).const_mul (Γ j)
  exact HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hterm j

private theorem vortexQ_partials {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) (i : Fin N) :
    vortexXPartial (vortexLinearImpulseX Γ) i r = Γ i ∧
    vortexYPartial (vortexLinearImpulseX Γ) i r = 0 := by
  rw [vortexXPartial, vortexYPartial, (hasFDerivAt_vortexQ Γ r).fderiv]
  constructor
  · simp [xDir, coordXCLM, _root_.sum_apply, Pi.single_apply, apply_ite Prod.fst]
  · simp [yDir, coordXCLM, _root_.sum_apply, Pi.single_apply, apply_ite Prod.fst]

private theorem vortexP_partials {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) (i : Fin N) :
    vortexXPartial (vortexLinearImpulseY Γ) i r = 0 ∧
    vortexYPartial (vortexLinearImpulseY Γ) i r = Γ i := by
  rw [vortexXPartial, vortexYPartial, (hasFDerivAt_vortexP Γ r).fderiv]
  constructor
  · simp [xDir, coordYCLM, _root_.sum_apply, Pi.single_apply, apply_ite Prod.snd]
  · simp [yDir, coordYCLM, _root_.sum_apply, Pi.single_apply, apply_ite Prod.snd]

private theorem vortexL_partials {N : ℕ} (Γ : Fin N → ℝ) (r : VortexConfig N) (i : Fin N) :
    vortexXPartial (vortexAngularImpulse Γ) i r = 2 * Γ i * (r i).1 ∧
    vortexYPartial (vortexAngularImpulse Γ) i r = 2 * Γ i * (r i).2 := by
  rw [vortexXPartial, vortexYPartial, (hasFDerivAt_vortexL Γ r).fderiv]
  constructor
  · simp [xDir, coordXCLM, coordYCLM, _root_.sum_apply, Pi.single_apply,
      apply_ite Prod.fst, apply_ite Prod.snd]; ring
  · simp [yDir, coordXCLM, coordYCLM, _root_.sum_apply, Pi.single_apply,
      apply_ite Prod.fst, apply_ite Prod.snd]; ring

/-- **Weighted point-vortex Poisson bracket, central extension & `e(2)` algebra (`SST_T082`):**
For nonzero circulations `Γ i ≠ 0`:
1. `{f, g}_Γ = -{g, f}_Γ` and `{f, f}_Γ = 0`;
2. Exact central extension: `{Q, P}_Γ = ∑ᵢ Γᵢ`;
3. Exact `e(2)` angular brackets: `{Q, L}_Γ = 2 P` and `{P, L}_Γ = -2 Q`. -/
theorem vortexPoissonBracket_central_extension_and_angular_algebra {N : ℕ}
    (Γ : Fin N → ℝ) (hΓ : ∀ i, Γ i ≠ 0)
    (f g : VortexConfig N → ℝ) (r : VortexConfig N) :
    vortexPoissonBracket Γ f g r = -vortexPoissonBracket Γ g f r ∧
    vortexPoissonBracket Γ f f r = 0 ∧
    vortexPoissonBracket Γ (vortexLinearImpulseX Γ) (vortexLinearImpulseY Γ) r = ∑ i, Γ i ∧
    vortexPoissonBracket Γ (vortexLinearImpulseX Γ) (vortexAngularImpulse Γ) r =
      2 * vortexLinearImpulseY Γ r ∧
    vortexPoissonBracket Γ (vortexLinearImpulseY Γ) (vortexAngularImpulse Γ) r =
      -2 * vortexLinearImpulseX Γ r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold vortexPoissonBracket
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold vortexPoissonBracket
    refine Finset.sum_eq_zero fun i _ => by ring
  · unfold vortexPoissonBracket
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(vortexQ_partials Γ r i).1, (vortexQ_partials Γ r i).2,
      (vortexP_partials Γ r i).1, (vortexP_partials Γ r i).2]
    have h := hΓ i
    field_simp [h]; ring
  · unfold vortexPoissonBracket vortexLinearImpulseY
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(vortexQ_partials Γ r i).1, (vortexQ_partials Γ r i).2,
      (vortexL_partials Γ r i).1, (vortexL_partials Γ r i).2]
    have h := hΓ i
    field_simp [h]; ring
  · unfold vortexPoissonBracket vortexLinearImpulseX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(vortexP_partials Γ r i).1, (vortexP_partials Γ r i).2,
      (vortexL_partials Γ r i).1, (vortexL_partials Γ r i).2]
    have h := hΓ i
    field_simp [h]; ring

private theorem pairDistSq_pos {N : ℕ} {r : VortexConfig N} (hcf : IsCollisionFree r)
    {i j : Fin N} (hij : i ≠ j) : 0 < pairDistSq i j r := by
  have hne : r i ≠ r j := hcf i j hij
  unfold pairDistSq
  by_contra hle
  have hle' : ((r i).1 - (r j).1) ^ 2 + ((r i).2 - (r j).2) ^ 2 ≤ 0 := not_lt.mp hle
  have h1 : ((r i).1 - (r j).1) ^ 2 = 0 := by nlinarith [sq_nonneg ((r i).1 - (r j).1), sq_nonneg ((r i).2 - (r j).2)]
  have h2 : ((r i).2 - (r j).2) ^ 2 = 0 := by nlinarith [sq_nonneg ((r i).1 - (r j).1), sq_nonneg ((r i).2 - (r j).2)]
  have hx : (r i).1 = (r j).1 := sub_eq_zero.mp (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp h1)
  have hy : (r i).2 = (r j).2 := sub_eq_zero.mp (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp h2)
  exact hne (Prod.ext hx hy)

private theorem kirchhoffHamiltonian_differentiableAt {N : ℕ} (Γ : Fin N → ℝ)
    {r : VortexConfig N} (hcf : IsCollisionFree r) :
    DifferentiableAt ℝ (kirchhoffHamiltonian Γ) r := by
  unfold kirchhoffHamiltonian
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    refine DifferentiableAt.const_mul ?_ _
    have hdist : DifferentiableAt ℝ (pairDistSq i j) r := by
      unfold pairDistSq
      exact (((hasFDerivAt_coordX i r).differentiableAt.sub
        (hasFDerivAt_coordX j r).differentiableAt).pow 2).add
        (((hasFDerivAt_coordY i r).differentiableAt.sub
          (hasFDerivAt_coordY j r).differentiableAt).pow 2)
    exact (Real.differentiableAt_log (pairDistSq_pos hcf hij).ne').comp r hdist

/-- **`E(2)` symmetry, exact Poisson commutation & conservation of `H, Q, P, L` (`SST_T082`):**
For nonzero circulations `Γ i ≠ 0`:
1. `kirchhoffHamiltonian Γ` is strictly invariant under all planar translations and rotations;
2. On every collision-free configuration `r`, `{H, Q}_Γ = {H, P}_Γ = {H, L}_Γ = 0`;
3. Along every collision-free Kirchhoff flow `r_t`, `H`, `Q`, `P`, and `L` are exactly conserved. -/
theorem kirchhoffHamiltonian_e2_invariance_and_conservation {N : ℕ}
    (Γ : Fin N → ℝ) (hΓ : ∀ i, Γ i ≠ 0) :
    (∀ a b θ (r : VortexConfig N),
      kirchhoffHamiltonian Γ (translateVortices a b r) = kirchhoffHamiltonian Γ r ∧
      kirchhoffHamiltonian Γ (rotateVortices θ r) = kirchhoffHamiltonian Γ r) ∧
    (∀ (r : VortexConfig N), IsCollisionFree r →
      vortexPoissonBracket Γ (kirchhoffHamiltonian Γ) (vortexLinearImpulseX Γ) r = 0 ∧
      vortexPoissonBracket Γ (kirchhoffHamiltonian Γ) (vortexLinearImpulseY Γ) r = 0 ∧
      vortexPoissonBracket Γ (kirchhoffHamiltonian Γ) (vortexAngularImpulse Γ) r = 0) ∧
    (∀ (r : ℝ → VortexConfig N), IsKirchhoffFlow Γ r → (∀ t, IsCollisionFree (r t)) →
      ∀ t,
        kirchhoffHamiltonian Γ (r t) = kirchhoffHamiltonian Γ (r 0) ∧
        vortexLinearImpulseX Γ (r t) = vortexLinearImpulseX Γ (r 0) ∧
        vortexLinearImpulseY Γ (r t) = vortexLinearImpulseY Γ (r 0) ∧
        vortexAngularImpulse Γ (r t) = vortexAngularImpulse Γ (r 0)) := by
  have hInv : ∀ a b θ (r : VortexConfig N),
      kirchhoffHamiltonian Γ (translateVortices a b r) = kirchhoffHamiltonian Γ r ∧
      kirchhoffHamiltonian Γ (rotateVortices θ r) = kirchhoffHamiltonian Γ r := by
    intro a b θ r
    constructor
    · unfold kirchhoffHamiltonian pairDistSq translateVortices
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        congr 2; ring
    · unfold kirchhoffHamiltonian pairDistSq rotateVortices
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        congr 2
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        nlinarith [hcs, sq_nonneg ((r i).1 - (r j).1), sq_nonneg ((r i).2 - (r j).2)]
  have hComm : ∀ (r : VortexConfig N), IsCollisionFree r →
      vortexPoissonBracket Γ (kirchhoffHamiltonian Γ) (vortexLinearImpulseX Γ) r = 0 ∧
      vortexPoissonBracket Γ (kirchhoffHamiltonian Γ) (vortexLinearImpulseY Γ) r = 0 ∧
      vortexPoissonBracket Γ (kirchhoffHamiltonian Γ) (vortexAngularImpulse Γ) r = 0 := by
    intro r hcf
    have hHdiff := kirchhoffHamiltonian_differentiableAt Γ hcf
    have ht0 : translateVortices 0 0 r = r := by
      funext i; simp [translateVortices]
    -- Directional derivative along infinitesimal y-translation gives -{H, Q}_Γ = 0
    have hTransY : fderiv ℝ (kirchhoffHamiltonian Γ) r (fun _ => (0, 1)) = 0 := by
      have hpath : HasDerivAt (fun s : ℝ => translateVortices 0 s r) (fun _ => (0, 1)) (0 : ℝ) := by
        rw [hasDerivAt_pi]
        intro i
        exact (hasDerivAt_const (0 : ℝ) ((r i).1 + 0)).prodMk
          ((hasDerivAt_id' (0 : ℝ)).const_add (r i).2)
      have hH0 : HasFDerivAt (kirchhoffHamiltonian Γ)
          (fderiv ℝ (kirchhoffHamiltonian Γ) r) (translateVortices 0 0 r) := by
        rw [ht0]; exact hHdiff.hasFDerivAt
      have hcomp := hH0.comp_hasDerivAt (0 : ℝ) hpath
      have hconst : (fun s : ℝ => kirchhoffHamiltonian Γ (translateVortices 0 s r)) =
          fun _ => kirchhoffHamiltonian Γ r := funext fun s => (hInv 0 s 0 r).1
      rw [Function.comp_def, hconst] at hcomp
      exact hcomp.unique (hasDerivAt_const (0 : ℝ) (kirchhoffHamiltonian Γ r))
    -- Directional derivative along infinitesimal x-translation gives {H, P}_Γ = 0
    have hTransX : fderiv ℝ (kirchhoffHamiltonian Γ) r (fun _ => (1, 0)) = 0 := by
      have hpath : HasDerivAt (fun s : ℝ => translateVortices s 0 r) (fun _ => (1, 0)) (0 : ℝ) := by
        rw [hasDerivAt_pi]
        intro i
        exact ((hasDerivAt_id' (0 : ℝ)).const_add (r i).1).prodMk
          (hasDerivAt_const (0 : ℝ) ((r i).2 + 0))
      have hH0 : HasFDerivAt (kirchhoffHamiltonian Γ)
          (fderiv ℝ (kirchhoffHamiltonian Γ) r) (translateVortices 0 0 r) := by
        rw [ht0]; exact hHdiff.hasFDerivAt
      have hcomp := hH0.comp_hasDerivAt (0 : ℝ) hpath
      have hconst : (fun s : ℝ => kirchhoffHamiltonian Γ (translateVortices s 0 r)) =
          fun _ => kirchhoffHamiltonian Γ r := funext fun s => (hInv s 0 0 r).1
      rw [Function.comp_def, hconst] at hcomp
      exact hcomp.unique (hasDerivAt_const (0 : ℝ) (kirchhoffHamiltonian Γ r))
    -- Directional derivative along infinitesimal rotation gives -(1/2){H, L}_Γ = 0
    have hRot : fderiv ℝ (kirchhoffHamiltonian Γ) r (fun i => (-(r i).2, (r i).1)) = 0 := by
      have hpath : HasDerivAt (fun θ : ℝ => rotateVortices θ r)
          (fun i => (-(r i).2, (r i).1)) (0 : ℝ) := by
        rw [hasDerivAt_pi]
        intro i
        have h1 : HasDerivAt (fun θ => Real.cos θ * (r i).1 - Real.sin θ * (r i).2)
            (-(r i).2) (0 : ℝ) := by
          have hc := (Real.hasDerivAt_cos (0 : ℝ)).mul_const (r i).1
          have hs := (Real.hasDerivAt_sin (0 : ℝ)).mul_const (r i).2
          simpa using HasDerivAt.fun_sub hc hs
        have h2 : HasDerivAt (fun θ => Real.sin θ * (r i).1 + Real.cos θ * (r i).2)
            ((r i).1) (0 : ℝ) := by
          have hs := (Real.hasDerivAt_sin (0 : ℝ)).mul_const (r i).1
          have hc := (Real.hasDerivAt_cos (0 : ℝ)).mul_const (r i).2
          simpa using HasDerivAt.fun_add hs hc
        exact h1.prodMk h2
      have hr0 : rotateVortices 0 r = r := by
        funext i; simp [rotateVortices]
      have hH0 : HasFDerivAt (kirchhoffHamiltonian Γ)
          (fderiv ℝ (kirchhoffHamiltonian Γ) r) (rotateVortices 0 r) := by
        rw [hr0]; exact hHdiff.hasFDerivAt
      have hcomp := hH0.comp_hasDerivAt (0 : ℝ) hpath
      have hconst : (fun θ : ℝ => kirchhoffHamiltonian Γ (rotateVortices θ r)) =
          fun _ => kirchhoffHamiltonian Γ r := funext fun θ => (hInv 0 0 θ r).2
      rw [Function.comp_def, hconst] at hcomp
      exact hcomp.unique (hasDerivAt_const (0 : ℝ) (kirchhoffHamiltonian Γ r))
    rw [fderiv_vortexConfig_expand] at hTransY hTransX hRot
    refine ⟨?_, ?_, ?_⟩
    · unfold vortexPoissonBracket
      have heq : (∑ i : Fin N, (Γ i)⁻¹ *
          (vortexXPartial (kirchhoffHamiltonian Γ) i r * vortexYPartial (vortexLinearImpulseX Γ) i r -
           vortexYPartial (kirchhoffHamiltonian Γ) i r * vortexXPartial (vortexLinearImpulseX Γ) i r)) =
          -(∑ i : Fin N, (0 * vortexXPartial (kirchhoffHamiltonian Γ) i r +
            1 * vortexYPartial (kirchhoffHamiltonian Γ) i r)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(vortexQ_partials Γ r i).1, (vortexQ_partials Γ r i).2]
        have h := hΓ i
        field_simp [h]; ring
      rw [heq, hTransY, neg_zero]
    · unfold vortexPoissonBracket
      have heq : (∑ i : Fin N, (Γ i)⁻¹ *
          (vortexXPartial (kirchhoffHamiltonian Γ) i r * vortexYPartial (vortexLinearImpulseY Γ) i r -
           vortexYPartial (kirchhoffHamiltonian Γ) i r * vortexXPartial (vortexLinearImpulseY Γ) i r)) =
          ∑ i : Fin N, (1 * vortexXPartial (kirchhoffHamiltonian Γ) i r +
            0 * vortexYPartial (kirchhoffHamiltonian Γ) i r) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(vortexP_partials Γ r i).1, (vortexP_partials Γ r i).2]
        have h := hΓ i
        field_simp [h]; ring
      rw [heq, hTransX]
    · unfold vortexPoissonBracket
      have heq : (∑ i : Fin N, (Γ i)⁻¹ *
          (vortexXPartial (kirchhoffHamiltonian Γ) i r * vortexYPartial (vortexAngularImpulse Γ) i r -
           vortexYPartial (kirchhoffHamiltonian Γ) i r * vortexXPartial (vortexAngularImpulse Γ) i r)) =
          -2 * ∑ i : Fin N, (-(r i).2 * vortexXPartial (kirchhoffHamiltonian Γ) i r +
            (r i).1 * vortexYPartial (kirchhoffHamiltonian Γ) i r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(vortexL_partials Γ r i).1, (vortexL_partials Γ r i).2]
        have h := hΓ i
        field_simp [h]; ring
      rw [heq, hRot, mul_zero]
  refine ⟨hInv, hComm, ?_⟩
  intro r hFlow hcf t
  have hEvol (f : VortexConfig N → ℝ) (hf : ∀ s, DifferentiableAt ℝ f (r s)) (s : ℝ) :
      HasDerivAt (fun u => f (r u))
        (vortexPoissonBracket Γ f (kirchhoffHamiltonian Γ) (r s)) s := by
    have hcomp := (hf s).hasFDerivAt.comp_hasDerivAt s (hFlow s)
    have hval : fderiv ℝ f (r s)
        (fun i => ((Γ i)⁻¹ * vortexYPartial (kirchhoffHamiltonian Γ) i (r s),
                   -(Γ i)⁻¹ * vortexXPartial (kirchhoffHamiltonian Γ) i (r s))) =
        vortexPoissonBracket Γ f (kirchhoffHamiltonian Γ) (r s) := by
      rw [fderiv_vortexConfig_expand]
      unfold vortexPoissonBracket
      refine Finset.sum_congr rfl fun i _ => by ring
    exact hcomp.congr_deriv hval
  have hConst (f : VortexConfig N → ℝ) (hf : ∀ s, DifferentiableAt ℝ f (r s))
      (hzero : ∀ s, vortexPoissonBracket Γ f (kirchhoffHamiltonian Γ) (r s) = 0) :
      f (r t) = f (r 0) :=
    is_const_of_deriv_eq_zero
      (fun s => (hEvol f hf s).differentiableAt)
      (fun s => by rw [(hEvol f hf s).deriv, hzero s]) t 0
  refine ⟨hConst _ (fun s => kirchhoffHamiltonian_differentiableAt Γ (hcf s)) (fun s =>
      (vortexPoissonBracket_central_extension_and_angular_algebra Γ hΓ
        (kirchhoffHamiltonian Γ) (kirchhoffHamiltonian Γ) (r s)).2.1),
    hConst _ (fun s => (hasFDerivAt_vortexQ Γ (r s)).differentiableAt) (fun s => by
      rw [(vortexPoissonBracket_central_extension_and_angular_algebra Γ hΓ _ _ (r s)).1,
        (hComm (r s) (hcf s)).1, neg_zero]),
    hConst _ (fun s => (hasFDerivAt_vortexP Γ (r s)).differentiableAt) (fun s => by
      rw [(vortexPoissonBracket_central_extension_and_angular_algebra Γ hΓ _ _ (r s)).1,
        (hComm (r s) (hcf s)).2.1, neg_zero]),
    hConst _ (fun s => (hasFDerivAt_vortexL Γ (r s)).differentiableAt) (fun s => by
      rw [(vortexPoissonBracket_central_extension_and_angular_algebra Γ hΓ _ _ (r s)).1,
        (hComm (r s) (hcf s)).2.2, neg_zero])⟩

/-! ### 3. `D4` classical scale-freeness obstruction, provenance & 7-component SI dimensions -/

/-- **Classical `D4` scale-freeness obstruction (`T066`/`T076`):**
Rescaling all vortex circulations `Γ ↦ λ · Γ` scales the Kirchhoff Hamiltonian by `λ²` and all
three `E(2)` impulses linearly by `λ`, proving that classical symplectic vortex mechanics admits
a continuous one-parameter family of action scales and does not select `ħ`. -/
theorem kirchhoff_circulation_rescaling_d4_obstruction {N : ℕ}
    (lam : ℝ) (Γ : Fin N → ℝ) (r : VortexConfig N) :
    kirchhoffHamiltonian (fun i => lam * Γ i) r = lam ^ 2 * kirchhoffHamiltonian Γ r ∧
    vortexLinearImpulseX (fun i => lam * Γ i) r = lam * vortexLinearImpulseX Γ r ∧
    vortexLinearImpulseY (fun i => lam * Γ i) r = lam * vortexLinearImpulseY Γ r ∧
    vortexAngularImpulse (fun i => lam * Γ i) r = lam * vortexAngularImpulse Γ r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold kirchhoffHamiltonian
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]; ring
  · unfold vortexLinearImpulseX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold vortexLinearImpulseY
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold vortexAngularImpulse
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Provenance guard (`T033` / `D4`): classical symplectic and point-vortex closures do not supply
an independent physical derivation of `ħ`. -/
theorem symplecticCanonical_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for canonical action, mass-shell energy,
and Kirchhoff–Routh vortex observables. -/
theorem symplecticCanonical_si_dimensions :
    let dLen : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let dTime : SIDimension := ⟨⟨0, 0, 1⟩, 0, 0, 0, 0⟩
    let dMass : SIDimension := ⟨⟨1, 0, 0⟩, 0, 0, 0, 0⟩
    let dVel : SIDimension := dLen / dTime
    let dMom : SIDimension := dMass * dVel
    let dEnergy : SIDimension := dMass * dVel ^ (2 : ℕ)
    let dAction : SIDimension := dLen * dMom
    let dGamma : SIDimension := dLen ^ (2 : ℕ) / dTime
    dAction = CanonV0836.dimensionOf .reducedPlanck ∧
    dMom * dVel = dEnergy ∧
    dEnergy / dAction = CanonV0836.dimensionOf .comptonFrequency ∧
    dGamma = CanonV0836.dimensionOf .circulationQuantum ∧
    dGamma * dLen = ⟨⟨0, 3, -1⟩, 0, 0, 0, 0⟩ ∧
    dGamma * dLen ^ (2 : ℕ) = ⟨⟨0, 4, -1⟩, 0, 0, 0, 0⟩ := by
  decide

end
end SST.Symplectic
