import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SST.Relativity.Rapidity
import SST.ElectronClosure.SpinorConfigurationSpace

/-!
# SST_T084 (Part 1): Full 3+1 Lorentz Group `O(1,3)` / `SO⁺(1,3)`, General 3D Boosts, Thomas–Wigner Non-Commutativity & Operational Radar Monometricity

Extends `SST_T081` (`Minkowski.lean`, `Rapidity.lean`) to the full `3+1` Lorentz group and the
Canon v0.8.36 Research Track Relativity Emergence Ladder (`sec:rt_relativity_emergence_ladder`,
`eq:rt_vortex_atom_radar_coordinates`, `eq:rt_monometricity`):

1. **Minkowski metric matrix `etaMatrix = diag(-1, 1, 1, 1)` & full `O(1,3)` / `SO⁺(1,3)` groups:**
   proves equivalence `IsLorentzMatrix Λ ↔ PreservesMinkowski (Λ.mulVec ·)`, group closure under
   multiplication and exact two-sided inverse `η Λᵀ η`, `det(Λ)² = 1`, `|Λ₀₀| ≥ 1`, closure of
   the restricted orthochronous subgroup `SO⁺(1,3)`, and exact `SO(3)` spatial embedding (`T075`).
2. **General 3D Lorentz boost `boost3DMatrix β` (`‖β‖ < 1`):**
   defined globally without singularity at `β = 0` via `γ² / (γ + 1)`, proved to belong to
   `SO⁺(1,3)` with exact inverse `boost3DMatrix (-β)`, exact reduction to `T081`'s `boost` along
   `x`, and constructive **Thomas–Wigner non-commutativity** of orthogonal boosts.
3. **Relativistic 4-velocity `fourVelocity c v` (`u^μ u_μ = -c²`), operational vortex-atom radar
   coordinates, conformal monometricity (`g_A = Ω² g`), and the `A009` preferred-frame falsifier.**
-/

namespace SST.Relativity

open Matrix Finset
open scoped BigOperators

noncomputable section

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, neg_one_sq, one_mul, neg_mul]
  simp only [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.succAbove (0 : Fin 4) (0 : Fin 3)) = 1 by decide,
    show (Fin.succAbove (0 : Fin 4) (1 : Fin 3)) = 2 by decide,
    show (Fin.succAbove (0 : Fin 4) (2 : Fin 3)) = 3 by decide,
    show (Fin.succAbove (1 : Fin 4) (0 : Fin 3)) = 0 by decide,
    show (Fin.succAbove (1 : Fin 4) (1 : Fin 3)) = 2 by decide,
    show (Fin.succAbove (1 : Fin 4) (2 : Fin 3)) = 3 by decide,
    show (Fin.succAbove (2 : Fin 4) (0 : Fin 3)) = 0 by decide,
    show (Fin.succAbove (2 : Fin 4) (1 : Fin 3)) = 1 by decide,
    show (Fin.succAbove (2 : Fin 4) (2 : Fin 3)) = 3 by decide,
    show (Fin.succAbove (3 : Fin 4) (0 : Fin 3)) = 0 by decide,
    show (Fin.succAbove (3 : Fin 4) (1 : Fin 3)) = 1 by decide,
    show (Fin.succAbove (3 : Fin 4) (2 : Fin 3)) = 2 by decide,
    show ((3 : Fin 4) : ℕ) = 3 by decide]
  ring

/-! ### 1. Minkowski metric matrix `η`, `O(1,3)`, and `SO⁺(1,3)` -/

/-- Minkowski metric matrix `η = diag(-1, 1, 1, 1)` on `Fin 4`. -/
def etaMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1)

/-- Full Lorentz group `O(1,3)` predicate `Λᵀ η Λ = η`. -/
def IsLorentzMatrix (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * etaMatrix * Λ = etaMatrix

/-- Restricted proper orthochronous Lorentz subgroup `SO⁺(1,3)`: `Λ ∈ O(1,3)`, `det Λ = 1`, `Λ₀₀ ≥ 1`. -/
def IsProperOrthochronous (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsLorentzMatrix Λ ∧ Λ.det = 1 ∧ 1 ≤ Λ 0 0

/-- Explicit Lorentz inverse `Λ⁻¹_L = η Λᵀ η`. -/
def lorentzInverse (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  etaMatrix * Λᵀ * etaMatrix

/-- Spatial `SO(3)` embedding `diag(1, R)` into `4 × 4` Lorentz matrices (`T075` link). -/
def spatialRotation4 (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
    | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ => R ⟨i', by omega⟩ ⟨j', by omega⟩

private theorem etaMatrix_props :
    etaMatrixᵀ = etaMatrix ∧ etaMatrix * etaMatrix = 1 ∧ etaMatrix.det = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [etaMatrix]
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [etaMatrix]
  · simp [etaMatrix, Matrix.det_diagonal]

private theorem dotProduct_eta_eq_minkowski (x y : MinkowskiSpace) :
    dotProduct x (etaMatrix.mulVec y) = minkowskiInner x y := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, etaMatrix, minkowskiInner]

private theorem dotProduct_mulVec_transpose_left (A : Matrix (Fin 4) (Fin 4) ℝ)
    (x y : MinkowskiSpace) :
    dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem lorentz_col0_sq {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    Λ 0 0 ^ 2 = 1 + Λ 1 0 ^ 2 + Λ 2 0 ^ 2 + Λ 3 0 ^ 2 := by
  have h00 := congrFun (congrFun hΛ 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four, etaMatrix] at h00
  linarith

private theorem lorentz_row0_sq {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    Λ 0 0 ^ 2 = 1 + Λ 0 1 ^ 2 + Λ 0 2 ^ 2 + Λ 0 3 ^ 2 := by
  -- From `Λ * η * Λᵀ = η` (deduced via `lorentzInverse`)
  have hEta := etaMatrix_props
  have hLeft : lorentzInverse Λ * Λ = 1 := by
    unfold lorentzInverse
    calc
      etaMatrix * Λᵀ * etaMatrix * Λ = etaMatrix * (Λᵀ * etaMatrix * Λ) := by simp [Matrix.mul_assoc]
      _ = etaMatrix * etaMatrix := by rw [hΛ]
      _ = 1 := hEta.2.1
  have hDet : Λ.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hΛ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hEta.2.2] at hd
    nlinarith
  have hDetNe : Λ.det ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hDet; norm_num at hDet
  have hRight : Λ * lorentzInverse Λ = 1 := by
    have hInv : lorentzInverse Λ = Λ⁻¹ := by
      calc
        lorentzInverse Λ = lorentzInverse Λ * (Λ * Λ⁻¹) := by
          rw [Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hDetNe), Matrix.mul_one]
        _ = (lorentzInverse Λ * Λ) * Λ⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = Λ⁻¹ := by rw [hLeft, Matrix.one_mul]
    rw [hInv, Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hDetNe)]
  have hT : Λ * etaMatrix * Λᵀ = etaMatrix := by
    calc
      Λ * etaMatrix * Λᵀ = Λ * (etaMatrix * Λᵀ * etaMatrix) * etaMatrix := by
        simp only [Matrix.mul_assoc, hEta.2.1, Matrix.mul_one]
      _ = (Λ * lorentzInverse Λ) * etaMatrix := by rfl
      _ = etaMatrix := by rw [hRight, Matrix.one_mul]
  have h00 := congrFun (congrFun hT 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four, etaMatrix] at h00
  linarith

/-- **Full `O(1,3)` and `SO⁺(1,3)` Lorentz group structure (`SST_T084` / `T081`):**
1. `Λ ∈ O(1,3) ↔ PreservesMinkowski (Λ.mulVec ·)`;
2. `1 ∈ SO⁺(1,3)` and `O(1,3)` is closed under multiplication and exact two-sided inverse
   `η Λᵀ η` with `(det Λ)² = 1`;
3. `SO⁺(1,3)` is closed under multiplication and inverse;
4. Spatial rotations `R ∈ SO(3)` embed into `SO⁺(1,3)` (`T075` link). -/
theorem lorentzGroup_closure_inverse_and_orthochronous
    (A B Λ : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (IsLorentzMatrix Λ ↔ PreservesMinkowski (fun x => Λ.mulVec x)) ∧
    IsProperOrthochronous (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    (IsLorentzMatrix A → IsLorentzMatrix B → IsLorentzMatrix (A * B)) ∧
    (IsLorentzMatrix Λ →
      lorentzInverse Λ * Λ = 1 ∧
      Λ * lorentzInverse Λ = 1 ∧
      IsLorentzMatrix (lorentzInverse Λ) ∧
      Λ.det ^ 2 = 1) ∧
    (IsProperOrthochronous A → IsProperOrthochronous B → IsProperOrthochronous (A * B)) ∧
    (IsProperOrthochronous Λ → IsProperOrthochronous (lorentzInverse Λ)) ∧
    (Rᵀ * R = 1 → R.det = 1 → IsProperOrthochronous (spatialRotation4 R)) := by
  have hEta := etaMatrix_props
  have hEquiv : IsLorentzMatrix Λ ↔ PreservesMinkowski (fun x => Λ.mulVec x) := by
    constructor
    · intro hΛ x y
      rw [← dotProduct_eta_eq_minkowski, ← dotProduct_eta_eq_minkowski,
        dotProduct_mulVec_transpose_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΛ]
    · intro hP
      ext i j
      have h := hP (Pi.single i 1) (Pi.single j 1)
      rw [← dotProduct_eta_eq_minkowski, ← dotProduct_eta_eq_minkowski,
        dotProduct_mulVec_transpose_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hMul (M N : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsLorentzMatrix M) (hN : IsLorentzMatrix N) :
      IsLorentzMatrix (M * N) := by
    unfold IsLorentzMatrix at hM hN ⊢
    calc
      (M * N)ᵀ * etaMatrix * (M * N) = Nᵀ * (Mᵀ * etaMatrix * M) * N := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Nᵀ * etaMatrix * N := by rw [hM]
      _ = etaMatrix := hN
  have hInvAll (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsLorentzMatrix M) :
      lorentzInverse M * M = 1 ∧ M * lorentzInverse M = 1 ∧
      IsLorentzMatrix (lorentzInverse M) ∧ M.det ^ 2 = 1 := by
    have hLeft : lorentzInverse M * M = 1 := by
      unfold lorentzInverse
      calc
        etaMatrix * Mᵀ * etaMatrix * M = etaMatrix * (Mᵀ * etaMatrix * M) := by simp [Matrix.mul_assoc]
        _ = etaMatrix * etaMatrix := by rw [hM]
        _ = 1 := hEta.2.1
    have hDet : M.det ^ 2 = 1 := by
      have hd := congrArg Matrix.det hM
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hEta.2.2] at hd
      nlinarith
    have hDetNe : M.det ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hDet; norm_num at hDet
    have hRight : M * lorentzInverse M = 1 := by
      have hEq : lorentzInverse M = M⁻¹ := by
        calc
          lorentzInverse M = lorentzInverse M * (M * M⁻¹) := by
            rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hDetNe), Matrix.mul_one]
          _ = (lorentzInverse M * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = M⁻¹ := by rw [hLeft, Matrix.one_mul]
      rw [hEq, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hDetNe)]
    have hInvL : IsLorentzMatrix (lorentzInverse M) := by
      unfold IsLorentzMatrix lorentzInverse
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hEta.1]
      have hStep : etaMatrix * (M * etaMatrix) * etaMatrix * (etaMatrix * Mᵀ * etaMatrix) =
          etaMatrix * (M * lorentzInverse M) := by
        unfold lorentzInverse
        simp only [Matrix.mul_assoc, hEta.2.1, Matrix.mul_one]
      rw [hStep, hRight, Matrix.mul_one]
    exact ⟨hLeft, hRight, hInvL, hDet⟩
  refine ⟨hEquiv, ⟨by unfold IsLorentzMatrix; simp, Matrix.det_one, by simp⟩,
    hMul A B, hInvAll Λ, ?_, ?_, ?_⟩
  · intro ⟨hAL, hAdet, hA00⟩ ⟨hBL, hBdet, hB00⟩
    refine ⟨hMul A B hAL hBL, by rw [Matrix.det_mul, hAdet, hBdet, mul_one], ?_⟩
    have hArow := lorentz_row0_sq hAL
    have hBcol := lorentz_col0_sq hBL
    have hCS : (A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0) ^ 2 ≤
        (A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2) * (B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2) := by
      nlinarith [sq_nonneg (A 0 1 * B 2 0 - A 0 2 * B 1 0),
        sq_nonneg (A 0 1 * B 3 0 - A 0 3 * B 1 0),
        sq_nonneg (A 0 2 * B 3 0 - A 0 3 * B 2 0)]
    have hCrossSq : (A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0) ^ 2 ≤
        (A 0 0 ^ 2 - 1) * (B 0 0 ^ 2 - 1) := by nlinarith
    have hProdGt : (A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0) ^ 2 ≤
        (A 0 0 * B 0 0 - 1) ^ 2 := by
      nlinarith [sq_nonneg (A 0 0 - B 0 0)]
    have h00_eq : (A * B) 0 0 =
        A 0 0 * B 0 0 + (A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0) := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]; ring
    have hAB_ge : 1 ≤ A 0 0 * B 0 0 := by nlinarith
    have hAbs : -(A 0 0 * B 0 0 - 1) ≤ A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0 := by
      nlinarith [sq_nonneg (A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 0 3 * B 3 0 + (A 0 0 * B 0 0 - 1))]
    linarith
  · intro ⟨hL, hDet, h00⟩
    obtain ⟨_, _, hInvL, _⟩ := hInvAll Λ hL
    refine ⟨hInvL, ?_, ?_⟩
    · unfold lorentzInverse
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hEta.2.2, hDet]; ring
    · have hEq : lorentzInverse Λ 0 0 = Λ 0 0 := by
        simp [lorentzInverse, Matrix.mul_apply, Fin.sum_univ_four, etaMatrix]
      linarith
  · intro hRtR hRdet
    refine ⟨?_, ?_, by simp [spatialRotation4]⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, etaMatrix,
        Matrix.diagonal_apply]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl
      · simp [spatialRotation4]
      · simp [spatialRotation4]
      · simp [spatialRotation4]
      · simp [spatialRotation4]
      · simp [spatialRotation4]
      · have h := congrFun (congrFun hRtR 0) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · have h := congrFun (congrFun hRtR 0) 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · have h := congrFun (congrFun hRtR 0) 2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · simp [spatialRotation4]
      · have h := congrFun (congrFun hRtR 1) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · have h := congrFun (congrFun hRtR 1) 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · have h := congrFun (congrFun hRtR 1) 2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · simp [spatialRotation4]
      · have h := congrFun (congrFun hRtR 2) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · have h := congrFun (congrFun hRtR 2) 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
      · have h := congrFun (congrFun hRtR 2) 2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] at h
        simpa [spatialRotation4] using h
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have hSub : (spatialRotation4 R).submatrix Fin.succ Fin.succ = R := by
        ext a b; rcases fin3_cases a with rfl | rfl | rfl <;>
          rcases fin3_cases b with rfl | rfl | rfl <;> rfl
      simp [spatialRotation4, hSub, hRdet]

/-! ### 2. General 3D Lorentz boost, `T081` reduction & Thomas–Wigner non-commutativity -/

/-- Squared norm `‖β‖² = β₀² + β₁² + β₂²` of a 3D velocity parameter `β : Fin 3 → ℝ`. -/
def betaSq3 (β : Fin 3 → ℝ) : ℝ :=
  β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2

/-- 3D Lorentz factor `γ(β) = 1 / √(1 - ‖β‖²)`. -/
def lorentzGamma3 (β : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (1 - betaSq3 β))⁻¹

/-- General 3D pure Lorentz boost matrix `B(β)` (globally smooth at `β = 0` via `γ² / (γ + 1)`). -/
def boost3DMatrix (β : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let γ := lorentzGamma3 β
  let α := γ ^ 2 / (γ + 1)
  ![![γ, -γ * β 0, -γ * β 1, -γ * β 2],
    ![-γ * β 0, 1 + α * β 0 * β 0, α * β 0 * β 1, α * β 0 * β 2],
    ![-γ * β 1, α * β 1 * β 0, 1 + α * β 1 * β 1, α * β 1 * β 2],
    ![-γ * β 2, α * β 2 * β 0, α * β 2 * β 1, 1 + α * β 2 * β 2]]

private theorem boost3D_isLorentz_and_det (β : Fin 3 → ℝ) (hβ : betaSq3 β < 1) :
    IsProperOrthochronous (boost3DMatrix β) ∧ boost3DMatrix (-β) * boost3DMatrix β = 1 := by
  have h1m : 0 < 1 - betaSq3 β := sub_pos.mpr hβ
  have hSq : 0 ≤ betaSq3 β := by unfold betaSq3; positivity
  have hRtPos : 0 < Real.sqrt (1 - betaSq3 β) := Real.sqrt_pos.mpr h1m
  have hRtLe : Real.sqrt (1 - betaSq3 β) ≤ 1 := by
    calc Real.sqrt (1 - betaSq3 β) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one
  set γ := lorentzGamma3 β with hγ_def
  have hγ_ge : 1 ≤ γ := by
    rw [hγ_def, lorentzGamma3, one_le_inv₀ hRtPos]; exact hRtLe
  have hγ_pos : 0 < γ := by linarith
  have hγp1 : γ + 1 ≠ 0 := by linarith
  have hγsq : γ ^ 2 * (1 - betaSq3 β) = 1 := by
    rw [hγ_def, lorentzGamma3, inv_pow, Real.sq_sqrt h1m.le, inv_mul_cancel₀ h1m.ne']
  have hPoly : γ ^ 2 * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) = γ ^ 2 - 1 := by
    unfold betaSq3 at hγsq; linarith
  set α := γ ^ 2 / (γ + 1) with hα_def
  have hαMul : α * (γ + 1) = γ ^ 2 := by rw [hα_def]; field_simp [hγp1]
  have hAlphaBeta : α * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) = γ - 1 := by
    rw [hα_def]; field_simp [hγp1]; linarith
  have hQuadCoeff : -γ ^ 2 + 2 * α + α ^ 2 * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) = 0 := by
    linear_combination α * hAlphaBeta + hαMul
  set B : Matrix (Fin 4) (Fin 4) ℝ := boost3DMatrix β with hB_def
  have hB00 : B 0 0 = γ := by simp [hB_def, boost3DMatrix, ← hγ_def]
  have hB01 : B 0 1 = -(γ * β 0) := by simp [hB_def, boost3DMatrix, ← hγ_def]
  have hB02 : B 0 2 = -(γ * β 1) := by simp [hB_def, boost3DMatrix, ← hγ_def]
  have hB03 : B 0 3 = -(γ * β 2) := by simp [hB_def, boost3DMatrix, ← hγ_def]
  have hB10 : B 1 0 = -(γ * β 0) := by simp [hB_def, boost3DMatrix, ← hγ_def]
  have hB11 : B 1 1 = 1 + α * β 0 * β 0 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB12 : B 1 2 = α * β 0 * β 1 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB13 : B 1 3 = α * β 0 * β 2 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB20 : B 2 0 = -(γ * β 1) := by simp [hB_def, boost3DMatrix, ← hγ_def]
  have hB21 : B 2 1 = α * β 1 * β 0 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB22 : B 2 2 = 1 + α * β 1 * β 1 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB23 : B 2 3 = α * β 1 * β 2 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB30 : B 3 0 = -(γ * β 2) := by simp [hB_def, boost3DMatrix, ← hγ_def]
  have hB31 : B 3 1 = α * β 2 * β 0 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB32 : B 3 2 = α * β 2 * β 1 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hB33 : B 3 3 = 1 + α * β 2 * β 2 := by simp [hB_def, boost3DMatrix, ← hγ_def, ← hα_def]
  have hLorentz : IsLorentzMatrix B := by
    unfold IsLorentzMatrix
    ext i j
    have hEntry : (Bᵀ * etaMatrix * B) i j =
        -(B 0 i * B 0 j) + B 1 i * B 1 j + B 2 i * B 2 j + B 3 i * B 3 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four, etaMatrix]
    rw [hEntry]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [hB00, hB01, hB02, hB03, hB10, hB11, hB12, hB13, hB20, hB21, hB22, hB23,
        hB30, hB31, hB32, hB33, etaMatrix, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
    · linear_combination hPoly
    · linear_combination -γ * β 0 * hAlphaBeta
    · linear_combination -γ * β 1 * hAlphaBeta
    · linear_combination -γ * β 2 * hAlphaBeta
    · linear_combination -γ * β 0 * hAlphaBeta
    · linear_combination β 0 * β 0 * hQuadCoeff
    · linear_combination β 0 * β 1 * hQuadCoeff
    · linear_combination β 0 * β 2 * hQuadCoeff
    · linear_combination -γ * β 1 * hAlphaBeta
    · linear_combination β 1 * β 0 * hQuadCoeff
    · linear_combination β 1 * β 1 * hQuadCoeff
    · linear_combination β 1 * β 2 * hQuadCoeff
    · linear_combination -γ * β 2 * hAlphaBeta
    · linear_combination β 2 * β 0 * hQuadCoeff
    · linear_combination β 2 * β 1 * hQuadCoeff
    · linear_combination β 2 * β 2 * hQuadCoeff
  have hInv : boost3DMatrix (-β) * B = 1 := by
    have hNegSq : betaSq3 (-β) = betaSq3 β := by unfold betaSq3; simp
    have hNegG : lorentzGamma3 (-β) = γ := by rw [hγ_def]; unfold lorentzGamma3; rw [hNegSq]
    have hEq : boost3DMatrix (-β) = lorentzInverse B := by
      ext i j
      have hInvEntry : lorentzInverse B i j =
          (if i = 0 then (-1 : ℝ) else 1) * B j i * (if j = 0 then (-1 : ℝ) else 1) := by
        simp [lorentzInverse, Matrix.mul_apply, Fin.sum_univ_four, etaMatrix]
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp
      rw [hInvEntry]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp only [boost3DMatrix, hNegG, ← hα_def, hB00, hB01, hB02, hB03, hB10, hB11, hB12, hB13,
          hB20, hB21, hB22, hB23, hB30, hB31, hB32, hB33, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte] <;> ring
    rw [hEq]
    exact (lorentzGroup_closure_inverse_and_orthochronous 1 1 B 1).2.2.2.1 hLorentz |>.1
  have hDet1 : B.det = 1 := by
    have hExp : B.det =
        γ * (1 + α * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2)) -
        γ ^ 2 * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) := by
      rw [det_fin4 B, hB00, hB01, hB02, hB03, hB10, hB11, hB12, hB13,
        hB20, hB21, hB22, hB23, hB30, hB31, hB32, hB33]
      ring
    rw [hExp, hAlphaBeta, hPoly]
    ring
  exact ⟨⟨hLorentz, hDet1, by simpa [hB_def, boost3DMatrix] using hγ_ge⟩, hInv⟩

/-- **General 3D boost in `SO⁺(1,3)`, exact inverse, `T081` reduction & Thomas–Wigner non-commutativity (`SST_T084`):**
1. For every `‖β‖² < 1`, `boost3DMatrix β ∈ SO⁺(1,3)` and `boost3DMatrix (-β)` is its exact inverse;
2. Along `x` (`β = ![β_x, 0, 0]`, `|β_x| < 1`), `(boost3DMatrix β).mulVec v = boost β_x v` (`T081`);
3. **Thomas–Wigner non-commutativity:** orthogonal boosts `β₁ = ![3/5, 0, 0]` and `β₂ = ![0, 3/5, 0]`
   do not commute (`B(β₁) B(β₂) ≠ B(β₂) B(β₁)`). -/
theorem boost3D_lorentz_reduces_to_t081_and_thomas_wigner
    (β : Fin 3 → ℝ) (hβ : betaSq3 β < 1) (βx : ℝ) (hβx : |βx| < 1) (v : MinkowskiSpace) :
    IsProperOrthochronous (boost3DMatrix β) ∧
    boost3DMatrix (-β) * boost3DMatrix β = 1 ∧
    (boost3DMatrix ![βx, 0, 0]).mulVec v = boost βx v ∧
    boost3DMatrix ![3 / 5, 0, 0] * boost3DMatrix ![0, 3 / 5, 0] ≠
      boost3DMatrix ![0, 3 / 5, 0] * boost3DMatrix ![3 / 5, 0, 0] := by
  obtain ⟨hSO, hInv⟩ := boost3D_isLorentz_and_det β hβ
  refine ⟨hSO, hInv, ?_, ?_⟩
  · have hgx : lorentzGamma3 ![βx, 0, 0] = lorentzGamma βx := by
      unfold lorentzGamma3 lorentzGamma betaSq3; simp
    have h1mx : 0 < 1 - βx ^ 2 := one_sub_sq_pos_of_abs_lt_one hβx
    have hgx_pos : 0 < lorentzGamma βx := lorentzGamma_pos hβx
    have hgx_sq : lorentzGamma βx ^ 2 * (1 - βx ^ 2) = 1 := by
      rw [lorentzGamma_sq hβx, inv_mul_cancel₀ h1mx.ne']
    have h1a : 1 + lorentzGamma βx ^ 2 / (lorentzGamma βx + 1) * βx * βx = lorentzGamma βx := by
      have hp1 : lorentzGamma βx + 1 ≠ 0 := by linarith
      field_simp [hp1]; nlinarith
    ext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boost3DMatrix, hgx, boost, h1a] <;> ring
  · intro hComm
    have hEntry := congrFun (congrFun hComm 1) 2
    have hg1 : lorentzGamma3 ![3 / 5, 0, 0] = 5 / 4 := by
      unfold lorentzGamma3 betaSq3
      have : (1 - ((3 / 5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2)) = (4 / 5) ^ 2 := by norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [this, Real.sqrt_sq (by norm_num)]; norm_num
    have hg2 : lorentzGamma3 ![0, 3 / 5, 0] = 5 / 4 := by
      unfold lorentzGamma3 betaSq3
      have : (1 - ((0 : ℝ) ^ 2 + (3 / 5) ^ 2 + 0 ^ 2)) = (4 / 5) ^ 2 := by norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [this, Real.sqrt_sq (by norm_num)]; norm_num
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four] at hEntry
    simp only [boost3DMatrix, hg1, hg2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hEntry
    norm_num at hEntry

/-! ### 3. Relativistic 4-velocity, operational radar coordinates, monometricity & `A009` falsifier -/

/-- Relativistic 4-velocity `u^μ = γ(v/c) (c, v₀, v₁, v₂)` on `MinkowskiSpace`. -/
def fourVelocity (c : ℝ) (v : Fin 3 → ℝ) : MinkowskiSpace :=
  let β : Fin 3 → ℝ := fun i => v i / c
  let γ := lorentzGamma3 β
  ![γ * c, γ * v 0, γ * v 1, γ * v 2]

/-- **4-velocity normalization `u^μ u_μ = -c²` and `O(1,3)` invariance (`SST_T084`):** -/
theorem fourVelocity_minkowski_norm_and_lorentz_invariant
    {c : ℝ} (hc : 0 < c) {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < c ^ 2)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    minkowskiInner (fourVelocity c v) (fourVelocity c v) = -(c ^ 2) ∧
    minkowskiInner (Λ.mulVec (fourVelocity c v)) (Λ.mulVec (fourVelocity c v)) = -(c ^ 2) := by
  have hβ : betaSq3 (fun i => v i / c) < 1 := by
    unfold betaSq3
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_lt_one (sq_pos_of_pos hc)]
    exact hv
  have h1m : 0 < 1 - betaSq3 (fun i => v i / c) := sub_pos.mpr hβ
  have hγsq : lorentzGamma3 (fun i => v i / c) ^ 2 * (1 - betaSq3 (fun i => v i / c)) = 1 := by
    unfold lorentzGamma3
    rw [inv_pow, Real.sq_sqrt h1m.le, inv_mul_cancel₀ h1m.ne']
  have hNorm : minkowskiInner (fourVelocity c v) (fourVelocity c v) = -(c ^ 2) := by
    unfold minkowskiInner fourVelocity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hFactor : -(lorentzGamma3 (fun i => v i / c) * c * (lorentzGamma3 (fun i => v i / c) * c)) +
        lorentzGamma3 (fun i => v i / c) * v 0 * (lorentzGamma3 (fun i => v i / c) * v 0) +
        lorentzGamma3 (fun i => v i / c) * v 1 * (lorentzGamma3 (fun i => v i / c) * v 1) +
        lorentzGamma3 (fun i => v i / c) * v 2 * (lorentzGamma3 (fun i => v i / c) * v 2) =
        -(c ^ 2) * (lorentzGamma3 (fun i => v i / c) ^ 2 * (1 - betaSq3 (fun i => v i / c))) := by
      unfold betaSq3; field_simp [hc.ne']; ring
    rw [hFactor, hγsq, mul_one]
  refine ⟨hNorm, ?_⟩
  have hP := (lorentzGroup_closure_inverse_and_orthochronous 1 1 Λ 1).1.mp hΛ
  rw [hP, hNorm]

/-- Operational vortex-atom radar time `t_A = ½ (τ_recv + τ_emit)` (`eq:rt_vortex_atom_radar_coordinates`). -/
def radarTime (τ_emit τ_recv : ℝ) : ℝ := (τ_recv + τ_emit) / 2

/-- Operational vortex-atom radar distance `ℓ_A = (c / 2)(τ_recv - τ_emit)`. -/
def radarDistance (c τ_emit τ_recv : ℝ) : ℝ := (c / 2) * (τ_recv - τ_emit)

/-- Measured two-way signal speed `c_A^(2w) = 2 ℓ / Δτ` (`eq:rt_vortex_atom_two_way_speed`). -/
def twoWayRadarSpeed (ℓ Δτ : ℝ) : ℝ := 2 * ℓ / Δτ

/-- Dimensionful 1+1 Alice–Bob Lorentz coordinate map (`eq:rt_alice_bob_lorentz_map`). -/
def aliceBobLorentzMap (c u_AB t_A x_A : ℝ) : ℝ × ℝ :=
  let β := u_AB / c
  let γ := lorentzGamma β
  (γ * (t_A - (u_AB / c ^ 2) * x_A), γ * (x_A - u_AB * t_A))

/-- **Operational radar coordinates, Alice–Bob interval invariance, conformal monometricity
(`eq:rt_monometricity`) & `A009` preferred-frame falsifier (`SST_T084`):**
1. For any emission/reception pair `τ_emit < τ_recv`, `twoWayRadarSpeed` identically recovers `c`;
2. The dimensionful Alice–Bob map preserves `-c² t² + x²` identically for `|u_AB| < c`;
3. Conformal metric rescaling `g_A = Ω² g` (`Ω ≠ 0`) preserves every null covector cone
   `kᵀ g_A k = 0 ↔ kᵀ g k = 0` (monometricity);
4. **`A009` Preferred-Frame Falsifier:** any linear substrate-velocity residual `κ_pf (u_A + u_B)`
   with `κ_pf ≠ 0` is nonzero at nonzero common substrate drift `u_A = u_B ≠ 0` even when relative
   velocity `u_A - u_B = 0`. -/
theorem operational_radar_monometricity_and_a009_falsifier
    {c τ_emit τ_recv u_AB t_A x_A Ω κ_pf u_sub : ℝ}
    (hc : 0 < c) (hτ : τ_emit < τ_recv) (hu : |u_AB| < c) (hΩ : Ω ≠ 0)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) :
    twoWayRadarSpeed (radarDistance c τ_emit τ_recv) (τ_recv - τ_emit) = c ∧
    -(c ^ 2) * (aliceBobLorentzMap c u_AB t_A x_A).1 ^ 2 +
        (aliceBobLorentzMap c u_AB t_A x_A).2 ^ 2 = -(c ^ 2) * t_A ^ 2 + x_A ^ 2 ∧
    (dotProduct k ((Ω ^ 2 • g).mulVec k) = 0 ↔ dotProduct k (g.mulVec k) = 0) ∧
    (κ_pf ≠ 0 → u_sub ≠ 0 → u_sub - u_sub = 0 ∧ κ_pf * (u_sub + u_sub) ≠ 0) := by
  have hdt : τ_recv - τ_emit ≠ 0 := sub_ne_zero.mpr hτ.ne'
  have hβ : |u_AB / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]; exact hu
  have h1m : 0 < 1 - (u_AB / c) ^ 2 := one_sub_sq_pos_of_abs_lt_one hβ
  have hγsq : lorentzGamma (u_AB / c) ^ 2 * (1 - (u_AB / c) ^ 2) = 1 := by
    rw [lorentzGamma_sq hβ, inv_mul_cancel₀ h1m.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold twoWayRadarSpeed radarDistance; field_simp [hdt]
  · unfold aliceBobLorentzMap
    have hFactor :
        -(c ^ 2) * (lorentzGamma (u_AB / c) * (t_A - u_AB / c ^ 2 * x_A)) ^ 2 +
          (lorentzGamma (u_AB / c) * (x_A - u_AB * t_A)) ^ 2 =
        (lorentzGamma (u_AB / c) ^ 2 * (1 - (u_AB / c) ^ 2)) * (-(c ^ 2) * t_A ^ 2 + x_A ^ 2) := by
      field_simp [hc.ne']; ring
    rw [hFactor, hγsq, one_mul]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero]
    have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
    exact ⟨fun h => h.resolve_left hΩ2, fun h => Or.inr h⟩
  · intro hκ hu_sub
    exact ⟨sub_self u_sub, mul_ne_zero hκ fun h => hu_sub (by linarith)⟩

end
end SST.Relativity
