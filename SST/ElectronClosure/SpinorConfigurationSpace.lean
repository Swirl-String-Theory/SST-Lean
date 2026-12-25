import SST.ElectronClosure.IndependentFineStructure
import SST.FiniteCore.TorusPoloidalSymmetry
import SST.FiniteCore.TwistClosure.CircularTubeFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# SST_T075: Spinor configuration space (`D6`), `SU(2) → SO(3)` double cover, `2π`/`4π` holonomy, Dirac belt null-homotopy & `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 15 (`T075` / `D6`:
`SpinorConfigurationSpace`, blocked on `D4`) and RC10 Story 07 (`S7`) contracts while linking
directly back to fourteen registered earlier `SST_T0xx` theorem families (`T001`, `T014–T015`,
`T029`, `T033`, `T036`, `T047–T048`, `T054`, `T056–T057`, `T066`, `T069`, `T081`). No physical
spin-½ derivation (`T076`), fermionic exchange proof (`T077`), imposed `ħ / 2`, or physical
closure is claimed:

1. **Exact `SU(2) ≅ S³ → SO(3)` universal double cover.**
   Constructs unit-quaternion spinor multiplication (`spinorMul`, `spinorOne`, `spinorConj`,
   `spinorNormSq`) and the homogeneous 3×3 rotation map `spinorToSO3`, proving associativity,
   Euler's four-square norm multiplicativity, `spinorToSO3 q ∈ SO(3)` (`Rᵀ R = 1` and `det R = 1`),
   exact group homomorphism `R(q r) = R(q) R(r)`, and exact 2-to-1 double-cover kernel
   `R(q) = 1 ↔ q = ±spinorOne` (`spinorToSO3_double_cover_kernel`).
2. **`2π` vs. `4π` spinor holonomy, unique path lifting & explicit Dirac belt null-homotopy.**
   Proves that the axis-rotation path `spinorRotAxis n θ` closes in `SO(3)` at `θ = 2π` while
   reaching `-spinorOne ≠ spinorOne` in `S³`, closes in `S³` at `θ = 4π`, admits an explicit
   continuous basepoint-fixing null-homotopy `diracBeltHomotopy` on `S³` contracting the `4π` loop
   to `spinorOne`, and proves by connectedness/IVT that **no** continuous lift of the `2π` `SO(3)`
   loop to `S³` can close (`twoPi_rotation_loop_unique_lift_open`, certifying nontrivial `2π`
   holonomy in `π₁(SO(3))`).
3. **Direct back-mapping to `T057`, `T047`, `T029`, `T048`, `T069`, and `T081`.**
   Proves exact agreement of `spinorToSO3 (spinorRotAxis e_z θ)` with `T057`'s `torusRotateZ θ`,
   computes the binary cyclic `2 C₃ ≅ ℤ/6ℤ` lift of the `T(2,3)` poloidal sector, matches `T047`'s
   `rotatedNormalCoords` and `tubularJacobian` invariance, separates `T029`'s single-valued `2π`
   Madelung phase from double-valued `4π` spinor phase, embeds `SO(3)` into `T081`'s
   `PreservesMinkowski`, and proves inner-product, cross-product, and `T048` determinant covariance.
4. **Story 15 / RC10 S7 boundary guard (`T014`/`T015`/`T056`/`T066`), `D6` gate & `T001` SI dimensions.**
   Proves that integer self-linking `m - p q ∈ ℤ` never equals a half-integer and Euler helicity
   scales continuously without selecting `ħ / 2`, formalizes the `D6` (`BLOCKED → OPEN`) gate,
   records `UNRESOLVED` provenance (`T033`), and verifies 7-component `SIDimension` homogeneity.
-/

namespace SST

open Matrix Set
open SST.FiniteCore
open SST.FiniteCore.TwistClosure
open scoped InnerProductSpace

noncomputable section

/-! ### 1. Exact `SU(2) ≅ S³ → SO(3)` universal double cover -/

/-- Identity unit spinor `(1, 0, 0, 0) ∈ S³ ⊂ ℝ⁴`. -/
def spinorOne : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Squared Euclidean norm `q₀² + q₁² + q₂² + q₃²` on `ℝ⁴` (`S³` is `spinorNormSq q = 1`). -/
def spinorNormSq (q : Fin 4 → ℝ) : ℝ :=
  q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

/-- Associative Hamilton quaternion / `SU(2)` group product on `ℝ⁴`. -/
def spinorMul (q r : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0 * r 0 - q 1 * r 1 - q 2 * r 2 - q 3 * r 3,
    q 0 * r 1 + q 1 * r 0 + q 2 * r 3 - q 3 * r 2,
    q 0 * r 2 - q 1 * r 3 + q 2 * r 0 + q 3 * r 1,
    q 0 * r 3 + q 1 * r 2 - q 2 * r 1 + q 3 * r 0]

/-- Spinor conjugate `(q₀, -q₁, -q₂, -q₃)` (exact inverse on `S³`). -/
def spinorConj (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, -q 1, -q 2, -q 3]

/-- Homogeneous Cayley–Klein / Rodrigues `3 × 3` rotation matrix `R(q)` associated to `q ∈ ℝ⁴`.
Restricts on `S³` (`spinorNormSq q = 1`) to the universal double cover `SU(2) → SO(3)`. -/
def spinorToSO3 (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3), 2 * (q 1 * q 3 + q 0 * q 2)],
    ![2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 - q 0 * q 1)],
    ![2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]]

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem spinorToSO3_conj (q : Fin 4 → ℝ) :
    spinorToSO3 (spinorConj q) = (spinorToSO3 q)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [spinorToSO3, spinorConj] <;> ring

/-- **Group axioms and Euler four-square multiplicativity on `S³ ≅ SU(2)`:**
`spinorMul` is associative with unit `spinorOne`, multiplicative for `spinorNormSq`, and
inverted by `spinorConj` on the unit 3-sphere `spinorNormSq q = 1`. -/
theorem spinorMul_assoc_unit_and_normSq (q r s : Fin 4 → ℝ) :
    spinorMul (spinorMul q r) s = spinorMul q (spinorMul r s) ∧
    spinorMul spinorOne q = q ∧
    spinorMul q spinorOne = q ∧
    spinorNormSq (spinorMul q r) = spinorNormSq q * spinorNormSq r ∧
    (spinorNormSq q = 1 →
      spinorMul q (spinorConj q) = spinorOne ∧ spinorMul (spinorConj q) q = spinorOne) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [spinorMul] <;> ring
  · funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [spinorMul, spinorOne]
  · funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [spinorMul, spinorOne]
  · simp only [spinorNormSq, spinorMul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · intro hq
    constructor <;>
    · funext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [spinorMul, spinorConj, spinorOne]
      · unfold spinorNormSq at hq; linarith
      · ring
      · ring
      · ring

/-- **Special orthogonality (`spinorToSO3 q ∈ SO(3)`):**
For every unit spinor `spinorNormSq q = 1`, `(spinorToSO3 q)ᵀ * spinorToSO3 q = 1`,
`spinorToSO3 q * (spinorToSO3 q)ᵀ = 1`, and `(spinorToSO3 q).det = 1`. -/
theorem spinorToSO3_mem_SO3 {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1) :
    (spinorToSO3 q)ᵀ * spinorToSO3 q = 1 ∧
    spinorToSO3 q * (spinorToSO3 q)ᵀ = 1 ∧
    (spinorToSO3 q).det = 1 := by
  have hSq : (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 = 1 := by
    unfold spinorNormSq at hq; rw [hq]; norm_num
  have hCube : (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 3 = 1 := by
    unfold spinorNormSq at hq; rw [hq]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij
      rcases fin3_cases i with rfl | rfl | rfl <;>
        (simp [spinorToSO3]; linear_combination hSq)
    · rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        first | contradiction | (simp [spinorToSO3]; ring)
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij
      rcases fin3_cases i with rfl | rfl | rfl <;>
        (simp [spinorToSO3]; linear_combination hSq)
    · rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        first | contradiction | (simp [spinorToSO3]; ring)
  · rw [Matrix.det_fin_three]
    simp only [spinorToSO3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hCube

/-- **Exact group homomorphism `SU(2) → SO(3)`:**
`spinorToSO3 (spinorMul q r) = spinorToSO3 q * spinorToSO3 r` holds identically for all `q, r`. -/
theorem spinorToSO3_homomorphism (q r : Fin 4 → ℝ) :
    spinorToSO3 (spinorMul q r) = spinorToSO3 q * spinorToSO3 r := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [spinorToSO3, spinorMul] <;> ring

/-- **Exact 2-to-1 universal double-cover kernel `{±1}`:**
Antipodal spinors project to the same rotation (`spinorToSO3 (-q) = spinorToSO3 q`), and a unit
spinor projects to the identity rotation `1 ∈ SO(3)` if and only if `q = spinorOne` or
`q = -spinorOne`. -/
theorem spinorToSO3_double_cover_kernel (q : Fin 4 → ℝ) :
    spinorToSO3 (-q) = spinorToSO3 q ∧
    (spinorNormSq q = 1 → (spinorToSO3 q = 1 ↔ q = spinorOne ∨ q = -spinorOne)) := by
  have hNeg : ∀ p : Fin 4 → ℝ, spinorToSO3 (-p) = spinorToSO3 p := by
    intro p
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [spinorToSO3]
  refine ⟨hNeg q, fun hq => ⟨?_, ?_⟩⟩
  · intro h1
    have h00 : spinorToSO3 q 0 0 = 1 := by rw [h1]; simp
    have h11 : spinorToSO3 q 1 1 = 1 := by rw [h1]; simp
    have h22 : spinorToSO3 q 2 2 = 1 := by rw [h1]; simp
    simp only [spinorToSO3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h00 h11 h22
    unfold spinorNormSq at hq
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq3 : q 3 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq0sq : q 0 ^ 2 = 1 := by nlinarith
    have hq0 : q 0 = 1 ∨ q 0 = -1 := sq_eq_one_iff.mp hq0sq
    rcases hq0 with hpos | hneg
    · left
      funext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [spinorOne, hpos, hq1, hq2, hq3]
    · right
      funext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [spinorOne, hneg, hq1, hq2, hq3]
  · rintro (rfl | rfl)
    · ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [spinorToSO3, spinorOne]
    · rw [hNeg spinorOne]
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [spinorToSO3, spinorOne]

/-! ### 2. `2π` vs. `4π` spinor holonomy, Dirac belt null-homotopy & unique path lifting -/

/-- One-parameter spinor rotation path `exp(θ/2 · n) = (cos(θ/2), sin(θ/2) n)` about axis `n`. -/
def spinorRotAxis (n : EulerSpace3) (θ : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (θ / 2), Real.sin (θ / 2) * n 0, Real.sin (θ / 2) * n 1, Real.sin (θ / 2) * n 2]

/-- **`2π` sign-flip holonomy vs. `4π` spinor periodicity:**
For any unit axis `‖n‖ = 1`:
1. `spinorRotAxis n θ` stays on `S³` and forms a one-parameter subgroup `γ(θ₁ + θ₂) = γ(θ₁) γ(θ₂)`;
2. At `θ = 2π`, the `SO(3)` rotation closes to `1` while the spinor reaches `-spinorOne ≠ spinorOne`;
3. At `θ = 4π`, the spinor returns to `+spinorOne`. -/
theorem spinorRotAxis_holonomy_twoPi_vs_fourPi {n : EulerSpace3} (hn : ‖n‖ = 1) (θ θ₁ θ₂ : ℝ) :
    spinorNormSq (spinorRotAxis n θ) = 1 ∧
    spinorRotAxis n (θ₁ + θ₂) = spinorMul (spinorRotAxis n θ₁) (spinorRotAxis n θ₂) ∧
    spinorRotAxis n 0 = spinorOne ∧
    spinorRotAxis n (2 * Real.pi) = -spinorOne ∧
    spinorRotAxis n (2 * Real.pi) ≠ spinorOne ∧
    spinorToSO3 (spinorRotAxis n (2 * Real.pi)) = 1 ∧
    spinorRotAxis n (4 * Real.pi) = spinorOne := by
  have hnSq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  have h2pi : spinorRotAxis n (2 * Real.pi) = -spinorOne := by
    funext i
    have hdiv : 2 * Real.pi / 2 = Real.pi := by ring
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [spinorRotAxis, spinorOne, hdiv, Real.cos_pi, Real.sin_pi]
  have hNe : spinorRotAxis n (2 * Real.pi) ≠ spinorOne := by
    rw [h2pi]
    intro hEq
    have h0 := congrFun hEq 0
    simp [spinorOne] at h0
    norm_num at h0
  have hSO3 : spinorToSO3 (spinorRotAxis n (2 * Real.pi)) = 1 := by
    rw [h2pi]
    have h1 : spinorNormSq spinorOne = 1 := by simp [spinorNormSq, spinorOne]
    exact (spinorToSO3_double_cover_kernel (-spinorOne)).2
      (by simpa [spinorNormSq] using h1) |>.2 (Or.inr rfl)
  refine ⟨?_, ?_, ?_, h2pi, hNe, hSO3, ?_⟩
  · unfold spinorNormSq spinorRotAxis
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    linear_combination hcs + Real.sin (θ / 2) ^ 2 * hnSq
  · funext i
    have hAdd : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [spinorRotAxis, spinorMul, hAdd, Real.cos_add, Real.sin_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * hnSq
    · ring
    · ring
    · ring
  · funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [spinorRotAxis, spinorOne]
  · funext i
    have hdiv : 4 * Real.pi / 2 = 2 * Real.pi := by ring
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [spinorRotAxis, spinorOne, hdiv, Real.cos_two_pi, Real.sin_two_pi]

/-- Explicit continuous null-homotopy on `S³` contracting the `4π` `z`-axis rotation loop
(`s = 0`) to the constant identity loop `spinorOne` (`s = 1`) with fixed endpoints `t = 0, 1`
(the Dirac belt / Balinese plate trick). -/
def diracBeltHomotopy (s t : ℝ) : Fin 4 → ℝ :=
  let β := (Real.pi / 2) * s
  let φ := 2 * Real.pi * t
  ![Real.sin β ^ 2 + Real.cos β ^ 2 * Real.cos φ,
    Real.sin β * Real.cos β * (1 - Real.cos φ),
    0,
    Real.cos β * Real.sin φ]

/-- **Dirac belt null-homotopy of the `4π` loop on `S³` and in `SO(3)`:**
`diracBeltHomotopy` is jointly continuous, stays strictly on `S³`, starts at the `4π` `z`-rotation
loop (`s = 0`), ends at the constant identity loop (`s = 1`), and fixes both endpoints `t = 0, 1`
in both `S³` and `SO(3)`. -/
theorem diracBeltHomotopy_contracts_fourPi_loop :
    Continuous (fun p : ℝ × ℝ => diracBeltHomotopy p.1 p.2) ∧
    (∀ s t, spinorNormSq (diracBeltHomotopy s t) = 1) ∧
    (∀ t, diracBeltHomotopy 0 t = spinorRotAxis (vec3 0 0 1) (4 * Real.pi * t)) ∧
    (∀ t, diracBeltHomotopy 1 t = spinorOne) ∧
    (∀ s, diracBeltHomotopy s 0 = spinorOne ∧ diracBeltHomotopy s 1 = spinorOne) ∧
    (∀ s, spinorToSO3 (diracBeltHomotopy s 0) = 1 ∧ spinorToSO3 (diracBeltHomotopy s 1) = 1) := by
  have hCont : Continuous (fun p : ℝ × ℝ => diracBeltHomotopy p.1 p.2) := by
    refine continuous_pi fun i => ?_
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [diracBeltHomotopy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  have hUnit : ∀ s t, spinorNormSq (diracBeltHomotopy s t) = 1 := by
    intro s t
    unfold spinorNormSq diracBeltHomotopy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hβ := Real.sin_sq_add_cos_sq ((Real.pi / 2) * s)
    have hφ := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    linear_combination
      (1 + Real.sin ((Real.pi / 2) * s) ^ 2 +
        Real.cos ((Real.pi / 2) * s) ^ 2 * Real.cos (2 * Real.pi * t) ^ 2) * hβ +
      Real.cos ((Real.pi / 2) * s) ^ 2 * hφ
  have hStart : ∀ t, diracBeltHomotopy 0 t = spinorRotAxis (vec3 0 0 1) (4 * Real.pi * t) := by
    intro t
    funext i
    have hdiv : 4 * Real.pi * t / 2 = 2 * Real.pi * t := by ring
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [diracBeltHomotopy, spinorRotAxis, hdiv]
  have hEnd : ∀ t, diracBeltHomotopy 1 t = spinorOne := by
    intro t
    funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [diracBeltHomotopy, spinorOne, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hBase : ∀ s, diracBeltHomotopy s 0 = spinorOne ∧ diracBeltHomotopy s 1 = spinorOne := by
    intro s
    constructor <;>
    · funext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [diracBeltHomotopy, spinorOne, Real.cos_two_pi, Real.sin_two_pi]
  have hSO3Base : ∀ s, spinorToSO3 (diracBeltHomotopy s 0) = 1 ∧
      spinorToSO3 (diracBeltHomotopy s 1) = 1 := by
    intro s
    have h1 : spinorToSO3 spinorOne = 1 :=
      (spinorToSO3_double_cover_kernel spinorOne).2 (by simp [spinorNormSq, spinorOne]) |>.2
        (Or.inl rfl)
    rw [(hBase s).1, (hBase s).2]
    exact ⟨h1, h1⟩
  exact ⟨hCont, hUnit, hStart, hEnd, hBase, hSO3Base⟩

/-- **Unique path lifting & nontriviality of the `2π` rotation loop in `π₁(SO(3))`:**
Any continuous path `γ : [0, 1] → S³` lifting the closed `2π` rotation loop
`t ↦ spinorToSO3 (spinorRotAxis n (2π t))` with `γ 0 = spinorOne` MUST coincide with
`spinorRotAxis n (2π t)` everywhere on `[0, 1]` and therefore ends at `γ 1 = -spinorOne ≠ spinorOne`.
Consequently, the `2π` rotation loop in `SO(3)` cannot lift to a closed loop in `S³`. -/
theorem twoPi_rotation_loop_unique_lift_open {n : EulerSpace3} (hn : ‖n‖ = 1)
    {γ : ℝ → (Fin 4 → ℝ)}
    (hCont : ContinuousOn γ (Icc 0 1))
    (hUnit : ∀ t ∈ Icc (0 : ℝ) 1, spinorNormSq (γ t) = 1)
    (hLift : ∀ t ∈ Icc (0 : ℝ) 1,
      spinorToSO3 (γ t) = spinorToSO3 (spinorRotAxis n (2 * Real.pi * t)))
    (hStart : γ 0 = spinorOne) :
    (∀ t ∈ Icc (0 : ℝ) 1, γ t = spinorRotAxis n (2 * Real.pi * t)) ∧
    γ 1 = -spinorOne ∧
    γ 1 ≠ spinorOne := by
  let u : ℝ → (Fin 4 → ℝ) := fun t => spinorRotAxis n (2 * Real.pi * t)
  let p : ℝ → (Fin 4 → ℝ) := fun t => spinorMul (γ t) (spinorConj (u t))
  have huUnit : ∀ t, spinorNormSq (u t) = 1 := fun t =>
    (spinorRotAxis_holonomy_twoPi_vs_fourPi hn (2 * Real.pi * t) 0 0).1
  have huCont : Continuous u := by
    refine continuous_pi fun i => ?_
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [u, spinorRotAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  have hp0Cont : ContinuousOn (fun t => p t 0) (Icc 0 1) := by
    have hγi (i : Fin 4) : ContinuousOn (fun t => γ t i) (Icc 0 1) :=
      (continuous_apply i).comp_continuousOn hCont
    have hui (i : Fin 4) : ContinuousOn (fun t => u t i) (Icc 0 1) :=
      ((continuous_apply i).comp huCont).continuousOn
    simp only [p, spinorMul, spinorConj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ((((hγi 0).mul (hui 0)).sub ((hγi 1).mul (hui 1).neg)).sub
      ((hγi 2).mul (hui 2).neg)).sub ((hγi 3).mul (hui 3).neg)
  have hpDichot : ∀ t ∈ Icc (0 : ℝ) 1, p t = spinorOne ∨ p t = -spinorOne := by
    intro t ht
    have hConjUnit : spinorNormSq (spinorConj (u t)) = 1 := by
      have h := huUnit t
      unfold spinorNormSq at h ⊢
      unfold spinorConj
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq] using h
    have hpUnit : spinorNormSq (p t) = 1 := by
      rw [(spinorMul_assoc_unit_and_normSq (γ t) (spinorConj (u t)) spinorOne).2.2.2.1,
        hUnit t ht, hConjUnit, mul_one]
    have hpSO3 : spinorToSO3 (p t) = 1 := by
      rw [spinorToSO3_homomorphism, hLift t ht, spinorToSO3_conj]
      exact (spinorToSO3_mem_SO3 (huUnit t)).2.1
    exact (spinorToSO3_double_cover_kernel (p t)).2 hpUnit |>.1 hpSO3
  have hp0At0 : p 0 0 = 1 := by
    have hu0 : u 0 = spinorOne := by
      simpa only [u, mul_zero] using (spinorRotAxis_holonomy_twoPi_vs_fourPi hn 0 0 0).2.2.1
    simp [p, hStart, hu0, spinorConj, spinorMul, spinorOne]
  have hpEqOne : ∀ t ∈ Icc (0 : ℝ) 1, p t = spinorOne := by
    intro t ht
    rcases hpDichot t ht with hpos | hneg
    · exact hpos
    · exfalso
      have hp0t : p t 0 = -1 := by rw [hneg]; simp [spinorOne]
      have hSub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
      have hIVT := intermediate_value_Icc' ht.1 (hp0Cont.mono hSub)
      have h0mem : (0 : ℝ) ∈ Icc (p t 0) (p 0 0) := by rw [hp0t, hp0At0]; norm_num
      obtain ⟨s, hs, hs0⟩ := hIVT h0mem
      rcases hpDichot s (hSub hs) with hsp | hsn
      · have : p s 0 = 1 := by rw [hsp]; simp [spinorOne]
        linarith
      · have : p s 0 = -1 := by rw [hsn]; simp [spinorOne]
        linarith
  have hAll : ∀ t ∈ Icc (0 : ℝ) 1, γ t = u t := by
    intro t ht
    have hMul := congrArg (fun x => spinorMul x (u t)) (hpEqOne t ht)
    dsimp only [p] at hMul
    rw [(spinorMul_assoc_unit_and_normSq (γ t) (spinorConj (u t)) (u t)).1,
      ((spinorMul_assoc_unit_and_normSq (u t) (u t) (u t)).2.2.2.2 (huUnit t)).2,
      (spinorMul_assoc_unit_and_normSq (γ t) (u t) (u t)).2.2.1,
      (spinorMul_assoc_unit_and_normSq (u t) (u t) (u t)).2.1] at hMul
    exact hMul
  have hAt1 : γ 1 = -spinorOne := by
    rw [hAll 1 ⟨zero_le_one, le_rfl⟩]
    simpa only [u, mul_one] using (spinorRotAxis_holonomy_twoPi_vs_fourPi hn 0 0 0).2.2.2.1
  refine ⟨hAll, hAt1, ?_⟩
  rw [hAt1]
  intro hEq
  have h0 := congrFun hEq 0
  simp [spinorOne] at h0
  norm_num at h0

/-! ### 3. Back-mapping to `T057`, `T047`, `T029`, `T048`, `T069` & `T081` -/

/-- **Direct bridge to `T057` (`torusRotateZ`):**
The `SU(2) → SO(3)` projection of `spinorRotAxis (vec3 0 0 1) θ` acts on `EulerSpace3`
identically as `T057`'s axial rotation `torusRotateZ θ`. -/
theorem spinorRotZ_matches_T057_torusRotateZ (θ : ℝ) (v : EulerSpace3) :
    WithLp.toLp 2 ((spinorToSO3 (spinorRotAxis (vec3 0 0 1) θ)).mulVec v.ofLp) =
      torusRotateZ θ v := by
  have hCos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact h.symm
  have hSin : 2 * (Real.cos (θ / 2) * Real.sin (θ / 2)) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith
  have hOne : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  apply WithLp.ofLp_injective 2
  funext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      spinorToSO3, spinorRotAxis, torusRotateZ, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · linear_combination v.ofLp 0 * hCos - v.ofLp 1 * hSin
  · linear_combination v.ofLp 0 * hSin + v.ofLp 1 * hCos
  · linear_combination v.ofLp 2 * hOne

/-- **Binary cyclic `2 C₃ ≅ ℤ/6ℤ` lift of the `T057` / `T036` Ruban `T(2,3)` poloidal sector:**
For `q = 3` (`torusPoloidalSector 3 = 2π / 3`):
1. Lifting a single `C₃` sector step `2π / 3` to `S³` gives `g` with `g³ = -spinorOne` (order 6);
2. Lifting a `T(2,3)` poloidal step `2 · (2π / 3) = 4π / 3` gives `h` with `h³ = +spinorOne`. -/
theorem torus_poloidal_sector_spinor_lift_order :
    let eZ := vec3 0 0 1
    let g := spinorRotAxis eZ (torusPoloidalSector 3)
    let h := spinorRotAxis eZ (2 * torusPoloidalSector 3)
    spinorMul g (spinorMul g g) = -spinorOne ∧
    spinorMul (spinorMul g (spinorMul g g)) (spinorMul g (spinorMul g g)) = spinorOne ∧
    spinorMul h (spinorMul h h) = spinorOne := by
  dsimp only
  have heZ : ‖vec3 0 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hAdd := fun a b => (spinorRotAxis_holonomy_twoPi_vs_fourPi heZ 0 a b).2.1.symm
  have h3g : torusPoloidalSector 3 + (torusPoloidalSector 3 + torusPoloidalSector 3) =
      2 * Real.pi := by
    unfold torusPoloidalSector; ring
  have h6g : 2 * Real.pi + 2 * Real.pi = 4 * Real.pi := by ring
  have h3h : 2 * torusPoloidalSector 3 + (2 * torusPoloidalSector 3 + 2 * torusPoloidalSector 3) =
      4 * Real.pi := by
    unfold torusPoloidalSector; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hAdd, hAdd, h3g]
    exact (spinorRotAxis_holonomy_twoPi_vs_fourPi heZ 0 0 0).2.2.2.1
  · rw [hAdd, hAdd, h3g, hAdd, h6g]
    exact (spinorRotAxis_holonomy_twoPi_vs_fourPi heZ 0 0 0).2.2.2.2.2.2
  · rw [hAdd, hAdd, h3h]
    exact (spinorRotAxis_holonomy_twoPi_vs_fourPi heZ 0 0 0).2.2.2.2.2.2

/-- **Bridge to `T047` (`CircularTubeFrame`):**
`spinorToSO3 (spinorRotAxis e_z (-χ))` reproduces `T047`'s `rotatedNormalCoords u v χ` on the
normal plane, preserves `tubularJacobian`, and preserves `circularTubeSection` under passive frame
rotation (distinct from active physical twist). -/
theorem spinorRotZ_matches_T047_frame_and_preserves_jacobian
    (k1 k2 u v χ a : ℝ) (c n b : EulerSpace3) :
    let w := WithLp.toLp 2 ((spinorToSO3 (spinorRotAxis (vec3 0 0 1) (-χ))).mulVec (vec3 u v 0).ofLp)
    w 0 = (rotatedNormalCoords u v χ).1 ∧
    w 1 = (rotatedNormalCoords u v χ).2 ∧
    tubularJacobian (rotatedCurvature k1 k2 χ).1 (rotatedCurvature k1 k2 χ).2 (w 0) (w 1) =
      tubularJacobian k1 k2 u v ∧
    circularTubeSection c (rotatedFrame n b χ).1 (rotatedFrame n b χ).2 a =
      circularTubeSection c n b a := by
  dsimp only
  have hRot :
      (spinorToSO3 (spinorRotAxis (vec3 0 0 1) (-χ))).mulVec (vec3 u v 0).ofLp =
        (torusRotateZ (-χ) (vec3 u v 0)).ofLp :=
    congrArg WithLp.ofLp (spinorRotZ_matches_T057_torusRotateZ (-χ) (vec3 u v 0))
  rw [hRot]
  have h0 : torusRotateZ (-χ) (vec3 u v 0) 0 = (rotatedNormalCoords u v χ).1 := by
    simp only [torusRotateZ, rotatedNormalCoords, vec3_apply_zero, vec3_apply_one,
      Real.cos_neg, Real.sin_neg]
    ring
  have h1 : torusRotateZ (-χ) (vec3 u v 0) 1 = (rotatedNormalCoords u v χ).2 := by
    simp only [torusRotateZ, rotatedNormalCoords, vec3_apply_zero, vec3_apply_one,
      Real.cos_neg, Real.sin_neg]
  refine ⟨h0, h1, ?_, circularTubeSection_frame_invariant c n b a χ⟩
  rw [h0, h1]
  exact tubularJacobian_frame_invariant k1 k2 u v χ

/-- **Separation of `T029` single-valued Madelung phase (`2π`) vs. double-valued spinor phase (`4π`):**
Under `θ ↦ θ + 2π`, `T029`'s `madelungWave` is strictly invariant (`+1`), whereas `spinorRotAxis`
strictly negates (`-1`, never equal to itself) and returns to `+1` only at `θ + 4π`. -/
theorem madelung_twoPi_phase_vs_spinor_fourPi_phase (F θ : ℝ) {n : EulerSpace3} (hn : ‖n‖ = 1) :
    madelungWave F (θ + 2 * Real.pi) = madelungWave F θ ∧
    spinorRotAxis n (θ + 2 * Real.pi) = -spinorRotAxis n θ ∧
    spinorRotAxis n (θ + 2 * Real.pi) ≠ spinorRotAxis n θ ∧
    spinorRotAxis n (θ + 4 * Real.pi) = spinorRotAxis n θ := by
  have hMad : madelungWave F (θ + 2 * Real.pi) = madelungWave F θ := by
    simpa only [Int.cast_one, mul_one] using phase_patch_compatible F θ 1
  have h2pi : spinorRotAxis n (θ + 2 * Real.pi) = -spinorRotAxis n θ := by
    funext i
    have hArg : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [spinorRotAxis, hArg, Real.cos_add_pi, Real.sin_add_pi]
  have hNe : spinorRotAxis n (θ + 2 * Real.pi) ≠ spinorRotAxis n θ := by
    rw [h2pi]
    intro hEq
    have hUnit := (spinorRotAxis_holonomy_twoPi_vs_fourPi hn θ 0 0).1
    have hZero (i : Fin 4) : spinorRotAxis n θ i = 0 := by
      have hi := congrFun hEq i
      simp only [Pi.neg_apply] at hi
      linarith
    unfold spinorNormSq at hUnit
    rw [hZero 0, hZero 1, hZero 2, hZero 3] at hUnit
    norm_num at hUnit
  have h4pi : spinorRotAxis n (θ + 4 * Real.pi) = spinorRotAxis n θ := by
    funext i
    have hArg : (θ + 4 * Real.pi) / 2 = θ / 2 + 2 * Real.pi := by ring
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [spinorRotAxis, hArg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact ⟨hMad, h2pi, hNe, h4pi⟩

/-- **Embedding of `SU(2) → SO(3)` into `T081`'s Minkowski Lorentz group (`PreservesMinkowski`):**
Every unit spinor rotation `R = spinorToSO3 q` acts on `T081` Minkowski space by fixing time
coordinate `v 0` and rotating the spatial triple `(v 1, v 2, v 3)`, preserving `minkowskiInner`
and the light cone `IsNull`. -/
theorem spinorToSO3_embeds_in_T081_minkowski {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1) :
    let R := spinorToSO3 q
    let L : Relativity.MinkowskiSpace → Relativity.MinkowskiSpace := fun v =>
      ![v 0,
        R 0 0 * v 1 + R 0 1 * v 2 + R 0 2 * v 3,
        R 1 0 * v 1 + R 1 1 * v 2 + R 1 2 * v 3,
        R 2 0 * v 1 + R 2 1 * v 2 + R 2 2 * v 3]
    Relativity.PreservesMinkowski L ∧ ∀ v, Relativity.IsNull v → Relativity.IsNull (L v) := by
  dsimp only
  have hOrth := (spinorToSO3_mem_SO3 hq).1
  have hEntry (i j : Fin 3) :
      spinorToSO3 q 0 i * spinorToSO3 q 0 j +
        spinorToSO3 q 1 i * spinorToSO3 q 1 j +
        spinorToSO3 q 2 i * spinorToSO3 q 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have h := congrFun (congrFun hOrth i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hPres : Relativity.PreservesMinkowski (fun v : Relativity.MinkowskiSpace =>
      ![v 0,
        spinorToSO3 q 0 0 * v 1 + spinorToSO3 q 0 1 * v 2 + spinorToSO3 q 0 2 * v 3,
        spinorToSO3 q 1 0 * v 1 + spinorToSO3 q 1 1 * v 2 + spinorToSO3 q 1 2 * v 3,
        spinorToSO3 q 2 0 * v 1 + spinorToSO3 q 2 1 * v 2 + spinorToSO3 q 2 2 * v 3]) := by
    intro x y
    unfold Relativity.minkowskiInner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h00 := hEntry 0 0; have h11 := hEntry 1 1; have h22 := hEntry 2 2
    have h01 := hEntry 0 1; have h02 := hEntry 0 2; have h12 := hEntry 1 2
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] at h00 h11 h22 h01 h02 h12
    linear_combination
      (x 1 * y 1) * h00 + (x 2 * y 2) * h11 + (x 3 * y 3) * h22 +
      (x 1 * y 2 + x 2 * y 1) * h01 + (x 1 * y 3 + x 3 * y 1) * h02 +
      (x 2 * y 3 + x 3 * y 2) * h12
  exact ⟨hPres, fun _ hv => Relativity.preservesMinkowski_null hPres hv⟩

/-- **Orientation-preserving `SO(3)` action linking `T048` determinant covariance and `T069` cross-product equivariance:**
For every unit spinor `spinorNormSq q = 1`, `R = spinorToSO3 q` preserves Euclidean inner products,
preserves `ThinTube.cross` (`R (u × v) = (R u) × (R v)`), and leaves `det (Rᵀ H R) = det H`
invariant. -/
theorem spinorToSO3_preserves_T048_det_and_T069_cross {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1)
    (u v : EulerSpace3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    let R := spinorToSO3 q
    let act : EulerSpace3 → EulerSpace3 := fun x => WithLp.toLp 2 (R.mulVec x.ofLp)
    ⟪act u, act v⟫_ℝ = ⟪u, v⟫_ℝ ∧
    act (ThinTube.cross u v) = ThinTube.cross (act u) (act v) ∧
    (Rᵀ * H * R).det = H.det := by
  dsimp only
  have ⟨hOrthL, _, hDet⟩ := spinorToSO3_mem_SO3 hq
  have hDetConj : ((spinorToSO3 q)ᵀ * H * spinorToSO3 q).det = H.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hDet]
    ring
  have hInn : ⟪WithLp.toLp 2 ((spinorToSO3 q).mulVec u.ofLp),
      WithLp.toLp 2 ((spinorToSO3 q).mulVec v.ofLp)⟫_ℝ = ⟪u, v⟫_ℝ := by
    have hEntry (i j : Fin 3) :
        spinorToSO3 q 0 i * spinorToSO3 q 0 j +
          spinorToSO3 q 1 i * spinorToSO3 q 1 j +
          spinorToSO3 q 2 i * spinorToSO3 q 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      have h := congrFun (congrFun hOrthL i) j
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
    have h00 := hEntry 0 0; have h11 := hEntry 1 1; have h22 := hEntry 2 2
    have h01 := hEntry 0 1; have h02 := hEntry 0 2; have h12 := hEntry 1 2
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] at h00 h11 h22 h01 h02 h12
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, star_trivial, dotProduct, Matrix.mulVec]
    linear_combination
      (u.ofLp 0 * v.ofLp 0) * h00 + (u.ofLp 1 * v.ofLp 1) * h11 + (u.ofLp 2 * v.ofLp 2) * h22 +
      (u.ofLp 0 * v.ofLp 1 + u.ofLp 1 * v.ofLp 0) * h01 +
      (u.ofLp 0 * v.ofLp 2 + u.ofLp 2 * v.ofLp 0) * h02 +
      (u.ofLp 1 * v.ofLp 2 + u.ofLp 2 * v.ofLp 1) * h12
  have hCross :
      WithLp.toLp 2 ((spinorToSO3 q).mulVec (ThinTube.cross u v).ofLp) =
        ThinTube.cross (WithLp.toLp 2 ((spinorToSO3 q).mulVec u.ofLp))
          (WithLp.toLp 2 ((spinorToSO3 q).mulVec v.ofLp)) := by
    have hSq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := hq
    apply WithLp.ofLp_injective 2
    funext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two,
        spinorToSO3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination
        (-(u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1) * (q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) -
          (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2) * (2 * (q 1 * q 2 - q 0 * q 3)) -
          (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) * (2 * (q 1 * q 3 + q 0 * q 2))) * hSq
    · linear_combination
        (-(u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1) * (2 * (q 1 * q 2 + q 0 * q 3)) -
          (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2) * (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) -
          (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) * (2 * (q 2 * q 3 - q 0 * q 1))) * hSq
    · linear_combination
        (-(u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1) * (2 * (q 1 * q 3 - q 0 * q 2)) -
          (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2) * (2 * (q 2 * q 3 + q 0 * q 1)) -
          (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) * (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2)) * hSq
  exact ⟨hInn, hCross, hDetConj⟩

/-! ### 4. Story 15 / RC10 S7 boundary guard, `D6` gate contract & `T001` SI dimensions -/

/-- **RC9 Story 15 / RC10 Story 07 boundary guard (`T014` / `T015` / `T056` / `T066`):**
1. Integer self-linking `SL = m - p q ∈ ℤ` (`T056`) never equals a half-integer `n + 1 / 2`;
2. Classical Euler helicity `H = (λ Γ)² SL` (`T015`/`T066`) scales continuously as `λ²` with no
   intrinsic `ħ / 2` quantum scale. Thus knot topology, writhe, and helicity alone do not derive
   spin-½ (`T076`) or fermionic exchange (`T077`). -/
theorem topology_writhe_helicity_alone_not_spin_half (m p q n : ℤ) (Γ SL lam : ℝ) :
    ((m - p * q : ℤ) : ℝ) ≠ (n : ℝ) + 1 / 2 ∧
    (lam * Γ) ^ 2 * SL = lam ^ 2 * (Γ ^ 2 * SL) := by
  refine ⟨?_, by ring⟩
  intro hEq
  have h2 : (2 * (m - p * q) : ℤ) = 2 * n + 1 := by
    have hR : ((2 * (m - p * q) : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
      push_cast at hEq ⊢
      linarith
    exact_mod_cast hR
  omega

/-- RC9 Story 15 `BLOCKED → OPEN` gate contract for `D6` / `T075` (`SpinorConfigurationSpace`):
requires `D4` quantization readiness, a physically constructed carrier configuration space,
verified `2π`/`4π` double-cover holonomy, a justified physical spinor lift (not ribbon framing
alone), no imposed `ħ / 2`, and positive `ħ`. -/
def d6SpinorConfigGateOpen
    (d4QuantizationReady hasCarrierConfigSpace hasDoubleCoverHolonomy
      hasPhysicalSpinorLift noImposedHbarHalf : Bool)
    (hbar : ℝ) : Prop :=
  d4QuantizationReady = true ∧
  hasCarrierConfigSpace = true ∧
  hasDoubleCoverHolonomy = true ∧
  hasPhysicalSpinorLift = true ∧
  noImposedHbarHalf = true ∧
  0 < hbar

/-- **RC9 Story 15 `BLOCKED` falsifier for `D6` / `T075`:**
Missing any single prerequisite keeps `d6SpinorConfigGateOpen` closed. -/
theorem d6SpinorConfigGate_blocked_if_any_prerequisite_missing
    (d4QuantizationReady hasCarrierConfigSpace hasDoubleCoverHolonomy
      hasPhysicalSpinorLift noImposedHbarHalf : Bool)
    (hbar : ℝ) :
    (d4QuantizationReady = false ∨
      hasCarrierConfigSpace = false ∨
      hasDoubleCoverHolonomy = false ∨
      hasPhysicalSpinorLift = false ∨
      noImposedHbarHalf = false ∨
      hbar ≤ 0) →
    ¬ d6SpinorConfigGateOpen d4QuantizationReady hasCarrierConfigSpace hasDoubleCoverHolonomy
        hasPhysicalSpinorLift noImposedHbarHalf hbar := by
  rintro (h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2]

/-- Formal provenance guard (`D0` / `D6` / `T033` / `T075`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem spinorConfigSpace_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for `SpinorConfigurationSpace` (`T001` `SIDimension`):**
Verifies dimensionless rotation angle / spinor amplitude `[0,0,0,0,0,0,0]`, action / angular
momentum `ħ = [1,2,-1,0,0,0,0]` (`CanonV0836.entry .reducedPlanck`), and hydrodynamic angular
impulse `ρ · L⁵ · T⁻¹ = ħ` (`T015`/`T069`, dimensional compatibility only). -/
theorem spinorConfigSpace_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let rho := M / L ^ (3 : ℕ)
    let angMom := M * L ^ (2 : ℕ) / T
    L / L = si 0 0 0 0 ∧
    angMom = (CanonV0836.entry .reducedPlanck).dimension ∧
    rho * L ^ (5 : ℕ) / T = angMom := by
  decide

end

end SST
