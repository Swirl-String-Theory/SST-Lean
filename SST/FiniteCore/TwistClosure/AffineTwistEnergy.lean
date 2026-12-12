import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# T046 — Affine twist energy and helicity (finite-dimensional model)

On a real inner-product space, if velocity and vorticity depend affinely on the
twist parameter `q`, kinetic energy is exactly quadratic. The even component is
nonnegative; helicity is a bilinear quadratic form. No claim that helicity is
universally linear in `q`.
-/

namespace SST.FiniteCore.TwistClosure

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine velocity field in the twist parameter. -/
def affineVelocity (u0 u1 : E) (q : ℝ) : E := u0 + q • u1

/-- Affine vorticity field in the twist parameter. -/
def affineVorticity (ω0 ω1 : E) (q : ℝ) : E := ω0 + q • ω1

/-- Kinetic energy `½ ‖u‖²` of an affine velocity. -/
noncomputable def affineKineticEnergy (u0 u1 : E) (q : ℝ) : ℝ :=
  (1 / 2) * ‖affineVelocity u0 u1 q‖ ^ 2

/-- Exact quadratic expansion of kinetic energy. -/
theorem affineKineticEnergy_quadratic (u0 u1 : E) (q : ℝ) :
    affineKineticEnergy u0 u1 q =
      (1 / 2) * ‖u0‖ ^ 2 + q * ⟪u0, u1⟫ + (q ^ 2 / 2) * ‖u1‖ ^ 2 := by
  unfold affineKineticEnergy affineVelocity
  have h := norm_add_sq_real u0 (q • u1)
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  have h' : ‖u0 + q • u1‖ ^ 2 = ‖u0‖ ^ 2 + 2 * q * ⟪u0, u1⟫ + q ^ 2 * ‖u1‖ ^ 2 := by
    simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using h
  calc
    (1 / 2) * ‖u0 + q • u1‖ ^ 2
        = (1 / 2) * (‖u0‖ ^ 2 + 2 * q * ⟪u0, u1⟫ + q ^ 2 * ‖u1‖ ^ 2) := by rw [h']
    _ = (1 / 2) * ‖u0‖ ^ 2 + q * ⟪u0, u1⟫ + (q ^ 2 / 2) * ‖u1‖ ^ 2 := by ring

/-- Even (quadratic-in-`q`) component of the kinetic energy increment. -/
noncomputable def affineKineticEnergyEven {F : Type*} [NormedAddCommGroup F]
    (u1 : F) (q : ℝ) : ℝ :=
  (q ^ 2 / 2) * ‖u1‖ ^ 2

/-- Odd (linear-in-`q`) component of the kinetic energy increment. -/
noncomputable def affineKineticEnergyOdd (u0 u1 : E) (q : ℝ) : ℝ :=
  q * ⟪u0, u1⟫

theorem affineKineticEnergy_increment (u0 u1 : E) (q : ℝ) :
    affineKineticEnergy u0 u1 q - affineKineticEnergy u0 u1 0 =
      affineKineticEnergyOdd u0 u1 q + affineKineticEnergyEven u1 q := by
  simp [affineKineticEnergy_quadratic, affineKineticEnergyOdd, affineKineticEnergyEven]
  ring

/-- Nonnegativity of the even kinetic component. -/
theorem affineKineticEnergyEven_nonneg {F : Type*} [NormedAddCommGroup F]
    (u1 : F) (q : ℝ) :
    0 ≤ affineKineticEnergyEven u1 q := by
  unfold affineKineticEnergyEven
  positivity

/-- Helicity as the real inner product of affine velocity and vorticity. -/
noncomputable def affineHelicity (u0 u1 ω0 ω1 : E) (q : ℝ) : ℝ :=
  ⟪affineVelocity u0 u1 q, affineVorticity ω0 ω1 q⟫

/-- Helicity expands as a bilinear quadratic polynomial in `q` (not assumed linear). -/
theorem affineHelicity_quadratic (u0 u1 ω0 ω1 : E) (q : ℝ) :
    affineHelicity u0 u1 ω0 ω1 q =
      ⟪u0, ω0⟫ + q * (⟪u0, ω1⟫ + ⟪u1, ω0⟫) + q ^ 2 * ⟪u1, ω1⟫ := by
  unfold affineHelicity affineVelocity affineVorticity
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

theorem affineKineticEnergy_neg (u0 u1 : E) (q : ℝ) :
    affineKineticEnergy u0 u1 (-q) =
      (1 / 2) * ‖u0‖ ^ 2 - q * ⟪u0, u1⟫ + (q ^ 2 / 2) * ‖u1‖ ^ 2 := by
  simp [affineKineticEnergy_quadratic]
  ring

theorem affineHelicity_neg (u0 u1 ω0 ω1 : E) (q : ℝ) :
    affineHelicity u0 u1 ω0 ω1 (-q) =
      ⟪u0, ω0⟫ - q * (⟪u0, ω1⟫ + ⟪u1, ω0⟫) + q ^ 2 * ⟪u1, ω1⟫ := by
  simp [affineHelicity_quadratic]
  ring

/-- Finite-box specialization: the same identities hold on any Euclidean space,
including the model of a finite box discretization. -/
theorem affineKineticEnergy_quadratic_euclidean {n : ℕ}
    (u0 u1 : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    affineKineticEnergy u0 u1 q =
      (1 / 2) * ‖u0‖ ^ 2 + q * ⟪u0, u1⟫ + (q ^ 2 / 2) * ‖u1‖ ^ 2 :=
  affineKineticEnergy_quadratic u0 u1 q

/-!
## Extended Integer Twist Sector Selection (v0.1.2)

The following theorems formalize continuous and integer minimization of the
static affine kinetic energy functional `E(q) = E₀ + A q + B q²` under explicit
admissibility hypotheses (`u1 ≠ 0`, i.e., strictly positive quadratic coefficient
`B = ½ ‖u1‖² > 0`, and explicit interval bounds).

**Physical admissibility caveat:** These theorems characterize the static
quadratic functional over admissible integer twist sectors `q ∈ ℤ`. They do
**not** claim that ideal 3D Euler dynamics can freely transition between sectors
of distinct conserved helicity, nor that matching a quadratic energy minimum
proves dynamical Euler equilibrium.
-/

/-- Continuous minimizer `q* = -A / (2 B) = -⟪u0, u1⟫ / ‖u1‖²` of the affine
kinetic energy functional (meaningful under the admissibility hypothesis `u1 ≠ 0`). -/
noncomputable def affineEnergyMinimizer (u0 u1 : E) : ℝ :=
  -⟪u0, u1⟫ / ‖u1‖ ^ 2

/-- Completed-square decomposition and global continuous minimality of `q*`
under the explicit admissibility assumption `u1 ≠ 0` (`B = ½ ‖u1‖² > 0`). -/
theorem affine_twist_energy_minimizer (u0 u1 : E) (hu1 : u1 ≠ 0) (q : ℝ) :
    affineKineticEnergy u0 u1 q =
      affineKineticEnergy u0 u1 (affineEnergyMinimizer u0 u1) +
        (1 / 2) * ‖u1‖ ^ 2 * (q - affineEnergyMinimizer u0 u1) ^ 2 ∧
    affineKineticEnergy u0 u1 (affineEnergyMinimizer u0 u1) ≤
      affineKineticEnergy u0 u1 q := by
  have hnorm_pos : (0 : ℝ) < ‖u1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
  have hnorm_ne : ‖u1‖ ^ 2 ≠ 0 := ne_of_gt hnorm_pos
  have hsq :
      affineKineticEnergy u0 u1 q =
        affineKineticEnergy u0 u1 (affineEnergyMinimizer u0 u1) +
          (1 / 2) * ‖u1‖ ^ 2 * (q - affineEnergyMinimizer u0 u1) ^ 2 := by
    rw [affineKineticEnergy_quadratic, affineKineticEnergy_quadratic]
    unfold affineEnergyMinimizer
    field_simp [hnorm_ne]
    ring
  refine ⟨hsq, ?_⟩
  have hnonneg : 0 ≤ (1 / 2) * ‖u1‖ ^ 2 * (q - affineEnergyMinimizer u0 u1) ^ 2 := by
    positivity
  linarith

/-- Strict convexity of the affine kinetic energy `q ↦ E(q)` under the explicit
admissibility hypothesis `u1 ≠ 0`. -/
theorem affine_twist_energy_strict_convexity (u0 u1 : E) (hu1 : u1 ≠ 0)
    {q₁ q₂ t : ℝ} (hne : q₁ ≠ q₂) (ht0 : 0 < t) (ht1 : t < 1) :
    affineKineticEnergy u0 u1 ((1 - t) * q₁ + t * q₂) <
      (1 - t) * affineKineticEnergy u0 u1 q₁ + t * affineKineticEnergy u0 u1 q₂ := by
  have hnorm_pos : (0 : ℝ) < ‖u1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
  have hdiff_pos : (0 : ℝ) < (q₁ - q₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1mt_pos : (0 : ℝ) < 1 - t := sub_pos.mpr ht1
  have hgap :
      (1 - t) * affineKineticEnergy u0 u1 q₁ + t * affineKineticEnergy u0 u1 q₂ -
        affineKineticEnergy u0 u1 ((1 - t) * q₁ + t * q₂) =
      (1 / 2) * ‖u1‖ ^ 2 * t * (1 - t) * (q₁ - q₂) ^ 2 := by
    rw [affineKineticEnergy_quadratic, affineKineticEnergy_quadratic, affineKineticEnergy_quadratic]
    ring
  have hpos : 0 < (1 / 2) * ‖u1‖ ^ 2 * t * (1 - t) * (q₁ - q₂) ^ 2 := by
    positivity
  linarith

/-- Unique nearest-integer minimizer: under `u1 ≠ 0`, if the continuous minimizer
`q*` lies strictly inside the open Voronoi cell `(k - 1/2, k + 1/2)` of an integer `k`,
then `k` strictly minimizes `affineKineticEnergy` over all integers `m ∈ ℤ`. -/
theorem integer_twist_nearest_minimizer (u0 u1 : E) (hu1 : u1 ≠ 0) (k : ℤ)
    (hlo : (k : ℝ) - 1 / 2 < affineEnergyMinimizer u0 u1)
    (hhi : affineEnergyMinimizer u0 u1 < (k : ℝ) + 1 / 2) :
    ∀ m : ℤ, m ≠ k →
      affineKineticEnergy u0 u1 (k : ℝ) < affineKineticEnergy u0 u1 (m : ℝ) := by
  intro m hmk
  have hnorm_pos : (0 : ℝ) < ‖u1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
  have hk_sq := (affine_twist_energy_minimizer u0 u1 hu1 (k : ℝ)).1
  have hm_sq := (affine_twist_energy_minimizer u0 u1 hu1 (m : ℝ)).1
  set qstar := affineEnergyMinimizer u0 u1
  have hdist : ((k : ℝ) - qstar) ^ 2 < ((m : ℝ) - qstar) ^ 2 := by
    have hcases : m ≤ k - 1 ∨ k + 1 ≤ m := by omega
    rcases hcases with hle | hge
    · have hmr : (m : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hle
      have h1 : (k : ℝ) - qstar < qstar - (m : ℝ) := by linarith
      have h2 : qstar - (k : ℝ) < qstar - (m : ℝ) := by linarith
      nlinarith
    · have hmr : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
      have h1 : qstar - (k : ℝ) < (m : ℝ) - qstar := by linarith
      have h2 : (k : ℝ) - qstar < (m : ℝ) - qstar := by linarith
      nlinarith
  rw [hk_sq, hm_sq]
  have hhalf_pos : (0 : ℝ) < (1 / 2) * ‖u1‖ ^ 2 := by positivity
  nlinarith

/-- Half-integer degeneracy: if `u1 ≠ 0` and `q* = k + 1/2` for an integer `k`,
then `k` and `k + 1` achieve the exact same minimum energy over all integers `ℤ`. -/
theorem integer_twist_half_integer_degeneracy (u0 u1 : E) (hu1 : u1 ≠ 0) (k : ℤ)
    (hhalf : affineEnergyMinimizer u0 u1 = (k : ℝ) + 1 / 2) :
    affineKineticEnergy u0 u1 (k : ℝ) = affineKineticEnergy u0 u1 ((k + 1 : ℤ) : ℝ) ∧
    ∀ m : ℤ, affineKineticEnergy u0 u1 (k : ℝ) ≤ affineKineticEnergy u0 u1 (m : ℝ) := by
  have hnorm_pos : (0 : ℝ) < ‖u1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
  have hhalf_pos : (0 : ℝ) < (1 / 2) * ‖u1‖ ^ 2 := by positivity
  have hk_sq := (affine_twist_energy_minimizer u0 u1 hu1 (k : ℝ)).1
  have hk1_sq := (affine_twist_energy_minimizer u0 u1 hu1 ((k + 1 : ℤ) : ℝ)).1
  refine ⟨?_, ?_⟩
  · rw [hk_sq, hk1_sq, hhalf]
    push_cast
    ring
  · intro m
    have hm_sq := (affine_twist_energy_minimizer u0 u1 hu1 (m : ℝ)).1
    rw [hk_sq, hm_sq, hhalf]
    have hcases : m ≤ k ∨ k + 1 ≤ m := by omega
    have hdist : ((k : ℝ) - ((k : ℝ) + 1 / 2)) ^ 2 ≤ ((m : ℝ) - ((k : ℝ) + 1 / 2)) ^ 2 := by
      rcases hcases with hle | hge
      · have hmr : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
        nlinarith
      · have hmr : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
        nlinarith
    nlinarith

/-- Unique nine-turn selection criterion: under `u1 ≠ 0`, `q = 9` strictly minimizes
the static affine kinetic energy over all integers `m ∈ ℤ` whenever `8.5 < q* < 9.5`.
This is a static functional criterion only; it does not claim dynamical transitions
between conserved helicity sectors. -/
theorem unique_nine_turn_selection_criterion (u0 u1 : E) (hu1 : u1 ≠ 0)
    (hlo : (17 : ℝ) / 2 < affineEnergyMinimizer u0 u1)
    (hhi : affineEnergyMinimizer u0 u1 < (19 : ℝ) / 2) :
    ∀ m : ℤ, m ≠ 9 →
      affineKineticEnergy u0 u1 ((9 : ℤ) : ℝ) < affineKineticEnergy u0 u1 (m : ℝ) := by
  apply integer_twist_nearest_minimizer u0 u1 hu1 9
  · norm_num; linarith
  · norm_num; linarith

/-- Uncertainty-interval integer selection: if `u1 ≠ 0` and an independently justified
uncertainty interval `[q_lo, q_hi]` containing `q*` lies strictly inside `(k - 1/2, k + 1/2)`,
then `k` is certified as the unique integer minimizer of the static affine energy. -/
theorem uncertainty_interval_integer_selection (u0 u1 : E) (hu1 : u1 ≠ 0) (k : ℤ)
    (q_lo q_hi : ℝ)
    (hmem_lo : q_lo ≤ affineEnergyMinimizer u0 u1)
    (hmem_hi : affineEnergyMinimizer u0 u1 ≤ q_hi)
    (hint_lo : (k : ℝ) - 1 / 2 < q_lo)
    (hint_hi : q_hi < (k : ℝ) + 1 / 2) :
    ∀ m : ℤ, m ≠ k →
      affineKineticEnergy u0 u1 (k : ℝ) < affineKineticEnergy u0 u1 (m : ℝ) := by
  exact integer_twist_nearest_minimizer u0 u1 hu1 k
    (lt_of_lt_of_le hint_lo hmem_lo)
    (lt_of_le_of_lt hmem_hi hint_hi)

end SST.FiniteCore.TwistClosure
