import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SST.FiniteCore.TwistClosure.AffineTwistEnergy

/-!
# T053 — Integer Twist Sector Selection (general lattice)

Owns the integer / lattice selection theory for the static affine kinetic energy

`E(q) = E₀ + A q + B q²`, `B > 0`.

Reuse of `affineKineticEnergy_quadratic` / continuous minimizer from T046.
Public declaration names for the ℤ-selection theorems remain those already
exported by `AffineTwistEnergy` (compatibility); this module adds the general
lattice `q ∈ q₀ + dℤ` and the conditional threefold lattice `3ℤ`.

Scientific neutrality:
- Does **not** prove that nine is physically selected.
- Does **not** assume C₃ symmetry forces admissibility on `3ℤ`.
- Does **not** claim Euler dynamics can jump helicity sectors.
- Triple Gear mechanical→Euler locking bridge remains UNRESOLVED.
- Global label correspondence `m = q + 3` (A008 `SL = m−6` vs projected `SL = q−3`)
  is topological only; it does not equate local vorticity fields.
-/

namespace SST.FiniteCore.TwistClosure

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine energy on an abstract real line with coefficients `E0`, `A`, `B`. -/
noncomputable def affineEnergy (E0 A B q : ℝ) : ℝ :=
  E0 + A * q + B * q ^ 2

/-- Continuous minimizer of `E0 + A q + B q²` when `B > 0`: `q* = -A/(2B)`. -/
noncomputable def continuousMinimizer (A B : ℝ) : ℝ :=
  -A / (2 * B)

/-- Completed-square identity under `B > 0`. -/
theorem affineEnergy_completed_square (E0 A B q : ℝ) (hB : 0 < B) :
    affineEnergy E0 A B q =
      affineEnergy E0 A B (continuousMinimizer A B) +
        B * (q - continuousMinimizer A B) ^ 2 := by
  unfold affineEnergy continuousMinimizer
  have hB0 : (2 * B : ℝ) ≠ 0 := by positivity
  field_simp [hB0]
  ring

theorem affineEnergy_strict_convex (E0 A B : ℝ) (hB : 0 < B)
    {q₁ q₂ t : ℝ} (hne : q₁ ≠ q₂) (ht0 : 0 < t) (ht1 : t < 1) :
    affineEnergy E0 A B ((1 - t) * q₁ + t * q₂) <
      (1 - t) * affineEnergy E0 A B q₁ + t * affineEnergy E0 A B q₂ := by
  have hgap :
      (1 - t) * affineEnergy E0 A B q₁ + t * affineEnergy E0 A B q₂ -
        affineEnergy E0 A B ((1 - t) * q₁ + t * q₂) =
      B * t * (1 - t) * (q₁ - q₂) ^ 2 := by
    unfold affineEnergy; ring
  have hpos : 0 < B * t * (1 - t) * (q₁ - q₂) ^ 2 := by
    have : 0 < (q₁ - q₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  linarith

/-- General nearest-lattice minimizer: on the affine lattice `q₀ + dℤ` with `d > 0`,
a lattice point `q_n = q₀ + n·d` is the unique minimizer of `E` precisely when
`|q* − q_n| < d/2`. -/
theorem general_lattice_unique_minimizer (E0 A B q0 d : ℝ) (hB : 0 < B) (hd : 0 < d)
    (n : ℤ) (qstar : ℝ)
    (hstar : qstar = continuousMinimizer A B)
    (hcell : |qstar - (q0 + (n : ℝ) * d)| < d / 2) :
    ∀ m : ℤ, m ≠ n →
      affineEnergy E0 A B (q0 + (n : ℝ) * d) <
        affineEnergy E0 A B (q0 + (m : ℝ) * d) := by
  intro m hmn
  have hsq_n := affineEnergy_completed_square E0 A B (q0 + (n : ℝ) * d) hB
  have hsq_m := affineEnergy_completed_square E0 A B (q0 + (m : ℝ) * d) hB
  rw [← hstar] at hsq_n hsq_m
  set qn := q0 + (n : ℝ) * d with hqn
  set qm := q0 + (m : ℝ) * d with hqm
  have habs := abs_lt.mp hcell
  have hdist : (qn - qstar) ^ 2 < (qm - qstar) ^ 2 := by
    have hcases : m ≤ n - 1 ∨ n + 1 ≤ m := by omega
    rcases hcases with hle | hge
    · have hmr : qm ≤ qn - d := by
        have : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hle
        simp [hqn, hqm]; nlinarith
      nlinarith [habs.1, habs.2]
    · have hmr : qn + d ≤ qm := by
        have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
        simp [hqn, hqm]; nlinarith
      nlinarith [habs.1, habs.2]
  rw [hsq_n, hsq_m]
  nlinarith

/-- Right midpoint degeneracy: `q* = q_n + d/2` yields equal energy at `n` and `n+1`. -/
theorem general_lattice_right_midpoint_degeneracy (E0 A B q0 d : ℝ) (hB : 0 < B)
    (n : ℤ) (qstar : ℝ)
    (hstar : qstar = continuousMinimizer A B)
    (hmid : qstar = q0 + (n : ℝ) * d + d / 2) :
    affineEnergy E0 A B (q0 + (n : ℝ) * d) =
      affineEnergy E0 A B (q0 + ((n + 1 : ℤ) : ℝ) * d) := by
  have hsq_n := affineEnergy_completed_square E0 A B (q0 + (n : ℝ) * d) hB
  have hsq_n1 := affineEnergy_completed_square E0 A B (q0 + ((n + 1 : ℤ) : ℝ) * d) hB
  rw [← hstar] at hsq_n hsq_n1
  rw [hsq_n, hsq_n1, hmid]
  push_cast
  ring

/-- Integer lattice specialization: `q ∈ ℤ` is `q0=0`, `d=1`.
Nine is uniquely selected when `8.5 < q* < 9.5`. -/
theorem integer_lattice_unique_nine (E0 A B : ℝ) (hB : 0 < B)
    (qstar : ℝ) (hstar : qstar = continuousMinimizer A B)
    (hlo : (17 : ℝ) / 2 < qstar) (hhi : qstar < (19 : ℝ) / 2) :
    ∀ m : ℤ, m ≠ 9 →
      affineEnergy E0 A B ((9 : ℤ) : ℝ) < affineEnergy E0 A B (m : ℝ) := by
  have hcell : |qstar - ((0 : ℝ) + (9 : ℝ) * 1)| < (1 : ℝ) / 2 := by
    simp; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  intro m hmk
  simpa using
    general_lattice_unique_minimizer E0 A B 0 1 hB (by norm_num) 9 qstar hstar hcell m hmk

/-- Threefold lattice specialization: `q ∈ 3ℤ` is `q0=0`, `d=3`.
Nine is uniquely selected when `7.5 < q* < 10.5`. -/
theorem threefold_lattice_unique_nine (E0 A B : ℝ) (hB : 0 < B)
    (qstar : ℝ) (hstar : qstar = continuousMinimizer A B)
    (hlo : (15 : ℝ) / 2 < qstar) (hhi : qstar < (21 : ℝ) / 2) :
    ∀ m : ℤ, m ≠ 3 →
      affineEnergy E0 A B ((9 : ℤ) : ℝ) <
        affineEnergy E0 A B ((0 : ℝ) + (m : ℝ) * 3) := by
  have hcell : |qstar - ((0 : ℝ) + (3 : ℝ) * 3)| < (3 : ℝ) / 2 := by
    simp; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  intro m hmk
  have h :=
    general_lattice_unique_minimizer E0 A B 0 3 hB (by norm_num) 3 qstar hstar hcell m hmk
  convert h using 1
  norm_num

/-- Compatibility alias: existing ℤ nine-turn criterion (T046 public name). -/
theorem unique_nine_turn_of_integer_lattice (u0 u1 : E) (hu1 : u1 ≠ 0)
    (hlo : (17 : ℝ) / 2 < affineEnergyMinimizer u0 u1)
    (hhi : affineEnergyMinimizer u0 u1 < (19 : ℝ) / 2) :
    ∀ m : ℤ, m ≠ 9 →
      affineKineticEnergy u0 u1 ((9 : ℤ) : ℝ) < affineKineticEnergy u0 u1 (m : ℝ) :=
  unique_nine_turn_selection_criterion u0 u1 hu1 hlo hhi

/-- Physical affine energy matches the abstract quadratic form. -/
theorem affineKineticEnergy_eq_affineEnergy (u0 u1 : E) (q : ℝ) :
    affineKineticEnergy u0 u1 q =
      affineEnergy ((1 / 2) * ‖u0‖ ^ 2) ⟪u0, u1⟫ ((1 / 2) * ‖u1‖ ^ 2) q := by
  rw [affineKineticEnergy_quadratic]
  unfold affineEnergy
  ring

theorem affineEnergyMinimizer_eq_continuousMinimizer (u0 u1 : E) (hu1 : u1 ≠ 0) :
    affineEnergyMinimizer u0 u1 =
      continuousMinimizer ⟪u0, u1⟫ ((1 / 2) * ‖u1‖ ^ 2) := by
  unfold affineEnergyMinimizer continuousMinimizer
  have hnorm : ‖u1‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hu1))
  field_simp [hnorm]

/-- Conditional threefold nine-turn criterion on the physical affine model:
among multiples of 3, `q = 9` is unique when `7.5 < q* < 10.5`. -/
theorem unique_nine_turn_threefold_criterion (u0 u1 : E) (hu1 : u1 ≠ 0)
    (hlo : (15 : ℝ) / 2 < affineEnergyMinimizer u0 u1)
    (hhi : affineEnergyMinimizer u0 u1 < (21 : ℝ) / 2) :
    ∀ m : ℤ, m ≠ 3 →
      affineKineticEnergy u0 u1 ((9 : ℤ) : ℝ) <
        affineKineticEnergy u0 u1 ((3 * m : ℤ) : ℝ) := by
  intro m hm3
  have hB : (0 : ℝ) < (1 / 2) * ‖u1‖ ^ 2 := by
    have : 0 < ‖u1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
    positivity
  set qstar := affineEnergyMinimizer u0 u1
  have hstar : qstar = continuousMinimizer ⟪u0, u1⟫ ((1 / 2) * ‖u1‖ ^ 2) :=
    affineEnergyMinimizer_eq_continuousMinimizer u0 u1 hu1
  have habs :=
    threefold_lattice_unique_nine
      ((1 / 2) * ‖u0‖ ^ 2) ⟪u0, u1⟫ ((1 / 2) * ‖u1‖ ^ 2) hB
      qstar hstar hlo hhi m hm3
  -- Abstract lattice uses `↑m * 3`; physical statement uses `↑(3 * m)`.
  have hcast : ((3 * m : ℤ) : ℝ) = (m : ℝ) * 3 := by push_cast; ring
  simpa [affineKineticEnergy_eq_affineEnergy, hcast] using habs

/-- Global topological label correspondence: projected-axis `SL = q − 3` and
A008 native `SL = m − 6` match when `m = q + 3`. -/
theorem winding_label_correspondence (q m : ℤ) :
    (m = q + 3) ↔ (m - 6 = q - 3) := by
  constructor <;> intro h <;> omega

/-- Frame-label translation covariance of the continuous minimizer under
`q ↦ q + δ` (energy coefficients transform so the physical ranking is preserved). -/
theorem continuousMinimizer_translate (A B δ : ℝ) (hB : B ≠ 0) :
    continuousMinimizer A B + δ = continuousMinimizer (A - 2 * B * δ) B := by
  unfold continuousMinimizer
  field_simp [hB]
  ring

/-- Triple Gear mechanical→Euler locking bridge remains unresolved. -/
def tripleGearLockingObligation : String :=
  "UNRESOLVED_TRIPLE_GEAR_MECHANICAL_TO_EULER_LOCKING"

theorem triple_gear_locking_obligation_recorded :
    tripleGearLockingObligation =
      "UNRESOLVED_TRIPLE_GEAR_MECHANICAL_TO_EULER_LOCKING" :=
  rfl

/-- C₃ symmetry does not by itself force the admissible lattice to be `3ℤ`. -/
def c3DoesNotForceThreefoldLattice : String :=
  "NO_C3_IMPLIES_3Z_ADMISSIBILITY"

theorem c3_does_not_force_threefold_lattice :
    c3DoesNotForceThreefoldLattice = "NO_C3_IMPLIES_3Z_ADMISSIBILITY" :=
  rfl

end SST.FiniteCore.TwistClosure
