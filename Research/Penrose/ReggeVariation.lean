import Research.Penrose.TetrahedronGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Euclidean Schläfli cancellation and a regulated radial state sum -/

open scoped BigOperators

namespace SST.Penrose

def radialDimensionSum (N : ℕ) : ℕ := ∑ n ∈ Finset.range (N+1), (n+1)^2

theorem radialDimensionSum_cubic (N : ℕ) :
    6*radialDimensionSum N = (N+1)*(N+2)*(2*N+3) := by
  induction N with
  | zero => decide
  | succ N ih =>
    unfold radialDimensionSum at *
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

theorem radialDimensionSum_diverges (bound : ℕ) : ∃ cutoff, bound < radialDimensionSum cutoff := by
  refine ⟨bound, ?_⟩
  have hl : (bound+1)^2 ≤ radialDimensionSum bound := by
    apply Finset.single_le_sum (f := fun n : ℕ => (n+1)^2)
    · exact fun _ _ => Nat.zero_le _
    · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
  have h : bound+1 ≤ (bound+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

theorem zeroBoundary_radial_term (n : ℕ) :
    ((n+1 : ℕ) : ℚ)^4 * (1/((n+1 : ℕ) : ℚ))^2 = ((n+1 : ℕ) : ℚ)^2 := by
  have h : (((n+1 : ℕ) : ℚ)) ≠ 0 := by positivity
  field_simp

theorem zeroBoundary_special_kernel_square (n : ℕ) :
    (((n+1).factorial : ℚ)/(n.factorial : ℚ))^2 *
      ((n.factorial : ℚ)/((n+1).factorial : ℚ))^3 = 1/((n : ℚ)+1) := by
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n : ℚ)+1 ≠ 0 := by positivity
  field_simp

noncomputable section

def normalGramRate {F K : Type*} [Fintype K] (normal rate : F → K → ℝ)
    (i j : F) : ℝ := ∑ k, (rate i k * normal j k + normal i k * rate j k)

theorem weighted_normal_rate_zero {F K : Type*} [Fintype F] [Fintype K]
    (area : F → ℝ) (normal rate : F → K → ℝ)
    (hclosure : ∀ k, ∑ i, area i * normal i k = 0) :
    ∑ i, ∑ j, area i * area j * normalGramRate normal rate i j = 0 := by
  have h (k : K) :
      ∑ i, ∑ j, area i * area j * (rate i k * normal j k + normal i k * rate j k) = 0 := by
    calc
      _ = ∑ i, ∑ j, ((area i*rate i k)*(area j*normal j k) +
          (area i*normal i k)*(area j*rate j k)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hclosure, mul_zero,
          ← Finset.sum_mul, zero_mul, zero_add]
  unfold normalGramRate
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, area i * area j * (rate i k * normal j k + normal i k * rate j k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, area i * area j * (rate i k * normal j k + normal i k * rate j k) := by
      rw [Finset.sum_comm]
    _ = 0 := by simp [h]

theorem schlaefli_weighted_cancel {F K : Type*} [Fintype F] [Fintype K]
    (area : F → ℝ) (normal rate : F → K → ℝ) (length angleRate : F → F → ℝ)
    (scale : ℝ) (hvol : scale ≠ 0)
    (hclosure : ∀ k, ∑ i, area i * normal i k = 0)
    (hmetric : ∀ i j, area i * area j * normalGramRate normal rate i j =
      scale * (length i j * angleRate i j)) :
    ∑ i, ∑ j, length i j * angleRate i j = 0 := by
  have hzero := weighted_normal_rate_zero area normal rate hclosure
  simp only [hmetric, ← Finset.mul_sum] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hvol

theorem regge_boundary_variation {E T : Type*} [Fintype E] [Fintype T]
    (length rate baseline : E → ℝ) (angle angleRate : T → E → ℝ)
    (h : ∀ t, ∑ e, length e * angleRate t e = 0) :
    (∑ e, (rate e * (baseline e - ∑ t, angle t e) -
        length e * (∑ t, angleRate t e))) =
      ∑ e, rate e * (baseline e - ∑ t, angle t e) := by
  rw [Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset T))]
  simp [h]

end
end SST.Penrose
