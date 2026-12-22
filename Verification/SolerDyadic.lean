import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped BigOperators ENNReal

namespace Verification.SolerDyadic

/-- The finite dyadic tail sum, indexed from one through `N`. -/
def finiteTailSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k ≤ j then a (j + 1) else 0

/-- Reordering the finite triangular sum counts the `j`th term exactly `j` times. -/
theorem finite_tail_identity (a : ℕ → ℝ) (N : ℕ) :
    finiteTailSum a N = ∑ j ∈ Finset.range N, (j + 1 : ℝ) * a (j + 1) := by
  unfold finiteTailSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  have hfilter :
      (Finset.range N).filter (fun k => k ≤ j) = Finset.range (j + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter]
  rw [hfilter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Tonelli's theorem for nonnegative series gives the infinite tail identity. -/
theorem infinite_tail_identity (a : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑' j : ℕ, if k ≤ j then a j else 0) =
      ∑' j : ℕ, (j + 1 : ℝ≥0∞) * a j := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr (fun (j : ℕ) => ?_)
  have hsum :
      (∑' k : ℕ, if k ≤ j then a j else 0) =
        ∑ k ∈ Finset.range (j + 1), if k ≤ j then a j else 0 :=
    tsum_eq_sum
      (L := SummationFilter.unconditional ℕ)
      (f := fun k : ℕ => if k ≤ j then a j else 0)
      (s := Finset.range (j + 1)) (fun k hk => by
        have hnot : ¬ k < j + 1 := by simpa only [Finset.mem_range] using hk
        have hjk : j < k := Nat.lt_of_succ_le (Nat.le_of_not_lt hnot)
        simp [not_le_of_gt hjk])
  have hrow :
      (∑' k : ℕ, if k ≤ j then a j else 0) = (j + 1 : ℝ≥0∞) * a j := by
    rw [hsum]
    calc
      _ = ∑ k ∈ Finset.range (j + 1), a j := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        simp [hkj]
      _ = (j + 1 : ℝ≥0∞) * a j := by
        simp [Finset.sum_const, nsmul_eq_mul]
  rw [hrow]

/-- A finitely supported sequence and its index-weighted sequence are summable. -/
theorem finite_support_weighted_summable {a : ℕ → ℝ}
    (N : ℕ) (ha : ∀ n, N ≤ n → a n = 0) :
    Summable a ∧ Summable (fun n : ℕ => (n + 1 : ℝ) * a n) := by
  constructor
  · apply summable_of_ne_finset_zero (f := a) (s := Finset.range N)
    intro n hn
    exact ha n (by simpa only [Finset.mem_range, not_lt] using hn)
  · apply summable_of_ne_finset_zero (f := fun n : ℕ => (n + 1 : ℝ) * a n)
      (s := Finset.range N)
    intro n hn
    rw [ha n (by simpa only [Finset.mem_range, not_lt] using hn)]
    simp

theorem inverse_square_summable :
    Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num : 1 < 2)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (_root_.summable_nat_add_iff
      (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 h

theorem inverse_square_weighted_not_summable :
    ¬ Summable (fun n : ℕ => (n + 1 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  intro h
  have hshift :
      Summable (fun n : ℕ => (n + 1 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := h
  have hharmonic : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    refine hshift.congr fun n => ?_
    have hn : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_num
    rw [hn]
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hn0]
  have hbase : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (_root_.summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1 hharmonic
  exact Real.not_summable_one_div_natCast hbase

/-- Conditional restart step for a contour evolution on `[0,T)`.
The analytic restart construction supplies an extension up to `t + lifespan (K t)`
at every regular slice. A uniform bound on the critical norm then contradicts a
finite maximal time. The contour and singular-integral estimates live in the
restart hypothesis. -/
theorem extends_past_of_bounded_critical_norm
    {T M : ℝ} (hT : 0 < T)
    {K lifespan : ℝ → ℝ} {ExtendsTo : ℝ → Prop}
    (hK : ∀ t ∈ Set.Ico 0 T, K t ≤ M)
    (hlife : Antitone lifespan) (hpos : 0 < lifespan M)
    (hrestart : ∀ t ∈ Set.Ico 0 T, ExtendsTo (t + lifespan (K t))) :
    ∃ U > T, ExtendsTo U := by
  let d := min (T / 2) (lifespan M / 2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdT : d ≤ T / 2 := min_le_left _ _
  have hdL : d ≤ lifespan M / 2 := min_le_right _ _
  have ht : T - d ∈ Set.Ico 0 T := ⟨by linarith, by linarith⟩
  have hL := hlife (hK _ ht)
  exact ⟨T - d + lifespan (K (T - d)), by linarith, hrestart _ ht⟩

end Verification.SolerDyadic
