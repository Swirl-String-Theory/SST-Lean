import SST.SwirlClock.Bounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.FieldSimp

namespace SST

open scoped Asymptotics Topology

private theorem quartic_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by
  exact (show Even (4 : ℕ) from ⟨2, rfl⟩).pow_nonneg x

/-- T005. The exact signed error of the quadratic approximation to the Swirl Clock. -/
theorem swirlClock_quadratic_remainder {v c : ℝ} (hc : 0 < c) (hvc : |v| ≤ c) :
    swirlClock v c - (1 - (v / c) ^ 2 / 2) =
      -((v / c) ^ 4) / (2 * (1 + swirlClock v c) ^ 2) := by
  obtain ⟨hRadicand, hClock, _⟩ := swirlClock_bounds_of_abs_le hc hvc
  have hSquare : swirlClock v c ^ 2 = 1 - (v / c) ^ 2 := Real.sq_sqrt hRadicand
  have hDenom : 1 + swirlClock v c ≠ 0 := by linarith
  have hRationalized : 1 - swirlClock v c = (v / c) ^ 2 / (1 + swirlClock v c) := by
    apply (eq_div_iff hDenom).2
    nlinarith only [hSquare]
  calc
    _ = -((1 - swirlClock v c) ^ 2) / 2 := by nlinarith only [hSquare]
    _ = _ := by
      rw [hRationalized]
      field_simp [hDenom]

/-- The quadratic approximation overestimates the clock by a uniformly quartic error. -/
theorem swirlClock_quadratic_error_bounds {v c : ℝ} (hc : 0 < c) (hvc : |v| ≤ c) :
    (v / c) ^ 4 / 8 ≤ (1 - (v / c) ^ 2 / 2) - swirlClock v c ∧
      (1 - (v / c) ^ 2 / 2) - swirlClock v c ≤ (v / c) ^ 4 / 2 := by
  obtain ⟨_, hClockNonneg, hClockLeOne⟩ := swirlClock_bounds_of_abs_le hc hvc
  have hError : (1 - (v / c) ^ 2 / 2) - swirlClock v c =
      (v / c) ^ 4 / (2 * (1 + swirlClock v c) ^ 2) := by
    have hRemainder := swirlClock_quadratic_remainder hc hvc
    rw [neg_div] at hRemainder
    linarith only [hRemainder]
  have hLower : (2 : ℝ) ≤ 2 * (1 + swirlClock v c) ^ 2 := by
    have hSum : 1 ≤ 1 + swirlClock v c := by linarith
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hSum 2]
  have hUpper : 2 * (1 + swirlClock v c) ^ 2 ≤ 8 := by
    have hSum : 1 + swirlClock v c ≤ 2 := by linarith
    have hNonneg : 0 ≤ 1 + swirlClock v c := by linarith
    nlinarith only [pow_le_pow_left₀ hNonneg hSum 2]
  rw [hError]
  have hQuartic := quartic_nonneg (v / c)
  exact ⟨div_le_div_of_nonneg_left hQuartic (lt_of_lt_of_le (by norm_num) hLower) hUpper,
    div_le_div_of_nonneg_left hQuartic (by norm_num) hLower⟩

/-- With fixed positive `c`, the error is O((v/c)^4) as `v → 0`. -/
theorem swirlClock_quadratic_isBigO {c : ℝ} (hc : 0 < c) :
    (fun v : ℝ => swirlClock v c - (1 - (v / c) ^ 2 / 2))
      =O[𝓝 (0 : ℝ)] (fun v => (v / c) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with v hv
  have hvc : |v| ≤ c := le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hv)
  obtain ⟨hLower, hUpper⟩ := swirlClock_quadratic_error_bounds hc hvc
  have hQuartic := quartic_nonneg (v / c)
  have hSign : swirlClock v c - (1 - (v / c) ^ 2 / 2) ≤ 0 := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonpos hSign, abs_of_nonneg hQuartic]
  linarith

end SST
