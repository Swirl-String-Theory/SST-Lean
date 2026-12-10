import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace SST

/-- Canon eq:swirl_clock with `v` the scalar speed of the chosen clock reduction. -/
noncomputable def swirlClock (v c : ℝ) : ℝ := Real.sqrt (1 - (v / c) ^ 2)

/-- SST_T004: on the stated physical domain the radicand is real and the rate lies in [0, 1]. -/
theorem swirlClock_bounds {v c : ℝ} (hc : 0 < c) (hv : 0 ≤ v) (hvc : v ≤ c) :
    0 ≤ 1 - (v / c) ^ 2 ∧ 0 ≤ swirlClock v c ∧ swirlClock v c ≤ 1 := by
  have hnonneg : 0 ≤ v / c := div_nonneg hv hc.le
  have hle : v / c ≤ 1 := (div_le_iff₀ hc).2 (by simpa using hvc)
  have hsquare : (v / c) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hle)]
  have hroot := Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg (v / c)))
  exact ⟨sub_nonneg.mpr hsquare, Real.sqrt_nonneg _, by simpa [swirlClock] using hroot⟩

/-- T004 for signed velocity components, on the whole real physical domain. -/
theorem swirlClock_bounds_of_abs_le {v c : ℝ} (hc : 0 < c) (hvc : |v| ≤ c) :
    0 ≤ 1 - (v / c) ^ 2 ∧ 0 ≤ swirlClock v c ∧ swirlClock v c ≤ 1 := by
  simpa only [swirlClock, div_pow, sq_abs] using swirlClock_bounds hc (abs_nonneg v) hvc

theorem swirlClock_neg (v c : ℝ) : swirlClock (-v) c = swirlClock v c := by
  simp only [swirlClock, neg_div, neg_sq]

theorem swirlClock_rest (c : ℝ) : swirlClock 0 c = 1 := by
  simp [swirlClock]

theorem swirlClock_atC {c : ℝ} (hc : 0 < c) : swirlClock c c = 0 := by
  simp [swirlClock, hc.ne']

theorem swirlClock_atNegC {c : ℝ} (hc : 0 < c) : swirlClock (-c) c = 0 :=
  (swirlClock_neg c c).trans (swirlClock_atC hc)

end SST
