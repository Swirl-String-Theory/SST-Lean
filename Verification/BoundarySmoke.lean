import SST

open SST

-- Rest and both signed endpoints of the clock domain.
example : swirlClock 0 5 = 1 ∧ swirlClock 5 5 = 0 ∧ swirlClock (-5) 5 = 0 :=
  ⟨swirlClock_rest 5, swirlClock_atC (by norm_num), swirlClock_atNegC (by norm_num)⟩

example : (1 - ((-5 : ℝ) / 5) ^ 2 / 2) - swirlClock (-5) 5 = 1 / 2 := by
  rw [swirlClock_atNegC (by norm_num : (0 : ℝ) < 5)]
  norm_num

-- The conversion loses reversibility when c vanishes.
example : ¬ ((0 : ℝ) = massEquivalentDensity 1 0 ↔ (0 : ℝ) * 0 ^ 2 = 1) := by
  norm_num [massEquivalentDensity]

example : massFromHorn 3 1 2 3 = massFromHorn 6 2 1 3 := by
  have h := massFromHorn_scale (density := 6) (v := 2) (r := 1) (c := 3)
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
  norm_num at h
  exact h

-- At c = 0, equal masses can correspond to different horn products.
example : massFromHorn 3 1 2 0 = massFromHorn 6 2 2 0 ∧
    (3 : ℝ) * 1 ^ 2 * 2 ^ 3 ≠ 6 * 2 ^ 2 * 2 ^ 3 := by
  norm_num [massFromHorn]
