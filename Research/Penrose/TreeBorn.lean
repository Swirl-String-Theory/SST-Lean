import Research.Penrose.TreeProjectors
import Research.Penrose.NormAdapter
import Mathlib.Tactic

/-! # The finite Born sum and the Penrose tree factor -/

open scoped BigOperators

namespace SST.Penrose

def bornWeight (α w : ℚ) : Option ℚ := if 0 < α then some (w / α) else none

theorem treeBorn_eq_penroseNormRatio (α β γ s r : ℚ) (ha : 0 < α) (hs : 0 < s)
    (hr : 0 < r) (htrace : γ = s*r) :
    bornWeight α (β/s) = probabilityFromNorms α β γ r := by
  have hg : 0 < γ := htrace ▸ mul_pos hs hr
  simp only [bornWeight, probabilityFromNorms, ha, hg, and_self, ite_true, Option.some.injEq]
  rw [htrace]
  field_simp

theorem treeBorn_sum_one {ι : Type*} [Fintype ι] (α : ℚ) (w : ι → ℚ) (hα : 0 < α)
    (hcomplete : ∑ i, w i = α) : ∑ i, w i / α = 1 := by
  rw [← Finset.sum_div, hcomplete, div_self (ne_of_gt hα)]

theorem treeBorn_bounds {ι : Type*} [Fintype ι] (α : ℚ) (w : ι → ℚ)
    (hα : 0 < α) (hw : ∀ i, 0 ≤ w i) (hcomplete : ∑ i, w i = α) (i : ι) :
    0 ≤ w i / α ∧ w i / α ≤ 1 := by
  classical
  refine ⟨div_nonneg (hw i) hα.le, (div_le_one hα).2 ?_⟩
  rw [← hcomplete]
  exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ _)

theorem treeBorn_zero_iff_branch_zero (α w : ℚ) (hα : 0 < α) :
    bornWeight α w = some 0 ↔ w = 0 := by
  simp [bornWeight, hα, ne_of_gt hα]

end SST.Penrose
