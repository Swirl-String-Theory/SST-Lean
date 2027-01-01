import Research.Penrose.NormAdapter
import Research.Penrose.SpinLabels
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

/-! # The finite probability law for disjoint, maximally mixed spin labels -/

open scoped BigOperators

namespace SST.Penrose

def mixedProb (a b c : ℕ) : ℚ :=
  if Admissible a b c then (spinDim c : ℚ) / (spinDim a * spinDim b : ℕ) else 0

theorem mixedProb_nonneg (a b c : ℕ) : 0 ≤ mixedProb a b c := by
  unfold mixedProb
  split
  · exact div_nonneg (by exact_mod_cast Nat.zero_le (spinDim c))
      (by exact_mod_cast Nat.zero_le (spinDim a * spinDim b))
  · exact le_rfl

theorem mixedProb_sum_one (a b : ℕ) : ∑ c ∈ admissibleOutputs a b, mixedProb a b c = 1 := by
  have h (c : ℕ) (hc : c ∈ admissibleOutputs a b) :
      mixedProb a b c = (spinDim c : ℚ) / (spinDim a * spinDim b : ℕ) := by
    simp [mixedProb, mem_admissibleOutputs.mp hc]
  have hdim : (∑ c ∈ admissibleOutputs a b, (spinDim c : ℚ)) = ((spinDim a * spinDim b : ℕ) : ℚ) := by
    exact_mod_cast coupling_dim a b
  have hn : 0 < ((spinDim a * spinDim b : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, hdim, div_self (ne_of_gt hn)]

/-- On independent inputs the coupled network is the single vertex with two
free edges extended. The scalar reduction uses equality and positivity of its
norm and the fresh single vertex norm. These are explicit graph-side premises. -/
theorem probabilityFromNorms_eq_mixedProb {a b c : ℕ} (h : Admissible a b c)
    {vertexNorm : ℚ} (hv : 0 < vertexNorm) :
    probabilityFromNorms (spinDim a * spinDim b : ℕ) vertexNorm vertexNorm (spinDim c) =
      some (mixedProb a b c) := by
  have ha : 0 < ((spinDim a * spinDim b : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  simp only [Nat.cast_mul] at ha
  simp [probabilityFromNorms, ha, hv, mixedProb, h]
  field_simp [ne_of_gt ha, ne_of_gt hv]

theorem probabilityFromNorms_zero_input (beta gamma output : ℚ) :
    probabilityFromNorms 0 beta gamma output = none := by simp [probabilityFromNorms]

theorem probabilityFromNorms_zero_vertex (alpha beta output : ℚ) :
    probabilityFromNorms alpha beta 0 output = none := by simp [probabilityFromNorms]

theorem independent_spin_half_probs : mixedProb 1 1 0 = 1 / 4 ∧ mixedProb 1 1 2 = 3 / 4 := by
  have h₀ : Admissible 1 1 0 := by decide
  have h₂ : Admissible 1 1 2 := by decide
  norm_num [mixedProb, h₀, h₂, spinDim]

/-- The electronic p. 24 expansion multiplies by the vertex factorial ratio. -/
def printedExpandedRatio (alpha beta gamma output : ℚ) : ℚ := beta * output * gamma / alpha

theorem printed_formula_counterexample :
    printedExpandedRatio 4 2 2 1 = 1 ∧ printedExpandedRatio 4 6 6 3 = 27 ∧
    printedExpandedRatio 4 2 2 1 + printedExpandedRatio 4 6 6 3 = 28 := by
  norm_num [printedExpandedRatio]

end SST.Penrose
