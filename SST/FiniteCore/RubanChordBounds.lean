import SST.FiniteCore.RubanAnalytic
import SST.FiniteCore.RubanMeridionalFlatten
import SST.FiniteCore.RubanNormalSeparation

/-!
# S2.1 — Periodic chord reduction (RC6.4 §13)

Any two angular parameters `s, t` of the analytic Ruban centerline `X_b` admit a
representative `t'` of `t` modulo the `2π` period with `|s - t'| ≤ π`. This lets the
Amendment C/D region estimates in `RubanNormalSeparation.lean`, which are stated for
`0 < |s-t| ≤ π`, be applied to *any* pair of real parameters after reduction.

The reduction itself reuses the generic periodic-representative lemma
`exists_rep_Ioc_at` (already proved and used for the T014 ribbon in
`RubanMeridionalFlatten.lean`); no new periodicity machinery is introduced here.
-/

namespace SST.FiniteCore

open Real

/-- **Periodic reduction.** For any `s, t : ℝ`, there is a representative `t'` with
`X_b(t') = X_b(t)` and `|s - t'| ≤ π`. Distinct-point hypotheses on `s, t'` recover the
domain `0 < |s - t'| ≤ π` used by the near/intermediate/antipodal chord estimates. -/
theorem ruban_periodic_reduction (R0 b s t : ℝ) :
    ∃ t', rubanCenterline R0 b t' = rubanCenterline R0 b t ∧ |s - t'| ≤ Real.pi := by
  obtain ⟨t', ht'mem, ht'eq⟩ :=
    exists_rep_Ioc_at (rubanCenterline_periodic R0 b) (s - Real.pi) t
  refine ⟨t', ht'eq, ?_⟩
  rw [abs_le]
  constructor <;> linarith [ht'mem.1, ht'mem.2]

/-- Reduction with an explicit angular half-period bound `|s - t'| ≤ π` packaged together
with the exact compact chord identity from `RubanNormalSeparation.lean`, evaluated at the
reduced parameter `t'`. This is the form used downstream by `RubanReach.lean`: distances
between `X_b(s)` and `X_b(t)` for *arbitrary* `s, t` equal distances between `X_b(s)` and a
representative at angular separation at most `π`. -/
theorem ruban_chord_reduced (R0 b s t : ℝ) :
    ∃ t', rubanCenterline R0 b t' = rubanCenterline R0 b t ∧ |s - t'| ≤ Real.pi ∧
      ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 =
        R0 ^ 2 *
          (4 * b ^ 2 * Real.sin (3 * (s - t') / 2) ^ 2 +
            4 * rubanPlanarRadiusFactor b s * rubanPlanarRadiusFactor b t' *
              Real.sin (s - t') ^ 2) := by
  obtain ⟨t', heq, hd⟩ := ruban_periodic_reduction R0 b s t
  refine ⟨t', heq, hd, ?_⟩
  rw [← heq]
  exact rubanCenterline_norm_sq_diff_compact R0 b s t'

/-- Convenience corollary used by `RubanReach.lean`: the all-normal strict nearest-point
inequality (near/intermediate/antipodal regions, `RubanNormalSeparation.lean`) applies at
basepoint `s` against *any* other parameter `t`, after replacing `t` by its periodic
representative `t'` with `|s-t'| ≤ π`. Equal images (`s` and `t'` collapsing to the same
point) are reported via `t' = s`. -/
theorem ruban_reduced_nearest_point_input {R0 b s t : ℝ} :
    ∃ t', rubanCenterline R0 b t' = rubanCenterline R0 b t ∧
      (t' = s ∨ (s ≠ t' ∧ |s - t'| ≤ Real.pi)) := by
  obtain ⟨t', heq, hd⟩ := ruban_periodic_reduction R0 b s t
  by_cases hst : t' = s
  · exact ⟨t', heq, Or.inl hst⟩
  · exact ⟨t', heq, Or.inr ⟨Ne.symm hst, hd⟩⟩

end SST.FiniteCore
