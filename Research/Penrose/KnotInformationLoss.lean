import Research.Penrose.KauffmanBracket

/-!
# Negative-one specialization loses knot information

The named witnesses are the standard closures of two-strand braids. The
algebraic assertions compare their evaluations, without assuming that equality
of either evaluation characterizes diagrams or geometric embeddings.
-/

namespace SST.Penrose

noncomputable section

def twoStrandBinor (k : ℤ) : ℤ := evaluateNegOne (laurentLoop * twoStrandNormalized k)

theorem binor_eval_trefoil_eq_unknot : twoStrandBinor 3 = twoStrandBinor 1 := by
  norm_num [twoStrandBinor, evaluateNegOne_normalized, twoStrandUsual,
    twoStrandCoefficients, bracketLoop]

theorem binor_eval_hopf_eq_unlink : twoStrandBinor 2 = twoStrandBinor 0 := by
  norm_num [twoStrandBinor, evaluateNegOne_normalized, twoStrandUsual,
    twoStrandCoefficients, bracketLoop]

theorem binor_eval_mirror_trefoils_eq : twoStrandBinor 3 = twoStrandBinor (-3) := by
  norm_num [twoStrandBinor, evaluateNegOne_normalized, twoStrandUsual,
    twoStrandCoefficients, bracketLoop]

private def rationalTwo : ℚˣ := Units.mk0 2 (by norm_num)

private def evaluateTwo : BracketLaurent →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) rationalTwo

private theorem evaluateTwo_values :
    evaluateTwo bracketA = 2 ∧ evaluateTwo bracketAInv = 1/2 ∧
    Units.map evaluateTwo.toMonoidHom curlUnit = Units.mk0 (-8) (by norm_num) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [evaluateTwo, bracketA, LaurentPolynomial.eval₂_T, rationalTwo]
  · norm_num [evaluateTwo, bracketAInv, LaurentPolynomial.eval₂_T, rationalTwo]
  · apply Units.ext
    norm_num [evaluateTwo, curlUnit, LaurentPolynomial.eval₂_T, rationalTwo]

private theorem evaluateTwo_curl : evaluateTwo curlUnit.val = -8 :=
  congrArg Units.val evaluateTwo_values.2.2

theorem trefoil_unknot_brackets_ne : twoStrandNormalized 3 ≠ twoStrandNormalized 1 := by
  intro h
  have h' := congrArg evaluateTwo h
  norm_num [twoStrandNormalized, map_writheNormalize, map_twoStrandUsual,
    evaluateTwo_values.1, evaluateTwo_values.2.1, evaluateTwo_curl,
    twoStrandUsual, twoStrandCoefficients, bracketLoop] at h'

theorem trefoil_mirror_brackets_ne : twoStrandNormalized 3 ≠ twoStrandNormalized (-3) := by
  intro h
  have h' := congrArg evaluateTwo h
  norm_num [twoStrandNormalized, map_writheNormalize, map_twoStrandUsual,
    evaluateTwo_values.1, evaluateTwo_values.2.1, evaluateTwo_curl,
    twoStrandUsual, twoStrandCoefficients, bracketLoop] at h'

theorem hopf_unlink_brackets_ne : twoStrandNormalized 2 ≠ twoStrandNormalized 0 := by
  intro h
  have h' := congrArg evaluateTwo h
  norm_num [twoStrandNormalized, map_writheNormalize, map_twoStrandUsual,
    evaluateTwo_values.1, evaluateTwo_values.2.1, evaluateTwo_curl,
    twoStrandUsual, twoStrandCoefficients, bracketLoop] at h'

theorem not_factor_through_of_collision {X Y Z : Type*} (invariant : X → Y) (label : X → Z)
    {x y : X} (hinv : invariant x = invariant y) (hlabel : label x ≠ label y) :
    ¬ ∃ decode : Y → Z, ∀ x, decode (invariant x) = label x := by
  rintro ⟨decode, h⟩
  exact hlabel ((h x).symm.trans ((congrArg decode hinv).trans (h y)))

theorem normalized_bracket_not_factor_through_binor :
    ¬ ∃ decode : ℤ → BracketLaurent, ∀ k, decode (twoStrandBinor k) = twoStrandNormalized k :=
  not_factor_through_of_collision twoStrandBinor twoStrandNormalized
    binor_eval_trefoil_eq_unknot trefoil_unknot_brackets_ne

end

end SST.Penrose
