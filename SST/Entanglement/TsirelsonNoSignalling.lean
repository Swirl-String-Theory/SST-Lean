import SST.Entanglement.BellCHSH

/-! State-vector Tsirelson bound and finite local measurement marginals (SST_T095). -/

namespace SST.Entanglement

open Matrix
open scoped Matrix Kronecker InnerProductSpace

noncomputable section

theorem tsirelson_sos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a₀ a₁ b₀ b₁ : E} (ha₀ : ‖a₀‖ = 1) (ha₁ : ‖a₁‖ = 1)
    (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    ‖a₀ - (Real.sqrt 2)⁻¹ • (b₀ + b₁)‖ ^ 2 +
      ‖a₁ - (Real.sqrt 2)⁻¹ • (b₀ - b₁)‖ ^ 2 =
      4 - Real.sqrt 2 * chsh ⟪a₀,b₀⟫_ℝ ⟪a₀,b₁⟫_ℝ ⟪a₁,b₀⟫_ℝ ⟪a₁,b₁⟫_ℝ := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [norm_sub_sq_real, norm_sub_sq_real, ha₀, ha₁]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_pow,
    norm_add_sq_real, norm_sub_sq_real b₀ b₁, hb₀, hb₁, real_inner_smul_right,
    inner_add_right, inner_sub_right, chsh, one_pow, inv_pow, hs]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [hp.ne']
    nlinarith
  rw [hinv]
  ring

theorem tsirelson_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a₀ a₁ b₀ b₁ : E} (ha₀ : ‖a₀‖ = 1) (ha₁ : ‖a₁‖ = 1)
    (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    |chsh ⟪a₀,b₀⟫_ℝ ⟪a₀,b₁⟫_ℝ ⟪a₁,b₀⟫_ℝ ⟪a₁,b₁⟫_ℝ| ≤ 2 * Real.sqrt 2 := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have upper {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      chsh ⟪u,b₀⟫_ℝ ⟪u,b₁⟫_ℝ ⟪v,b₀⟫_ℝ ⟪v,b₁⟫_ℝ ≤ 2 * Real.sqrt 2 := by
    have h := tsirelson_sos hu hv hb₀ hb₁
    have hnon : 0 ≤ 4 - Real.sqrt 2 *
        chsh ⟪u,b₀⟫_ℝ ⟪u,b₁⟫_ℝ ⟪v,b₀⟫_ℝ ⟪v,b₁⟫_ℝ := by
      rw [← h]
      positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith
  refine abs_le.mpr ⟨?_, upper ha₀ ha₁⟩
  have h := upper (u := -a₀) (v := -a₁) (by simpa using ha₀) (by simpa using ha₁)
  simp only [inner_neg_left, chsh] at h ⊢
  linarith

def jointWeight {A B : Type*} [Fintype A] [Fintype B]
    (D : Matrix (A × B) (A × B) ℂ) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) : ℂ :=
  (D * (P ⊗ₖ Q)).trace

theorem jointWeight_identity_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (D : Matrix (A × B) (A × B) ℂ) (P : Matrix A A ℂ) :
    jointWeight D P 1 = (partialTraceB D * P).trace := by
  simp only [jointWeight, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, partialTraceB]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Finset.sum_mul]

theorem povm_no_signalling {A B J : Type*} [Fintype A] [Fintype B] [Fintype J] [DecidableEq B]
    (D : Matrix (A × B) (A × B) ℂ) (P : Matrix A A ℂ) (Q : J → Matrix B B ℂ)
    (complete : ∑ j, Q j = 1) :
    ∑ j, jointWeight D P (Q j) = (partialTraceB D * P).trace := by
  rw [← jointWeight_identity_right]
  unfold jointWeight
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← complete]
  congr 2
  ext i j : 2
  simp [Matrix.sum_apply, Finset.mul_sum]

structure BellGapContract where
  cosineReadout : Prop
  chshViolation : Prop
  bornWeights : Prop
  noSignalling : Prop

def closesBellGap (g : BellGapContract) : Prop :=
  g.cosineReadout ∧ g.chshViolation ∧ g.bornWeights ∧ g.noSignalling

/-- A scalar overlap penalty alone cannot determine the four conditions. -/
theorem overlapPenalty_does_not_determine_bellClosure (energy : ℝ) :
    ∃ good bad : ℝ × BellGapContract, good.1 = energy ∧ bad.1 = energy ∧
      closesBellGap good.2 ∧ ¬ closesBellGap bad.2 := by
  exact ⟨(energy, ⟨True, True, True, True⟩), (energy, ⟨False, False, False, False⟩),
    rfl, rfl, ⟨trivial, trivial, trivial, trivial⟩, fun h => h.1⟩

end
end SST.Entanglement
