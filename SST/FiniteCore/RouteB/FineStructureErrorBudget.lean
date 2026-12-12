import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import SST.FiniteCore.BEMScaleCovariance

/-!
# T044 — Fine-structure error budget with M-sensitivity (RC2)

Candidate budget

`F = ½ (C·L + ΔF / (M·L²))`

with positive denominator bounds, genuine `HasDerivAt` theorems in each independent
variable, and interval propagation for signed spectral corrections using
`RigorousBudgetInputs`.
-/

namespace SST.FiniteCore.RouteB

/-- Candidate fine-structure budget. -/
noncomputable def fineStructureBudget (C L DeltaF M : ℝ) : ℝ :=
  (1 / 2) * (C * L + DeltaF / (M * L ^ 2))

theorem fineStructureBudget_eq (C L DeltaF M : ℝ) :
    fineStructureBudget C L DeltaF M =
      (1 / 2) * (C * L + DeltaF / (M * L ^ 2)) :=
  rfl

/-- Denominator positivity for the spectral correction term. -/
theorem fineStructure_denom_pos {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    0 < M * L ^ 2 := by
  positivity

/-- Algebraic rewrite separating the `C·L` and `ΔF/(M L²)` contributions.
Not a derivative identity (RC2 rename of the former `fineStructureBudget_dF_dM`). -/
theorem fineStructureBudget_split_M_term (C L DeltaF M : ℝ) (hM : M ≠ 0) (hL : L ≠ 0) :
    fineStructureBudget C L DeltaF M =
      (1 / 2) * C * L + DeltaF / (2 * M * L ^ 2) := by
  unfold fineStructureBudget
  field_simp [hM, hL]

/-- Compatibility alias retained for older smoke references. -/
theorem fineStructureBudget_dF_dM (C L DeltaF M : ℝ) (hM : M ≠ 0) (hL : L ≠ 0) :
    fineStructureBudget C L DeltaF M =
      (1 / 2) * C * L + DeltaF / (2 * M * L ^ 2) :=
  fineStructureBudget_split_M_term C L DeltaF M hM hL

/-- Decreasing in `M` when `ΔF > 0` and `M,L > 0`. -/
theorem fineStructureBudget_antimono_M {C L DeltaF M₁ M₂ : ℝ}
    (hL : 0 < L) (hD : 0 < DeltaF) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hle : M₁ ≤ M₂) :
    fineStructureBudget C L DeltaF M₂ ≤ fineStructureBudget C L DeltaF M₁ := by
  unfold fineStructureBudget
  have hden1 : 0 < M₁ * L ^ 2 := fineStructure_denom_pos hM₁ hL
  have hden2 : 0 < M₂ * L ^ 2 := fineStructure_denom_pos hM₂ hL
  have hfrac : DeltaF / (M₂ * L ^ 2) ≤ DeltaF / (M₁ * L ^ 2) := by
    refine div_le_div_of_nonneg_left hD.le hden1 ?_
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg L)
  linarith

/-! ## Genuine HasDerivAt theorems in each independent variable -/

theorem hasDerivAt_fineStructureBudget_C (L DeltaF M C : ℝ) (_hM : M ≠ 0) (_hL : L ≠ 0) :
    HasDerivAt (fun c => fineStructureBudget c L DeltaF M) ((1 / 2) * L) C := by
  have hf :
      (fun c : ℝ => fineStructureBudget c L DeltaF M) =
        fun c => ((1 / 2) * L) * c + (1 / 2) * (DeltaF / (M * L ^ 2)) := by
    funext c; unfold fineStructureBudget; ring
  rw [hf]
  have hfun :
      (fun c : ℝ => ((1 / 2) * L) * c + (1 / 2) * (DeltaF / (M * L ^ 2))) =
        (fun c => ((1 / 2) * L) * c) + fun _ => (1 / 2) * (DeltaF / (M * L ^ 2)) :=
    rfl
  rw [hfun]
  simpa using (HasDerivAt.const_mul ((1 / 2) * L) (hasDerivAt_id C)).add
    (hasDerivAt_const C ((1 / 2) * (DeltaF / (M * L ^ 2))))

theorem hasDerivAt_fineStructureBudget_DeltaF (C L M DeltaF : ℝ) (hM : M ≠ 0) (hL : L ≠ 0) :
    HasDerivAt (fun d => fineStructureBudget C L d M) (1 / (2 * (M * L ^ 2))) DeltaF := by
  have hden : M * L ^ 2 ≠ 0 := mul_ne_zero hM (pow_ne_zero 2 hL)
  -- Coefficient form matches Mathlib's simplified `const_mul` result.
  have hf :
      (fun d : ℝ => fineStructureBudget C L d M) =
        fun d => (1 / 2) * C * L + ((L ^ 2)⁻¹ * M⁻¹ * (2 : ℝ)⁻¹) * d := by
    funext d; unfold fineStructureBudget; field_simp [hden]; try ring
  rw [hf]
  have hfun :
      (fun d : ℝ => (1 / 2) * C * L + ((L ^ 2)⁻¹ * M⁻¹ * (2 : ℝ)⁻¹) * d) =
        (fun _ => (1 / 2) * C * L) + fun d => ((L ^ 2)⁻¹ * M⁻¹ * (2 : ℝ)⁻¹) * d :=
    rfl
  rw [hfun]
  have hcoeff : (L ^ 2)⁻¹ * M⁻¹ * (2 : ℝ)⁻¹ = 1 / (2 * (M * L ^ 2)) := by
    field_simp [hden]
  have h := (hasDerivAt_const DeltaF ((1 / 2) * C * L)).add
    (HasDerivAt.const_mul ((L ^ 2)⁻¹ * M⁻¹ * (2 : ℝ)⁻¹) (hasDerivAt_id DeltaF))
  simpa [← hcoeff] using h

theorem hasDerivAt_fineStructureBudget_M (C L DeltaF M : ℝ) (hM : M ≠ 0) (hL : L ≠ 0) :
    HasDerivAt (fun m => fineStructureBudget C L DeltaF m)
      (-DeltaF / (2 * M ^ 2 * L ^ 2)) M := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hf :
      (fun m : ℝ => fineStructureBudget C L DeltaF m) =
        fun m => (1 / 2) * C * L + ((1 / 2) * DeltaF * (L ^ 2)⁻¹) * m⁻¹ := by
    funext m; unfold fineStructureBudget; field_simp [hL2]; try ring
  rw [hf]
  have hfun :
      (fun m : ℝ => (1 / 2) * C * L + ((1 / 2) * DeltaF * (L ^ 2)⁻¹) * m⁻¹) =
        (fun _ => (1 / 2) * C * L) + fun m => ((1 / 2) * DeltaF * (L ^ 2)⁻¹) * m⁻¹ :=
    rfl
  rw [hfun]
  have hterm :
      HasDerivAt (fun m : ℝ => ((1 / 2) * DeltaF * (L ^ 2)⁻¹) * m⁻¹)
        (((1 / 2) * DeltaF * (L ^ 2)⁻¹) * (-(M ^ 2)⁻¹)) M := by
    simpa using HasDerivAt.const_mul ((1 / 2) * DeltaF * (L ^ 2)⁻¹) (hasDerivAt_inv hM)
  have hcoeff :
      ((1 / 2 : ℝ) * DeltaF * (L ^ 2)⁻¹) * (-(M ^ 2)⁻¹) =
        -DeltaF / (2 * M ^ 2 * L ^ 2) := by
    field_simp [hM, hL2]; try ring
  have hterm' :
      HasDerivAt (fun m : ℝ => ((1 / 2) * DeltaF * (L ^ 2)⁻¹) * m⁻¹)
        (-DeltaF / (2 * M ^ 2 * L ^ 2)) M := by
    rw [← hcoeff]; exact hterm
  simpa using (hasDerivAt_const M ((1 / 2) * C * L)).add hterm'

theorem hasDerivAt_fineStructureBudget_L (C DeltaF M L : ℝ) (hM : M ≠ 0) (hL : L ≠ 0) :
    HasDerivAt (fun ℓ => fineStructureBudget C ℓ DeltaF M)
      ((1 / 2) * C - DeltaF / (M * L ^ 3)) L := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hf :
      (fun ℓ : ℝ => fineStructureBudget C ℓ DeltaF M) =
        fun ℓ => ((1 / 2) * C) * ℓ + ((1 / 2) * DeltaF * M⁻¹) * (ℓ ^ (2 : ℕ))⁻¹ := by
    funext ℓ; unfold fineStructureBudget; field_simp [hM]; try ring
  rw [hf]
  have hfun :
      (fun ℓ : ℝ => ((1 / 2) * C) * ℓ + ((1 / 2) * DeltaF * M⁻¹) * (ℓ ^ (2 : ℕ))⁻¹) =
        (fun ℓ => ((1 / 2) * C) * ℓ) +
          fun ℓ => ((1 / 2) * DeltaF * M⁻¹) * (ℓ ^ (2 : ℕ))⁻¹ :=
    rfl
  rw [hfun]
  have hlin : HasDerivAt (fun ℓ : ℝ => ((1 / 2) * C) * ℓ) ((1 / 2) * C) L := by
    simpa using HasDerivAt.const_mul ((1 / 2) * C) (hasDerivAt_id L)
  have hp : HasDerivAt (fun ℓ : ℝ => ℓ ^ (2 : ℕ)) (2 * L) L := by
    simpa using hasDerivAt_pow 2 L
  have hterm :
      HasDerivAt (fun ℓ : ℝ => ((1 / 2) * DeltaF * M⁻¹) * (ℓ ^ (2 : ℕ))⁻¹)
        (((1 / 2) * DeltaF * M⁻¹) * (-(2 * L) / (L ^ 2) ^ 2)) L := by
    simpa using HasDerivAt.const_mul ((1 / 2) * DeltaF * M⁻¹) (hp.inv hL2)
  have hcoeff :
      ((1 / 2 : ℝ) * DeltaF * M⁻¹) * (-(2 * L) / (L ^ 2) ^ 2) =
        -DeltaF / (M * L ^ 3) := by
    field_simp [hM, hL]; try ring
  have hterm' :
      HasDerivAt (fun ℓ : ℝ => ((1 / 2) * DeltaF * M⁻¹) * (ℓ ^ (2 : ℕ))⁻¹)
        (-DeltaF / (M * L ^ 3)) L := by
    rw [← hcoeff]; exact hterm
  have hadd := hlin.add hterm'
  have hd : (1 / 2) * C + -DeltaF / (M * L ^ 3) =
      (1 / 2) * C - DeltaF / (M * L ^ 3) := by
    ring
  rw [← hd]
  simpa using hadd

/-- Interval hull of a signed correction: lower and upper bounds may straddle zero. -/
structure SignedInterval where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi

def SignedInterval.contains (I : SignedInterval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def SignedInterval.crossesZero (I : SignedInterval) : Prop :=
  I.lo < 0 ∧ 0 < I.hi

theorem SignedInterval.crossesZero_example :
    (⟨(-1 : ℝ), 2, by norm_num⟩ : SignedInterval).crossesZero := by
  constructor <;> norm_num

/-- Propagate a signed spectral-correction interval through the budget's ΔF slot,
keeping a strictly positive denominator bound. -/
noncomputable def budgetInterval (C L M : ℝ) (I : SignedInterval)
    (hM : 0 < M) (hL : 0 < L) : SignedInterval where
  lo := (1 / 2) * (C * L + I.lo / (M * L ^ 2))
  hi := (1 / 2) * (C * L + I.hi / (M * L ^ 2))
  ordered := by
    have hden : 0 < M * L ^ 2 := fineStructure_denom_pos hM hL
    have hfrac : I.lo / (M * L ^ 2) ≤ I.hi / (M * L ^ 2) :=
      div_le_div_of_nonneg_right I.ordered hden.le
    linarith

theorem budgetInterval_contains {C L M x : ℝ} {I : SignedInterval}
    (hM : 0 < M) (hL : 0 < L) (hx : I.contains x) :
    (budgetInterval C L M I hM hL).contains (fineStructureBudget C L x M) := by
  unfold budgetInterval fineStructureBudget SignedInterval.contains at *
  have hden : 0 < M * L ^ 2 := fineStructure_denom_pos hM hL
  have hlo : I.lo / (M * L ^ 2) ≤ x / (M * L ^ 2) :=
    div_le_div_of_nonneg_right hx.1 hden.le
  have hhi : x / (M * L ^ 2) ≤ I.hi / (M * L ^ 2) :=
    div_le_div_of_nonneg_right hx.2 hden.le
  constructor <;> linarith

/-- Rigorous input bound package (not an empirical regression spread). -/
structure RigorousBudgetInputs where
  C_lo : ℝ
  C_hi : ℝ
  L_lo : ℝ
  L_hi : ℝ
  DeltaF_lo : ℝ
  DeltaF_hi : ℝ
  M_lo : ℝ
  M_hi : ℝ
  C_ordered : C_lo ≤ C_hi
  L_ordered : L_lo ≤ L_hi
  DeltaF_ordered : DeltaF_lo ≤ DeltaF_hi
  M_ordered : M_lo ≤ M_hi
  M_pos : 0 < M_lo
  L_pos : 0 < L_lo

/-- Signed ΔF envelope from rigorous inputs. -/
def rigorousDeltaFInterval (B : RigorousBudgetInputs) : SignedInterval :=
  ⟨B.DeltaF_lo, B.DeltaF_hi, B.DeltaF_ordered⟩

/-- Pointwise budget at any admissible (C,L,M,ΔF) lies in the ΔF-slot interval
built from the rigorous ΔF envelope at that (C,L,M), using strictly positive
denominator bounds inherited from `M_lo` and `L_lo`. -/
theorem rigorousBudgetInputs_deltaF_slot_contains
    (B : RigorousBudgetInputs) (C L DeltaF M : ℝ)
    (_hC : B.C_lo ≤ C ∧ C ≤ B.C_hi)
    (hL : B.L_lo ≤ L ∧ L ≤ B.L_hi)
    (hD : B.DeltaF_lo ≤ DeltaF ∧ DeltaF ≤ B.DeltaF_hi)
    (hM : B.M_lo ≤ M ∧ M ≤ B.M_hi) :
    let I := rigorousDeltaFInterval B
    let hMpos : 0 < M := lt_of_lt_of_le B.M_pos hM.1
    let hLpos : 0 < L := lt_of_lt_of_le B.L_pos hL.1
    (budgetInterval C L M I hMpos hLpos).contains (fineStructureBudget C L DeltaF M) := by
  intro I hMpos hLpos
  exact budgetInterval_contains hMpos hLpos ⟨hD.1, hD.2⟩

/-- Uncertain positive denominators: every M,L in the input box remain strictly positive. -/
theorem rigorousBudgetInputs_denom_pos
    (B : RigorousBudgetInputs) (M L : ℝ)
    (hM : B.M_lo ≤ M) (hL : B.L_lo ≤ L) :
    0 < M * L ^ 2 := by
  exact fineStructure_denom_pos (lt_of_lt_of_le B.M_pos hM) (lt_of_lt_of_le B.L_pos hL)

/-- Empirical refinement diagnostic (explicitly not a rigorous error bound). -/
structure EmpiricalRefinementDiagnostic where
  regressionSpread : ℝ

def empiricalDiagnosticNote : String :=
  "Empirical regression spread is a diagnostic only; not a rigorous error bound."

theorem empirical_not_rigorous :
    empiricalDiagnosticNote =
      "Empirical regression spread is a diagnostic only; not a rigorous error bound." :=
  rfl

/-- Link to the definitional Route-B normalizer appearing in the denominator. -/
theorem budget_uses_routeB_normalizer (C L DeltaF M : ℝ) :
    fineStructureBudget C L DeltaF M =
      (1 / 2) * (C * L + DeltaF / SST.FiniteCore.routeB_normalizer M L) := by
  unfold fineStructureBudget SST.FiniteCore.routeB_normalizer
  rfl

end SST.FiniteCore.RouteB
