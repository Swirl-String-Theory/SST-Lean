/-
Copyright (c) 2026 SST-Lean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# SST_T081 — Minkowski special relativity (Story S0)

Hand-rolled Minkowski product on `ℝ⁴` with signature `(−,+,+,+)`, concrete
collinear boosts, light-cone invariance for form-preserving maps,
time-dilation γ-identity, and collinear velocity composition.

GR / variational / Jacobson routes remain OPEN (definitions only later).
Does **not** allocate Electron Closure contract IDs T060–T080.
-/

namespace SST
namespace Relativity

/-- Cartesian four-space used as Minkowski coordinates `(t, x, y, z)`. -/
abbrev MinkowskiSpace := Fin 4 → ℝ

noncomputable section

/-- Minkowski inner product with signature `(−,+,+,+)`. -/
def minkowskiInner (x y : MinkowskiSpace) : ℝ :=
  -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

theorem minkowskiInner_symm (x y : MinkowskiSpace) :
    minkowskiInner x y = minkowskiInner y x := by
  simp [minkowskiInner, mul_comm]

theorem minkowskiInner_add_left (x y z : MinkowskiSpace) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp [minkowskiInner]; ring

theorem minkowskiInner_smul_left (a : ℝ) (x y : MinkowskiSpace) :
    minkowskiInner (a • x) y = a * minkowskiInner x y := by
  simp [minkowskiInner]; ring

/-- Null (lightlike) vectors for the Minkowski product. -/
def IsNull (v : MinkowskiSpace) : Prop := minkowskiInner v v = 0

/-- A self-map that preserves the Minkowski product (linear or not). -/
def PreservesMinkowski (L : MinkowskiSpace → MinkowskiSpace) : Prop :=
  ∀ x y, minkowskiInner (L x) (L y) = minkowskiInner x y

/-- SST_T081: form-preserving maps send the light cone to itself. -/
theorem preservesMinkowski_null {L : MinkowskiSpace → MinkowskiSpace}
    (hL : PreservesMinkowski L) {v : MinkowskiSpace} (hv : IsNull v) :
    IsNull (L v) := by
  rw [IsNull, hL]
  exact hv

/-- Lorentz factor `γ(β) = 1/√(1 − β²)` for `|β| < 1`. -/
noncomputable def lorentzGamma (β : ℝ) : ℝ :=
  (Real.sqrt (1 - β ^ 2))⁻¹

theorem one_sub_sq_pos_of_abs_lt_one {β : ℝ} (hβ : |β| < 1) : 0 < 1 - β ^ 2 := by
  have : β ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one β).2 hβ
  linarith

theorem lorentzGamma_pos {β : ℝ} (hβ : |β| < 1) : 0 < lorentzGamma β := by
  have hsqrt : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos_of_abs_lt_one hβ)
  simpa [lorentzGamma] using inv_pos.2 hsqrt

theorem lorentzGamma_sq {β : ℝ} (hβ : |β| < 1) :
    lorentzGamma β ^ 2 = (1 - β ^ 2)⁻¹ := by
  have hpos := one_sub_sq_pos_of_abs_lt_one hβ
  have hsq : (Real.sqrt (1 - β ^ 2)) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt hpos.le
  rw [lorentzGamma, inv_pow, hsq]

/-- Time-dilation factor identity: `γ(β) · √(1 − β²) = 1` when `|β| < 1`. -/
theorem lorentzGamma_mul_sqrt {β : ℝ} (hβ : |β| < 1) :
    lorentzGamma β * Real.sqrt (1 - β ^ 2) = 1 := by
  have hsqrt_ne : Real.sqrt (1 - β ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (one_sub_sq_pos_of_abs_lt_one hβ)).ne'
  rw [lorentzGamma, inv_mul_cancel₀ hsqrt_ne]

/-- Standard boost along the spatial `x`-axis (coordinate `1`). -/
noncomputable def boost (β : ℝ) (v : MinkowskiSpace) : MinkowskiSpace := fun i =>
  if i = 0 then
    lorentzGamma β * (v 0 - β * v 1)
  else if i = 1 then
    lorentzGamma β * (v 1 - β * v 0)
  else
    v i

@[simp] theorem boost_apply_0 (β : ℝ) (v : MinkowskiSpace) :
    boost β v 0 = lorentzGamma β * (v 0 - β * v 1) := by
  simp [boost]

@[simp] theorem boost_apply_1 (β : ℝ) (v : MinkowskiSpace) :
    boost β v 1 = lorentzGamma β * (v 1 - β * v 0) := by
  simp [boost]

@[simp] theorem boost_apply_2 (β : ℝ) (v : MinkowskiSpace) :
    boost β v 2 = v 2 := by
  simp [boost]

@[simp] theorem boost_apply_3 (β : ℝ) (v : MinkowskiSpace) :
    boost β v 3 = v 3 := by
  simp [boost]

theorem boost_add (β : ℝ) (x y : MinkowskiSpace) :
    boost β (x + y) = boost β x + boost β y := by
  ext i; fin_cases i <;> simp <;> ring

theorem boost_smul (β a : ℝ) (x : MinkowskiSpace) :
    boost β (a • x) = a • boost β x := by
  ext i; fin_cases i <;> simp <;> ring

/-- SST_T081: the standard `x`-boost preserves the Minkowski product. -/
theorem boost_preserves_minkowskiInner {β : ℝ} (hβ : |β| < 1) (x y : MinkowskiSpace) :
    minkowskiInner (boost β x) (boost β y) = minkowskiInner x y := by
  set γ := lorentzGamma β
  have hγsq : γ ^ 2 * (1 - β ^ 2) = 1 := by
    have hne : 1 - β ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hβ).ne'
    have := lorentzGamma_sq hβ
    simp [γ, this, hne]
  have hexpand :
      -(γ * (x 0 - β * x 1)) * (γ * (y 0 - β * y 1))
        + (γ * (x 1 - β * x 0)) * (γ * (y 1 - β * y 0))
        = γ ^ 2 *
          (-(x 0 - β * x 1) * (y 0 - β * y 1)
            + (x 1 - β * x 0) * (y 1 - β * y 0)) := by
    ring
  have hinner :
      -(x 0 - β * x 1) * (y 0 - β * y 1) + (x 1 - β * x 0) * (y 1 - β * y 0)
        = (1 - β ^ 2) * (-(x 0 * y 0) + x 1 * y 1) := by
    ring
  have hblock :
      -(γ * (x 0 - β * x 1)) * (γ * (y 0 - β * y 1))
        + (γ * (x 1 - β * x 0)) * (γ * (y 1 - β * y 0))
        = -(x 0 * y 0) + x 1 * y 1 := by
    calc
      _ = γ ^ 2 *
            (-(x 0 - β * x 1) * (y 0 - β * y 1)
              + (x 1 - β * x 0) * (y 1 - β * y 0)) := hexpand
      _ = γ ^ 2 * ((1 - β ^ 2) * (-(x 0 * y 0) + x 1 * y 1)) := by rw [hinner]
      _ = (γ ^ 2 * (1 - β ^ 2)) * (-(x 0 * y 0) + x 1 * y 1) := by ring
      _ = 1 * (-(x 0 * y 0) + x 1 * y 1) := by rw [hγsq]
      _ = -(x 0 * y 0) + x 1 * y 1 := by ring
  change
    minkowskiInner
        (fun i => if i = 0 then γ * (x 0 - β * x 1)
          else if i = 1 then γ * (x 1 - β * x 0) else x i)
        (fun i => if i = 0 then γ * (y 0 - β * y 1)
          else if i = 1 then γ * (y 1 - β * y 0) else y i)
      = minkowskiInner x y
  simp [minkowskiInner, γ]
  linarith [hblock]

theorem boost_preservesMinkowski {β : ℝ} (hβ : |β| < 1) :
    PreservesMinkowski (boost β) :=
  fun x y => boost_preserves_minkowskiInner hβ x y

/-- Collinear velocity composition. -/
noncomputable def composeBoost (β₁ β₂ : ℝ) : ℝ :=
  (β₁ + β₂) / (1 + β₁ * β₂)

theorem one_add_mul_pos_of_abs_lt_one {β₁ β₂ : ℝ}
    (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) : 0 < 1 + β₁ * β₂ := by
  have hprod : |β₁ * β₂| < 1 := by
    have : |β₁| * |β₂| < (1 : ℝ) * 1 :=
      mul_lt_mul'' h₁ h₂ (abs_nonneg _) (abs_nonneg _)
    simpa using this
  linarith [neg_lt_of_abs_lt hprod]

theorem composeBoost_abs_lt_one {β₁ β₂ : ℝ}
    (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    |composeBoost β₁ β₂| < 1 := by
  have hden_pos := one_add_mul_pos_of_abs_lt_one h₁ h₂
  have ha : -1 < β₁ := neg_lt_of_abs_lt h₁
  have hb : β₁ < 1 := lt_of_abs_lt h₁
  have hc : -1 < β₂ := neg_lt_of_abs_lt h₂
  have hd : β₂ < 1 := lt_of_abs_lt h₂
  have hpos1 : 0 < (1 - β₁) * (1 - β₂) := mul_pos (sub_pos.2 hb) (sub_pos.2 hd)
  have hpos2 : 0 < (1 + β₁) * (1 + β₂) := mul_pos (by linarith) (by linarith)
  have hsum_lt : β₁ + β₂ < 1 + β₁ * β₂ := by nlinarith [hpos1]
  have hneg_lt : -(β₁ + β₂) < 1 + β₁ * β₂ := by nlinarith [hpos2]
  have hgoal : |β₁ + β₂| < 1 + β₁ * β₂ := abs_lt.2 ⟨by linarith [hneg_lt], hsum_lt⟩
  rw [composeBoost, abs_div, abs_of_pos hden_pos]
  exact (div_lt_one hden_pos).2 hgoal

theorem composeBoost_sq_identity {β₁ β₂ : ℝ}
    (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    1 - composeBoost β₁ β₂ ^ 2
      = (1 - β₁ ^ 2) * (1 - β₂ ^ 2) / (1 + β₁ * β₂) ^ 2 := by
  have hden := (one_add_mul_pos_of_abs_lt_one h₁ h₂).ne'
  simp only [composeBoost]
  field_simp [hden]
  ring

theorem lorentzGamma_compose {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    lorentzGamma (composeBoost β₁ β₂)
      = lorentzGamma β₁ * lorentzGamma β₂ * (1 + β₁ * β₂) := by
  have hcomp := composeBoost_abs_lt_one h₁ h₂
  have hden := one_add_mul_pos_of_abs_lt_one h₁ h₂
  have hsq :
      lorentzGamma (composeBoost β₁ β₂) ^ 2
        = (lorentzGamma β₁ * lorentzGamma β₂ * (1 + β₁ * β₂)) ^ 2 := by
    rw [lorentzGamma_sq hcomp, composeBoost_sq_identity h₁ h₂,
      mul_pow, mul_pow, lorentzGamma_sq h₁, lorentzGamma_sq h₂]
    field_simp [hden.ne']
  have hposL : 0 ≤ lorentzGamma (composeBoost β₁ β₂) := (lorentzGamma_pos hcomp).le
  have hposR : 0 ≤ lorentzGamma β₁ * lorentzGamma β₂ * (1 + β₁ * β₂) := by
    have := lorentzGamma_pos h₁
    have := lorentzGamma_pos h₂
    positivity
  exact (mul_self_inj hposL hposR).1 (by simpa [pow_two] using hsq)

private theorem boost_tx_block (β₁ β₂ : ℝ) (v0 v1 : ℝ) :
    lorentzGamma β₁ *
        (lorentzGamma β₂ * (v0 - β₂ * v1) - β₁ * (lorentzGamma β₂ * (v1 - β₂ * v0)))
      = lorentzGamma β₁ * lorentzGamma β₂ * ((1 + β₁ * β₂) * v0 - (β₁ + β₂) * v1) := by
  ring

private theorem compose_clear_den (β₁ β₂ v0 v1 : ℝ) (hden : 1 + β₁ * β₂ ≠ 0) :
    (1 + β₁ * β₂) * (v0 - composeBoost β₁ β₂ * v1)
      = (1 + β₁ * β₂) * v0 - (β₁ + β₂) * v1 := by
  simp only [composeBoost]
  field_simp [hden]

/-- SST_T081: collinear boosts compose by the relativistic velocity sum. -/
theorem boost_compose_eq {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1)
    (v : MinkowskiSpace) :
    boost β₁ (boost β₂ v) = boost (composeBoost β₁ β₂) v := by
  have hγ := lorentzGamma_compose h₁ h₂
  have hden := (one_add_mul_pos_of_abs_lt_one h₁ h₂).ne'
  ext i
  fin_cases i
  · -- t-component
    have hL := boost_tx_block β₁ β₂ (v 0) (v 1)
    have hClear := compose_clear_den β₁ β₂ (v 0) (v 1) hden
    have hR :
        lorentzGamma (composeBoost β₁ β₂) * (v 0 - composeBoost β₁ β₂ * v 1)
          = lorentzGamma β₁ * lorentzGamma β₂ *
              ((1 + β₁ * β₂) * v 0 - (β₁ + β₂) * v 1) := by
      rw [hγ]
      -- γ1 γ2 (1+β1β2) * (v0 - compose v1) = γ1 γ2 * ((1+β1β2)v0 - (β1+β2)v1)
      calc
        lorentzGamma β₁ * lorentzGamma β₂ * (1 + β₁ * β₂) *
            (v 0 - composeBoost β₁ β₂ * v 1)
            = lorentzGamma β₁ * lorentzGamma β₂ *
                ((1 + β₁ * β₂) * (v 0 - composeBoost β₁ β₂ * v 1)) := by ring
        _ = lorentzGamma β₁ * lorentzGamma β₂ *
                ((1 + β₁ * β₂) * v 0 - (β₁ + β₂) * v 1) := by rw [hClear]
    simpa [boost_apply_0, boost_apply_1] using hL.trans hR.symm
  · -- x-component
    have hL :
        lorentzGamma β₁ *
            (lorentzGamma β₂ * (v 1 - β₂ * v 0) - β₁ * (lorentzGamma β₂ * (v 0 - β₂ * v 1)))
          = lorentzGamma β₁ * lorentzGamma β₂ * ((1 + β₁ * β₂) * v 1 - (β₁ + β₂) * v 0) := by
      ring
    have hClear := compose_clear_den β₁ β₂ (v 1) (v 0) hden
    have hR :
        lorentzGamma (composeBoost β₁ β₂) * (v 1 - composeBoost β₁ β₂ * v 0)
          = lorentzGamma β₁ * lorentzGamma β₂ *
              ((1 + β₁ * β₂) * v 1 - (β₁ + β₂) * v 0) := by
      rw [hγ]
      calc
        lorentzGamma β₁ * lorentzGamma β₂ * (1 + β₁ * β₂) *
            (v 1 - composeBoost β₁ β₂ * v 0)
            = lorentzGamma β₁ * lorentzGamma β₂ *
                ((1 + β₁ * β₂) * (v 1 - composeBoost β₁ β₂ * v 0)) := by ring
        _ = lorentzGamma β₁ * lorentzGamma β₂ *
                ((1 + β₁ * β₂) * v 1 - (β₁ + β₂) * v 0) := by rw [hClear]
    simpa [boost_apply_0, boost_apply_1] using hL.trans hR.symm
  · simp
  · simp

/-- Boosts preserve null vectors. -/
theorem boost_preserves_null {β : ℝ} (hβ : |β| < 1) {v : MinkowskiSpace}
    (hv : IsNull v) : IsNull (boost β v) :=
  preservesMinkowski_null (boost_preservesMinkowski hβ) hv

end
end Relativity
end SST
