/-
Copyright (c) 2026 SST-Lean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Data.Fin.VecNotation
import SST.Relativity.Minkowski
import SST.SwirlClock.Bounds

/-! # SST_T081 — Collinear boost rapidity

Rapidity parametrizes the existing velocity-based Lorentz boosts. The 1+1
plane is their restriction to zero transverse coordinates. The Swirl Clock
comparison identifies the scalar formulas at the normalized velocity `v / c`.
-/

namespace SST.Relativity

noncomputable section

theorem lorentzGamma_tanh (φ : ℝ) : lorentzGamma (Real.tanh φ) = Real.cosh φ := by
  have h := Real.cosh_artanh (x := Real.tanh φ)
    ⟨Real.neg_one_lt_tanh φ, Real.tanh_lt_one φ⟩
  simpa only [Real.artanh_tanh, one_div, lorentzGamma] using h.symm

/-- Einstein velocity composition becomes addition in rapidity coordinates. -/
theorem composeBoost_tanh (φ ψ : ℝ) :
    composeBoost (Real.tanh φ) (Real.tanh ψ) = Real.tanh (φ + ψ) := by
  have hden := (one_add_mul_pos_of_abs_lt_one (Real.abs_tanh_lt_one φ)
    (Real.abs_tanh_lt_one ψ)).ne'
  rw [composeBoost, Real.tanh_eq_sinh_div_cosh (x := φ + ψ)]
  apply (div_eq_div_iff hden (Real.cosh_pos (φ + ψ)).ne').2
  rw [Real.sinh_add, Real.cosh_add, Real.tanh_eq_sinh_div_cosh (x := φ),
    Real.tanh_eq_sinh_div_cosh (x := ψ)]
  field_simp [(Real.cosh_pos φ).ne', (Real.cosh_pos ψ).ne']

/-- The collinear boost in the rapidity parameter; `β = tanh φ`. -/
def rapidityBoost (φ : ℝ) : MinkowskiSpace → MinkowskiSpace := boost (Real.tanh φ)

theorem rapidityBoost_apply_0 (φ : ℝ) (x : MinkowskiSpace) :
    rapidityBoost φ x 0 = Real.cosh φ * x 0 - Real.sinh φ * x 1 := by
  rw [rapidityBoost, boost_apply_0, lorentzGamma_tanh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos φ).ne']

theorem rapidityBoost_apply_1 (φ : ℝ) (x : MinkowskiSpace) :
    rapidityBoost φ x 1 = Real.cosh φ * x 1 - Real.sinh φ * x 0 := by
  rw [rapidityBoost, boost_apply_1, lorentzGamma_tanh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos φ).ne']

theorem rapidityBoost_preservesMinkowski (φ : ℝ) : PreservesMinkowski (rapidityBoost φ) :=
  boost_preservesMinkowski (Real.abs_tanh_lt_one φ)

theorem rapidityBoost_comp (φ ψ : ℝ) (x : MinkowskiSpace) :
    rapidityBoost φ (rapidityBoost ψ x) = rapidityBoost (φ + ψ) x := by
  rw [rapidityBoost, rapidityBoost, boost_compose_eq (Real.abs_tanh_lt_one φ)
    (Real.abs_tanh_lt_one ψ), composeBoost_tanh, rapidityBoost]

theorem rapidityBoost_zero : rapidityBoost 0 = id := by
  funext x i
  fin_cases i <;> simp [rapidityBoost, lorentzGamma, Real.tanh_zero]

theorem rapidityBoost_left_inv (φ : ℝ) (x : MinkowskiSpace) :
    rapidityBoost (-φ) (rapidityBoost φ x) = x := by
  rw [rapidityBoost_comp, neg_add_cancel, rapidityBoost_zero, id_eq]

/-- Every admissible velocity boost is reached by the inverse rapidity map. -/
theorem rapidityBoost_artanh {β : ℝ} (hβ : |β| < 1) :
    rapidityBoost (Real.artanh β) = boost β := by
  rw [rapidityBoost, Real.tanh_artanh (abs_lt.mp hβ)]

/-- Distinct rapidities induce distinct collinear boosts. -/
theorem rapidityBoost_injective : Function.Injective rapidityBoost := by
  intro φ ψ h
  let e : MinkowskiSpace := ![1, 0, 0, 0]
  have h₀ := congrArg (fun L : MinkowskiSpace → MinkowskiSpace => L e 0) h
  have h₁ := congrArg (fun L : MinkowskiSpace → MinkowskiSpace => L e 1) h
  have hc : Real.cosh φ = Real.cosh ψ := by
    simpa [e, rapidityBoost_apply_0] using h₀
  have hs : Real.sinh φ = Real.sinh ψ := by
    simpa [e, rapidityBoost_apply_1] using h₁
  apply Real.tanh_injective
  simp only [Real.tanh_eq_sinh_div_cosh, hc, hs]

/-- The time/longitudinal-space plane of Minkowski four-space. -/
abbrev BoostPlane := Fin 2 → ℝ

/-- Include the boost plane by setting the transverse coordinates to zero. -/
def boostPlaneEmbedding (x : BoostPlane) : MinkowskiSpace := ![x 0, x 1, 0, 0]

private theorem boostPlaneEmbedding_injective : Function.Injective boostPlaneEmbedding := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

/-- Restriction of the four-dimensional form to the boost plane. -/
def minkowskiPlaneInner (x y : BoostPlane) : ℝ :=
  minkowskiInner (boostPlaneEmbedding x) (boostPlaneEmbedding y)

theorem minkowskiPlaneInner_eq (x y : BoostPlane) :
    minkowskiPlaneInner x y = -(x 0 * y 0) + x 1 * y 1 := by
  simp [minkowskiPlaneInner, minkowskiInner, boostPlaneEmbedding]

/-- The 1+1 boost is the restriction of the existing four-dimensional boost. -/
def boostPlane (φ : ℝ) (x : BoostPlane) : BoostPlane :=
  ![rapidityBoost φ (boostPlaneEmbedding x) 0, rapidityBoost φ (boostPlaneEmbedding x) 1]

theorem boostPlane_eq (φ : ℝ) (x : BoostPlane) :
    boostPlane φ x = ![Real.cosh φ * x 0 - Real.sinh φ * x 1,
      Real.cosh φ * x 1 - Real.sinh φ * x 0] := by
  simp [boostPlane, boostPlaneEmbedding, rapidityBoost_apply_0, rapidityBoost_apply_1]

theorem boostPlaneEmbedding_boostPlane (φ : ℝ) (x : BoostPlane) :
    boostPlaneEmbedding (boostPlane φ x) = rapidityBoost φ (boostPlaneEmbedding x) := by
  funext i
  fin_cases i <;> simp [boostPlaneEmbedding, boostPlane, rapidityBoost]

theorem boostPlane_preserves_minkowskiInner (φ : ℝ) (x y : BoostPlane) :
    minkowskiPlaneInner (boostPlane φ x) (boostPlane φ y) = minkowskiPlaneInner x y := by
  simp only [minkowskiPlaneInner, boostPlaneEmbedding_boostPlane]
  exact rapidityBoost_preservesMinkowski φ _ _

theorem boostPlane_lightlike_iff (φ : ℝ) (x : BoostPlane) :
    minkowskiPlaneInner (boostPlane φ x) (boostPlane φ x) = 0 ↔ minkowskiPlaneInner x x = 0 := by
  rw [boostPlane_preserves_minkowskiInner]

theorem boostPlane_comp (φ ψ : ℝ) (x : BoostPlane) :
    boostPlane φ (boostPlane ψ x) = boostPlane (φ + ψ) x := by
  apply boostPlaneEmbedding_injective
  simp only [boostPlaneEmbedding_boostPlane, rapidityBoost_comp]

theorem boostPlane_zero : boostPlane 0 = id := by
  funext x
  apply boostPlaneEmbedding_injective
  simp [boostPlaneEmbedding_boostPlane, rapidityBoost_zero]

theorem boostPlane_left_inv (φ : ℝ) (x : BoostPlane) : boostPlane (-φ) (boostPlane φ x) = x := by
  rw [boostPlane_comp, neg_add_cancel, boostPlane_zero, id_eq]

/-- Scalar formula shared by the Canon Swirl Clock and inverse Lorentz factor. -/
theorem swirlClock_eq_lorentzGamma_inv (v c : ℝ) :
    swirlClock v c = (lorentzGamma (v / c))⁻¹ := by
  simp only [swirlClock, lorentzGamma, inv_inv]

/-- On the physical subluminal domain the inverse gamma is a genuine reciprocal. -/
theorem lorentzGamma_mul_swirlClock {v c : ℝ} (hc : 0 < c) (hv : |v| < c) :
    lorentzGamma (v / c) * swirlClock v c = 1 := by
  have hβ : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, one_mul]
    exact hv
  exact lorentzGamma_mul_sqrt hβ

end

end SST.Relativity
