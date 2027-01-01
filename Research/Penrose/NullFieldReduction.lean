import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! # Positive-density dust, light-cone coordinates and local invariant constitutive laws -/

open scoped BigOperators Matrix Topology
open Filter

namespace SST.Penrose.NullFieldReduction

noncomputable section

/-- The two conservation laws expanded by the product rule for one momentum component. -/
theorem dust_acceleration_from_conservation (ρ rate divV component componentRate : ℝ)
    (v gradDensity gradComponent : Fin 3 → ℝ) (hρ : 0 < ρ)
    (hMass : rate + (v ⬝ᵥ gradDensity) + ρ*divV = 0)
    (hMomentum : rate*component + ρ*componentRate +
      (v ⬝ᵥ gradDensity)*component + ρ*divV*component + ρ*(v ⬝ᵥ gradComponent) = 0) :
    componentRate + (v ⬝ᵥ gradComponent) = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hρ.ne'
  linear_combination hMomentum - component*hMass

def dustDen (x y τ : ℝ) : ℝ := 1 + x^2 + y^2 + τ^2

def dustDirection (x y τ : ℝ) : Fin 3 → ℝ :=
  ![2*(y+τ*x),2*(-x+τ*y),x^2+y^2-1-τ^2] / (fun _ => dustDen x y τ)

theorem dustDen_pos (x y τ : ℝ) : 0 < dustDen x y τ := by
  unfold dustDen
  positivity

theorem hopfDust_speedOne (x y τ : ℝ) : dustDirection x y τ ⬝ᵥ dustDirection x y τ = 1 := by
  simp [dustDirection,dotProduct,Fin.sum_univ_three]
  field_simp [(dustDen_pos x y τ).ne']
  unfold dustDen
  ring

theorem lightCone_denominator (x y τ : ℝ) :
    1 - dustDirection x y τ 2 = 2*(1+τ^2)/dustDen x y τ := by
  simp [dustDirection]
  field_simp [(dustDen_pos x y τ).ne']
  unfold dustDen
  ring

theorem lightCone_denominator_pos (x y τ : ℝ) : 0 < 1 - dustDirection x y τ 2 := by
  rw [lightCone_denominator]
  exact div_pos (by positivity) (dustDen_pos x y τ)

theorem hopfBeta_exact (x y τ : ℝ) :
    dustDirection x y τ 0 / (1-dustDirection x y τ 2) = (τ*x+y)/(1+τ^2) ∧
    dustDirection x y τ 1 / (1-dustDirection x y τ 2) = (τ*y-x)/(1+τ^2) := by
  rw [lightCone_denominator]
  have hτ : 0 < 1+τ^2 := by positivity
  constructor <;> simp [dustDirection] <;> field_simp [(dustDen_pos x y τ).ne',hτ.ne'] <;> ring

theorem lightCone_burgers_quotient_rule (d w timeD timeW transportD transportW : ℝ)
    (hd : d ≠ 0) (hdustD : d*timeD+transportD=0) (hdustW : d*timeW+transportW=0) :
    (d*timeW-w*timeD)/d^2 + (d*transportW-w*transportD)/d^3 = 0 := by
  field_simp [hd]
  linear_combination d*hdustW-w*hdustD

theorem source_lightCone_denominator_counterexamples :
    (2*(-(1/2 : ℝ)))/((1/2)^2-1) = 4/3 ∧
      (-(1/2 : ℝ))/(1+0^2) = -1/2 ∧
      1-(1 : ℝ)^2=0 ∧ 1-dustDirection 1 0 0 2 = 1 := by
  norm_num [dustDirection,dustDen]
  rfl

theorem hopfDust_helicity_unbounded (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ M < 16*Real.pi*(r - Real.arctan r) := by
  have hπ : 0 < 16*Real.pi := by positivity
  let r := |M|/(16*Real.pi)+Real.pi/2+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hlt : |M|/(16*Real.pi) < r-Real.arctan r := by
    dsimp [r]
    linarith [Real.arctan_lt_pi_div_two r]
  refine ⟨r,hr,(le_abs_self M).trans_lt ?_⟩
  calc
    |M| = (16*Real.pi)*(|M|/(16*Real.pi)) := by field_simp [hπ.ne']
    _ < _ := mul_lt_mul_of_pos_left hlt hπ

theorem constitutive_derivative_at_null
    (a b : ℝ × ℝ → ℝ) (invI invJ F dualF : ℝ → ℝ) (t dF dDual : ℝ)
    (hI : invI =ᶠ[𝓝 t] fun _ => 0) (hJ : invJ =ᶠ[𝓝 t] fun _ => 0)
    (hF : HasDerivAt F dF t) (hDual : HasDerivAt dualF dDual t) :
    HasDerivAt (fun s => a (invI s, invJ s)*F s + b (invI s, invJ s)*dualF s)
      (a (0,0)*dF + b (0,0)*dDual) t := by
  have hconstA : HasDerivAt (fun s => a (invI s, invJ s)) 0 t := by
    apply (hasDerivAt_const t (a (0,0))).congr_of_eventuallyEq
    filter_upwards [hI,hJ] with s hi hj
    rw [hi,hj]
  have hconstB : HasDerivAt (fun s => b (invI s, invJ s)) 0 t := by
    apply (hasDerivAt_const t (b (0,0))).congr_of_eventuallyEq
    filter_upwards [hI,hJ] with s hi hj
    rw [hi,hj]
  have hi := hI.eq_of_nhds
  have hj := hJ.eq_of_nhds
  simpa [hi,hj,add_comm,Pi.add_def,Pi.mul_def] using
    HasDerivAt.add (HasDerivAt.mul hconstA hF) (HasDerivAt.mul hconstB hDual)

theorem nullMaxwell_solvesLocalNLED {ι : Type*} [Fintype ι]
    (a b : ℝ × ℝ → ℝ) (invI invJ F dualF : ι → ℝ → ℝ) (t dF dDual : ι → ℝ)
    (hI : ∀ i, invI i =ᶠ[𝓝 (t i)] fun _ => 0) (hJ : ∀ i, invJ i =ᶠ[𝓝 (t i)] fun _ => 0)
    (hF : ∀ i, HasDerivAt (F i) (dF i) (t i)) (hDual : ∀ i, HasDerivAt (dualF i) (dDual i) (t i))
    (hMaxwell : ∑ i, dF i = 0) (hBianchi : ∑ i, dDual i = 0) :
    (∑ i, deriv (fun s => a (invI i s,invJ i s)*F i s +
      b (invI i s,invJ i s)*dualF i s) (t i)) = 0 := by
  simp_rw [(constitutive_derivative_at_null a b _ _ _ _ _ _ _ (hI _) (hJ _) (hF _) (hDual _)).deriv]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hMaxwell,hBianchi,mul_zero,mul_zero,zero_add]

end
end SST.Penrose.NullFieldReduction
