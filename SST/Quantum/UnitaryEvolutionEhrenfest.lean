import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import SST.Quantum.HilbertStatesBornRule

/-! Finite-dimensional quantum evolution and the conditional Canon R ↔ T
rate and delay models (SST_T093). -/

namespace SST.Quantum

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

noncomputable section

section Evolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Anti-Hermitian generator -iH/ℏ for a Hermitian Hamiltonian. -/
def schrodingerGenerator (H : Matrix ι ι ℂ) (hbar : ℝ) : Matrix ι ι ℂ :=
  (-(Complex.I / (hbar : ℂ))) • H

/-- Time-independent quantum propagator. -/
def unitaryEvolution (H : Matrix ι ι ℂ) (hbar t : ℝ) : Matrix ι ι ℂ :=
  exp (t • schrodingerGenerator H hbar)

theorem unitaryEvolution_zero (H : Matrix ι ι ℂ) (hbar : ℝ) :
    unitaryEvolution H hbar 0 = 1 := by simp [unitaryEvolution]

theorem unitaryEvolution_add (H : Matrix ι ι ℂ) (hbar s t : ℝ) :
    unitaryEvolution H hbar (s + t) = unitaryEvolution H hbar s * unitaryEvolution H hbar t := by
  simp only [unitaryEvolution, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (schrodingerGenerator H hbar)).smul_left s).smul_right t)

theorem unitaryEvolution_adjoint {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hbar t : ℝ) :
    (unitaryEvolution H hbar t)ᴴ = unitaryEvolution H hbar (-t) := by
  change star (exp (t • schrodingerGenerator H hbar)) = _
  rw [star_exp, star_smul, star_trivial]
  have hg : star (schrodingerGenerator H hbar) = -(schrodingerGenerator H hbar) := by
    unfold schrodingerGenerator
    rw [star_smul, show star H = H from hH.eq]
    change conj (-(Complex.I / (hbar : ℂ))) • H = _
    rw [← neg_smul]
    congr 1
    simp [neg_div]
  rw [hg, smul_neg, unitaryEvolution, neg_smul]

theorem unitaryEvolution_isUnitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hbar t : ℝ) :
    (unitaryEvolution H hbar t)ᴴ * unitaryEvolution H hbar t = 1 ∧
      unitaryEvolution H hbar t * (unitaryEvolution H hbar t)ᴴ = 1 := by
  rw [unitaryEvolution_adjoint hH, ← unitaryEvolution_add, ← unitaryEvolution_add,
    neg_add_cancel, add_neg_cancel, unitaryEvolution_zero]
  exact ⟨rfl, rfl⟩

theorem schrodingerEvolution_hasDerivAt (H : Matrix ι ι ℂ) (hbar t : ℝ) :
    HasDerivAt (unitaryEvolution H hbar) (schrodingerGenerator H hbar * unitaryEvolution H hbar t) t :=
  hasDerivAt_exp_smul_const' (schrodingerGenerator H hbar) t

theorem schrodingerEvolution_ode (H : Matrix ι ι ℂ) {hbar : ℝ} (hh : hbar ≠ 0) (t : ℝ) :
    (Complex.I * (hbar : ℂ)) • deriv (unitaryEvolution H hbar) t =
      H * unitaryEvolution H hbar t := by
  rw [(schrodingerEvolution_hasDerivAt H hbar t).deriv, schrodingerGenerator,
    Matrix.smul_mul, smul_smul]
  have h : Complex.I * (hbar : ℂ) * -(Complex.I / (hbar : ℂ)) = 1 := by
    have hc : (hbar : ℂ) ≠ 0 := by exact_mod_cast hh
    calc
      _ = -(Complex.I ^ 2 * (hbar : ℂ) / (hbar : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_sq, mul_div_cancel_right₀ _ hc, neg_neg]
  rw [h, one_smul]

private theorem evolution_negative_deriv (H : Matrix ι ι ℂ) (hbar t : ℝ) :
    HasDerivAt (fun s => unitaryEvolution H hbar (-s))
      (-(unitaryEvolution H hbar (-t) * schrodingerGenerator H hbar)) t := by
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have h := (hasDerivAt_exp_smul_const (schrodingerGenerator H hbar) (-t)).scomp_of_eq
    t hneg rfl
  simpa only [Function.comp_def, neg_smul, one_smul, unitaryEvolution] using h

def evolveDensity (H D : Matrix ι ι ℂ) (hbar t : ℝ) : Matrix ι ι ℂ :=
  unitaryEvolution H hbar t * D * unitaryEvolution H hbar (-t)

def evolveObservable (H A : Matrix ι ι ℂ) (hbar t : ℝ) : Matrix ι ι ℂ :=
  unitaryEvolution H hbar (-t) * A * unitaryEvolution H hbar t

/-- Unitary evolution transports a positive trace-one state to another such state. -/
def evolveDensityState {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (D : DensityState ι)
    (hbar t : ℝ) : DensityState ι where
  operator := evolveDensity H D.operator hbar t
  positive := by
    rw [evolveDensity, ← unitaryEvolution_adjoint hH]
    exact D.positive.mul_mul_conjTranspose_same _
  trace_one := by
    rw [evolveDensity, ← unitaryEvolution_adjoint hH, trace_mul_comm,
      ← Matrix.mul_assoc, (unitaryEvolution_isUnitary hH hbar t).1, one_mul, D.trace_one]

/-- The von Neumann equation in generator form. -/
theorem evolveDensity_vonNeumann (H D : Matrix ι ι ℂ) (hbar t : ℝ) :
    HasDerivAt (evolveDensity H D hbar)
      (schrodingerGenerator H hbar * evolveDensity H D hbar t -
        evolveDensity H D hbar t * schrodingerGenerator H hbar) t := by
  have h := ((schrodingerEvolution_hasDerivAt H hbar t).mul_const D).fun_mul
    (evolution_negative_deriv H hbar t)
  change HasDerivAt (evolveDensity H D hbar) _ t at h
  refine h.congr_deriv ?_
  unfold evolveDensity
  noncomm_ring

/-- Heisenberg equation for a time-independent observable. -/
theorem evolveObservable_heisenberg (H A : Matrix ι ι ℂ) (hbar t : ℝ) :
    HasDerivAt (evolveObservable H A hbar)
      (unitaryEvolution H hbar (-t) *
        (A * schrodingerGenerator H hbar - schrodingerGenerator H hbar * A) *
        unitaryEvolution H hbar t) t := by
  have h := ((evolution_negative_deriv H hbar t).mul_const A).fun_mul
    (schrodingerEvolution_hasDerivAt H hbar t)
  change HasDerivAt (evolveObservable H A hbar) _ t at h
  refine h.congr_deriv ?_
  noncomm_ring

theorem quantumPictures_trace_eq (H D A : Matrix ι ι ℂ) (hbar t : ℝ) :
    (evolveDensity H D hbar t * A).trace = (D * evolveObservable H A hbar t).trace := by
  unfold evolveDensity evolveObservable
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (unitaryEvolution H hbar t)]
  simp only [Matrix.mul_assoc]

/-- Ehrenfest's expectation equation in generator form for fixed observable A. -/
theorem quantumExpectation_ehrenfest (H D A : Matrix ι ι ℂ) (hbar t : ℝ) :
    HasDerivAt (fun s => (evolveDensity H D hbar s * A).trace)
      (evolveDensity H D hbar t *
        (A * schrodingerGenerator H hbar - schrodingerGenerator H hbar * A)).trace t := by
  let traceCLM := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have h := traceCLM.hasFDerivAt.comp_hasDerivAt t
    ((evolveDensity_vonNeumann H D hbar t).mul_const A)
  change HasDerivAt (fun s => (evolveDensity H D hbar s * A).trace) _ t at h
  refine h.congr_deriv ?_
  change ((_ - _) * A).trace = _
  rw [sub_mul, trace_sub, mul_sub, trace_sub,
    Matrix.mul_assoc, trace_mul_comm (schrodingerGenerator H hbar),
    Matrix.mul_assoc, Matrix.mul_assoc]

end Evolution

/-- Local population transfer specified by the Canon R ↔ T rate model. -/
def rtTransfer (rateRT rateTR pT : ℝ) : ℝ :=
  rateRT * (1 - pT) - rateTR * pT

/-- The constant-rate solution, with total population normalized to one. -/
def rtOccupation (rateRT rateTR initial t : ℝ) : ℝ :=
  let fixed := rateRT / (rateRT + rateTR)
  fixed + (initial - fixed) * Real.exp (-(rateRT + rateTR) * t)

theorem rtOccupation_solves {r s : ℝ} (hrs : r + s ≠ 0) (initial t : ℝ) :
    rtOccupation r s initial 0 = initial ∧
      HasDerivAt (rtOccupation r s initial) (rtTransfer r s (rtOccupation r s initial t)) t := by
  refine ⟨by simp [rtOccupation], ?_⟩
  have h := (((hasDerivAt_id t).const_mul (-(r + s))).exp.const_mul
    (initial - r / (r + s))).const_add (r / (r + s))
  change HasDerivAt (rtOccupation r s initial) _ t at h
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one, rtTransfer, rtOccupation]
  field_simp [hrs]
  ring

theorem rtOccupation_bounds {r s initial t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : 0 < r + s) (hinitial : initial ∈ Set.Icc 0 1) (ht : 0 ≤ t) :
    rtOccupation r s initial t ∈ Set.Icc 0 1 := by
  let p := r / (r + s)
  let e := Real.exp (-(r + s) * t)
  have hp0 : 0 ≤ p := div_nonneg hr hrs.le
  have hp1 : p ≤ 1 := (div_le_one hrs).2 (by linarith)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  change 0 ≤ p + (initial - p) * e ∧ p + (initial - p) * e ≤ 1
  have he' : 0 ≤ 1 - e := sub_nonneg.mpr he1
  constructor
  · nlinarith [mul_nonneg hp0 he', mul_nonneg hinitial.1 he0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp1) he',
      mul_nonneg (sub_nonneg.mpr hinitial.2) he0]

/-- A constant angular-rate mode solves the delay equation precisely when
its rate satisfies the locked-branch equation. -/
theorem delayedPhase_locked_mode (ω₀ κ τ Ω φ₀ t : ℝ) :
    let φ := fun s : ℝ => Ω * s + φ₀
    deriv φ t = ω₀ + κ * Real.sin (φ (t - τ) - φ t) ↔
      Ω = ω₀ - κ * Real.sin (Ω * τ) := by
  dsimp only
  rw [show deriv (fun s : ℝ => Ω * s + φ₀) t = Ω by simp,
    show Ω * (t - τ) + φ₀ - (Ω * t + φ₀) = -(Ω * τ) by ring, Real.sin_neg]
  simp [sub_eq_add_neg]

/-- A locked rate exists in the interval with radius |κ| around the free rate. -/
theorem delayedPhase_locked_exists (ω₀ κ τ : ℝ) :
    ∃ Ω ∈ Set.Icc (ω₀ - |κ|) (ω₀ + |κ|), Ω = ω₀ - κ * Real.sin (Ω * τ) := by
  let f (x : ℝ) := x - ω₀ + κ * Real.sin (x * τ)
  have hcont : Continuous f := by unfold f; fun_prop
  have hbound (x : ℝ) : |κ * Real.sin (x * τ)| ≤ |κ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_sin_le_one _)
  have hleft : f (ω₀ - |κ|) ≤ 0 := by
    unfold f
    linarith [(abs_le.mp (hbound (ω₀ - |κ|))).2]
  have hright : 0 ≤ f (ω₀ + |κ|) := by
    unfold f
    linarith [(abs_le.mp (hbound (ω₀ + |κ|))).1]
  have hab : ω₀ - |κ| ≤ ω₀ + |κ| := by linarith [abs_nonneg κ]
  obtain ⟨Ω, hΩ, hzero⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hleft, hright⟩
  refine ⟨Ω, hΩ, ?_⟩
  unfold f at hzero
  linarith

/-- Within the contraction regime, the locked branch has at most one rate. -/
theorem delayedPhase_locked_unique {ω₀ κ τ Ω Ω' : ℝ} (contractive : |κ| * |τ| < 1)
    (h : Ω = ω₀ - κ * Real.sin (Ω * τ))
    (h' : Ω' = ω₀ - κ * Real.sin (Ω' * τ)) :
    Ω = Ω' := by
  have hb : |Ω - Ω'| ≤ |κ| * |τ| * |Ω - Ω'| := calc
    _ = |-(κ * (Real.sin (Ω * τ) - Real.sin (Ω' * τ)))| := by
      congr 1
      linear_combination h - h'
    _ ≤ |κ| * |Ω * τ - Ω' * τ| := by
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
    _ = _ := by rw [← sub_mul, abs_mul]; ring
  by_contra hn
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hn)
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr contractive) hpos]

end
end SST.Quantum
