import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Deterministic collapse of three point vortices

Identify the plane with the complex numbers and take the collision time to be
zero. The strengths below are circulations divided by `2π`. The point-vortex
equation is asserted only where the labelled positions are pairwise distinct.
-/

namespace Verification.ThreeVortexCollapse

open Complex Filter
open scoped BigOperators ComplexConjugate Topology

noncomputable section

abbrev Configuration := Fin 3 → ℂ

def strengths : Fin 3 → ℝ := ![4, -3, 12]

/-- Multiplication by `I` rotates counterclockwise. The inverse conjugate of
the displacement is the displacement divided by its squared norm. -/
def velocity (z : Configuration) (i : Fin 3) : ℂ :=
  ∑ j : Fin 3, if j = i then 0 else I * ((strengths j : ℂ) / conj (z i - z j))

def SolvesAt (z : ℝ → Configuration) (t : ℝ) : Prop :=
  Function.Injective (z t) ∧ ∀ i, HasDerivAt (fun s => z s i) (velocity (z t) i) t

/-- Complex scaling combines the rotation and positive dilation laws.
For unit modulus the factor on the right is the rotation itself. -/
theorem velocity_mul (c : ℂ) (z : Configuration) (i : Fin 3) :
    velocity (fun j => c * z j) i = (conj c)⁻¹ * velocity z i := by
  unfold velocity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h]
  · simp only [ite_eq_right h, ← mul_sub, map_mul, div_eq_mul_inv, mul_inv_rev]
    ring

theorem velocity_conj (z : Configuration) (i : Fin 3) :
    velocity (fun j => conj (z j)) i = -conj (velocity z i) := by
  unfold velocity
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h]
  · have hd : conj (conj (z i) - conj (z j)) = z i - z j := by simp
    rw [ite_eq_right h, ite_eq_right h, hd]
    simp

/-- Centred triangle obtained from `(0,0), (1,0), (0,2)`
by subtracting the centre of circulation. -/
def centred : Configuration :=
  ![⟨3 / 13, -24 / 13⟩, ⟨16 / 13, -24 / 13⟩, ⟨3 / 13, 2 / 13⟩]

theorem centred_injective : Function.Injective centred := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      norm_num [centred] at hre <;> norm_num [centred] at him

theorem centred_velocity (i : Fin 3) :
    velocity centred i = (-6 / 5 + (17 / 5 : ℂ) * I) * centred i := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h2 : (2 : Fin 3) = ⟨2, by decide⟩ := rfl
  fin_cases i <;> apply Complex.ext <;>
    norm_num [velocity, strengths, centred, Fin.sum_univ_three, h20, h21, h2,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Complex.div_re,
      Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]

theorem collapse_invariants :
    strengths 0 * strengths 1 + strengths 0 * strengths 2 + strengths 1 * strengths 2 = 0 ∧
    strengths 0 * strengths 1 * Complex.normSq (centred 0 - centred 1) +
    strengths 0 * strengths 2 * Complex.normSq (centred 0 - centred 2) +
    strengths 1 * strengths 2 * Complex.normSq (centred 1 - centred 2) = 0 := by
  norm_num [strengths, centred, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

def profile (i : Fin 3) : ℂ := (Real.sqrt (12 / 5) : ℂ) * centred i

private theorem sqrtScale_ne : (Real.sqrt (12 / 5) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 12 / 5)).ne'

theorem profile_injective : Function.Injective profile := by
  intro i j h
  exact centred_injective (mul_left_cancel₀ sqrtScale_ne h)

theorem profile_velocity (i : Fin 3) :
    velocity profile i = (-(1 / 2 : ℂ) + (17 / 12 : ℂ) * I) * profile i := by
  have hs : (Real.sqrt (12 / 5) : ℂ)^2 = (12 / 5 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    norm_num
  unfold profile
  rw [velocity_mul, centred_velocity, Complex.conj_ofReal, inv_mul_eq_div]
  apply (div_eq_iff sqrtScale_ne).2
  linear_combination -((-(1 / 2 : ℂ) + (17 / 12 : ℂ) * I) * centred i) * hs

def rotation (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

def scalePhase (b s : ℝ) : ℂ :=
  (Real.sqrt s : ℂ) * rotation (b * Real.log s)

private theorem norm_rotation (θ : ℝ) : ‖rotation θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private theorem norm_scalePhase (b s : ℝ) : ‖scalePhase b s‖ = Real.sqrt s := by
  rw [scalePhase, norm_mul, norm_rotation, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s)]

private theorem scalePhase_ne (b : ℝ) {s : ℝ} (hs : 0 < s) : scalePhase b s ≠ 0 := by
  intro h
  have hn := norm_scalePhase b s
  rw [h, norm_zero] at hn
  exact (Real.sqrt_pos.2 hs).ne' hn.symm

private theorem scalePhase_mul_conj (b : ℝ) {s : ℝ} (hs : 0 < s) :
    scalePhase b s * conj (scalePhase b s) = (s : ℂ) := by
  rw [Complex.mul_conj, ← Complex.sq_norm, norm_scalePhase, Real.sq_sqrt hs.le]

private theorem scalePhase_hasDerivAt (b : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (scalePhase b) ((1 / 2 + (b : ℂ) * I) / conj (scalePhase b s)) s := by
  have hroot := (Real.hasDerivAt_sqrt hs.ne').ofReal_comp
  have hlog := ((Real.hasDerivAt_log hs.ne').const_mul b).ofReal_comp
  have hangle := hlog.mul_const I
  have hexp : HasDerivAt (fun u : ℝ => rotation (b * Real.log u))
      (rotation (b * Real.log s) * (((b * s⁻¹ : ℝ) : ℂ) * I)) s := by
    exact hangle.cexp
  have hd := hroot.mul hexp
  refine hd.congr_deriv ?_
  have hc : conj (scalePhase b s) ≠ 0 := by
    simpa using scalePhase_ne b hs
  have hr : (Real.sqrt s : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsq : (Real.sqrt s : ℂ)^2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
  have hrw : 1 / (2 * (Real.sqrt s : ℂ)) = (Real.sqrt s : ℂ) / (2 * (s : ℂ)) := by
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    apply (div_eq_div_iff (mul_ne_zero htwo hr) (mul_ne_zero htwo hs')).2
    linear_combination -2 * hsq
  push_cast
  rw [hrw]
  calc
    _ = (1 / 2 + (b : ℂ) * I) * scalePhase b s / (s : ℂ) := by
      unfold scalePhase
      ring
    _ = _ := by
      apply (div_eq_div_iff hs' hc).2
      rw [mul_assoc, scalePhase_mul_conj b hs]

def incoming (t : ℝ) (i : Fin 3) : ℂ := scalePhase (-17 / 12) (-t) * profile i

def outgoing (t : ℝ) (i : Fin 3) : ℂ := scalePhase (17 / 12) t * conj (profile i)

def oppositeOutgoing (t : ℝ) (i : Fin 3) : ℂ := -outgoing t i

theorem incoming_solves {t : ℝ} (ht : t < 0) : SolvesAt incoming t := by
  have hp : 0 < -t := neg_pos.mpr ht
  refine ⟨fun _ _ h => profile_injective (mul_left_cancel₀ (scalePhase_ne _ hp) h), ?_⟩
  intro i
  have hd := ((scalePhase_hasDerivAt (-17 / 12) hp).scomp t (hasDerivAt_id t).neg).mul_const
    (profile i)
  refine hd.congr_deriv ?_
  change _ = velocity (fun j => scalePhase (-17 / 12) (-t) * profile j) i
  rw [velocity_mul, profile_velocity]
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
  push_cast
  ring

theorem outgoing_solves {t : ℝ} (ht : 0 < t) : SolvesAt outgoing t := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have h' := mul_left_cancel₀ (scalePhase_ne (17 / 12) ht) h
    exact profile_injective (by simpa using congrArg (fun z : ℂ => conj z) h')
  · intro i
    have hd := (scalePhase_hasDerivAt (17 / 12) ht).mul_const (conj (profile i))
    refine hd.congr_deriv ?_
    change _ = velocity (fun j => scalePhase (17 / 12) t * conj (profile j)) i
    rw [velocity_mul, velocity_conj, profile_velocity]
    have hcoeff : conj (-(1 / 2 : ℂ) + (17 / 12 : ℂ) * I) =
        -(1 / 2 : ℂ) + (17 / 12 : ℂ) * (-I) := by
      apply Complex.ext <;>
        norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.normSq_apply]
    rw [map_mul, hcoeff]
    push_cast
    ring

theorem oppositeOutgoing_solves {t : ℝ} (ht : 0 < t) : SolvesAt oppositeOutgoing t := by
  obtain ⟨hinj, hderiv⟩ := outgoing_solves ht
  refine ⟨fun i j h => hinj (neg_injective h), fun i => ?_⟩
  have hvel : velocity (oppositeOutgoing t) i = -velocity (outgoing t) i := by
    have hscaled : oppositeOutgoing t = fun j => (-1 : ℂ) * outgoing t j := by
      funext j
      simp [oppositeOutgoing]
    rw [hscaled, velocity_mul]
    simp
  rw [hvel]
  exact (hderiv i).neg

theorem incoming_at_collision : incoming 0 = 0 := by
  funext i
  simp [incoming, scalePhase]

theorem outgoing_at_collision : outgoing 0 = 0 := by
  funext i
  simp [outgoing, scalePhase]

theorem oppositeOutgoing_at_collision : oppositeOutgoing 0 = 0 := by
  funext i
  simp [oppositeOutgoing, congrFun outgoing_at_collision i]

private theorem scalePhase_tendsto_zero (b : ℝ) :
    Tendsto (scalePhase b) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_scalePhase]
  simpa [ContinuousAt] using Real.continuous_sqrt.continuousAt (x := (0 : ℝ))

theorem incoming_tendsto_collision : Tendsto incoming (𝓝 0) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using
      (continuous_neg : Continuous fun t : ℝ => -t).continuousAt (x := (0 : ℝ))
  simpa [incoming, Function.comp_def] using
    (((scalePhase_tendsto_zero (-17 / 12)).comp hneg).mul (tendsto_const_nhds (x := profile i)))

theorem outgoing_tendsto_collision : Tendsto outgoing (𝓝 0) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  simpa [outgoing] using
    ((scalePhase_tendsto_zero (17 / 12)).mul (tendsto_const_nhds (x := conj (profile i))))

theorem oppositeOutgoing_tendsto_collision : Tendsto oppositeOutgoing (𝓝 0) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  simpa [oppositeOutgoing] using ((tendsto_pi_nhds.1 outgoing_tendsto_collision i).neg)

/-- The two outgoing branches differ at every strictly positive time. -/
theorem outgoing_ne_opposite {t : ℝ} (ht : 0 < t) : outgoing t ≠ oppositeOutgoing t := by
  intro h
  have hz (i : Fin 3) : outgoing t i = 0 := by
    have hi : outgoing t i = -outgoing t i := congrFun h i
    apply Complex.ext <;>
      first
      | have he := congrArg Complex.re hi
        simp only [Complex.neg_re] at he
        simpa using (show (outgoing t i).re = 0 by linarith)
      | have he := congrArg Complex.im hi
        simp only [Complex.neg_im] at he
        simpa using (show (outgoing t i).im = 0 by linarith)
  have heq : (0 : Fin 3) = 1 := (outgoing_solves ht).1 ((hz 0).trans (hz 1).symm)
  exact (by decide : (0 : Fin 3) ≠ 1) heq

/-- The collision point is excluded by the domain condition of the ODE. -/
theorem collision_not_solves : ¬ SolvesAt incoming 0 := by
  intro h
  have heq : (0 : Fin 3) = 1 := h.1 (by simp [incoming_at_collision])
  exact (by decide : (0 : Fin 3) ≠ 1) heq

/-- Both choices join to the same incoming solution through the same
configuration, and give different labelled positions at time one. -/
theorem deterministic_collision_witness :
    (∀ t < 0, SolvesAt incoming t) ∧
    (∀ t > 0, SolvesAt outgoing t ∧ SolvesAt oppositeOutgoing t) ∧
    Tendsto incoming (𝓝 0) (𝓝 0) ∧ Tendsto outgoing (𝓝 0) (𝓝 0) ∧
    Tendsto oppositeOutgoing (𝓝 0) (𝓝 0) ∧ outgoing 1 ≠ oppositeOutgoing 1 := by
  exact ⟨fun _ ht => incoming_solves ht,
    fun _ ht => ⟨outgoing_solves ht, oppositeOutgoing_solves ht⟩,
    incoming_tendsto_collision, outgoing_tendsto_collision,
    oppositeOutgoing_tendsto_collision, outgoing_ne_opposite zero_lt_one⟩

end

end Verification.ThreeVortexCollapse
