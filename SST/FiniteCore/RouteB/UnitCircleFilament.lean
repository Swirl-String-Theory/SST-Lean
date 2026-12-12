import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import SST.FiniteCore.BiotSavartAsymptotics

/-!
# Unit-circle BSFilament witness (RC2 / P1)

Concrete filament

`X(s) = (cos s)·e₀ + (sin s)·e₁`, `L = 2π`, Lipschitz constant `K = 1`.

Chord identity: `‖X(s+θ) − X(s)‖ = 2 |sin(θ/2)|`.

The closed-form exact `E_norm` formula for `0 < a < 2` is recorded as an analytical
definition pending a full integral-reduction proof; numerical quadrature regressions
live in Python.
-/

namespace SST.FiniteCore.RouteB

open Real SST.FiniteCore
open scoped NNReal InnerProductSpace Topology Filter

private noncomputable def e0 : EulerSpace3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private noncomputable def e1 : EulerSpace3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- Unit-circle centreline in `ℝ³`. -/
noncomputable def unitCirclePosition (s : ℝ) : EulerSpace3 :=
  Real.cos s • e0 + Real.sin s • e1

/-- Unit-speed tangent of the unit circle. -/
noncomputable def unitCircleTangent (s : ℝ) : EulerSpace3 :=
  (-Real.sin s) • e0 + Real.cos s • e1

private theorem pos_comp0 (s : ℝ) : unitCirclePosition s 0 = Real.cos s := by
  simp [unitCirclePosition, e0, e1, PiLp.add_apply, PiLp.smul_apply]

private theorem pos_comp1 (s : ℝ) : unitCirclePosition s 1 = Real.sin s := by
  simp [unitCirclePosition, e0, e1, PiLp.add_apply, PiLp.smul_apply]

private theorem pos_comp2 (s : ℝ) : unitCirclePosition s 2 = 0 := by
  simp [unitCirclePosition, e0, e1, PiLp.add_apply, PiLp.smul_apply]

private theorem tan_comp0 (s : ℝ) : unitCircleTangent s 0 = -Real.sin s := by
  simp [unitCircleTangent, e0, e1, PiLp.add_apply, PiLp.smul_apply]

private theorem tan_comp1 (s : ℝ) : unitCircleTangent s 1 = Real.cos s := by
  simp [unitCircleTangent, e0, e1, PiLp.add_apply, PiLp.smul_apply]

private theorem tan_comp2 (s : ℝ) : unitCircleTangent s 2 = 0 := by
  simp [unitCircleTangent, e0, e1, PiLp.add_apply, PiLp.smul_apply]

theorem unitCirclePosition_periodic :
    Function.Periodic unitCirclePosition (2 * Real.pi) := by
  intro s
  simp [unitCirclePosition, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_unitCirclePosition (s : ℝ) :
    HasDerivAt unitCirclePosition (unitCircleTangent s) s := by
  have hc : HasDerivAt (fun t : ℝ => Real.cos t • e0) ((-Real.sin s) • e0) s :=
    (Real.hasDerivAt_cos s).smul_const e0
  have hs : HasDerivAt (fun t : ℝ => Real.sin t • e1) (Real.cos s • e1) s :=
    (Real.hasDerivAt_sin s).smul_const e1
  have hfun :
      unitCirclePosition =
        (fun t : ℝ => Real.cos t • e0) + fun t => Real.sin t • e1 :=
    rfl
  rw [hfun]
  simpa [unitCircleTangent] using hc.add hs

theorem unitCirclePosition_norm (s : ℝ) : ‖unitCirclePosition s‖ = 1 := by
  have hsq : ‖unitCirclePosition s‖ ^ 2 = Real.cos s ^ 2 + Real.sin s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, pos_comp0, pos_comp1, pos_comp2]
  have hn : 0 ≤ ‖unitCirclePosition s‖ := norm_nonneg _
  rw [← sq_eq_sq₀ hn (by norm_num : (0 : ℝ) ≤ 1), one_pow, hsq]
  exact Real.cos_sq_add_sin_sq s

theorem unitCircleTangent_unit (s : ℝ) : ‖unitCircleTangent s‖ = 1 := by
  have hsq : ‖unitCircleTangent s‖ ^ 2 = Real.sin s ^ 2 + Real.cos s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, tan_comp0, tan_comp1, tan_comp2]
    try ring
  have hn : 0 ≤ ‖unitCircleTangent s‖ := norm_nonneg _
  rw [← sq_eq_sq₀ hn (by norm_num : (0 : ℝ) ≤ 1), one_pow, hsq]
  exact Real.sin_sq_add_cos_sq s

theorem unitCircle_inner (s θ : ℝ) :
    inner ℝ (unitCirclePosition (s + θ)) (unitCirclePosition s) = Real.cos θ := by
  -- Expand via components (PiLp.inner uses ofLp order).
  simp [PiLp.inner_apply, Fin.sum_univ_three, pos_comp0, pos_comp1, pos_comp2]
  -- cos s * cos(s+θ) + sin s * sin(s+θ) = cos θ
  simpa [mul_comm] using (Real.cos_sub (s + θ) s).symm

/-- Chord length on the unit circle: `2 |sin(θ/2)|`. -/
theorem unitCircle_chord (s θ : ℝ) :
    ‖unitCirclePosition (s + θ) - unitCirclePosition s‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq :
      ‖unitCirclePosition (s + θ) - unitCirclePosition s‖ ^ 2 =
        2 - 2 * Real.cos θ := by
    have hexp :
        ‖unitCirclePosition (s + θ) - unitCirclePosition s‖ ^ 2 =
          ‖unitCirclePosition (s + θ)‖ ^ 2 + ‖unitCirclePosition s‖ ^ 2 -
            2 * inner ℝ (unitCirclePosition (s + θ)) (unitCirclePosition s) := by
      simp [norm_sub_sq_real]; ring
    rw [hexp, unitCirclePosition_norm, unitCirclePosition_norm, unitCircle_inner]
    ring
  have hhalf : 4 * Real.sin (θ / 2) ^ 2 = 2 - 2 * Real.cos θ := by
    -- From |sin(θ/2)|² = (1 − cos θ)/2.
    have h := Real.abs_sin_half θ
    have hnonneg : 0 ≤ (1 - Real.cos θ) / 2 := by
      have : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
      positivity
    have : (|Real.sin (θ / 2)|) ^ 2 = (1 - Real.cos θ) / 2 := by
      rw [h, Real.sq_sqrt hnonneg]
    have habs : (|Real.sin (θ / 2)|) ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
    rw [← habs, this]
    ring
  have hgoal :
      ‖unitCirclePosition (s + θ) - unitCirclePosition s‖ ^ 2 =
        (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [hsq, ← hhalf, mul_pow, sq_abs]; ring
  have hL : 0 ≤ ‖unitCirclePosition (s + θ) - unitCirclePosition s‖ := norm_nonneg _
  have hR : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  exact (sq_eq_sq₀ hL hR).mp hgoal

private theorem tangent_phase (u : ℝ) :
    unitCircleTangent u = unitCirclePosition (u + Real.pi / 2) := by
  have hc : Real.cos (u + Real.pi / 2) = -Real.sin u := by
    simp [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hs : Real.sin (u + Real.pi / 2) = Real.cos u := by
    simp [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [unitCircleTangent, unitCirclePosition, hc, hs]

/-- Tangent inherits the unit-circle chord Lipschitz bound. -/
theorem unitCircleTangent_lipschitz :
    LipschitzWith (1 : ℝ≥0) unitCircleTangent := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have hEq :
      ‖unitCircleTangent s - unitCircleTangent t‖ =
        2 * |Real.sin ((s - t) / 2)| := by
    rw [tangent_phase s, tangent_phase t]
    have h := unitCircle_chord (t + Real.pi / 2) (s - t)
    -- (t+π/2) + (s-t) = s+π/2
    have harg : (t + Real.pi / 2) + (s - t) = s + Real.pi / 2 := by ring
    simpa [harg] using h
  have h' : 2 * |Real.sin ((s - t) / 2)| ≤ |s - t| := by
    have h := @Real.abs_sin_le_abs ((s - t) / 2)
    calc
      2 * |Real.sin ((s - t) / 2)| ≤ 2 * |(s - t) / 2| :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = |s - t| := by
          have : |(s - t) / 2| = |s - t| / 2 := by
            rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
          rw [this]; ring
  simpa [dist_eq_norm, hEq, NNReal.coe_one, one_mul, Real.dist_eq] using h'

/-- Concrete unit-circle Biot–Savart filament witness. -/
noncomputable def unitCircleFilament : BSFilament (2 * Real.pi) 1 where
  position := unitCirclePosition
  tangent := unitCircleTangent
  periodic := unitCirclePosition_periodic
  velocity := hasDerivAt_unitCirclePosition
  unit := unitCircleTangent_unit
  regular := unitCircleTangent_lipschitz

theorem unitCircleFilament_chord (s e u : ℝ) (_he : |e| = 1) :
    unitCircleFilament.chord s e u = 2 * |Real.sin ((e * u) / 2)| := by
  unfold BSFilament.chord unitCircleFilament
  simpa using unitCircle_chord s (e * u)

private theorem abs_eq_one {e : ℝ} (he : |e| = 1) : e = 1 ∨ e = -1 :=
  (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he

/-- Nonlocal separation: for `0 < h ≤ π` and `u ∈ [h, π]`, chord ≥ `2 sin(h/2)`. -/
theorem unitCircleFilament_separated {h : ℝ}
    (hh0 : 0 < h) (hhπ : h ≤ Real.pi) :
    unitCircleFilament.Separated h (2 * Real.sin (h / 2)) := by
  intro s _hs e he u hu
  have hu0 : h ≤ u := hu.1
  have huπ : u ≤ Real.pi := by
    have : (2 * Real.pi) / 2 = Real.pi := by ring
    simpa [this] using hu.2
  have he1 := abs_eq_one he
  have hchord := unitCircleFilament_chord s e u he
  have hsin : |Real.sin ((e * u) / 2)| = Real.sin (u / 2) := by
    cases he1 with
    | inl h1 =>
        rw [h1, one_mul, abs_of_nonneg]
        exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hh0, hu0], by linarith [huπ]⟩
    | inr hm1 =>
        have : ((-1 : ℝ) * u) / 2 = -(u / 2) := by ring
        rw [hm1, this, Real.sin_neg, abs_neg, abs_of_nonneg]
        exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hh0, hu0], by linarith [huπ]⟩
  have hmono : Real.sin (h / 2) ≤ Real.sin (u / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hh0] : -(Real.pi / 2) ≤ h / 2)
      (by linarith [huπ] : u / 2 ≤ Real.pi / 2)
      (by linarith : h / 2 ≤ u / 2)
  have hsin_nonneg : 0 ≤ Real.sin (h / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hh0], by linarith [hhπ]⟩
  rw [hchord, hsin]
  nlinarith

theorem unitCircle_admissible_window {h : ℝ} (_hh : 0 < h) (hhK : h ≤ 1 / 2) :
    ((1 : ℝ≥0) : ℝ) * h ≤ 1 / 2 := by
  simpa using hhK

/-- Analytical closed-form candidate (definition, not a proved integral identity). -/
noncomputable def unitCircleENorm_exact (a : ℝ) : ℝ :=
  (Real.log ((2 + Real.sqrt (4 - a ^ 2)) / a) - Real.sqrt (4 - a ^ 2)) / (4 * Real.pi)

theorem unitCircleENorm_exact_of_pos {a : ℝ} (ha : 0 < a) (_ha2 : a < 2) :
    unitCircleENorm_exact a =
      (Real.log (2 + Real.sqrt (4 - a ^ 2)) - Real.log a - Real.sqrt (4 - a ^ 2)) /
        (4 * Real.pi) := by
  have hsqrt : 0 < 2 + Real.sqrt (4 - a ^ 2) := by
    have : 0 ≤ Real.sqrt (4 - a ^ 2) := Real.sqrt_nonneg _
    linarith
  unfold unitCircleENorm_exact
  rw [Real.log_div hsqrt.ne' ha.ne']

def unitCircleExactIntegralObligation : String :=
  "UNRESOLVED_UNIT_CIRCLE_EXACT_INTEGRAL_IDENTITY"

theorem unitCircle_exact_integral_obligation_recorded :
    unitCircleExactIntegralObligation =
      "UNRESOLVED_UNIT_CIRCLE_EXACT_INTEGRAL_IDENTITY" :=
  rfl

/-- Apply T023 log-coefficient asymptotics to the concrete unit-circle witness. -/
theorem unitCircle_normalizedEnergy_log_coefficient {κ h : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hhπ : h ≤ Real.pi) (hhK : h ≤ 1 / 2) :
    Filter.Tendsto (fun a => unitCircleFilament.normalizedEnergy (κ * a) /
        Real.log ((2 * Real.pi) / a)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / (4 * Real.pi))) := by
  have hsep := unitCircleFilament_separated hh hhπ
  have hKL : ((1 : ℝ≥0) : ℝ) * h ≤ 1 / 2 := unitCircle_admissible_window hh hhK
  have hhL : h ≤ (2 * Real.pi) / 2 := by
    have : (2 * Real.pi) / 2 = Real.pi := by ring
    simpa [this] using hhπ
  have hd : 0 < 2 * Real.sin (h / 2) := by
    have : 0 < Real.sin (h / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hhπ])
    positivity
  exact unitCircleFilament.normalizedEnergy_log_coefficient hκ hh hhL hd hKL hsep

end SST.FiniteCore.RouteB
