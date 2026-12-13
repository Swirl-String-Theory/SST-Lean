import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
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

The exact `E_norm` for `0 < a < 2` follows from the strict chord mask,
which truncates each half of the integration at `2 arcsin(a/2)`.
-/

namespace SST.FiniteCore.RouteB

open Real SST.FiniteCore
open MeasureTheory Set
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

/-- Closed form of the normalized, chord-cutoff unit-circle energy. -/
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

private theorem unitCircle_kernel_eq {u e : ℝ} (s a : ℝ) (hu : u ∈ Icc 0 Real.pi)
    (he : |e| = 1) :
    unitCircleFilament.kernel a e s u =
      if a < 2 * Real.sin (u / 2) then Real.cos u / (2 * Real.sin (u / 2)) else 0 := by
  have hs : 0 ≤ Real.sin (u / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩
  have hChord := unitCircleFilament_chord s e u he
  have hDot : inner ℝ (unitCircleTangent s) (unitCircleTangent (s + e * u)) =
      Real.cos (e * u) := by
    rw [real_inner_comm, tangent_phase s, tangent_phase (s + e * u)]
    rw [show s + e * u + Real.pi / 2 = (s + Real.pi / 2) + e * u by ring,
      unitCircle_inner]
  unfold BSFilament.kernel
  change (if a < unitCircleFilament.chord s e u then
    inner ℝ (unitCircleTangent s) (unitCircleTangent (s + e * u)) /
      unitCircleFilament.chord s e u else 0) = _
  rw [hDot, hChord]
  rcases abs_eq_one he with rfl | rfl
  · simp [abs_of_nonneg hs]
  · simp [neg_div, abs_of_nonneg hs]

private noncomputable def circlePrimitive (u : ℝ) : ℝ :=
  Real.log (Real.sin (u / 2)) - Real.log (1 + Real.cos (u / 2)) + 2 * Real.cos (u / 2)

private theorem half_sin_pos {u : ℝ} (hu : 0 < u) (hπ : u ≤ Real.pi) :
    0 < Real.sin (u / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private theorem hasDerivAt_circlePrimitive {u : ℝ} (hu : 0 < u) (hπ : u ≤ Real.pi) :
    HasDerivAt circlePrimitive (Real.cos u / (2 * Real.sin (u / 2))) u := by
  have hs := half_sin_pos hu hπ
  have hc : 0 ≤ Real.cos (u / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcp : 0 < 1 + Real.cos (u / 2) := by linarith
  have hhalf := (hasDerivAt_id' u).div_const 2
  have hSin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (u / 2) / 2) u := by
    simpa [Function.comp_def, div_eq_mul_inv] using (Real.hasDerivAt_sin (u / 2)).comp u hhalf
  have hCos : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (u / 2) / 2) u := by
    simpa [Function.comp_def, div_eq_mul_inv] using (Real.hasDerivAt_cos (u / 2)).comp u hhalf
  have hDer := ((hSin.log hs.ne').sub ((hCos.const_add 1).log hcp.ne')).add (hCos.const_mul 2)
  apply HasDerivAt.congr_deriv hDer
  change (Real.cos (u / 2) / 2) / Real.sin (u / 2) -
    (-Real.sin (u / 2) / 2) / (1 + Real.cos (u / 2)) + 2 * (-Real.sin (u / 2) / 2) = _
  have hcos : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  rw [hcos]
  field_simp [hs.ne', hcp.ne']
  linear_combination Real.sin_sq_add_cos_sq (u / 2)

private theorem unitCircle_row_exact {a : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (s e : ℝ) (he : |e| = 1) :
    unitCircleFilament.row a e s =
      Real.log ((2 + Real.sqrt (4 - a ^ 2)) / a) - Real.sqrt (4 - a ^ 2) := by
  let c := 2 * Real.arcsin (a / 2)
  have hc : 0 < c := by unfold c; exact mul_pos two_pos (Real.arcsin_pos.mpr (by linarith))
  have hcπ : c < Real.pi := by
    have h := Real.arcsin_lt_pi_div_two.mpr (show a / 2 < 1 by linarith)
    dsimp [c]
    linarith
  have hch : c / 2 = Real.arcsin (a / 2) := by unfold c; ring
  have haSin : Real.sin (c / 2) = a / 2 := by
    rw [hch, Real.sin_arcsin (by linarith) (by linarith)]
  have hmask (u : ℝ) (hu : u ∈ Icc 0 Real.pi) :
      a < 2 * Real.sin (u / 2) ↔ c < u := by
    have hu' : u / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩
    have hc' : c / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have h := Real.strictMonoOn_sin.lt_iff_lt hc' hu'
    rw [haSin] at h
    constructor <;> intro H
    · have hlt := h.mp (show a / 2 < Real.sin (u / 2) by linarith)
      linarith
    · have hlt := h.mpr (show c / 2 < u / 2 by linarith)
      linarith
  let f := fun u : ℝ => Real.cos u / (2 * Real.sin (u / 2))
  have hRow : unitCircleFilament.row a e s = ∫ u in c..Real.pi, f u := by
    unfold BSFilament.row
    rw [show (2 * Real.pi) / 2 = Real.pi by ring,
      intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hcπ.le]
    calc
      _ = ∫ u in Ioc 0 Real.pi, (Ioi c).indicator f u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        have hu' : u ∈ Icc 0 Real.pi := ⟨hu.1.le, hu.2⟩
        simp only [unitCircle_kernel_eq s a hu' he, hmask u hu', indicator, mem_Ioi, f]
      _ = _ := by
        have hI : Ioi c ∩ Ioc 0 Real.pi = Ioc c Real.pi := by
          ext u
          simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc.trans h.1, h.2⟩⟩
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hI]
  have hCont : ContinuousOn f (Icc c Real.pi) := by
    apply Real.continuous_cos.continuousOn.div (by fun_prop)
    exact fun u hu => mul_ne_zero two_ne_zero (half_sin_pos (hc.trans_le hu.1) hu.2).ne'
  rw [hRow, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hasDerivAt_circlePrimitive (hc.trans_le ((uIcc_of_le hcπ.le ▸ hu).1))
      ((uIcc_of_le hcπ.le ▸ hu).2))
    (hCont.intervalIntegrable_of_Icc hcπ.le)]
  have hcos : 2 * Real.cos (c / 2) = Real.sqrt (4 - a ^ 2) := by
    have hsqrt : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hch, Real.cos_arcsin, show 4 - a ^ 2 = 4 * (1 - (a / 2) ^ 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt]
  have hcarg : 0 < 1 + Real.cos (c / 2) := by linarith [Real.sqrt_nonneg (4 - a ^ 2)]
  have hlog : Real.log ((2 + Real.sqrt (4 - a ^ 2)) / a) =
      Real.log (1 + Real.cos (c / 2)) - Real.log (a / 2) := by
    rw [← Real.log_div hcarg.ne' (by positivity : a / 2 ≠ 0), ← hcos]
    congr 1
    field_simp
  simp only [circlePrimitive, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.log_one,
    add_zero, sub_self, mul_zero, haSin, hcos, hlog]
  ring

/-- Exact T023 continuum energy of the unit circle at every positive chord
cutoff below the diameter. Both oriented rows have the same closed form. -/
theorem unitCircle_normalizedEnergy_eq_exact {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    unitCircleFilament.normalizedEnergy a = unitCircleENorm_exact a := by
  unfold BSFilament.normalizedEnergy
  simp_rw [unitCircle_row_exact ha ha2 _ 1 (by norm_num),
    unitCircle_row_exact ha ha2 _ (-1) (by norm_num), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, unitCircleENorm_exact]
  field_simp [Real.pi_ne_zero]; ring

/-- Local cutoff derivative of the actual unit-circle integral. -/
theorem unitCircle_normalizedEnergy_hasDerivAt {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    HasDerivAt unitCircleFilament.normalizedEnergy
      ((a ^ 2 - 2) / (4 * Real.pi * a * Real.sqrt (4 - a ^ 2))) a := by
  have hr : 0 < 4 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ha2) (by linarith : 0 < 2 + a)]
  let r := Real.sqrt (4 - a ^ 2)
  have hp : 0 < r := Real.sqrt_pos.mpr hr
  have hsum : 0 < 2 + r := by positivity
  have hpoly : HasDerivAt (fun x : ℝ => 4 - x ^ 2) (-2 * a) a := by
    convert (hasDerivAt_const a (4 : ℝ)).sub ((hasDerivAt_id' a).pow 2) using 1
    all_goals first | rfl | ring
  have hroot : HasDerivAt (fun x : ℝ => Real.sqrt (4 - x ^ 2)) (-a / r) a := by
    convert hpoly.sqrt hr.ne' using 1
    field_simp [hp.ne']
    rfl
  have h := (((hroot.const_add 2).log hsum.ne').sub
    (Real.hasDerivAt_log ha.ne')).sub hroot
  have hf : HasDerivAt unitCircleENorm_exact
      ((-a / r / (2 + r) - a⁻¹ - (-a / r)) / (4 * Real.pi)) a := by
    unfold unitCircleENorm_exact
    have he : (fun x : ℝ => (Real.log ((2 + Real.sqrt (4 - x ^ 2)) / x) -
        Real.sqrt (4 - x ^ 2)) / (4 * Real.pi)) =ᶠ[nhds a]
      (fun x : ℝ => (Real.log (2 + Real.sqrt (4 - x ^ 2)) - Real.log x -
        Real.sqrt (4 - x ^ 2)) / (4 * Real.pi)) := by
      filter_upwards [Ioi_mem_nhds ha] with x hx
      rw [Real.log_div (by positivity) (ne_of_gt (show 0 < x from hx))]
    exact (h.div_const (4 * Real.pi)).congr_of_eventuallyEq he
  have hd : (-a / r / (2 + r) - a⁻¹ - (-a / r)) / (4 * Real.pi) =
      (a ^ 2 - 2) / (4 * Real.pi * a * r) := by
    have hr2 : r ^ 2 = 4 - a ^ 2 := Real.sq_sqrt hr.le
    field_simp [ha.ne', hp.ne', hsum.ne', Real.pi_ne_zero]
    linear_combination -hr2
  rw [hd] at hf
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha ha2] with x hx
  exact unitCircle_normalizedEnergy_eq_exact hx.1 hx.2

/-- Local slope against the v9.3 horizontal axis `-log a`. -/
theorem unitCircle_normalizedEnergy_log_slope {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    -a * deriv unitCircleFilament.normalizedEnergy a =
      (2 - a ^ 2) / (4 * Real.pi * Real.sqrt (4 - a ^ 2)) := by
  have hr : 0 < Real.sqrt (4 - a ^ 2) := Real.sqrt_pos.mpr (by
    have h := mul_pos (sub_pos.mpr ha2) (show 0 < 2 + a by linarith)
    nlinarith)
  rw [(unitCircle_normalizedEnergy_hasDerivAt ha ha2).deriv]
  field_simp [Real.pi_ne_zero, ha.ne', hr.ne']
  ring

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
