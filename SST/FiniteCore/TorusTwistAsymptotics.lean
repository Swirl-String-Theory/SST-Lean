import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import SST.FiniteCore.RubanIntrinsicTwist

/-! T055: the fourth-degree scalar torus twist expansion with a uniform sixth-order error. -/

namespace SST.FiniteCore

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology Nat

private noncomputable def twistRadicand (k c b : ℝ) : ℝ :=
  1 + 2 * c * b + (c ^ 2 + k ^ 2) * b ^ 2

private noncomputable def twistRadicandSlope (k c b : ℝ) : ℝ :=
  2 * (c + (c ^ 2 + k ^ 2) * b)

/-- The scale-free reciprocal speed in the scalar twist integrand. -/
noncomputable def torusTwistIntegrand (k c b : ℝ) : ℝ :=
  (Real.sqrt (twistRadicand k c b))⁻¹

private theorem twistRadicand_sq (k c b : ℝ) :
    twistRadicand k c b = (1 + b * c) ^ 2 + (k * b) ^ 2 := by
  unfold twistRadicand
  ring

private theorem radial_lower {β b c : ℝ} (hb : |b| ≤ β) (hc : |c| ≤ 1) :
    1 - β ≤ 1 + b * c := by
  have h : |b * c| ≤ β := (abs_mul b c ▸ mul_le_of_le_one_right (abs_nonneg b) hc).trans hb
  linarith [neg_abs_le (b * c)]

private theorem lower_sqrt_twistRadicand {k β b c : ℝ}
    (hβ : β < 1) (hb : |b| ≤ β) (hc : |c| ≤ 1) :
    1 - β ≤ Real.sqrt (twistRadicand k c b) := by
  rw [twistRadicand_sq]
  apply (Real.le_sqrt (by linarith) (by positivity)).2
  exact (pow_le_pow_left₀ (by linarith) (radial_lower hb hc) 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

private theorem twistRadicand_pos {k b c : ℝ} (hb : |b| < 1) (hc : |c| ≤ 1) :
    0 < twistRadicand k c b := by
  rw [twistRadicand_sq]
  have h : 0 < 1 + b * c := lt_of_lt_of_le (by linarith) (radial_lower le_rfl hc)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)

private theorem twistRadicand_contDiff (k c : ℝ) : ContDiff ℝ ∞ (twistRadicand k c) := by
  unfold twistRadicand
  fun_prop

private theorem torusTwistIntegrand_contDiffAt_of_pos {k c b : ℝ}
    (h : 0 < twistRadicand k c b) : ContDiffAt ℝ ∞ (torusTwistIntegrand k c) b :=
  ((twistRadicand_contDiff k c).contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne'

/-- Smoothness holds locally at every point of the compact window. -/
theorem torusTwistIntegrand_contDiffAt {k c b β : ℝ} (hβ : β < 1)
    (hb : |b| ≤ β) (hc : |c| ≤ 1) : ContDiffAt ℝ ∞ (torusTwistIntegrand k c) b :=
  torusTwistIntegrand_contDiffAt_of_pos (twistRadicand_pos (hb.trans_lt hβ) hc)

private theorem hasDerivAt_twistRadicand (k c b : ℝ) :
    HasDerivAt (twistRadicand k c) (twistRadicandSlope k c b) b := by
  have hx := hasDerivAt_id' b
  have h := ((hx.const_mul (2 * c)).const_add 1).add ((hx.pow 2).const_mul (c ^ 2 + k ^ 2))
  change HasDerivAt (twistRadicand k c) _ b at h
  convert h using 1
  unfold twistRadicandSlope
  ring

private theorem hasDerivAt_twistRadicandSlope (k c b : ℝ) :
    HasDerivAt (twistRadicandSlope k c) (2 * (c ^ 2 + k ^ 2)) b := by
  have h := (((hasDerivAt_id' b).const_mul (c ^ 2 + k ^ 2)).const_add c).const_mul 2
  change HasDerivAt (twistRadicandSlope k c) _ b at h
  simpa only [mul_one] using h

private theorem hasDerivAt_torusTwistIntegrand {k c b : ℝ} (h : 0 < twistRadicand k c b) :
    HasDerivAt (torusTwistIntegrand k c)
      (-twistRadicandSlope k c b * torusTwistIntegrand k c b ^ 3 / 2) b := by
  have hs := (Real.sqrt_pos.2 h).ne'
  have hd := ((hasDerivAt_twistRadicand k c b).sqrt h.ne').inv hs
  change HasDerivAt (torusTwistIntegrand k c) _ b at hd
  convert hd using 1
  unfold torusTwistIntegrand
  field_simp [hs]

/-- Derivatives divided by their factorial, expressed in the slope, quadratic
coefficient, and reciprocal square root. Only degrees zero through six are used. -/
private noncomputable def twistJet : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, r => r
  | 1, u, _, r => -(1 / 2 : ℝ) * u * r ^ 3
  | 2, u, d, r => (3 / 8 : ℝ) * u ^ 2 * r ^ 5 - (1 / 2 : ℝ) * d * r ^ 3
  | 3, u, d, r => -(5 / 16 : ℝ) * u ^ 3 * r ^ 7 + (3 / 4 : ℝ) * u * d * r ^ 5
  | 4, u, d, r =>
      (35 / 128 : ℝ) * u ^ 4 * r ^ 9 - (15 / 16 : ℝ) * u ^ 2 * d * r ^ 7 +
        (3 / 8 : ℝ) * d ^ 2 * r ^ 5
  | 5, u, d, r =>
      -(63 / 256 : ℝ) * u ^ 5 * r ^ 11 + (35 / 32 : ℝ) * u ^ 3 * d * r ^ 9 -
        (15 / 16 : ℝ) * u * d ^ 2 * r ^ 7
  | 6, u, d, r =>
      (231 / 1024 : ℝ) * u ^ 6 * r ^ 13 - (315 / 256 : ℝ) * u ^ 4 * d * r ^ 11 +
        (105 / 64 : ℝ) * u ^ 2 * d ^ 2 * r ^ 9 - (5 / 16 : ℝ) * d ^ 3 * r ^ 7
  | _ + 7, _, _, _ => 0

private theorem hasDerivAt_twistJet {k c b : ℝ} (h : 0 < twistRadicand k c b)
    {n : ℕ} (hn : n < 6) :
    HasDerivAt
      (fun x => twistJet n (twistRadicandSlope k c x) (c ^ 2 + k ^ 2) (torusTwistIntegrand k c x))
      ((n + 1 : ℝ) * twistJet (n + 1) (twistRadicandSlope k c b) (c ^ 2 + k ^ 2)
        (torusTwistIntegrand k c b)) b := by
  have hu := hasDerivAt_twistRadicandSlope k c b
  have hr := hasDerivAt_torusTwistIntegrand h
  let term (a : ℝ) (i j l : ℕ) :=
    ((((hu.pow i).mul_const ((c ^ 2 + k ^ 2) ^ j)).mul (hr.pow l)).const_mul a)
  interval_cases n
  · convert! hr using 1
    norm_num [twistJet]
    ring
  · convert! term (-(1 / 2)) 1 0 3 using 1 <;> norm_num [twistJet] <;> ring
  · convert! (term (3 / 8) 2 0 5).sub (term (1 / 2) 0 1 3) using 1 <;>
      (try funext x) <;> norm_num [twistJet, Pi.sub_apply] <;> ring
  · convert! (term (-(5 / 16)) 3 0 7).add (term (3 / 4) 1 1 5) using 1 <;>
      (try funext x) <;> norm_num [twistJet, Pi.add_apply] <;> ring
  · convert! ((term (35 / 128) 4 0 9).sub (term (15 / 16) 2 1 7)).add
      (term (3 / 8) 0 2 5) using 1 <;> (try funext x) <;>
      norm_num [twistJet, Pi.add_apply, Pi.sub_apply] <;> ring
  · convert! ((term (-(63 / 256)) 5 0 11).add (term (35 / 32) 3 1 9)).sub
      (term (15 / 16) 1 2 7) using 1 <;> (try funext x) <;>
      norm_num [twistJet, Pi.add_apply, Pi.sub_apply] <;> ring

private theorem iteratedDeriv_twistJet {k c : ℝ} {n : ℕ} (hn : n ≤ 6)
    {b : ℝ} (h : 0 < twistRadicand k c b) :
    iteratedDeriv n (torusTwistIntegrand k c) b =
      (n ! : ℝ) * twistJet n (twistRadicandSlope k c b) (c ^ 2 + k ^ 2)
        (torusTwistIntegrand k c b) := by
  induction n generalizing b with
  | zero => simp [twistJet]
  | succ n ih =>
    have hn' : n < 6 := by omega
    have hOpen : IsOpen {x | 0 < twistRadicand k c x} :=
      isOpen_lt continuous_const (twistRadicand_contDiff k c).continuous
    have heq : iteratedDeriv n (torusTwistIntegrand k c) =ᶠ[𝓝 b]
        fun x => (n ! : ℝ) * twistJet n (twistRadicandSlope k c x) (c ^ 2 + k ^ 2)
          (torusTwistIntegrand k c x) :=
      Filter.eventually_of_mem (hOpen.mem_nhds h) (fun _ hx => ih hn'.le hx)
    rw [iteratedDeriv_succ, heq.deriv_eq, ((hasDerivAt_twistJet h hn').const_mul (n ! : ℝ)).deriv,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

/-- The sixth derivative divided by `6!`, on the positive-radicand domain. -/
theorem torusTwistIntegrand_sixthDerivative {k c b : ℝ} (hb : |b| < 1) (hc : |c| ≤ 1) :
    let d := c ^ 2 + k ^ 2
    let u := 2 * (c + d * b)
    let r := torusTwistIntegrand k c b
    iteratedDeriv 6 (torusTwistIntegrand k c) b / (6 ! : ℝ) =
      (231 / 1024 : ℝ) * u ^ 6 * r ^ 13 - (315 / 256 : ℝ) * u ^ 4 * d * r ^ 11 +
        (105 / 64 : ℝ) * u ^ 2 * d ^ 2 * r ^ 9 - (5 / 16 : ℝ) * d ^ 3 * r ^ 7 := by
  rw [iteratedDeriv_twistJet (by decide : 6 ≤ 6) (twistRadicand_pos hb hc)]
  norm_num [twistJet, twistRadicandSlope, Nat.factorial]

/-- The uniform sixth-order remainder constant, with the half-Pochhammer
coefficients evaluated. -/
noncomputable def torusTwistRemainderConstant (k β : ℝ) : ℝ :=
  let D := 1 + k ^ 2
  let H := 2 * (1 + D * β)
  let r := (1 - β)⁻¹
  (231 / 1024 : ℝ) * H ^ 6 * r ^ 13 + (315 / 256 : ℝ) * H ^ 4 * D * r ^ 11 +
    (105 / 64 : ℝ) * H ^ 2 * D ^ 2 * r ^ 9 + (5 / 16 : ℝ) * D ^ 3 * r ^ 7

/-- The evaluated constant agrees with the four-term Pochhammer formula in the proof spec. -/
theorem torusTwistRemainderConstant_eq_sum (k β : ℝ) :
    let D := 1 + k ^ 2
    let H := 2 * (1 + D * β)
    torusTwistRemainderConstant k β =
      ∑ j ∈ Finset.range 4,
        (∏ i ∈ Finset.range (6 - j), ((i : ℝ) + 1 / 2)) * H ^ (6 - 2 * j) * D ^ j /
          (((6 - 2 * j)! : ℝ) * (j ! : ℝ) * (1 - β) ^ (13 - 2 * j)) := by
  norm_num [torusTwistRemainderConstant, Finset.sum_range_succ, Finset.prod_range_succ,
    Nat.factorial, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

theorem torusTwistRemainderConstant_nonneg {k β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β < 1) :
    0 ≤ torusTwistRemainderConstant k β := by
  have hL : 0 < 1 - β := sub_pos.mpr hβ
  unfold torusTwistRemainderConstant
  positivity

private theorem abs_four_alternating_le (a b c d : ℝ) :
    |a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]

/-- The explicit constant bounds the normalized sixth derivative uniformly. -/
theorem torusTwistIntegrand_sixthDerivative_bound {k c b β : ℝ} (hβ : β < 1)
    (hb : |b| ≤ β) (hc : |c| ≤ 1) :
    |iteratedDeriv 6 (torusTwistIntegrand k c) b / (6 ! : ℝ)| ≤
      torusTwistRemainderConstant k β := by
  have hL : 0 < 1 - β := sub_pos.mpr hβ
  have hd : 0 ≤ c ^ 2 + k ^ 2 := by positivity
  have hcSq : c ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hc)
  have hdD : c ^ 2 + k ^ 2 ≤ 1 + k ^ 2 := by linarith
  have hr : 0 ≤ torusTwistIntegrand k c b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrr : torusTwistIntegrand k c b ≤ (1 - β)⁻¹ :=
    inv_anti₀ hL (lower_sqrt_twistRadicand hβ hb hc)
  have hu : |c + (c ^ 2 + k ^ 2) * b| ≤ 1 + (1 + k ^ 2) * β := by
    calc
      |c + (c ^ 2 + k ^ 2) * b| ≤ |c| + |(c ^ 2 + k ^ 2) * b| := abs_add_le _ _
      _ = |c| + (c ^ 2 + k ^ 2) * |b| := by rw [abs_mul, abs_of_nonneg hd]
      _ ≤ 1 + (1 + k ^ 2) * β := by gcongr
  rw [torusTwistIntegrand_sixthDerivative (hb.trans_lt hβ) hc]
  refine (abs_four_alternating_le _ _ _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_of_nonneg hd, abs_of_nonneg hr,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 231 / 1024), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 315 / 256),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 105 / 64), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 16)]
  unfold torusTwistRemainderConstant
  dsimp only
  gcongr

/-- The degree-five Taylor polynomial about zero for the scale-free integrand. -/
noncomputable def torusTwistTaylorFive (k c b : ℝ) : ℝ :=
  1 - c * b + (c ^ 2 - k ^ 2 / 2) * b ^ 2 +
    (-c ^ 3 + 3 / 2 * k ^ 2 * c) * b ^ 3 +
    (c ^ 4 - 3 * k ^ 2 * c ^ 2 + 3 / 8 * k ^ 4) * b ^ 4 +
    (-c ^ 5 + 5 * k ^ 2 * c ^ 3 - 15 / 8 * k ^ 4 * c) * b ^ 5

/-- Identification of the explicit coefficients with Mathlib's Taylor polynomial. -/
theorem torusTwistTaylorFive_eq_taylorWithinEval (k c b : ℝ) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s) :
    taylorWithinEval (torusTwistIntegrand k c) 5 s 0 b = torusTwistTaylorFive k c b := by
  have hP : 0 < twistRadicand k c 0 := by norm_num [twistRadicand]
  have hDiff := torusTwistIntegrand_contDiffAt_of_pos hP
  have hWithin (n : ℕ) (hn : n ≤ 5) :
      iteratedDerivWithin n (torusTwistIntegrand k c) s 0 =
        (n ! : ℝ) * twistJet n (2 * c) (c ^ 2 + k ^ 2) 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs (hDiff.of_le (by simp)) h0,
      iteratedDeriv_twistJet (hn.trans (by decide : 5 ≤ 6)) hP]
    simp [twistRadicandSlope, torusTwistIntegrand, twistRadicand]
  norm_num [taylorWithinEval_succ, taylor_within_zero_eval, hWithin, twistJet, Nat.factorial,
    torusTwistIntegrand, twistRadicand, torusTwistTaylorFive, smul_eq_mul]
  ring

/-- The Lagrange remainder is uniformly sixth order on the compact window. -/
theorem torusTwistIntegrand_taylor_bound {k c b β : ℝ} (hβ : β < 1)
    (hb : |b| ≤ β) (hc : |c| ≤ 1) :
    |torusTwistIntegrand k c b - torusTwistTaylorFive k c b| ≤
      torusTwistRemainderConstant k β * |b| ^ 6 := by
  by_cases hb0 : b = 0
  · simp [hb0, torusTwistIntegrand, twistRadicand, torusTwistTaylorFive]
  have h0b : (0 : ℝ) ≠ b := Ne.symm hb0
  have hβ₀ := (abs_nonneg b).trans hb
  have hSeg : uIcc 0 b ⊆ Icc (-β) β :=
    uIcc_subset_Icc ⟨neg_nonpos.mpr hβ₀, hβ₀⟩ (abs_le.mp hb)
  have hDiff : ContDiffOn ℝ (5 + 1) (torusTwistIntegrand k c) (uIcc 0 b) := by
    intro x hx
    have hxβ := abs_le.mpr (hSeg hx)
    exact ((torusTwistIntegrand_contDiffAt hβ hxβ hc).of_le (by simp)).contDiffWithinAt
  obtain ⟨x, hx, hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h0b hDiff
  have hxβ := abs_le.mpr (hSeg (uIoo_subset_uIcc_self hx))
  rw [torusTwistTaylorFive_eq_taylorWithinEval k c b (uniqueDiffOn_uIcc h0b) left_mem_uIcc,
    sub_zero, mul_div_right_comm] at hr
  rw [hr, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (torusTwistIntegrand_sixthDerivative_bound hβ hxβ hc) (by positivity)

private theorem fullTurn_pos : 0 < 2 * Real.pi := by positivity

private theorem continuous_twistIntegrand_cos {k b : ℝ} (hb : |b| < 1) :
    Continuous (fun t => torusTwistIntegrand k (Real.cos t) b) := by
  have hP : Continuous (fun t => twistRadicand k (Real.cos t) b) := by
    unfold twistRadicand
    fun_prop
  exact (Real.continuous_sqrt.comp hP).inv₀ (fun t =>
    (Real.sqrt_pos.2 (twistRadicand_pos hb (Real.abs_cos_le_one t))).ne')

/-- Rescale the angular variable by the positive integer frequency and reduce
its integral over that many complete turns to the one-turn mean. -/
theorem torusNativeTwistIntegral_eq_angularMean {p b : ℝ} (hp : 0 < p) (hb : |b| < 1)
    {q : ℕ} (hq : q ≠ 0) :
    torusNativeTwistIntegral p q b = -(q : ℝ) / (2 * Real.pi) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), torusTwistIntegrand ((q : ℝ) / p) (Real.cos t) b := by
  let f := fun t : ℝ => torusTwistIntegrand ((q : ℝ) / p) (Real.cos t) b
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro t
    simp only [f, Real.cos_periodic t]
  have hc : Continuous f := continuous_twistIntegrand_cos hb
  have hRepeat : (∫ t in (0 : ℝ)..((q : ℝ) * (2 * Real.pi)), f t) =
      (q : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    simpa [zsmul_eq_mul, smul_eq_mul] using
      hf.intervalIntegral_add_zsmul_eq (q : ℤ) 0 (fun a z => hc.intervalIntegrable a z)
  have hChange : (∫ t in (0 : ℝ)..(2 * Real.pi), f ((q : ℝ) * t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    rw [intervalIntegral.integral_comp_mul_left f hq', mul_zero, hRepeat, smul_eq_mul]
    field_simp [hq']
  have hFactor (t : ℝ) :
      (Real.sqrt (p ^ 2 * (1 + b * Real.cos (q * t)) ^ 2 + (q : ℝ) ^ 2 * b ^ 2))⁻¹ =
        p⁻¹ * f ((q : ℝ) * t) := by
    have hSq : p ^ 2 * (1 + b * Real.cos (q * t)) ^ 2 + (q : ℝ) ^ 2 * b ^ 2 =
        p ^ 2 * twistRadicand ((q : ℝ) / p) (Real.cos (q * t)) b := by
      rw [twistRadicand_sq]
      field_simp [hp.ne']
    rw [hSq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
    simp [f, torusTwistIntegrand, mul_comm]
  unfold torusNativeTwistIntegral
  simp_rw [hFactor]
  rw [intervalIntegral.integral_const_mul, hChange]
  field_simp [hp.ne', Real.pi_ne_zero]
  rfl

private theorem integral_cos_neg_eq (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), g (-Real.cos t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), g (Real.cos t) := by
  let f := fun t : ℝ => g (Real.cos t)
  have hf : Function.Periodic f (2 * Real.pi) := fun t => congrArg g (Real.cos_periodic t)
  calc
    (∫ t in (0 : ℝ)..(2 * Real.pi), g (-Real.cos t)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (t + Real.pi) := by simp [f, Real.cos_add_pi]
    _ = ∫ t in (0 + Real.pi)..(2 * Real.pi + Real.pi), f t :=
      intervalIntegral.integral_comp_add_right f Real.pi
    _ = ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
      simpa [add_comm] using hf.intervalIntegral_add_eq Real.pi 0

/-- A half-turn changes the sign of the cosine, so every odd cosine
coefficient has zero angular mean. In the original parameter this is the shift
`t ↦ t + π/q`. -/
theorem torusTwist_integral_odd_cos {g : ℝ → ℝ} (hg : Function.Odd g) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), g (Real.cos t) = 0 := by
  have h := integral_cos_neg_eq g
  change ∀ x : ℝ, g (-x) = -g x at hg
  simp_rw [hg, intervalIntegral.integral_neg] at h
  linarith

/-- The scalar native twist is even in the amplitude on `|b| < 1`. -/
theorem torusNativeTwistIntegral_even {p b : ℝ} (hp : 0 < p) (hb : |b| < 1)
    {q : ℕ} (hq : q ≠ 0) :
    torusNativeTwistIntegral p q (-b) = torusNativeTwistIntegral p q b := by
  rw [torusNativeTwistIntegral_eq_angularMean hp (by simpa only [abs_neg] using hb) hq,
    torusNativeTwistIntegral_eq_angularMean hp hb hq]
  have hSign (c : ℝ) : torusTwistIntegrand ((q : ℝ) / p) c (-b) =
      torusTwistIntegrand ((q : ℝ) / p) (-c) b := by
    unfold torusTwistIntegrand
    have hP : twistRadicand ((q : ℝ) / p) c (-b) = twistRadicand ((q : ℝ) / p) (-c) b := by
      unfold twistRadicand
      ring
    rw [hP]
  simp_rw [hSign]
  rw [integral_cos_neg_eq (fun c => torusTwistIntegrand ((q : ℝ) / p) c b)]

/-- The cosine-square moment before division by the full-turn length. -/
theorem torusTwist_integral_cos_sq :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2 = Real.pi := by
  rw [integral_cos_sq]
  simp [Real.sin_two_pi]

/-- The cosine-fourth moment before division by the full-turn length. -/
theorem torusTwist_integral_cos_four :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 4 = 3 * Real.pi / 4 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, integral_cos_pow, torusTwist_integral_cos_sq]
  simp [Real.sin_two_pi]
  ring

/-- The averaged fourth-degree polynomial with its exact second and fourth coefficients. -/
noncomputable def torusTwistAverageFour (k b : ℝ) : ℝ :=
  1 + (1 - k ^ 2) / 2 * b ^ 2 + 3 * (1 - 4 * k ^ 2 + k ^ 4) / 8 * b ^ 4

/-- The averaged Taylor polynomial retains only the even terms. -/
theorem torusTwistTaylorFive_integral (k b : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), torusTwistTaylorFive k (Real.cos t) b) =
      (2 * Real.pi) * torusTwistAverageFour k b := by
  let f := fun t : ℝ => torusTwistTaylorFive k (Real.cos t) b
  let g := fun t : ℝ => torusTwistTaylorFive k (-Real.cos t) b
  have hf : Continuous f := by unfold f torusTwistTaylorFive; fun_prop
  have hg : Continuous g := by unfold g torusTwistTaylorFive; fun_prop
  have hMean : (∫ t in (0 : ℝ)..(2 * Real.pi), (f t + g t) / 2) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    rw [show (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = ∫ t in (0 : ℝ)..(2 * Real.pi), f t from
      integral_cos_neg_eq (fun c => torusTwistTaylorFive k c b)]
    ring
  have hEven (t : ℝ) : (f t + g t) / 2 =
      (1 - k ^ 2 / 2 * b ^ 2 + 3 / 8 * k ^ 4 * b ^ 4) +
        (b ^ 2 - 3 * k ^ 2 * b ^ 4) * Real.cos t ^ 2 + b ^ 4 * Real.cos t ^ 4 := by
    unfold f g torusTwistTaylorFive
    ring
  change (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = _
  rw [← hMean]
  simp_rw [hEven]
  have h₂ : Continuous (fun t : ℝ => (b ^ 2 - 3 * k ^ 2 * b ^ 4) * Real.cos t ^ 2) := by fun_prop
  have h₄ : Continuous (fun t : ℝ => b ^ 4 * Real.cos t ^ 4) := by fun_prop
  have hLeft : Continuous (fun t : ℝ => 1 - k ^ 2 / 2 * b ^ 2 + 3 / 8 * k ^ 4 * b ^ 4 +
      (b ^ 2 - 3 * k ^ 2 * b ^ 4) * Real.cos t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_add
    (hLeft.intervalIntegrable _ _) (h₄.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, torusTwist_integral_cos_sq, torusTwist_integral_cos_four]
  simp only [sub_zero, smul_eq_mul, torusTwistAverageFour]
  ring

/-- The actual scalar twist integral has the fourth-degree expansion with
uniform remainder bounded by `q C(q/p, β) |b|⁶`. -/
theorem torusNativeTwistIntegral_fourthOrder_remainder {p β b : ℝ} (hp : 0 < p)
    (hβ : β < 1) (hb : |b| ≤ β) {q : ℕ} (hq : q ≠ 0) :
    |torusNativeTwistIntegral p q b + (q : ℝ) * torusTwistAverageFour ((q : ℝ) / p) b| ≤
      (q : ℝ) * torusTwistRemainderConstant ((q : ℝ) / p) β * |b| ^ 6 := by
  let k := (q : ℝ) / p
  let f := fun t => torusTwistIntegrand k (Real.cos t) b
  let g := fun t => torusTwistTaylorFive k (Real.cos t) b
  let T := 2 * Real.pi
  have hT : 0 < T := fullTurn_pos
  have hf : Continuous f := continuous_twistIntegrand_cos (hb.trans_lt hβ)
  have hg : Continuous g := by unfold g torusTwistTaylorFive; fun_prop
  have hError : |∫ t in (0 : ℝ)..T, f t - g t| ≤ torusTwistRemainderConstant k β * |b| ^ 6 * T := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ torusTwistRemainderConstant k β * |b| ^ 6 * |T - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => by
          simpa only [Real.norm_eq_abs] using
            torusTwistIntegrand_taylor_bound (k := k) hβ hb (Real.abs_cos_le_one t))
      _ = _ := by rw [sub_zero, abs_of_pos hT]
  have hActual : torusNativeTwistIntegral p q b =
      -(q : ℝ) / T * ∫ t in (0 : ℝ)..T, f t :=
    torusNativeTwistIntegral_eq_angularMean hp (hb.trans_lt hβ) hq
  have hApprox : (∫ t in (0 : ℝ)..T, g t) = T * torusTwistAverageFour k b :=
    torusTwistTaylorFive_integral k b
  have hSigned : torusNativeTwistIntegral p q b + (q : ℝ) * torusTwistAverageFour k b =
      -((q : ℝ) / T * ((∫ t in (0 : ℝ)..T, f t) - ∫ t in (0 : ℝ)..T, g t)) := by
    rw [hActual, hApprox]
    field_simp [hT.ne']
    ring
  change |torusNativeTwistIntegral p q b + (q : ℝ) * torusTwistAverageFour k b| ≤ _
  calc
    _ = (q : ℝ) / T * |∫ t in (0 : ℝ)..T, f t - g t| := by
      rw [hSigned, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg q) hT.le),
        intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    _ ≤ (q : ℝ) / T * (torusTwistRemainderConstant k β * |b| ^ 6 * T) :=
      mul_le_mul_of_nonneg_left hError (div_nonneg (Nat.cast_nonneg q) hT.le)
    _ = _ := by
      field_simp [hT.ne']
      ring

end SST.FiniteCore
