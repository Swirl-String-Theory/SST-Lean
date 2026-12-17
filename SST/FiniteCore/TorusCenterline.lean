import Mathlib.Data.Int.GCD
import SST.FiniteCore.RubanTwistedRibbon

/-! The angular torus centerline for general winding frequencies. -/

namespace SST.FiniteCore

open Real ThinTube Matrix
open scoped ContDiff InnerProductSpace

private noncomputable def e0 : EulerSpace3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private noncomputable def e1 : EulerSpace3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private noncomputable def e2 : EulerSpace3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Angular torus centerline at amplitude `b` and torus scale `R0`. -/
noncomputable def torusCenterline (p q R0 b t : ℝ) : EulerSpace3 :=
  let ρ := 1 + b * Real.cos (q * t)
  (R0 * ρ * Real.cos (p * t)) • e0 +
    (R0 * ρ * Real.sin (p * t)) • e1 +
    (R0 * b * Real.sin (q * t)) • e2

theorem torusCenterline_apply_zero (p q R0 b t : ℝ) :
    torusCenterline p q R0 b t 0 =
      R0 * ((1 + b * Real.cos (q * t)) * Real.cos (p * t)) := by
  simp [torusCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem torusCenterline_apply_one (p q R0 b t : ℝ) :
    torusCenterline p q R0 b t 1 =
      R0 * ((1 + b * Real.cos (q * t)) * Real.sin (p * t)) := by
  simp [torusCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem torusCenterline_apply_two (p q R0 b t : ℝ) :
    torusCenterline p q R0 b t 2 = R0 * (b * Real.sin (q * t)) := by
  simp [torusCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

-- Legacy private aliases for in-module proofs that used the old names.
private theorem torusCenterline_x (p q R0 b t : ℝ) :
    torusCenterline p q R0 b t 0 =
      R0 * ((1 + b * Real.cos (q * t)) * Real.cos (p * t)) :=
  torusCenterline_apply_zero p q R0 b t

private theorem torusCenterline_y (p q R0 b t : ℝ) :
    torusCenterline p q R0 b t 1 =
      R0 * ((1 + b * Real.cos (q * t)) * Real.sin (p * t)) :=
  torusCenterline_apply_one p q R0 b t

private theorem torusCenterline_z (p q R0 b t : ℝ) :
    torusCenterline p q R0 b t 2 = R0 * (b * Real.sin (q * t)) :=
  torusCenterline_apply_two p q R0 b t

/-- At windings two and three the general formula is the A008 Ruban centerline. -/
theorem torusCenterline_two_three (R0 b : ℝ) :
    torusCenterline 2 3 R0 b = rubanCenterline R0 b := rfl

/-- Integer frequencies make the angular curve periodic. -/
theorem torusCenterline_periodic (p q : ℕ) (R0 b : ℝ) :
    Function.Periodic (torusCenterline p q R0 b) (2 * Real.pi) := by
  intro t
  have shift (k : ℕ) : (k : ℝ) * (t + 2 * Real.pi) =
      (k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  simp only [torusCenterline, shift, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- Speed squared of the analytic curve with the scale factored out. -/
noncomputable def torusCenterlineSpeedSq (p q b t : ℝ) : ℝ :=
  p ^ 2 * (1 + b * Real.cos (q * t)) ^ 2 + q ^ 2 * b ^ 2

/-- Velocity in the angular parametrization, before arclength reparametrization. -/
noncomputable def torusCenterlineVelocity (p q R0 b t : ℝ) : EulerSpace3 :=
  let r := 1 + b * Real.cos (q * t)
  let dr := b * (-Real.sin (q * t) * q)
  (R0 * (dr * Real.cos (p * t) + r * (-Real.sin (p * t) * p))) • e0 +
    (R0 * (dr * Real.sin (p * t) + r * (Real.cos (p * t) * p))) • e1 +
    (R0 * (b * (Real.cos (q * t) * q))) • e2

theorem hasDerivAt_torusCenterline (p q R0 b t : ℝ) :
    HasDerivAt (torusCenterline p q R0 b) (torusCenterlineVelocity p q R0 b t) t := by
  have hArg (k : ℝ) : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have hCos (k : ℝ) :
      HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * t)).comp t (hArg k)
  have hSin (k : ℝ) :
      HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * t)).comp t (hArg k)
  have hr := ((hCos q).const_mul b).const_add 1
  have hx := ((hr.mul (hCos p)).const_mul R0).smul_const e0
  have hy := ((hr.mul (hSin p)).const_mul R0).smul_const e1
  have hz := (((hSin q).const_mul b).const_mul R0).smul_const e2
  have h := (hx.add hy).add hz
  have hf : torusCenterline p q R0 b =
      (fun x => (R0 * ((1 + b * Real.cos (q * x)) * Real.cos (p * x))) • e0) +
      (fun x => (R0 * ((1 + b * Real.cos (q * x)) * Real.sin (p * x))) • e1) +
      (fun x => (R0 * (b * Real.sin (q * x))) • e2) := by
    funext x
    simp only [torusCenterline, Pi.add_apply]
    simp only [mul_assoc]
  rw [hf]
  exact h

theorem torusCenterline_deriv_norm_sq (p q R0 b t : ℝ) :
    ‖deriv (torusCenterline p q R0 b) t‖ ^ 2 = R0 ^ 2 * torusCenterlineSpeedSq p q b t := by
  rw [(hasDerivAt_torusCenterline p q R0 b t).deriv, EuclideanSpace.norm_sq_eq]
  simp [torusCenterlineVelocity, torusCenterlineSpeedSq, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
  linear_combination
    (R0 ^ 2 * ((-q * b * Real.sin (q * t)) ^ 2 + p ^ 2 * (1 + b * Real.cos (q * t)) ^ 2)) *
      (Real.sin_sq_add_cos_sq (p * t)) +
    (R0 ^ 2 * q ^ 2 * b ^ 2) * (Real.sin_sq_add_cos_sq (q * t))

/-- The angular parametrization is smooth. -/
theorem torusCenterline_smooth (p q R0 b : ℝ) :
    ContDiff ℝ ∞ (torusCenterline p q R0 b) := by
  unfold torusCenterline
  fun_prop

/-- The meridional contribution gives positive speed squared. -/
theorem torusCenterlineSpeedSq_pos {q b : ℝ} (hq : q ≠ 0) (hb : b ≠ 0) (p t : ℝ) :
    0 < torusCenterlineSpeedSq p q b t := by
  unfold torusCenterlineSpeedSq
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (sq_pos_of_ne_zero hq) (sq_pos_of_ne_zero hb))

/-- The curve is regular when its scale, amplitude and meridional frequency are nonzero. -/
theorem torusCenterline_deriv_ne_zero {q R0 b : ℝ}
    (hq : q ≠ 0) (hR0 : R0 ≠ 0) (hb : b ≠ 0) (p t : ℝ) :
    deriv (torusCenterline p q R0 b) t ≠ 0 := by
  intro h
  have hnorm := torusCenterline_deriv_norm_sq p q R0 b t
  rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hnorm
  exact (mul_pos (sq_pos_of_ne_zero hR0) (torusCenterlineSpeedSq_pos hq hb p t)).ne' hnorm.symm

/-- Coincident points have angular parameters that differ by a whole turn. -/
theorem torusCenterline_period_multiple {p q : ℕ} (hpq : p.Coprime q)
    {R0 b s t : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    (heq : torusCenterline p q R0 b s = torusCenterline p q R0 b t) :
    ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = s - t := by
  let radius (u : ℝ) := R0 * (1 + b * Real.cos (q * u))
  have hr (u : ℝ) : 0 < radius u := mul_pos hR0 (by
    have hc := abs_cos_le_one ((q : ℝ) * u)
    have hmul : |b * Real.cos (q * u)| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) hc
    linarith [(abs_lt.mp (hmul.trans_lt hb)).1])
  have hx : radius s * Real.cos (p * s) = radius t * Real.cos (p * t) := by
    simpa only [radius, torusCenterline_x, mul_assoc] using
      congrArg (fun v : EulerSpace3 => v 0) heq
  have hy : radius s * Real.sin (p * s) = radius t * Real.sin (p * t) := by
    simpa only [radius, torusCenterline_y, mul_assoc] using
      congrArg (fun v : EulerSpace3 => v 1) heq
  have hsquare (u : ℝ) :
      (radius u * Real.cos (p * u)) ^ 2 + (radius u * Real.sin (p * u)) ^ 2 =
        radius u ^ 2 := by
    linear_combination radius u ^ 2 * Real.sin_sq_add_cos_sq (p * u)
  have hequalRadius : radius s = radius t :=
    (sq_eq_sq₀ (hr s).le (hr t).le).mp <| by rw [← hsquare s, hx, hy, hsquare t]
  rw [← hequalRadius] at hx hy
  have hcosP := mul_left_cancel₀ (hr s).ne' hx
  have hsinP := mul_left_cancel₀ (hr s).ne' hy
  have hcosQ : Real.cos (q * s) = Real.cos (q * t) :=
    mul_left_cancel₀ hb₀ (add_left_cancel (mul_left_cancel₀ hR0.ne' hequalRadius))
  have hz : R0 * (b * Real.sin (q * s)) = R0 * (b * Real.sin (q * t)) := by
    simpa only [torusCenterline_z] using congrArg (fun v : EulerSpace3 => v 2) heq
  have hsinQ := mul_left_cancel₀ hb₀ (mul_left_cancel₀ hR0.ne' hz)
  have angle_difference (k : ℝ) (hc : Real.cos (k * s) = Real.cos (k * t))
      (hn : Real.sin (k * s) = Real.sin (k * t)) :
      Real.cos (k * (s - t)) = 1 ∧ Real.sin (k * (s - t)) = 0 := by
    rw [mul_sub, Real.cos_sub, Real.sin_sub, hc, hn]
    constructor
    · linear_combination Real.sin_sq_add_cos_sq (k * t)
    · ring
  obtain ⟨a, ha⟩ := (Real.cos_eq_one_iff _).mp (angle_difference p hcosP hsinP).1
  obtain ⟨d, hd⟩ := (Real.cos_eq_one_iff _).mp (angle_difference q hcosQ hsinQ).1
  have hz : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    simpa [hpq.gcd_eq_one] using Nat.gcd_eq_gcd_ab (x := p) (y := q)
  have hbez : (1 : ℝ) = (p : ℝ) * (Nat.gcdA p q : ℝ) +
      (q : ℝ) * (Nat.gcdB p q : ℝ) := by exact_mod_cast hz
  refine ⟨a * Nat.gcdA p q + d * Nat.gcdB p q, ?_⟩
  push_cast
  linear_combination (Nat.gcdA p q : ℝ) * ha + (Nat.gcdB p q : ℝ) * hd -
    (s - t) * hbez

/-- Injectivity on one angular period. -/
theorem torusCenterline_injOn_period {p q : ℕ} (hpq : p.Coprime q)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    Set.InjOn (torusCenterline p q R0 b) (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht heq
  obtain ⟨k, hk⟩ := torusCenterline_period_multiple hpq hR0 hb₀ hb heq
  have hc : Real.cos (s - t) = 1 := (Real.cos_eq_one_iff _).mpr ⟨k, hk⟩
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])).mp hc)

/-- The analytic centerline with labels taken modulo one full turn. -/
noncomputable def torusCenterlineCircle (p q : ℕ) (R0 b : ℝ) :
    AddCircle (2 * Real.pi) → EulerSpace3 :=
  (torusCenterline_periodic p q R0 b).lift

/-- The periodic analytic centerline embeds the angular circle as a closed subset of space. -/
theorem torusCenterlineCircle_isClosedEmbedding {p q : ℕ} (hpq : p.Coprime q)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) : Topology.IsClosedEmbedding (torusCenterlineCircle p q R0 b) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  have hContinuous : Continuous (torusCenterlineCircle p q R0 b) := by
    apply (isQuotientMap_quotient_mk'.continuous_iff).2
    change Continuous (torusCenterline p q R0 b)
    exact continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_torusCenterline p q R0 b t).continuousAt
  apply hContinuous.isClosedEmbedding
  intro x y hxy
  obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico y
  change torusCenterline p q R0 b s = torusCenterline p q R0 b t at hxy
  exact congrArg (fun u : ℝ => (u : AddCircle (2 * Real.pi)))
    (torusCenterline_injOn_period hpq hR0 hb₀ hb hs ht hxy)

/-! ## Native frame -/

/-- The outward native normal of the torus. -/
noncomputable def torusNativeNormal (p q t : ℝ) : EulerSpace3 :=
  (Real.cos (q * t) * Real.cos (p * t)) • e0 +
    (Real.cos (q * t) * Real.sin (p * t)) • e1 + Real.sin (q * t) • e2

/-- The meridional direction of the torus. -/
noncomputable def torusMeridional (p q t : ℝ) : EulerSpace3 :=
  (-Real.sin (q * t) * Real.cos (p * t)) • e0 +
    (-Real.sin (q * t) * Real.sin (p * t)) • e1 + Real.cos (q * t) • e2

/-- The positive azimuthal direction. -/
noncomputable def torusAzimuth (p t : ℝ) : EulerSpace3 :=
  (-Real.sin (p * t)) • e0 + Real.cos (p * t) • e1

theorem torusAzimuth_apply_zero (p t : ℝ) :
    torusAzimuth p t 0 = -Real.sin (p * t) := by
  simp [torusAzimuth, e0, e1, PiLp.add_apply, PiLp.smul_apply]

theorem torusAzimuth_apply_one (p t : ℝ) :
    torusAzimuth p t 1 = Real.cos (p * t) := by
  simp [torusAzimuth, e0, e1, PiLp.add_apply, PiLp.smul_apply]

theorem torusAzimuth_apply_two (p t : ℝ) : torusAzimuth p t 2 = 0 := by
  simp [torusAzimuth, e0, e1, PiLp.add_apply, PiLp.smul_apply]

theorem torusMeridional_apply_zero (p q t : ℝ) :
    torusMeridional p q t 0 = -Real.sin (q * t) * Real.cos (p * t) := by
  simp [torusMeridional, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem torusMeridional_apply_one (p q t : ℝ) :
    torusMeridional p q t 1 = -Real.sin (q * t) * Real.sin (p * t) := by
  simp [torusMeridional, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem torusMeridional_apply_two (p q t : ℝ) :
    torusMeridional p q t 2 = Real.cos (q * t) := by
  simp [torusMeridional, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

/-- The scale-free speed in the angular parametrization. -/
noncomputable def torusCenterlineSpeed (p q b t : ℝ) : ℝ :=
  Real.sqrt (torusCenterlineSpeedSq p q b t)

theorem torusCenterlineSpeed_pos {q b : ℝ} (hq : q ≠ 0) (hb : b ≠ 0) (p t : ℝ) :
    0 < torusCenterlineSpeed p q b t :=
  Real.sqrt_pos.2 (torusCenterlineSpeedSq_pos hq hb p t)

/-- The positively oriented unit tangent on a regular positive-scale torus. -/
noncomputable def torusUnitTangent (p q R0 b t : ℝ) : EulerSpace3 :=
  (R0 * torusCenterlineSpeed p q b t)⁻¹ • torusCenterlineVelocity p q R0 b t

/-- The binormal oriented by the tangent followed by the outward normal. -/
noncomputable def torusNativeBinormal (p q R0 b t : ℝ) : EulerSpace3 :=
  euclidCross (torusUnitTangent p q R0 b t) (torusNativeNormal p q t)

theorem torusNativeNormal_periodic (p q : ℕ) :
    Function.Periodic (torusNativeNormal p q) (2 * Real.pi) := by
  intro t
  have shift (k : ℕ) : (k : ℝ) * (t + 2 * Real.pi) =
      (k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  simp only [torusNativeNormal, shift, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem torusNativeNormal_smooth (p q : ℝ) : ContDiff ℝ ∞ (torusNativeNormal p q) := by
  unfold torusNativeNormal
  fun_prop

theorem torusNativeNormal_apply_zero (p q t : ℝ) :
    torusNativeNormal p q t 0 = Real.cos (q * t) * Real.cos (p * t) := by
  simp [torusNativeNormal, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem torusNativeNormal_apply_one (p q t : ℝ) :
    torusNativeNormal p q t 1 = Real.cos (q * t) * Real.sin (p * t) := by
  simp [torusNativeNormal, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem torusNativeNormal_apply_two (p q t : ℝ) :
    torusNativeNormal p q t 2 = Real.sin (q * t) := by
  simp [torusNativeNormal, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]

theorem norm_torusNativeNormal (p q t : ℝ) : ‖torusNativeNormal p q t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  simp [torusNativeNormal, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
  linear_combination Real.cos (q * t) ^ 2 * Real.sin_sq_add_cos_sq (p * t) +
    Real.sin_sq_add_cos_sq (q * t)

private theorem torusVelocity_inner_normal (p q R0 b t : ℝ) :
    ⟪torusCenterlineVelocity p q R0 b t, torusNativeNormal p q t⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp [torusCenterlineVelocity, torusNativeNormal, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
  linear_combination (-q * R0 * b * Real.sin (q * t) * Real.cos (q * t)) *
    Real.sin_sq_add_cos_sq (p * t)

theorem hasDerivAt_torusNativeNormal (p q t : ℝ) :
    HasDerivAt (torusNativeNormal p q)
      (q • torusMeridional p q t + (p * Real.cos (q * t)) • torusAzimuth p t) t := by
  have hp := (hasDerivAt_id' t).const_mul p
  have hq := (hasDerivAt_id' t).const_mul q
  have hx := (hq.cos.mul hp.cos).smul_const e0
  have hy := (hq.cos.mul hp.sin).smul_const e1
  have hz := hq.sin.smul_const e2
  have h := (hx.add hy).add hz
  change HasDerivAt (torusNativeNormal p q) _ t at h
  convert h using 1
  ext i
  fin_cases i <;>
    simp [torusMeridional, torusAzimuth, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2] <;> ring

/-- The angular derivative of the centerline splits into azimuthal and meridional parts. -/
theorem torusCenterlineVelocity_decompose (p q R0 b t : ℝ) :
    torusCenterlineVelocity p q R0 b t =
      R0 • ((p * (1 + b * Real.cos (q * t))) • torusAzimuth p t +
        (q * b) • torusMeridional p q t) := by
  ext i
  fin_cases i <;>
    simp [torusCenterlineVelocity, torusMeridional, torusAzimuth,
      PiLp.add_apply, PiLp.smul_apply, e0, e1, e2] <;> ring_nf
  all_goals simp

theorem norm_torusUnitTangent {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0) (hb : b ≠ 0)
    (p t : ℝ) : ‖torusUnitTangent p q R0 b t‖ = 1 := by
  have hspeed := torusCenterlineSpeed_pos hq hb p t
  have hnorm : ‖torusCenterlineVelocity p q R0 b t‖ = R0 * torusCenterlineSpeed p q b t := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_pos hR0 hspeed).le).mp
    rw [← (hasDerivAt_torusCenterline p q R0 b t).deriv, torusCenterline_deriv_norm_sq,
      mul_pow, torusCenterlineSpeed, Real.sq_sqrt (torusCenterlineSpeedSq_pos hq hb p t).le]
  rw [torusUnitTangent, norm_smul, hnorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hR0 hspeed))]
  exact inv_mul_cancel₀ (mul_pos hR0 hspeed).ne'

theorem torusUnitTangent_inner_normal (p q R0 b t : ℝ) :
    ⟪torusUnitTangent p q R0 b t, torusNativeNormal p q t⟫_ℝ = 0 := by
  rw [torusUnitTangent, real_inner_smul_left, torusVelocity_inner_normal, mul_zero]

theorem norm_torusNativeBinormal {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0) (hb : b ≠ 0)
    (p t : ℝ) : ‖torusNativeBinormal p q R0 b t‖ = 1 := by
  exact norm_euclidCross_of_orthogonal (norm_torusUnitTangent hR0 hq hb p t)
    (norm_torusNativeNormal p q t) (torusUnitTangent_inner_normal p q R0 b t)

/-- The oriented binormal in the meridional and azimuthal basis. -/
theorem torusNativeBinormal_decompose {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0) (hb : b ≠ 0)
    (p t : ℝ) :
    torusNativeBinormal p q R0 b t =
      (torusCenterlineSpeed p q b t)⁻¹ •
        ((q * b) • torusAzimuth p t -
          (p * (1 + b * Real.cos (q * t))) • torusMeridional p q t) := by
  let W := (q * b) • torusAzimuth p t -
    (p * (1 + b * Real.cos (q * t))) • torusMeridional p q t
  have hc : euclidCross (torusCenterlineVelocity p q R0 b t) (torusNativeNormal p q t) =
      R0 • W := by
    ext i
    change (euclidCross _ _).ofLp i = (R0 • W).ofLp i
    rw [euclidCross_ofLp]
    fin_cases i <;> simp [cross_apply, W, torusCenterlineVelocity, torusNativeNormal,
      torusAzimuth, torusMeridional, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, e0, e1, e2]
    · linear_combination (-R0 * b * q * Real.sin (p * t)) * Real.sin_sq_add_cos_sq (q * t)
    · linear_combination (R0 * b * q * Real.cos (p * t)) * Real.sin_sq_add_cos_sq (q * t)
    · linear_combination (-R0 * Real.cos (q * t) * p * (1 + b * Real.cos (q * t))) *
        Real.sin_sq_add_cos_sq (p * t)
  have hc' := congrArg (fun v : EulerSpace3 => v.ofLp) hc
  rw [euclidCross_ofLp] at hc'
  have hs := torusCenterlineSpeed_pos hq hb p t
  ext i
  change (euclidCross (torusUnitTangent p q R0 b t) (torusNativeNormal p q t)).ofLp i =
    ((torusCenterlineSpeed p q b t)⁻¹ • W).ofLp i
  rw [euclidCross_ofLp]
  change (((R0 * torusCenterlineSpeed p q b t)⁻¹ •
      (torusCenterlineVelocity p q R0 b t).ofLp) ⨯₃ (torusNativeNormal p q t).ofLp) i = _
  rw [map_smul, LinearMap.smul_apply, hc']
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hR0.ne', hs.ne']

private theorem torusVelocity_native_triple (p q R0 b t : ℝ) :
    ribbonTriple (torusCenterlineVelocity p q R0 b t) (torusNativeNormal p q t)
      (deriv (torusNativeNormal p q) t) = -p * q * R0 := by
  rw [(hasDerivAt_torusNativeNormal p q t).deriv]
  unfold ribbonTriple torusCenterlineVelocity torusNativeNormal torusMeridional torusAzimuth
  simp [cross_apply, e0, e1, e2]
  linear_combination
    (-p * q * R0 * (Real.sin (q * t) ^ 2 + Real.cos (q * t) ^ 2)) *
      Real.sin_sq_add_cos_sq (p * t) - p * q * R0 * Real.sin_sq_add_cos_sq (q * t)

/-- The native angular connection density of the oriented frame. -/
theorem torusNativeBinormal_inner_deriv_normal {q R0 b : ℝ}
    (hR0 : 0 < R0) (hq : q ≠ 0) (hb : b ≠ 0) (p t : ℝ) :
    ⟪torusNativeBinormal p q R0 b t, deriv (torusNativeNormal p q) t⟫_ℝ =
      -p * q / torusCenterlineSpeed p q b t := by
  rw [torusNativeBinormal, ← ribbonTriple_eq_binormal_inner]
  have hv := torusVelocity_native_triple p q R0 b t
  unfold ribbonTriple at hv ⊢
  unfold torusUnitTangent
  change ((R0 * torusCenterlineSpeed p q b t)⁻¹ • (torusCenterlineVelocity p q R0 b t).ofLp)
    ⬝ᵥ ((torusNativeNormal p q t).ofLp ⨯₃ (deriv (torusNativeNormal p q) t).ofLp) = _
  rw [smul_dotProduct, hv]
  simp only [smul_eq_mul]
  field_simp [hR0.ne', (torusCenterlineSpeed_pos hq hb p t).ne']

end SST.FiniteCore
