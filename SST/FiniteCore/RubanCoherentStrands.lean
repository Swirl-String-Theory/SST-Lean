import SST.FiniteCore.BiotSavartCirculation
import SST.FiniteCore.RubanFiniteCoreLinking
import SST.Vorticity.SelfHelicity
import SST.FiniteCore.RubanStrandProfile

/-! # The Ruban coherent strand tube

The transverse coordinates are the first two Cartesian coordinates of a label.
They rotate by the active phase measured relative to its value at zero.
-/

namespace SST.FiniteCore

open ThinTube MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

namespace RubanFiniteCoreFieldCertificate

variable (c : RubanFiniteCoreFieldCertificate)

private def strandNormal (t : ℝ) : EulerSpace3 :=
  rotatedNormal (rubanTorusNormal t) (rubanBinormal c.g.R0 c.g.b t) (c.χ t - c.χ 0)

private def strandBinormal (t : ℝ) : EulerSpace3 :=
  rotatedBinormal (rubanTorusNormal t) (rubanBinormal c.g.R0 c.g.b t) (c.χ t - c.χ 0)

private theorem strandNormal_smooth : ContDiff ℝ ∞ c.strandNormal := by
  have hφ := c.hχ.sub (contDiff_const (c := c.χ 0))
  exact (hφ.cos.smul rubanTorusNormal_contDiff).add
    (hφ.sin.smul (rubanBinormal_contDiff c.g.hR0 c.g.hb0 c.g.hb1))

private theorem strandBinormal_smooth : ContDiff ℝ ∞ c.strandBinormal := by
  have hφ := c.hχ.sub (contDiff_const (c := c.χ 0))
  exact (hφ.sin.neg.smul rubanTorusNormal_contDiff).add
    (hφ.cos.smul (rubanBinormal_contDiff c.g.hR0 c.g.hb0 c.g.hb1))

private def strandOffset (q : Sample) : EulerSpace3 :=
  q.1 0 • c.strandNormal ((2 * Real.pi) * q.2) +
    q.1 1 • c.strandBinormal ((2 * Real.pi) * q.2)

private def strandOffsetTangent (q : Sample) : EulerSpace3 :=
  (2 * Real.pi) • (q.1 0 • deriv c.strandNormal ((2 * Real.pi) * q.2) +
    q.1 1 • deriv c.strandBinormal ((2 * Real.pi) * q.2))

private theorem strandOffset_norm_sq (q : Sample) :
    ‖c.strandOffset q‖ ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
  let t := (2 * Real.pi) * q.2
  have hN := rubanTorusNormal_norm t
  have hB := rubanBinormal_norm (t := t) c.g.hR0 (by
    rw [abs_of_nonneg c.g.hb0]; exact c.g.hb1)
  have hNB := rubanBinormal_orthogonal_normal (R0 := c.g.R0) (b := c.g.b) (t := t)
  have hn : ‖c.strandNormal t‖ = 1 := rotatedNormal_unit hN hB hNB
  have hb : ‖c.strandBinormal t‖ = 1 := rotatedBinormal_unit hN hB hNB
  have hnB : ⟪c.strandNormal t, c.strandBinormal t⟫_ℝ = 0 :=
    rotatedNormal_orthogonal_rotatedBinormal hN hB hNB
  have hbN : ⟪c.strandBinormal t, c.strandNormal t⟫_ℝ = 0 := by
    rwa [real_inner_comm]
  change ‖q.1 0 • c.strandNormal t + q.1 1 • c.strandBinormal t‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hnB, hbN, real_inner_self_eq_norm_sq]
  rw [norm_smul, norm_smul, hn, hb, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  simp

private theorem phase_endpoints (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) :
    c.χ (2 * Real.pi) - c.χ 0 = (m : ℝ) * (2 * Real.pi) := by
  have h := hχ 0
  rw [zero_add] at h
  linarith

/-- Ruban strands on the increasing unit parameter, with thickness supplied separately. -/
def strandTube (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) : Tube where
  core :=
    { position := fun s => rubanCenterline c.g.R0 c.g.b ((2 * Real.pi) * s)
      tangent := fun s => (2 * Real.pi) • rubanVelocity c.g.R0 c.g.b ((2 * Real.pi) * s)
      continuous_position := (rubanCenterline_contDiff _ _).continuous.comp
        (continuous_const.mul continuous_id)
      continuous_tangent := by
        have h : Continuous (rubanVelocity c.g.R0 c.g.b) := by
          unfold rubanVelocity
          fun_prop
        exact (h.comp (continuous_const.mul continuous_id)).const_smul (2 * Real.pi)
      hasDerivAt := fun s _ => (hasDerivAt_rubanCenterline _ _ ((2 * Real.pi) * s)).scomp s
        (by simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi))
      closed := by simpa using (rubanCenterline_periodic c.g.R0 c.g.b 0).symm }
  offset := c.strandOffset
  offsetTangent := c.strandOffsetTangent
  continuous_offset := by
    have hN := c.strandNormal_smooth.continuous
    have hB := c.strandBinormal_smooth.continuous
    have he (i : Fin 3) : Continuous (fun q : Sample => q.1 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_fst
    exact ((he 0).smul (hN.comp (continuous_const.mul continuous_snd))).add
      ((he 1).smul (hB.comp (continuous_const.mul continuous_snd)))
  continuous_offsetTangent := by
    have hN := (c.strandNormal_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv_one
    have hB := (c.strandBinormal_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv_one
    have he (i : Fin 3) : Continuous (fun q : Sample => q.1 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_fst
    have ht : Continuous (fun q : Sample => (2 * Real.pi) * q.2) :=
      continuous_const.mul continuous_snd
    exact (((he 0).smul (hN.comp ht)).add ((he 1).smul (hB.comp ht))).const_smul (2 * Real.pi)
  hasDerivAt_offset := by
    intro a s _
    have hs : HasDerivAt (fun x : ℝ => (2 * Real.pi) * x) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
    have hN := (c.strandNormal_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      (x := (2 * Real.pi) * s)
    have hB := (c.strandBinormal_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      (x := (2 * Real.pi) * s)
    have hh := ((hN.scomp s hs).const_smul (a 0)).add ((hB.scomp s hs).const_smul (a 1))
    convert hh using 1 <;> try rfl
    simp only [strandOffsetTangent, smul_add, smul_smul]
    rw [mul_comm (a 0), mul_comm (a 1)]
  closed_offset := by
    intro a _
    have h := c.phase_endpoints m hχ
    have hcos : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by simp
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 m
    have hN : rubanTorusNormal (2 * Real.pi) = rubanTorusNormal 0 := by
      simpa using rubanTorusNormal_periodic 0
    have hB : rubanBinormal c.g.R0 c.g.b (2 * Real.pi) = rubanBinormal c.g.R0 c.g.b 0 := by
      simpa using rubanBinormal_periodic (R0 := c.g.R0) (b := c.g.b) 0
    simp [strandOffset, strandNormal, strandBinormal, rotatedNormal, rotatedBinormal,
      h, hcos, hsin, hN, hB]
  offset_bound := by
    intro q hq
    have h : ‖q.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
    have hs : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
    rw [norm_sq_eq_coords] at hs
    have ho := c.strandOffset_norm_sq q
    nlinarith [norm_nonneg (c.strandOffset q), sq_nonneg (q.1 2)]

/-- The tube evaluated at any thickness is the tubular lift of the RC7 phase path. -/
theorem strandTube_position_eq_phasePath (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (ε : ℝ) (a : EulerSpace3) (s : ℝ) :
    let t := (2 * Real.pi) * s
    let z := rubanFiniteCorePhasePath c.χ 0 ⟨ε * a 0, ε * a 1⟩ t
    (c.strandTube m hχ).position ε (a, s) =
      rubanTubularMap c.g.R0 c.g.b t z.re z.im := by
  dsimp only [Tube.position, strandTube, strandOffset, strandNormal, strandBinormal,
    rubanTubularMap, rubanFiniteCorePhasePath, rotatedNormal, rotatedBinormal]
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  module


private def phaseMultiplier (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((c.χ t - c.χ 0 : ℝ) : ℂ))

private theorem phaseMultiplier_periodic (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) :
    Function.Periodic c.phaseMultiplier (2 * Real.pi) := by
  intro t
  have h : c.χ (t + 2 * Real.pi) - c.χ 0 =
      (c.χ t - c.χ 0) + (m : ℝ) * (2 * Real.pi) := by rw [hχ]; ring
  unfold phaseMultiplier
  rw [h]
  simp only [mul_comm Complex.I, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

private theorem label_phasePath_mem_tube (a : EulerSpace3)
    (ha : ‖a‖ ≤ 1) (t : ℝ) :
    let z := rubanFiniteCorePhasePath c.χ 0 ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩ t
    (z.re, z.im) ∈ openDisk c.g.a := by
  let z₀ : ℂ := ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩
  let z := z₀ * c.phaseMultiplier t
  have hnorm : ‖c.phaseMultiplier t‖ = 1 := by
    unfold phaseMultiplier
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hnom : Complex.normSq (c.phaseMultiplier t) = 1 := by
    rw [← Complex.sq_norm, hnorm, one_pow]
  have h : a 0 ^ 2 + a 1 ^ 2 ≤ 1 := by
    have hs : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    rw [norm_sq_eq_coords] at hs
    nlinarith [sq_nonneg (a 2)]
  have hz : Complex.normSq z ≤ c.g.aStar ^ 2 := by
    dsimp only [z]
    rw [Complex.normSq_mul, hnom, mul_one, Complex.normSq_apply]
    change (c.g.aStar * a 0) * (c.g.aStar * a 0) +
      (c.g.aStar * a 1) * (c.g.aStar * a 1) ≤ _
    calc
      _ = c.g.aStar ^ 2 * (a 0 ^ 2 + a 1 ^ 2) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h (sq_nonneg c.g.aStar)
  change z.re ^ 2 + z.im ^ 2 < c.g.a ^ 2
  rw [pow_two, pow_two, ← Complex.normSq_apply]
  exact hz.trans_lt ((sq_lt_sq₀ c.g.haStar_pos.le c.g.a_pos.le).2 c.g.haStar_lt_a)

/-- Distinct labels in the supported plane produce disjoint strands at all
longitudinal representatives of the parameter circle. -/
theorem strandTube_position_ne_of_distinct_labels (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {a b : EulerSpace3} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b) (s t : ℝ) :
    (c.strandTube m hχ).position c.g.aStar (a, s) ≠
      (c.strandTube m hχ).position c.g.aStar (b, t) := by
  intro heq
  rw [strandTube_position_eq_phasePath, strandTube_position_eq_phasePath] at heq
  let p := 2 * Real.pi * s
  let q := 2 * Real.pi * t
  let A : ℂ := ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩
  let B : ℂ := ⟨c.g.aStar * b 0, c.g.aStar * b 1⟩
  let u := A * c.phaseMultiplier p
  let v := B * c.phaseMultiplier q
  change rubanTubularMap c.g.R0 c.g.b p u.re u.im =
    rubanTubularMap c.g.R0 c.g.b q v.re v.im at heq
  let period := 2 * Real.pi
  have hcircle : rubanTubularMapCircle c.g.R0 c.g.b (p : AddCircle period) u.re u.im =
      rubanTubularMapCircle c.g.R0 c.g.b (q : AddCircle period) v.re v.im := by
    simpa [period, rubanTubularMapCircle_coe] using heq
  obtain ⟨htime, hRe, hIm⟩ := rubanTubularMapCircle_injective
    c.g.hR0 c.g.hb0_ne c.g.hb_lo c.g.hb_hi c.g.hadm _ _ _ _ _ _
    (c.label_phasePath_mem_tube a ha p) (c.label_phasePath_mem_tube b hb q) hcircle
  have h0 : ((p - q : ℝ) : AddCircle period) = 0 := by
    rw [AddCircle.coe_sub, htime, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := period)).mp h0
  have hpq : p = q + (n : ℝ) * period := by
    rw [zsmul_eq_mul] at hn
    linarith
  have hf : c.phaseMultiplier p = c.phaseMultiplier q := by
    rw [hpq]
    exact (c.phaseMultiplier_periodic m hχ).int_mul n q
  have hA : A = B := by
    have hne : c.phaseMultiplier q ≠ 0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ hne
    have huv : u = v := Complex.ext hRe hIm
    simpa only [u, v, hf] using huv
  apply hab
  have hx : a 0 = b 0 := mul_left_cancel₀ c.g.haStar_pos.ne' (congrArg Complex.re hA)
  have hy : a 1 = b 1 := mul_left_cancel₀ c.g.haStar_pos.ne' (congrArg Complex.im hA)
  exact WithLp.ofLp_injective 2 (funext fun i => by
    fin_cases i
    · exact hx
    · exact hy
    · exact ha₂.trans hb₂.symm)

private def pairBlend (τ : ℝ) : ℝ := (1 - Real.cos (Real.pi * τ)) / 2

private theorem pairBlend_mem (τ : ℝ) : pairBlend τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold pairBlend; linarith [Real.cos_le_one (Real.pi * τ)],
    by unfold pairBlend; linarith [Real.neg_one_le_cos (Real.pi * τ)]⟩

private theorem blend_mem_label_ball {a b : EulerSpace3}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (τ : ℝ) :
    (1 - pairBlend τ) • a + pairBlend τ • b ∈ Metric.closedBall 0 1 := by
  have h := pairBlend_mem τ
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.2),
    abs_of_nonneg h.1]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.2), mul_le_mul_of_nonneg_left hb h.1]

private theorem labelMotion_smooth (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (ε : ℝ) {a : ℝ → EulerSpace3}
    (h : ContDiff ℝ 2 a) (ha : ∀ τ, a τ ∈ Metric.closedBall 0 1) :
    ContDiff ℝ 2 (coreMotion (fun τ => (c.strandTube m hχ).strand ε (ha τ))) := by
  change ContDiff ℝ 2 (fun p : ℝ × ℝ =>
    rubanCenterline c.g.R0 c.g.b (2 * Real.pi * p.2) +
      ε • ((a p.1) 0 • c.strandNormal (2 * Real.pi * p.2) +
        (a p.1) 1 • c.strandBinormal (2 * Real.pi * p.2)))
  have ht : ContDiff ℝ 2 (fun p : ℝ × ℝ => 2 * Real.pi * p.2) :=
    contDiff_const.mul contDiff_snd
  have hC := (rubanCenterline_contDiff c.g.R0 c.g.b).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hN := c.strandNormal_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hB := c.strandBinormal_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have he (i : Fin 3) : ContDiff ℝ 2 (fun p : ℝ × ℝ => (a p.1) i) :=
    (EuclideanSpace.proj i).contDiff.comp (h.comp contDiff_fst)
  exact (hC.comp ht).add ((((he 0).smul (hN.comp ht)).add
    ((he 1).smul (hB.comp ht))).const_smul ε)

/-- Every fixed-label Ruban strand is a twice differentiable closed lift. -/
theorem strandTube_strand_contDiff (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (ε : ℝ) {a : EulerSpace3} (ha : a ∈ Metric.closedBall 0 1) :
    ContDiff ℝ 2 ((c.strandTube m hχ).strand ε ha).position := by
  change ContDiff ℝ 2 (fun s : ℝ =>
    rubanCenterline c.g.R0 c.g.b (2 * Real.pi * s) +
      ε • (a 0 • c.strandNormal (2 * Real.pi * s) + a 1 • c.strandBinormal (2 * Real.pi * s)))
  have ht : ContDiff ℝ 2 (fun s : ℝ => 2 * Real.pi * s) := contDiff_const.mul contDiff_id
  have hC := (rubanCenterline_contDiff c.g.R0 c.g.b).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hN := c.strandNormal_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hB := c.strandBinormal_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  exact (hC.comp ht).add ((((hN.comp ht).const_smul (a 0)).add
    ((hB.comp ht).const_smul (a 1))).const_smul ε)

private theorem thirdDifference_norm_le_one {a b : EulerSpace3}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(1 / 3 : ℝ) • (b - a)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  linarith [norm_sub_le b a]

private theorem thirdDifference_mem_label_ball {a b : EulerSpace3}
    (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1) :
    (1 / 3 : ℝ) • (b - a) ∈ Metric.closedBall 0 1 := by
  simp only [Metric.mem_closedBall, dist_zero_right] at ha hb ⊢
  exact thirdDifference_norm_le_one ha hb

/-- Shrink the first label to the axis and translate the second to one third of their
difference. This smooth motion keeps both labels in the disk and preserves
pairwise Gauss linking. -/
theorem strandTube_linking_eq_axis_and_thirdDifference (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {a b : EulerSpace3} (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b) :
    gaussLinking ((c.strandTube m hχ).strand c.g.aStar ha)
      ((c.strandTube m hχ).strand c.g.aStar hb) =
    gaussLinking ((c.strandTube m hχ).strand c.g.aStar (Metric.mem_closedBall_self zero_le_one))
      ((c.strandTube m hχ).strand c.g.aStar (thirdDifference_mem_label_ball ha hb)) := by
  let d : EulerSpace3 := (1 / 3 : ℝ) • (b - a)
  let A (τ : ℝ) : EulerSpace3 := (1 - pairBlend τ) • a + pairBlend τ • (0 : EulerSpace3)
  let B (τ : ℝ) : EulerSpace3 := (1 - pairBlend τ) • b + pairBlend τ • d
  have ha' : ‖a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
  have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hA τ : A τ ∈ Metric.closedBall 0 1 :=
    blend_mem_label_ball ha' (by simp) τ
  have hB τ : B τ ∈ Metric.closedBall 0 1 :=
    blend_mem_label_ball hb' (thirdDifference_norm_le_one ha' hb') τ
  have hAs : ContDiff ℝ 2 A := by unfold A pairBlend; fun_prop
  have hBs : ContDiff ℝ 2 B := by unfold B pairBlend; fun_prop
  let C (τ : ℝ) := (c.strandTube m hχ).strand c.g.aStar (hA τ)
  let D (τ : ℝ) := (c.strandTube m hχ).strand c.g.aStar (hB τ)
  have hDisjoint : DisjointCoreMotion C D Set.univ := by
    intro τ _
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
    have hne : A τ ≠ B τ := by
      intro he
      have hd : B τ - A τ = (1 - pairBlend τ + pairBlend τ / 3) • (b - a) := by
        dsimp only [A, B, d]
        module
      rw [he, sub_self, eq_comm, smul_eq_zero] at hd
      exact hd.elim (fun h => by linarith [(pairBlend_mem τ).2]) (sub_ne_zero.mpr hab.symm)
    have hA₂ : A τ 2 = 0 := by simp [A, ha₂]
    have hB₂ : B τ 2 = 0 := by simp [B, d, ha₂, hb₂]
    exact c.strandTube_position_ne_of_distinct_labels m hχ
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hA τ)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hB τ)
      hA₂ hB₂ hne s t heq.symm
  have hlink := gaussLinking_eq_of_smooth_deformation (C := C) (D := D) (t₀ := 0) (t₁ := 1)
    isOpen_univ isPreconnected_univ isOpen_univ isOpen_univ (Set.subset_univ _) (Set.subset_univ _)
    (c.labelMotion_smooth m hχ c.g.aStar hAs hA).contDiffOn
    (c.labelMotion_smooth m hχ c.g.aStar hBs hB).contDiffOn
    hDisjoint (Set.mem_univ _) (Set.mem_univ _)
  have hzero : pairBlend 0 = 0 := by simp [pairBlend]
  have hone : pairBlend 1 = 1 := by norm_num [pairBlend, Real.cos_pi]
  simpa only [C, D, A, B, d, hzero, hone, sub_zero, sub_self, zero_smul, one_smul,
    add_zero, zero_add] using hlink.symm

private theorem gaussLinking_congr_position (C C' D D' : Core)
    (hC : C.position = C'.position) (hD : D.position = D'.position) :
    gaussLinking C D = gaussLinking C' D' := by
  unfold gaussLinking
  apply MeasureTheory.integral_congr_ae
  have hparam : ∀ᵐ r ∂parameterMeasure, r ∈ parameterInterval :=
    MeasureTheory.ae_restrict_mem measurableSet_Icc
  have hprod : ∀ᵐ p ∂(parameterMeasure.prod parameterMeasure),
      p ∈ parameterInterval ×ˢ parameterInterval :=
    (MeasureTheory.Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Icc.prod measurableSet_Icc)).2 <|
      hparam.mono fun _ hr => hparam.mono fun _ hs => ⟨hr, hs⟩
  apply hprod.mono
  intro p hp
  have hCt := C.hasDerivAt p.1 hp.1
  have hDt := D.hasDerivAt p.2 hp.2
  rw [hC] at hCt
  rw [hD] at hDt
  simp only [coreKernel, hC, hD, hCt.unique (C'.hasDerivAt p.1 hp.1),
    hDt.unique (D'.hasDerivAt p.2 hp.2)]

set_option maxHeartbeats 800000 in
/-- Two distinct supported plane labels wind about one another with signed
Gauss linking m − 6 in the increasing longitudinal orientation. -/
theorem strandTube_linking_eq_winding_sub_six (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {a b : EulerSpace3} (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b) :
    gaussLinking ((c.strandTube m hχ).strand c.g.aStar ha)
      ((c.strandTube m hχ).strand c.g.aStar hb) = (m : ℝ) - 6 := by
  rw [c.strandTube_linking_eq_axis_and_thirdDifference m hχ ha hb ha₂ hb₂ hab]
  let T := c.strandTube m hχ
  let d : EulerSpace3 := (1 / 3 : ℝ) • (b - a)
  let D := T.strand c.g.aStar (thirdDifference_mem_label_ball ha hb)
  let C := T.strand c.g.aStar (Metric.mem_closedBall_self zero_le_one)
  change gaussLinking C D = _
  have hd₂ : d 2 = 0 := by simp [d, ha₂, hb₂]
  have hd : d ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm)
  let z₀ : ℂ := ⟨c.g.aStar * d 0, c.g.aStar * d 1⟩
  have hz : z₀ ≠ 0 := by
    intro he
    have hRe : d 0 = 0 := by
      have hh := congrArg Complex.re he
      change c.g.aStar * d 0 = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left c.g.haStar_pos.ne'
    have hIm : d 1 = 0 := by
      have hh := congrArg Complex.im he
      change c.g.aStar * d 1 = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left c.g.haStar_pos.ne'
    apply hd
    exact WithLp.ofLp_injective 2 (funext fun i => by
      fin_cases i
      · exact hRe
      · exact hIm
      · exact hd₂)
  have hzIn : Complex.normSq z₀ < c.g.aStar ^ 2 := by
    have hnorm : ‖d‖ < 1 := by
      have ha' : ‖a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
      have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
      dsimp only [d]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      linarith [norm_sub_le b a]
    have hsq := (sq_lt_sq₀ (norm_nonneg d) zero_le_one).2 hnorm
    rw [norm_sq_eq_coords, hd₂, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, one_pow] at hsq
    rw [Complex.normSq_apply]
    change (c.g.aStar * d 0) * (c.g.aStar * d 0) + (c.g.aStar * d 1) * (c.g.aStar * d 1) < _
    calc
      _ = c.g.aStar ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by ring
      _ < c.g.aStar ^ 2 * 1 := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos c.g.haStar_pos)
      _ = _ := mul_one _
  let Y (t : ℝ) : EulerSpace3 :=
    let z := rubanFiniteCorePhasePath c.χ 0 z₀ t
    rubanTubularLift c.g.R0 c.g.b (t, z.re, z.im)
  have hD (s : ℝ) : D.position s = Y ((2 * Real.pi) * s) :=
    c.strandTube_position_eq_phasePath m hχ c.g.aStar d s
  have hC (s : ℝ) : C.position s = rubanCenterline c.g.R0 c.g.b ((2 * Real.pi) * s) := by
    simp [C, T, Tube.strand, Tube.position, strandTube, strandOffset]
  let φ (t : ℝ) := z₀.arg + (c.χ t - c.χ 0)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (c.hχ.sub contDiff_const)
  have hYeq : Y = rubanWindingCurve c.g.R0 c.g.b ‖z₀‖ φ :=
    funext fun _ => rubanFiniteCorePhasePath_spatial_eq_windingCurve _ _ _ _ _ _
  have hY : ContDiff ℝ ∞ Y := by
    rw [hYeq]
    have hcoords : ContDiff ℝ ∞ (fun t : ℝ =>
        (t, ‖z₀‖ * Real.cos (φ t), ‖z₀‖ * Real.sin (φ t))) :=
      contDiff_id.prodMk (((contDiff_const (c := ‖z₀‖)).mul hφ.cos).prodMk
        ((contDiff_const (c := ‖z₀‖)).mul hφ.sin))
    change ContDiff ℝ ∞ ((rubanTubularLift c.g.R0 c.g.b) ∘
      (fun t : ℝ => (t, ‖z₀‖ * Real.cos (φ t), ‖z₀‖ * Real.sin (φ t))))
    exact (rubanTubularMap_contDiff c.g.hR0 c.g.hb0 c.g.hb1).comp hcoords
  have hclose : Y 0 = Y (2 * Real.pi) := by
    simpa [hD] using D.closed
  have hsep (t s : ℝ) : rubanCenterline c.g.R0 c.g.b t ≠ Y s := by
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    have hdmem : d ∈ Metric.closedBall 0 1 := thirdDifference_mem_label_ball ha hb
    have hdnorm : ‖d‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hdmem
    have hsep := c.strandTube_position_ne_of_distinct_labels m hχ (a := 0) (b := d)
      (by simp) hdnorm
      (by rfl) hd₂ hd.symm (t / (2 * Real.pi)) (s / (2 * Real.pi))
    change C.position _ ≠ D.position _ at hsep
    rw [hC, hD] at hsep
    have hscale (x : ℝ) : 2 * Real.pi * (x / (2 * Real.pi)) = x := by field_simp
    simpa only [hscale] using hsep
  have hCon := gaussLinking_congr_position C (rubanCenterCore c.g.R0 c.g.b)
    D (smoothCore Y hY hclose)
    (funext fun s => by simpa [rubanCenterCore, smoothCore] using hC s)
    (funext fun s => by simpa [smoothCore] using hD s)
  rw [hCon, gaussLinking_rubanCenterCore_smoothCore hY hclose hsep]
  exact rubanFiniteCorePhasePath_linking_eq_winding_sub_six c.g c.hχ 0 hz hzIn (by
    simpa only [zero_add] using hχ 0)

/-- Local current factor in the interior of the profile disk. The derivative
of the increasing unit parameter contributes 2π, and the factor G/J retains
the circulation sign. At Γ = 0 both sides vanish. -/
theorem strandTube_weighted_tangent_eq_omega (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {a : EulerSpace3} {s : ℝ} (hs : (a, s) ∈ sampleSet)
    (ha : Complex.normSq ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩ < c.g.aStar ^ 2) :
    let t := 2 * Real.pi * s
    let z := rubanFiniteCorePhasePath c.χ 0 ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩ t
    let p : ℝ × ℝ × ℝ := (t, z.re, z.im)
    (rubanFiniteCoreG_uv c.Γ c.g.aStar z.re z.im / rubanFiniteCoreJ c.g.R0 c.g.b p) •
      (c.strandTube m hχ).tangent c.g.aStar (a, s) =
      (2 * Real.pi) • c.omega ((c.strandTube m hχ).position c.g.aStar (a, s)) := by
  let t := 2 * Real.pi * s
  let z₀ : ℂ := ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩
  let z := rubanFiniteCorePhasePath c.χ 0 z₀
  let p : ℝ × ℝ × ℝ := (t, (z t).re, (z t).im)
  let T := c.strandTube m hχ
  change (rubanFiniteCoreG_uv c.Γ c.g.aStar p.2.1 p.2.2 / rubanFiniteCoreJ c.g.R0 c.g.b p) •
    T.tangent c.g.aStar (a, s) = (2 * Real.pi) • c.omega (T.position c.g.aStar (a, s))
  by_cases hΓ : c.Γ = 0
  · simp [RubanFiniteCoreFieldCertificate.omega, hΓ, rubanFiniteCoreG_uv, rubanFiniteCoreG,
      rubanFiniteCoreOmegaGlobal_zero_circulation]
  have hψ := (c.hχ.differentiable (by simp)).differentiableAt (x := t)
  have h := rubanFiniteCorePhasePath_spatial_hasDerivAt c.g (Γ := c.Γ) (t₀ := 0)
    hψ c.hχ'per hΓ ha
  have ht : HasDerivAt (fun u : ℝ => (2 * Real.pi) * u) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
  have hd := h.scomp s ht
  have hpos : (fun r : ℝ => T.position c.g.aStar (a, r)) =
      (fun r : ℝ => rubanTubularLift c.g.R0 c.g.b (r, (z r).re, (z r).im)) ∘
        (fun r : ℝ => 2 * Real.pi * r) :=
    funext (c.strandTube_position_eq_phasePath m hχ c.g.aStar a)
  have hT := T.strand_hasDerivAt c.g.aStar hs
  rw [hpos] at hT
  have htan := hT.unique hd
  have hnorm : Complex.normSq (z t) = Complex.normSq z₀ := by
    change Complex.normSq (z₀ * c.phaseMultiplier t) = _
    have hunit : ‖c.phaseMultiplier t‖ = 1 := by
      unfold phaseMultiplier
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [Complex.normSq_mul, ← Complex.sq_norm (c.phaseMultiplier t), hunit, one_pow, mul_one]
  have hin : p.2.1 ^ 2 + p.2.2 ^ 2 < c.g.aStar ^ 2 := by
    simpa [p, Complex.normSq_apply, pow_two] using hnorm.trans_lt ha
  have hG := (rubanFiniteCoreG_uv_ne_zero_iff c.g.haStar_pos hin).2 hΓ
  have hJ := rubanFiniteCoreJ_ne_zero_of_mem_disk c.g.hR0 c.g.hb_lo c.g.hb_hi c.g.hadm
    (c.g.supportDisk_subset_tubeDisk hin)
  change T.tangent c.g.aStar (a, s) = (2 * Real.pi) •
    ((rubanFiniteCoreJ c.g.R0 c.g.b p / rubanFiniteCoreG_uv c.Γ c.g.aStar p.2.1 p.2.2) •
      c.omega (rubanTubularLift c.g.R0 c.g.b p)) at htan
  have hpos' := congrFun hpos s
  change T.position c.g.aStar (a, s) = rubanTubularLift c.g.R0 c.g.b p at hpos'
  rw [htan, hpos', smul_smul, smul_smul]
  congr 1
  field_simp

private def referenceLabel : EulerSpace3 := WithLp.toLp 2 ![1, 0, 0]

private theorem referenceLabel_mem : referenceLabel ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
  simp [norm_sq_eq_coords, referenceLabel]

private theorem core_eq_of_position_tangent {C D : Core}
    (hpos : C.position = D.position) (htan : C.tangent = D.tangent) : C = D := by
  cases C
  cases D
  cases hpos
  cases htan
  rfl

private theorem strandTube_axis_eq_rubanRibbon_axis (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) :
    (c.strandTube m hχ).core = (rubanTwistedRibbon m c.g.hR0
      (lt_of_le_of_ne c.g.hb0 c.g.hb0_ne.symm) c.g.hb1).core := by
  apply core_eq_of_position_tangent
  · rfl
  · funext s
    change (2 * Real.pi) • rubanVelocity c.g.R0 c.g.b (2 * Real.pi * s) =
      (2 * Real.pi) • deriv (rubanCenterline c.g.R0 c.g.b) (2 * Real.pi * s)
    rw [(hasDerivAt_rubanCenterline _ _ _).deriv]

/-- Reference ribbon given by the unit first normal of the same active phase. -/
def strandRibbon (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) : Ribbon := by
  let T := c.strandTube m hχ
  have href := c.strandTube_axis_eq_rubanRibbon_axis m hχ
  refine ⟨T.core, ⟨fun s => T.offset (referenceLabel, s), fun s => T.offsetTangent (referenceLabel, s),
    T.continuous_offset.comp (continuous_const.prodMk continuous_id),
    T.continuous_offsetTangent.comp (continuous_const.prodMk continuous_id),
    fun s hs => T.hasDerivAt_offset referenceLabel s ⟨referenceLabel_mem, hs⟩,
    T.closed_offset referenceLabel referenceLabel_mem⟩, ?_, ?_, ?_, ?_⟩
  · rw [href]
    exact (rubanTwistedRibbon m c.g.hR0 (lt_of_le_of_ne c.g.hb0 c.g.hb0_ne.symm) c.g.hb1).regular
  · intro s _
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    change ‖c.strandOffset (referenceLabel, s)‖ ^ 2 = 1 ^ 2
    rw [c.strandOffset_norm_sq]
    simp [referenceLabel]
  · intro s _
    let t := 2 * Real.pi * s
    change ⟪(2 * Real.pi) • rubanVelocity c.g.R0 c.g.b t,
      referenceLabel 0 • c.strandNormal t + referenceLabel 1 • c.strandBinormal t⟫_ℝ = 0
    simp only [referenceLabel, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_smul, zero_smul, add_zero, real_inner_smul_left]
    have hb : |c.g.b| < 1 := by rw [abs_of_nonneg c.g.hb0]; exact c.g.hb1
    have hu : ⟪rubanUnitTangent c.g.R0 c.g.b t, c.strandNormal t⟫_ℝ = 0 :=
      rotatedNormal_orthogonal_tangent
        (rubanUnitTangent_orthogonal_normal c.g.hR0 hb) rubanBinormal_orthogonal_tangent
    have hV : rubanVelocity c.g.R0 c.g.b t =
        rubanSpeed c.g.R0 c.g.b t • rubanUnitTangent c.g.R0 c.g.b t := by
      unfold rubanUnitTangent
      rw [smul_smul, rubanSpeed_eq_R0_speedFactor c.g.hR0.le,
        mul_inv_cancel₀ (mul_ne_zero c.g.hR0.ne' (rubanSpeedFactor_pos c.g.hb0 c.g.hb1).ne'),
        one_smul]
    rw [hV, real_inner_smul_left, hu, mul_zero, mul_zero]
  · rw [href]
    exact (rubanTwistedRibbon m c.g.hR0 (lt_of_le_of_ne c.g.hb0 c.g.hb0_ne.symm) c.g.hb1).simple

private def rotateLabel (θ : ℝ) (a : EulerSpace3) : EulerSpace3 :=
  WithLp.toLp 2 ![Real.cos θ * a 0 - Real.sin θ * a 1,
    Real.sin θ * a 0 + Real.cos θ * a 1, a 2]

private theorem rotateLabel_norm (θ : ℝ) (a : EulerSpace3) : ‖rotateLabel θ a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_coords, norm_sq_eq_coords]
  change (Real.cos θ * a 0 - Real.sin θ * a 1) ^ 2 +
    (Real.sin θ * a 0 + Real.cos θ * a 1) ^ 2 + a 2 ^ 2 = _
  linear_combination (a 0 ^ 2 + a 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private theorem rotateLabel_injective (θ : ℝ) : Function.Injective (rotateLabel θ) := by
  intro a b h
  have h0 := congrArg (fun x : EulerSpace3 => x 0) h
  have h1 := congrArg (fun x : EulerSpace3 => x 1) h
  have h2 := congrArg (fun x : EulerSpace3 => x 2) h
  change Real.cos θ * a 0 - Real.sin θ * a 1 = Real.cos θ * b 0 - Real.sin θ * b 1 at h0
  change Real.sin θ * a 0 + Real.cos θ * a 1 = Real.sin θ * b 0 + Real.cos θ * b 1 at h1
  have hh0 : a 0 = b 0 := by
    linear_combination Real.cos θ * h0 + Real.sin θ * h1 -
      (a 0 - b 0) * Real.cos_sq_add_sin_sq θ
  have hh1 : a 1 = b 1 := by
    linear_combination -Real.sin θ * h0 + Real.cos θ * h1 -
      (a 1 - b 1) * Real.cos_sq_add_sin_sq θ
  exact WithLp.ofLp_injective 2 (funext fun i => by
    fin_cases i
    · exact hh0
    · exact hh1
    · exact h2)

private theorem rotateLabel_zero_phase (a : EulerSpace3) : rotateLabel 0 a = a := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [rotateLabel]

private theorem rotateLabel_smooth {θ : ℝ → ℝ} {a : ℝ → EulerSpace3}
    (hθ : ContDiff ℝ 2 θ) (ha : ContDiff ℝ 2 a) :
    ContDiff ℝ 2 (fun t => rotateLabel (θ t) (a t)) := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun t => a t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ha
  let f (t : ℝ) : Fin 3 → ℝ :=
    ![Real.cos (θ t) * (a t) 0 - Real.sin (θ t) * (a t) 1,
      Real.sin (θ t) * (a t) 0 + Real.cos (θ t) * (a t) 1, (a t) 2]
  have hf : ContDiff ℝ 2 f := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (hθ.cos.mul (h 0)).sub (hθ.sin.mul (h 1))
    · exact (hθ.sin.mul (h 0)).add (hθ.cos.mul (h 1))
    · exact h 2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hf

private theorem alignDifference_eq (d : EulerSpace3) (hd : d ≠ 0) (hd₂ : d 2 = 0) :
    let z : ℂ := ⟨d 0, d 1⟩
    rotateLabel (-z.arg) ((1 / (3 * ‖d‖)) • d) = (1 / 3 : ℝ) • referenceLabel := by
  let z : ℂ := ⟨d 0, d 1⟩
  have hnorm : ‖z‖ = ‖d‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_coords, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hd₂]
    change d 0 * d 0 + d 1 * d 1 = _
    ring
  have hrot : z * Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) = (‖z‖ : ℂ) := by
    calc
      _ = ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) *
          Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul,
          add_neg_cancel, Complex.exp_zero, mul_one]
  rw [Complex.exp_mul_I] at hrot
  have hre := congrArg Complex.re hrot
  have him := congrArg Complex.im hrot
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im] at hre him
  change d 0 * Real.cos (-z.arg) - d 1 * Real.sin (-z.arg) = ‖z‖ at hre
  change d 0 * Real.sin (-z.arg) + d 1 * Real.cos (-z.arg) = 0 at him
  rw [hnorm] at hre
  have hdn := norm_ne_zero_iff.mpr hd
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change Real.cos (-z.arg) * ((1 / (3 * ‖d‖)) * d 0) -
      Real.sin (-z.arg) * ((1 / (3 * ‖d‖)) * d 1) = 1 / 3 * 1
    field_simp [hdn]
    linarith [hre]
  · change Real.sin (-z.arg) * ((1 / (3 * ‖d‖)) * d 0) +
      Real.cos (-z.arg) * ((1 / (3 * ‖d‖)) * d 1) = 1 / 3 * 0
    field_simp [hdn]
    linarith [him]
  · change (1 / (3 * ‖d‖)) * d 2 = 1 / 3 * 0
    rw [hd₂, mul_zero, mul_zero]

private theorem strand_eq_pushOff (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    (h : (1 / 3 : ℝ) • referenceLabel ∈ Metric.closedBall 0 1) :
    (c.strandTube m hχ).strand c.g.aStar h = (c.strandRibbon m hχ).pushOff (c.g.aStar / 3) := by
  apply core_eq_of_position_tangent
  · funext s
    change _ + c.g.aStar • c.strandOffset ((1 / 3 : ℝ) • referenceLabel, s) =
      _ + (c.g.aStar / 3) • c.strandOffset (referenceLabel, s)
    simp [strandOffset, referenceLabel, smul_smul, div_eq_mul_inv]
    rfl
  · funext s
    change _ + c.g.aStar • c.strandOffsetTangent ((1 / 3 : ℝ) • referenceLabel, s) =
      _ + (c.g.aStar / 3) • c.strandOffsetTangent (referenceLabel, s)
    simp [strandOffsetTangent, referenceLabel, smul_smul, div_eq_mul_inv, mul_comm, mul_left_comm]
    rfl

set_option maxHeartbeats 800000 in
private theorem strandPairDeformation (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi))
    {a b : EulerSpace3} (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b) :
    RibbonPairDeformation ((c.strandTube m hχ).strand c.g.aStar ha)
      ((c.strandTube m hχ).strand c.g.aStar hb) (c.strandRibbon m hχ) (c.g.aStar / 3) := by
  let d := b - a
  let z : ℂ := ⟨d 0, d 1⟩
  let r := 1 / (3 * ‖d‖)
  let d' : EulerSpace3 := r • d
  let θ (τ : ℝ) := -pairBlend τ * z.arg
  let A (τ : ℝ) := rotateLabel (θ τ) ((1 - pairBlend τ) • a + pairBlend τ • (0 : EulerSpace3))
  let B (τ : ℝ) := rotateLabel (θ τ) ((1 - pairBlend τ) • b + pairBlend τ • d')
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hr : 0 < r := by dsimp [r]; positivity
  have hd₂ : d 2 = 0 := by simp [d, ha₂, hb₂]
  have hd' : ‖d'‖ ≤ 1 := by
    dsimp only [d']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    dsimp only [r]
    field_simp
    linarith
  have ha' : ‖a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
  have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hA τ : A τ ∈ Metric.closedBall 0 1 := by
    simpa [A, Metric.mem_closedBall, dist_zero_right, rotateLabel_norm] using
      blend_mem_label_ball ha' (by simp : ‖(0 : EulerSpace3)‖ ≤ 1) τ
  have hB τ : B τ ∈ Metric.closedBall 0 1 := by
    simpa [B, Metric.mem_closedBall, dist_zero_right, rotateLabel_norm] using
      blend_mem_label_ball hb' hd' τ
  have hθ : ContDiff ℝ 2 θ := by unfold θ pairBlend; fun_prop
  have hAs : ContDiff ℝ 2 A := rotateLabel_smooth hθ (by unfold pairBlend; fun_prop)
  have hBs : ContDiff ℝ 2 B := rotateLabel_smooth hθ (by unfold pairBlend; fun_prop)
  let T := c.strandTube m hχ
  let C (τ : ℝ) := T.strand c.g.aStar (hA τ)
  let D (τ : ℝ) := T.strand c.g.aStar (hB τ)
  have hDisjoint : DisjointCoreMotion C D Set.univ := by
    intro τ _
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
    have hne : A τ ≠ B τ := by
      intro he
      have hh := rotateLabel_injective (θ τ) he
      have hh' : (1 - pairBlend τ + pairBlend τ * r) • d = 0 := by
        calc
          _ = ((1 - pairBlend τ) • b + pairBlend τ • d') -
              ((1 - pairBlend τ) • a + pairBlend τ • (0 : EulerSpace3)) := by
            dsimp only [d', d]
            module
          _ = 0 := sub_eq_zero.mpr hh.symm
      have hc : 0 < 1 - pairBlend τ + pairBlend τ * r := by
        rcases lt_or_ge (pairBlend τ) 1 with h | h
        · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg (pairBlend_mem τ).1 hr.le)
        · have hh := le_antisymm (pairBlend_mem τ).2 h
          simpa [hh] using hr
      exact smul_ne_zero hc.ne' hd hh'
    have hA₂ : A τ 2 = 0 := by simp [A, rotateLabel, ha₂]
    have hB₂ : B τ 2 = 0 := by simp [B, rotateLabel, d', hd₂, hb₂]
    exact c.strandTube_position_ne_of_distinct_labels m hχ
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hA τ)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hB τ) hA₂ hB₂ hne s t heq.symm
  have h0 : pairBlend 0 = 0 := by simp [pairBlend]
  have h1 : pairBlend 1 = 1 := by norm_num [pairBlend, Real.cos_pi]
  have hA0 : A 0 = a := by simp [A, θ, h0, rotateLabel_zero_phase]
  have hB0 : B 0 = b := by simp [B, θ, h0, rotateLabel_zero_phase]
  have hA1 : A 1 = 0 := by simp [A, h1, rotateLabel]
  have hB1 : B 1 = (1 / 3 : ℝ) • referenceLabel := by
    simpa [B, θ, h1, d', r] using alignDifference_eq d hd hd₂
  refine ⟨C, D, Set.univ, isOpen_univ, isPreconnected_univ, Set.mem_univ _, Set.mem_univ _,
    (c.labelMotion_smooth m hχ c.g.aStar hAs hA).contDiffOn,
    (c.labelMotion_smooth m hχ c.g.aStar hBs hB).contDiffOn, hDisjoint, ?_, ?_, ?_, ?_⟩
  · change T.strand c.g.aStar (hA 0) = T.strand c.g.aStar ha
    congr 1
  · change T.strand c.g.aStar (hB 0) = T.strand c.g.aStar hb
    congr 1
  · apply core_eq_of_position_tangent
    · funext s
      change T.position c.g.aStar (A 1, s) = T.core.position s
      simp [hA1, T, Tube.position, strandTube, strandOffset]
    · funext s
      change T.tangent c.g.aStar (A 1, s) = T.core.tangent s
      simp [hA1, T, Tube.tangent, strandTube, strandOffsetTangent]
  · have hlabel : (1 / 3 : ℝ) • referenceLabel ∈ Metric.closedBall 0 1 := hB1 ▸ hB 1
    refine Eq.trans ?_ (c.strand_eq_pushOff m hχ hlabel)
    change T.strand c.g.aStar (hB 1) = T.strand c.g.aStar hlabel
    congr 1

/-- All distinct pairs in the profile plane deform to the edges of one
fixed reference ribbon at width aStar/3. -/
theorem strandTube_coherentRibbon (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) :
    CoherentRibbon (c.strandTube m hχ) (rubanStrandProfile c.g)
      (c.strandRibbon m hχ) c.g.aStar (c.g.aStar / 3) where
  axis := rfl
  transport := by
    filter_upwards [rubanStrandProfile_ae_third_eq_zero c.g] with a ha₂
    filter_upwards [rubanStrandProfile_ae_third_eq_zero c.g] with b hb₂
    intro ha hb hab
    exact c.strandPairDeformation m hχ ha hb ha₂ hb₂ hab

/-- The common reference ribbon realizes the same signed linking as the
coherent pair that starts at the axis and first planar unit label. -/
theorem strandRibbon_selfLinking_eq_winding_sub_six (m : ℤ)
    (hχ : ∀ t, c.χ (t + 2 * Real.pi) = c.χ t + (m : ℝ) * (2 * Real.pi)) :
    (c.strandRibbon m hχ).selfLinking (c.g.aStar / 3) = (m : ℝ) - 6 := by
  have ha : (0 : EulerSpace3) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
  have hab : (0 : EulerSpace3) ≠ referenceLabel := by
    intro h
    have hh := congrArg (fun x : EulerSpace3 => x 0) h
    norm_num [referenceLabel] at hh
  have hdef := c.strandPairDeformation m hχ ha referenceLabel_mem (by rfl) (by rfl) hab
  exact hdef.linking_eq.symm.trans
    (c.strandTube_linking_eq_winding_sub_six m hχ ha referenceLabel_mem (by rfl) (by rfl) hab)

end RubanFiniteCoreFieldCertificate

end

end SST.FiniteCore

