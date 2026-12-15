import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import SST.FiniteCore.RubanFiniteCoreWinding
import SST.FiniteCore.RubanSelfLinkingIncrement

/-! # Closed Ruban winding lines and their Gauss linking -/

namespace SST.FiniteCore

open Set ThinTube
open scoped ContDiff

/-- The spatial winding line at positive normal radius, with the phase measured
in the native normal frame. -/
noncomputable def rubanWindingCurve (R0 b r : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : EulerSpace3 :=
  rubanTubularMap R0 b t (r * Real.cos (ψ t)) (r * Real.sin (ψ t))

private theorem phasePath_polar (ψ : ℝ → ℝ) (t₀ t : ℝ) (z₀ : ℂ) :
    rubanFiniteCorePhasePath ψ t₀ z₀ t =
      (‖z₀‖ : ℂ) * Complex.exp (Complex.I * ((z₀.arg + (ψ t - ψ t₀) : ℝ) : ℂ)) := by
  unfold rubanFiniteCorePhasePath
  calc
    _ = ((‖z₀‖ : ℂ) * Complex.exp ((z₀.arg : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * ((ψ t - ψ t₀ : ℝ) : ℂ)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- An arbitrary transverse initial value gives a normal radius `‖z₀‖` and
the constant initial-phase shift `arg z₀ - ψ(t₀)`. -/
theorem rubanFiniteCorePhasePath_spatial_eq_windingCurve (R0 b : ℝ) (ψ : ℝ → ℝ)
    (t₀ t : ℝ) (z₀ : ℂ) :
    let z := rubanFiniteCorePhasePath ψ t₀ z₀ t
    rubanTubularLift R0 b (t, z.re, z.im) =
      rubanWindingCurve R0 b ‖z₀‖ (fun s => z₀.arg + (ψ s - ψ t₀)) t := by
  dsimp only [rubanTubularLift, rubanWindingCurve]
  rw [phasePath_polar, mul_comm Complex.I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- At zero phase shift, angular winding gives the existing angular ribbon edge. -/
theorem rubanWindingCurve_angular_eq_pushOff (R0 b r : ℝ) (m : ℤ) :
    rubanWindingCurve R0 b r (rubanAngularWindingPhase m) =
      rubanTwistedPushOff_angular R0 b m r := by
  funext t
  simp [rubanWindingCurve, rubanTubularMap, rubanTwistedPushOff_angular,
    rubanTwistedNormal_angular, smul_add, smul_smul, add_assoc]

/-- At zero phase shift, normalized arclength winding gives the existing
equal-arclength ribbon edge, expressed in the common angular label. -/
theorem rubanWindingCurve_arclength_eq_pushOff (R0 b r : ℝ) (m : ℤ) :
    rubanWindingCurve R0 b r (rubanArclengthWindingPhase b m) =
      rubanTwistedPushOff_arclength R0 b m r := by
  funext t
  simp [rubanWindingCurve, rubanTubularMap, rubanTwistedPushOff_arclength,
    rubanTwistedNormal_arclength, smul_add, smul_smul, add_assoc]

/-- A positive field-line radius in the support disk can be moved to a positive
radius strictly inside both the support disk and the old ribbon width bound. -/
theorem rubanWindingCurve_exists_inner_radius (g : RubanFiniteCoreGeometry)
    {r : ℝ} (hr : 0 < r) (ha : r < g.aStar) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r ∧ r₁ < g.aStar ∧ r₁ < rubanSafeRadius g.R0 g.b := by
  have hs := rubanSafeRadius_pos g.hR0 (lt_of_le_of_ne g.hb0 g.hb0_ne.symm) g.hb1
  let r₁ := min r (rubanSafeRadius g.R0 g.b) / 2
  have hp : 0 < min r (rubanSafeRadius g.R0 g.b) := lt_min hr hs
  have hlt : r₁ < min r (rubanSafeRadius g.R0 g.b) := by dsimp [r₁]; linarith
  have h₁ := hlt.trans_le (min_le_left r (rubanSafeRadius g.R0 g.b))
  exact ⟨r₁, by dsimp [r₁]; positivity, h₁, h₁.trans ha,
    hlt.trans_le (min_le_right r (rubanSafeRadius g.R0 g.b))⟩

/-- Smooth interpolation with endpoints at 0 and 1 and values between them
for every real homotopy time. This also supplies an open time domain for T013. -/
noncomputable def rubanWindingBlend (x y μ : ℝ) : ℝ :=
  let w := (1 - Real.cos (Real.pi * μ)) / 2
  (1 - w) * x + w * y

@[simp] theorem rubanWindingBlend_zero (x y : ℝ) : rubanWindingBlend x y 0 = x := by
  simp [rubanWindingBlend]

@[simp] theorem rubanWindingBlend_one (x y : ℝ) : rubanWindingBlend x y 1 = y := by
  simp [rubanWindingBlend]

theorem rubanWindingBlend_mem_Ioo {x y a : ℝ} (hx : x ∈ Ioo (0 : ℝ) a)
    (hy : y ∈ Ioo (0 : ℝ) a) (μ : ℝ) : rubanWindingBlend x y μ ∈ Ioo (0 : ℝ) a := by
  let w := (1 - Real.cos (Real.pi * μ)) / 2
  have hw : w ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [w]; linarith [Real.cos_le_one (Real.pi * μ)], by dsimp [w]; linarith [Real.neg_one_le_cos (Real.pi * μ)]⟩
  exact (convex_Ioo (0 : ℝ) a) hx hy (show 0 ≤ 1 - w by linarith [hw.2]) hw.1 (by ring)

private theorem windingCurve_smooth_family {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) {r ψ : (ℝ × ℝ) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => rubanWindingCurve R0 b (r q) (fun _ => ψ q) q.2) := by
  let proj : ℝ × ℝ → ℝ := Prod.snd
  have hp : ContDiff ℝ ∞ proj := contDiff_snd
  have hC := (rubanCenterline_contDiff R0 b).comp hp
  have hN := rubanTorusNormal_contDiff.comp hp
  have hB := (rubanBinormal_contDiff hR0 hb0 hb1).comp hp
  unfold rubanWindingCurve rubanTubularMap
  exact (hC.add ((hr.mul hψ.cos).smul hN)).add ((hr.mul hψ.sin).smul hB)

/-- The actual smooth radial homotopy, including radii beyond the old ribbon
width bound, stays inside the certified tube. -/
theorem rubanWindingCurve_radial_homotopy (g : RubanFiniteCoreGeometry) {r r₁ : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) g.aStar) (hr₁ : r₁ ∈ Ioo (0 : ℝ) g.aStar)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
      rubanWindingCurve g.R0 g.b (rubanWindingBlend r r₁ q.1) ψ q.2) ∧
    ∀ μ, rubanWindingBlend r r₁ μ ∈ Ioo (0 : ℝ) g.aStar := by
  refine ⟨windingCurve_smooth_family g.hR0 g.hb0 g.hb1 ?_ (hψ.comp contDiff_snd), fun μ =>
    rubanWindingBlend_mem_Ioo hr hr₁ μ⟩
  unfold rubanWindingBlend
  fun_prop

/-- The certified all-normal tube keeps any positive normal radius separated
from the centerline at every pair of labels. -/
theorem rubanWindingCurve_centerline_separated (g : RubanFiniteCoreGeometry) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) g.a) (ψ : ℝ → ℝ) (s t : ℝ) :
    rubanCenterline g.R0 g.b s ≠ rubanWindingCurve g.R0 g.b r ψ t := by
  have hnorm : (r * Real.cos (ψ t)) ^ 2 + (r * Real.sin (ψ t)) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (ψ t)
  have hz : ((0, 0) : ℝ × ℝ) ∈ openDisk g.a := by
    simpa [openDisk] using sq_pos_of_pos g.a_pos
  have hd : (r * Real.cos (ψ t), r * Real.sin (ψ t)) ∈ openDisk g.a := by
    change (r * Real.cos (ψ t)) ^ 2 + (r * Real.sin (ψ t)) ^ 2 < g.a ^ 2
    rw [hnorm]
    nlinarith [mul_pos (sub_pos.mpr hr.2) (add_pos g.a_pos hr.1)]
  intro heq
  have hc : rubanTubularMapCircle g.R0 g.b (s : AddCircle (2 * Real.pi)) 0 0 =
      rubanTubularMapCircle g.R0 g.b (t : AddCircle (2 * Real.pi))
        (r * Real.cos (ψ t)) (r * Real.sin (ψ t)) := by
    rw [rubanTubularMapCircle_coe, rubanTubularMapCircle_coe]
    simpa only [rubanTubularMap, zero_smul, add_zero, rubanWindingCurve] using heq
  obtain ⟨_, hu, hv⟩ := rubanTubularMapCircle_injective
    g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm _ _ _ _ _ _ hz hd hc
  rw [← hu, ← hv] at hnorm
  nlinarith [sq_pos_of_pos hr.1]

private theorem windingCurve_closed (R0 b r : ℝ) {ψ : ℝ → ℝ} {m : ℤ}
    (hψ : ψ (2 * Real.pi) = ψ 0 + (m : ℝ) * (2 * Real.pi)) :
    rubanWindingCurve R0 b r ψ 0 = rubanWindingCurve R0 b r ψ (2 * Real.pi) := by
  unfold rubanWindingCurve
  rw [hψ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simpa only [zero_add] using
    (rubanTubularMap_periodic R0 b 0 (r * Real.cos (ψ 0)) (r * Real.sin (ψ 0))).symm

set_option maxHeartbeats 800000 in
/-- T013 applied to a genuine smooth motion of closed winding curves. Radius
and phase may vary independently as long as separation and seam closure hold. -/
theorem rubanWindingCurve_linking_homotopy (g : RubanFiniteCoreGeometry)
    {r : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {m : ℤ}
    (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ψ q.1 q.2))
    (hrs : ∀ μ, r μ ∈ Ioo (0 : ℝ) g.a)
    (hinc : ∀ μ, ψ μ (2 * Real.pi) = ψ μ 0 + (m : ℝ) * (2 * Real.pi))
    (μ₀ μ₁ : ℝ) :
    rubanLk g.R0 g.b (rubanWindingCurve g.R0 g.b (r μ₁) (ψ μ₁)) =
      rubanLk g.R0 g.b (rubanWindingCurve g.R0 g.b (r μ₀) (ψ μ₀)) := by
  let C := rubanCenterline g.R0 g.b
  let Y (μ : ℝ) := rubanWindingCurve g.R0 g.b (r μ) (ψ μ)
  have hC : ContDiff ℝ ∞ C := rubanCenterline_contDiff g.R0 g.b
  have hY : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Y q.1 q.2) :=
    windingCurve_smooth_family g.hR0 g.hb0 g.hb1 (hr.comp contDiff_fst) hψ
  have hy (μ : ℝ) : ContDiff ℝ ∞ (Y μ) := by
    have hpar : ContDiff ℝ ∞ (fun t : ℝ => (μ, t)) := contDiff_prodMk_right μ
    simpa only [Function.comp_def] using hY.comp hpar
  have hcl (μ : ℝ) : Y μ 0 = Y μ (2 * Real.pi) := windingCurve_closed _ _ _ (hinc μ)
  have hsep (μ s t : ℝ) : C s ≠ Y μ t :=
    rubanWindingCurve_centerline_separated g (hrs μ) (ψ μ) s t
  let D (μ : ℝ) : Core := smoothCore (Y μ) (hy μ) (hcl μ)
  let C₀ : ℝ → Core := fun _ => rubanCenterCore g.R0 g.b
  have ht : ContDiff ℝ 2 (fun p : ℝ × ℝ => (2 * Real.pi) * p.2) :=
    contDiff_const.mul contDiff_snd
  have hf : ContDiff ℝ 2 C := hC.of_le (by simp)
  have hc : ContDiffOn ℝ 2 (coreMotion C₀) (univ ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun q : ℝ × ℝ => C (0 + (2 * Real.pi - 0) * q.2)) (univ ×ˢ univ)
    simpa only [sub_zero, zero_add, Function.comp_def] using
      (hf.comp ht).contDiffOn (s := (univ : Set ℝ) ×ˢ (univ : Set ℝ))
  have hY₂ : ContDiff ℝ 2 (fun q : ℝ × ℝ => Y q.1 q.2) := hY.of_le (by simp)
  have hm : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, (2 * Real.pi) * p.2)) :=
    (contDiff_fst : ContDiff ℝ 2 (Prod.fst : ℝ × ℝ → ℝ)).prodMk ht
  have hd : ContDiffOn ℝ 2 (coreMotion D) (univ ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun q : ℝ × ℝ => Y q.1 (0 + (2 * Real.pi - 0) * q.2))
      (univ ×ˢ univ)
    simpa only [sub_zero, zero_add, Function.comp_def] using
      (hY₂.comp hm).contDiffOn (s := (univ : Set ℝ) ×ˢ (univ : Set ℝ))
  have hdis : DisjointCoreMotion C₀ D univ := by
    intro μ _
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
    exact hsep μ (0 + (2 * Real.pi - 0) * s) (0 + (2 * Real.pi - 0) * t) heq.symm
  have hT := gaussLinking_eq_of_smooth_deformation (C := C₀) (D := D) (t₀ := μ₀) (t₁ := μ₁)
    isOpen_univ isPreconnected_univ isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hc hd hdis (mem_univ _) (mem_univ _)
  change gaussLinking (rubanCenterCore g.R0 g.b) (smoothCore (Y μ₁) (hy μ₁) (hcl μ₁)) =
    gaussLinking (rubanCenterCore g.R0 g.b) (smoothCore (Y μ₀) (hy μ₀) (hcl μ₀)) at hT
  rw [gaussLinking_rubanCenterCore_smoothCore _ _ (hsep μ₁),
    gaussLinking_rubanCenterCore_smoothCore _ _ (hsep μ₀)] at hT
  exact hT

/-- V6 radius transport to a common safe width under the certified reach bound. -/
theorem rubanWindingCurve_linking_eq_of_radii (g : RubanFiniteCoreGeometry) {r r₁ : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) g.a) (hr₁ : r₁ ∈ Ioo (0 : ℝ) g.a)
    {ψ : ℝ → ℝ} {m : ℤ} (hψ : ContDiff ℝ ∞ ψ)
    (hinc : ψ (2 * Real.pi) = ψ 0 + (m : ℝ) * (2 * Real.pi)) :
    rubanLk g.R0 g.b (rubanWindingCurve g.R0 g.b r ψ) =
      rubanLk g.R0 g.b (rubanWindingCurve g.R0 g.b r₁ ψ) := by
  have hs : ContDiff ℝ ∞ (rubanWindingBlend r₁ r) := by unfold rubanWindingBlend; fun_prop
  simpa only [rubanWindingBlend_zero, rubanWindingBlend_one] using
    rubanWindingCurve_linking_homotopy g (ψ := fun _ => ψ) hs (hψ.comp contDiff_snd)
      (rubanWindingBlend_mem_Ioo hr₁ hr) (fun _ => hinc) 0 1

/-- V6 phase transport at fixed positive radius, including any initial phase. -/
theorem rubanWindingCurve_linking_eq_of_phases (g : RubanFiniteCoreGeometry) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) g.a) {ψ₀ ψ₁ : ℝ → ℝ} {m : ℤ}
    (hψ₀ : ContDiff ℝ ∞ ψ₀) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hinc₀ : ψ₀ (2 * Real.pi) = ψ₀ 0 + (m : ℝ) * (2 * Real.pi))
    (hinc₁ : ψ₁ (2 * Real.pi) = ψ₁ 0 + (m : ℝ) * (2 * Real.pi)) :
    rubanLk g.R0 g.b (rubanWindingCurve g.R0 g.b r ψ₁) =
      rubanLk g.R0 g.b (rubanWindingCurve g.R0 g.b r ψ₀) := by
  let Ψ (μ t : ℝ) := rubanWindingBlend (ψ₀ t) (ψ₁ t) μ
  have had0 := hψ₀.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
  have had1 := hψ₁.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
  have hΨ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Ψ q.1 q.2) := by
    unfold Ψ rubanWindingBlend
    fun_prop
  have hinc (μ : ℝ) : Ψ μ (2 * Real.pi) = Ψ μ 0 + (m : ℝ) * (2 * Real.pi) := by
    unfold Ψ rubanWindingBlend
    rw [hinc₀, hinc₁]
    ring
  simpa only [Ψ, rubanWindingBlend_zero, rubanWindingBlend_one] using
    rubanWindingCurve_linking_homotopy g (r := fun _ => r) contDiff_const hΨ (fun _ => hr) hinc 0 1

/-- The Gauss linking of a closed winding line with its centerline, in
increasing longitudinal orientation, is the actual ribbon value `m - 6`. -/
theorem rubanWindingCurve_linking_eq_winding_sub_six (g : RubanFiniteCoreGeometry) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) g.aStar) {ψ : ℝ → ℝ} {m : ℤ}
    (hψ : ContDiff ℝ ∞ ψ) (hinc : ψ (2 * Real.pi) = ψ 0 + (m : ℝ) * (2 * Real.pi)) :
    rubanLk g.R0 g.b (rubanWindingCurve g.R0 g.b r ψ) = (m : ℝ) - 6 := by
  have hb : 0 < g.b := lt_of_le_of_ne g.hb0 g.hb0_ne.symm
  obtain ⟨r₁, hr₁, _, hr₁a, hr₁safe⟩ := rubanWindingCurve_exists_inner_radius g hr.1 hr.2
  have hrad := rubanWindingCurve_linking_eq_of_radii g
    ⟨hr.1, hr.2.trans g.haStar_lt_a⟩ ⟨hr₁, hr₁a.trans g.haStar_lt_a⟩ hψ hinc
  have hφ : rubanAngularWindingPhase m (2 * Real.pi) =
      rubanAngularWindingPhase m 0 + (m : ℝ) * (2 * Real.pi) := by
    simp [rubanAngularWindingPhase_eq_mul]
  have hphase := rubanWindingCurve_linking_eq_of_phases g
    ⟨hr₁, hr₁a.trans g.haStar_lt_a⟩ (rubanAngularWindingPhase_contDiff m) hψ hφ hinc
  rw [hrad, hphase, rubanWindingCurve_angular_eq_pushOff]
  have hlink := ribbon_pushOff_linking_eq_rubanLk
    (rubanTwistedRibbon m g.hR0 hb g.hb1) (rubanTwistedNormal_angular g.R0 g.b m)
    (rubanTwistedNormal_angular_contDiff m g.hR0 g.hb0 g.hb1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun s t => rubanCenterline_ne_normalCircle g.hR0 hb g.hb1 hr₁ hr₁safe s t
      (rubanAngularWindingPhase m t))
  exact hlink.symm.trans (rubanTwistedRibbon_selfLinking_eq_winding_sub_six m g.hR0 hb g.hb1 hr₁ hr₁safe)

/-- The actual spatial phase path has the same longitudinal Gauss linking,
for any nonzero initial transverse value inside the support. -/
theorem rubanFiniteCorePhasePath_linking_eq_winding_sub_six (g : RubanFiniteCoreGeometry)
    {ψ : ℝ → ℝ} {m : ℤ} (hψ : ContDiff ℝ ∞ ψ) (t₀ : ℝ) {z₀ : ℂ}
    (hz : z₀ ≠ 0) (hinside : Complex.normSq z₀ < g.aStar ^ 2)
    (hinc : ψ (2 * Real.pi) = ψ 0 + (m : ℝ) * (2 * Real.pi)) :
    rubanLk g.R0 g.b (fun t =>
      let z := rubanFiniteCorePhasePath ψ t₀ z₀ t
      rubanTubularLift g.R0 g.b (t, z.re, z.im)) = (m : ℝ) - 6 := by
  have hr : ‖z₀‖ ∈ Ioo (0 : ℝ) g.aStar := by
    rw [Complex.normSq_eq_norm_sq] at hinside
    refine ⟨norm_pos_iff.mpr hz, ?_⟩
    exact (sq_lt_sq₀ (norm_nonneg _) g.haStar_pos.le).1 hinside
  let θ (s : ℝ) := z₀.arg + (ψ s - ψ t₀)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add (hψ.sub contDiff_const)
  have hθinc : θ (2 * Real.pi) = θ 0 + (m : ℝ) * (2 * Real.pi) := by
    unfold θ
    rw [hinc]
    ring
  have heq : (fun t =>
      let z := rubanFiniteCorePhasePath ψ t₀ z₀ t
      rubanTubularLift g.R0 g.b (t, z.re, z.im)) = rubanWindingCurve g.R0 g.b ‖z₀‖ θ :=
    funext fun t => rubanFiniteCorePhasePath_spatial_eq_windingCurve g.R0 g.b ψ t₀ t z₀
  rw [heq]
  exact rubanWindingCurve_linking_eq_winding_sub_six g hr hθ hθinc

/-- The longitudinal component has the circulation sign in the open support.
Together with positive J this fixes the sign of the spatial tangent multiplier. -/
theorem rubanFiniteCore_phase_orientation (g : RubanFiniteCoreGeometry)
    (Γ t u v : ℝ) (h : (u, v) ∈ g.supportDisk) :
    (0 < rubanFiniteCoreJ g.R0 g.b (t, u, v) / rubanFiniteCoreG_uv Γ g.aStar u v ↔ 0 < Γ) ∧
    (rubanFiniteCoreJ g.R0 g.b (t, u, v) / rubanFiniteCoreG_uv Γ g.aStar u v < 0 ↔ Γ < 0) := by
  have ha2 : 0 < g.aStar ^ 2 := pow_pos g.haStar_pos 2
  have hξ : rubanFiniteCoreXi g.aStar u v < 1 := by
    change (u ^ 2 + v ^ 2) / g.aStar ^ 2 < 1
    exact (div_lt_iff₀ ha2).2 (by simpa only [one_mul] using (show u ^ 2 + v ^ 2 < g.aStar ^ 2 from h))
  have hden := mul_pos Real.pi_pos ha2
  have hfac := rubanFiniteCoreFderiv_pos_of_lt_one hξ
  have hd : (u, v) ∈ openDisk g.a := g.supportDisk_subset_tubeDisk h
  have hrad : Real.sqrt (u ^ 2 + v ^ 2) ≤ g.a :=
    (Real.sqrt_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) g.a_pos.le).2 hd |>.le
  have hJ : 0 < rubanFiniteCoreJ g.R0 g.b (t, u, v) :=
    rubanTubularJacobianAngular_pos g.hR0 g.hb_lo g.hb_hi g.a_pos.le g.a_lt_reach hrad
  have hGpos : 0 < rubanFiniteCoreG_uv Γ g.aStar u v ↔ 0 < Γ := by
    unfold rubanFiniteCoreG_uv rubanFiniteCoreG
    rw [mul_pos_iff_of_pos_right hfac, div_pos_iff_of_pos_right hden]
  have hGneg : rubanFiniteCoreG_uv Γ g.aStar u v < 0 ↔ Γ < 0 := by
    unfold rubanFiniteCoreG_uv rubanFiniteCoreG
    rw [mul_neg_iff, div_neg_iff, div_pos_iff_of_pos_right hden]
    simp [hfac, hden, hfac.le.not_gt, hden.le.not_gt]
  constructor
  · exact (div_pos_iff_of_pos_left hJ).trans hGpos
  · rw [div_neg_iff]
    simp [hJ, hJ.le.not_gt, hGneg]

end SST.FiniteCore
