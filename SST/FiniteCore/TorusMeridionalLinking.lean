import SST.FiniteCore.TorusSelfLinkingIncrement

/-! The native meridian links once for all positive coprime windings.
Near the outer equator the two transverse coordinates have compatible signs.
Away from it, a compact axial gap separates a sufficiently small meridian from
the entire straight-line deformation to a round circle. -/

namespace SST.FiniteCore

open ThinTube Set
open scoped ContDiff InnerProductSpace

noncomputable section

private theorem radius_factor_pos {b x : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    0 < 1 + b * Real.cos x := by
  linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hb.le]

private theorem center_x_lt {p q : ℕ} (hpq : p.Coprime q) (hp : p ≠ 0) (hq : q ≠ 0)
    {R b t : ℝ} (hR : 0 < R) (hb : 0 < b) (hb1 : b < 1)
    (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    torusCenterline p q R b t 0 < R * (1 + b) := by
  rw [torusCenterline_apply_zero]
  apply mul_lt_mul_of_pos_left _ hR
  have hr : 0 < 1 + b * Real.cos ((q : ℝ) * t) := radius_factor_pos hb hb1
  have hqle := mul_le_mul_of_nonneg_left (Real.cos_le_one ((q : ℝ) * t)) hb.le
  rcases (Real.cos_le_one ((p : ℝ) * t)).lt_or_eq with hcos | hcos
  · exact (mul_lt_mul_of_pos_left hcos hr).trans_le (by linarith)
  · rw [hcos, mul_one]
    rcases (Real.cos_le_one ((q : ℝ) * t)).lt_or_eq with hqcos | hqcos
    · linarith [mul_lt_mul_of_pos_left hqcos hb]
    · exact (torusFlat_outer_equator_params hpq hp hq hcos hqcos ht ht').elim

private theorem center_circle_gap {p q : ℕ} (hpq : p.Coprime q) (hp : p ≠ 0) (hq : q ≠ 0)
    {R b a : ℝ} (hR : 0 < R) (hb : 0 < b) (hb1 : b < 1) (ha : 0 < a)
    (haπ : a ≤ Real.pi) :
    ∃ g > 0, ∀ t ∈ Icc (-Real.pi) Real.pi, a ≤ |t| →
      torusCenterline p q R b t 0 ≤ R * (1 + b) - g ∧
        torusCirc 1 (R * (1 + b) - 1) 1 t 0 ≤ R * (1 + b) - g := by
  let P := R * (1 + b)
  let gap (t : ℝ) := min (P - torusCenterline p q R b t 0) (1 - Real.cos t)
  have hcont : Continuous gap :=
    (continuous_const.sub ((EuclideanSpace.proj 0).continuous.comp
      (torusCenterline_smooth p q R b).continuous)).min (continuous_const.sub Real.continuous_cos)
  let K := Icc (-Real.pi) Real.pi ∩ {t : ℝ | a ≤ |t|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hne : K.Nonempty := ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩,
    by simpa [abs_of_pos Real.pi_pos] using haπ⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < |x| := ha.trans_le hx.2
  have hxπ : |x| ≤ Real.pi := abs_le.mpr hx.1
  have hcos₁ : ∀ k : ℝ, Real.cos (k * |x|) = Real.cos (k * x) := by
    intro k
    rcases le_total 0 x with hx' | hx'
    · rw [abs_of_nonneg hx']
    · rw [abs_of_nonpos hx', mul_neg, Real.cos_neg]
  have hc := center_x_lt hpq hp hq hR hb hb1 hpos (by linarith [Real.pi_pos] : |x| < 2 * Real.pi)
  rw [torusCenterline_apply_zero, hcos₁, hcos₁, ← torusCenterline_apply_zero] at hc
  have hcirc := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hxπ⟩ hpos
  rw [Real.cos_zero, ← one_mul |x|, hcos₁, one_mul] at hcirc
  refine ⟨gap x, lt_min (sub_pos.mpr hc) (sub_pos.mpr hcirc), ?_⟩
  intro t ht hat
  have h := hmin (show t ∈ K from ⟨ht, hat⟩)
  have h₁ := h.trans (min_le_left (P - torusCenterline p q R b t 0) (1 - Real.cos t))
  have h₂ := h.trans (min_le_right (P - torusCenterline p q R b t 0) (1 - Real.cos t))
  constructor
  · linarith
  · simp [torusCirc, vec3_apply_zero, ← show P = R * (1 + b) from rfl]
    linarith

private theorem mix_pos {l x y : ℝ} (hl : l ∈ Icc 0 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - l) * x + l * y := by
  by_cases h : l = 0
  · simpa [h] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl.2) hx.le)
      (mul_pos (lt_of_le_of_ne hl.1 (Ne.symm h)) hy)

private theorem sin_mul_label_pos {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0)
    (hkt : k * |t| < Real.pi) : 0 < Real.sin (k * t) * t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [abs_of_neg h, mul_neg] at hkt
    have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (mul_neg_of_pos_of_neg hk h)) hkt
    rw [Real.sin_neg] at hs
    exact mul_pos_of_neg_of_neg (neg_pos.mp hs) h
  · rw [abs_of_pos h] at hkt
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk h) hkt) h

private theorem meridian_family_separated {p q : ℕ} {R b a g ε : ℝ}
    (hp : (0 : ℝ) < p) (hq : (0 : ℝ) < q) (hR : 0 < R) (hb : 0 < b) (hb1 : b < 1)
    (haπ : a ≤ Real.pi) (hpa : (p : ℝ) * a ≤ Real.pi) (hqa : (q : ℝ) * a ≤ Real.pi)
    (hgap : ∀ t ∈ Icc (-Real.pi) Real.pi, a ≤ |t| →
      torusCenterline p q R b t 0 ≤ R * (1 + b) - g ∧
        torusCirc 1 (R * (1 + b) - 1) 1 t 0 ≤ R * (1 + b) - g)
    (hε : 0 < ε) (hεg : ε < g) {l y z t s : ℝ} (hl : l ∈ Icc 0 1)
    (hy : 0 ≤ y) (hz : z < 0) (ht : t ∈ Icc (-Real.pi) Real.pi) :
    (1 - l) • torusCenterline p q R b t + l • torusCirc 1 (R * (1 + b) - 1) 1 t ≠
      merid3 (R * (1 + b)) ε y z s := by
  intro heq
  have hw : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
  have hx := congrArg (fun v : Space => v 0) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, merid3, vec3_apply_zero] at hx
  by_cases hfar : a ≤ |t|
  · obtain ⟨hc, hd⟩ := hgap t ht hfar
    linarith [mul_le_mul_of_nonneg_left hc hw, mul_le_mul_of_nonneg_left hd hl.1,
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * Real.pi * s)) hε.le]
  have h₁ := congrArg (fun v : Space => v 1) heq
  have h₂ := congrArg (fun v : Space => v 2) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, merid3, vec3_apply_one,
    torusCenterline_apply_one, torusCirc, Nat.cast_one, one_mul] at h₁
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, merid3, vec3_apply_two,
    torusCenterline_apply_two, torusCirc, mul_zero, add_zero] at h₂
  by_cases ht0 : t = 0
  · subst t
    simp only [torusCenterline_apply_zero, torusCirc, vec3_apply_zero, mul_zero,
      Real.cos_zero, mul_one, sub_add_cancel] at hx
    simp only [mul_zero, Real.sin_zero] at h₂
    have hc : Real.cos (2 * Real.pi * s) = 0 := by
      exact (mul_eq_zero.mp (show ε * Real.cos (2 * Real.pi * s) = 0 by linarith)).resolve_left hε.ne'
    have hs : Real.sin (2 * Real.pi * s) = 0 := by
      exact (mul_eq_zero.mp h₂.symm).resolve_left (mul_ne_zero hε.ne' hz.ne)
    simpa [hs, hc] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  · have hnear := lt_of_not_ge hfar
    have hpy := sin_mul_label_pos hp ht0 ((mul_lt_mul_of_pos_left hnear hp).trans_le hpa)
    have hqz := sin_mul_label_pos hq ht0 ((mul_lt_mul_of_pos_left hnear hq).trans_le hqa)
    have hcy := sin_mul_label_pos one_pos ht0 (by linarith)
    simp only [one_mul] at hcy
    have hρ : 0 < 1 + b * Real.cos ((q : ℝ) * t) := radius_factor_pos hb hb1
    have hy' := mix_pos hl (mul_pos (mul_pos hR hρ) hpy) hcy
    have hz' := mul_nonneg hw (mul_nonneg (mul_nonneg hR.le hb.le) hqz.le)
    have hY : 0 < ε * y * Real.sin (2 * Real.pi * s) * t := by nlinarith only [hy', congrArg (· * t) h₁]
    have hZ : 0 ≤ ε * z * Real.sin (2 * Real.pi * s) * t := by nlinarith only [hz', congrArg (· * t) h₂]
    linarith [mul_neg_of_neg_of_pos hz hY, mul_nonneg hy hZ]

private theorem circle_periodic (c : ℝ) :
    Function.Periodic (torusCirc 1 c 1) (2 * Real.pi) := by
  intro t
  simp [torusCirc, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At every sufficiently small positive width, the native oriented meridian has
actual Gauss linking `+1` with the centerline. Both windings can have either parity. -/
theorem torusMeridian_linking_eq_one {p q : ℕ} (hpq : p.Coprime q) (hp : p ≠ 0) (hq : q ≠ 0)
    {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (hb1 : b < 1) :
    ∃ a > 0, ∀ ε ∈ Ioo 0 a,
      gaussLinking (torusAngularCore p q R b) (torusMeridianCore p q R b ε) = 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  let a := Real.pi / ((p : ℝ) + q + 1)
  have hden : 0 < (p : ℝ) + q + 1 := by positivity
  have ha : 0 < a := div_pos Real.pi_pos hden
  have haπ : a ≤ Real.pi := (div_le_iff₀ hden).mpr (by nlinarith [Real.pi_pos])
  have hpa : (p : ℝ) * a ≤ Real.pi := by
    rw [show (p : ℝ) * a = (p * Real.pi) / ((p : ℝ) + q + 1) by simp [a, mul_div_assoc]]
    exact (div_le_iff₀ hden).mpr (by nlinarith [Real.pi_pos])
  have hqa : (q : ℝ) * a ≤ Real.pi := by
    rw [show (q : ℝ) * a = (q * Real.pi) / ((p : ℝ) + q + 1) by simp [a, mul_div_assoc]]
    exact (div_le_iff₀ hden).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨g, hg, hgap⟩ := center_circle_gap hpq hp hq hR hb hb1 ha haπ
  refine ⟨min g 1, lt_min hg one_pos, ?_⟩
  intro ε hε
  have hεg := hε.2.trans_le (min_le_left g 1)
  have hε2 : ε ∈ Ioo 0 (2 * (1 : ℝ)) := ⟨hε.1, by linarith [hε.2.trans_le (min_le_right g 1)]⟩
  let P := R * (1 + b)
  let blend := Real.smoothTransition
  let Y (u : ℝ) := (1 - blend u) * torusMeridianDirY p q b
  let Z (u : ℝ) := (1 - blend u) * torusMeridianDirZ p q b - blend u
  let F (u t : ℝ) := (1 - blend u) • torusCenterline p q R b t + blend u • torusCirc 1 (P - 1) 1 t
  let V (u t : ℝ) := (1 - blend u) • torusCenterlineVelocity p q R b t +
    blend u • torusCircVel 1 (P - 1) 1 t
  have hBlend (u : ℝ) : blend u ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hY (u : ℝ) : 0 ≤ Y u := by
    have hs := torusCenterlineSpeed_pos (Nat.cast_ne_zero.mpr hq) hb.ne' (p : ℝ) 0
    exact mul_nonneg (sub_nonneg.mpr (hBlend u).2) (div_nonneg (mul_nonneg hq0.le hb.le) hs.le)
  have hZ (u : ℝ) : Z u < 0 := by
    have hz := (torusMeridianDirZ_bounds hp0 hq0 hb).2
    have hh := mix_pos (hBlend u) (neg_pos.mpr hz) (show (0 : ℝ) < 1 by norm_num)
    dsimp [Z]
    linarith
  have hFc (u : ℝ) : Function.Periodic (F u) (2 * Real.pi) := by
    intro t
    simp only [F, torusCenterline_periodic p q R b t, circle_periodic (P - 1) t]
  have hsep (u t s : ℝ) : F u t ≠ merid3 P ε (Y u) (Z u) s := by
    obtain ⟨t', ht', heq⟩ := exists_rep_Ioc_at (hFc u) (-Real.pi) t
    rw [← heq]
    have ht'' : t' ∈ Icc (-Real.pi) Real.pi := ⟨ht'.1.le, by linarith [ht'.2]⟩
    exact meridian_family_separated hp0 hq0 hR hb hb1 haπ hpa hqa hgap hε.1 hεg
      (hBlend u) (hY u) (hZ u) ht''
  have hD (u t : ℝ) : HasDerivAt (F u) (V u t) t :=
    ((hasDerivAt_torusCenterline p q R b t).const_smul (1 - blend u)).add
      ((hasDerivAt_torusCirc 1 (P - 1) 1 t).const_smul (blend u))
  have hV (u : ℝ) : Continuous (V u) := by
    have hC : Continuous (torusCenterlineVelocity p q R b) := by
      rw [← show deriv (torusCenterline p q R b) = torusCenterlineVelocity p q R b from
        funext fun t => (hasDerivAt_torusCenterline p q R b t).deriv]
      exact (torusCenterline_smooth p q R b).continuous_deriv (by simp)
    exact (hC.const_smul (1 - blend u)).add
      ((continuous_torusCircVel 1 (P - 1) 1).const_smul (blend u))
  have hBlends : ContDiff ℝ 2 (fun w : ℝ × ℝ => blend w.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hFs : ContDiff ℝ 2 (fun w : ℝ × ℝ => F w.1 w.2) := by
    have hRound : ContDiff ℝ 2 (fun w : ℝ × ℝ => torusCirc 1 (P - 1) 1 w.2) := by
      unfold torusCirc
      exact contDiff_vec3 (by fun_prop) (by fun_prop) contDiff_const
    exact ((contDiff_const.sub hBlends).smul
      (((torusCenterline_smooth p q R b).of_le (by simp)).comp contDiff_snd)).add
      (hBlends.smul hRound)
  have hMs : ContDiff ℝ 2 (fun w : ℝ × ℝ => merid3 P ε (Y w.1) (Z w.1) w.2) := by
    have hYs : ContDiff ℝ 2 (fun w : ℝ × ℝ => Y w.1) :=
      (contDiff_const.sub hBlends).mul contDiff_const
    have hZs : ContDiff ℝ 2 (fun w : ℝ × ℝ => Z w.1) :=
      ((contDiff_const.sub hBlends).mul contDiff_const).sub hBlends
    unfold merid3
    exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hClosed (u : ℝ) : F u 0 = F u (2 * Real.pi) := (hFc u).eq.symm
  have hHom := gaussLinking_eq_of_family (Φ := F) (Φ' := V)
    (Ψ := fun u => merid3 P ε (Y u) (Z u)) (Ψ' := fun u => meridVel3 ε (Y u) (Z u))
    (hd := hD) (hc := hV) (he := fun u => hasDerivAt_merid3 P ε (Y u) (Z u))
    (hc' := fun u => continuous_meridVel3 ε (Y u) (Z u))
    (hcl := hClosed) (hcl' := fun u => merid3_closed P ε (Y u) (Z u)) hFs hMs
    isOpen_univ isPreconnected_univ (fun u _ t _ s _ => hsep u _ _) (mem_univ (0 : ℝ))
    (mem_univ (1 : ℝ))
  let D := meridCore P ε 0 (-1)
  let E := mkCore (torusCirc 1 (P - 1) 1) (torusCircVel 1 (P - 1) 1)
    (hasDerivAt_torusCirc 1 (P - 1) 1) (continuous_torusCircVel 1 (P - 1) 1)
    0 (2 * Real.pi) (circle_periodic (P - 1)).eq.symm
  have hEq : gaussLinking E D =
      gaussLinking (torusAngularCore p q R b) (torusMeridianCore p q R b ε) := by
    convert hHom using 1 <;> apply gaussLinking_congr <;> funext t <;>
      simp [E, D, F, V, Y, Z, blend, P, torusAngularCore, torusMeridianCore, meridCore,
        mkCore_position, mkCore_tangent, Real.smoothTransition.zero, Real.smoothTransition.one]
  rw [← hEq]
  have hPerV : Function.Periodic (torusCircVel 1 (P - 1) 1) (2 * Real.pi) := by
    intro t
    simp [torusCircVel, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hSepFinal (t s : ℝ) : torusCirc 1 (P - 1) 1 t ≠ merid3 P ε 0 (-1) s := by
    simpa [F, Y, Z, blend, Real.smoothTransition.one] using hsep 1 t s
  have hshift : gaussLinking E D = gaussLinking (torusCircCore 1 (P - 1) 1 one_ne_zero) D := by
    unfold E D torusCircCore meridCore
    exact gaussLinking_mkCore_periodic_shift (circle_periodic (P - 1)) hPerV
      (by ring) (by norm_num; ring) hSepFinal
  rw [hshift]
  simpa only [sub_add_cancel, D] using
    (torusCircCore_meridian_linking_width (p := 1) (c := P - 1) one_ne_zero one_pos hε2)

/-- A single positive width bound works for every integer winding. -/
theorem torusWoundRibbon_selfLinking_eq_m_sub_pq {p q : ℕ} (hpq : p.Coprime q)
    (hp : p ≠ 0) (hq : q ≠ 0) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (hb1 : b < 1) :
    ∃ a > 0, ∀ (m : ℤ), ∀ ε ∈ Ioo 0 a,
      (torusWoundRibbon hpq hq hR hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩) m).selfLinking ε =
        (m : ℝ) - (p : ℝ) * (q : ℝ) := by
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  obtain ⟨a, ha, hmer⟩ := torusMeridian_linking_eq_one hpq hp hq hR hb hb1
  obtain ⟨aSep, haSep, hsep⟩ := torusCenterline_uniform_normal_separation hpq hq hR hb.ne' hbAbs
  refine ⟨min (min a aSep) (R * (1 - b)), lt_min (lt_min ha haSep) (by positivity), ?_⟩
  intro m ε hε
  have hεmin := hε.2.trans_le (min_le_left (min a aSep) (R * (1 - b)))
  have hSafe : ε ∈ Ioo 0 aSep := ⟨hε.1, hεmin.trans_le (min_le_right a aSep)⟩
  have hSmall : ε ∈ Ioo 0 a := ⟨hε.1, hεmin.trans_le (min_le_left a aSep)⟩
  have hNative := torusLk_native_eq_neg_mul hpq hq hR hb hb1 hε.1
    (hε.2.trans_le (min_le_right (min a aSep) (R * (1 - b))))
  have hMeridian := torusLk_meridian_eq_gaussLinking_meridianCore hpq hq hR hb hb1 hsep hSafe
  have hHom := torusLk_path_homotopy hpq hq hR hb.ne' hbAbs hsep hSafe m
    (x0 := fun t => t) (y0 := fun t => (m : ℝ) * t) (x1 := torusR1) (y1 := torusR2 m)
    contDiff_id (contDiff_const.mul contDiff_id) torusR1_contDiff (torusR2_contDiff m)
    rfl (by simp) torusR1_zero (torusR2_zero m) rfl (by ring) torusR1_two_pi (torusR2_two_pi m)
  have hSplit := hHom.symm.trans (torusLk_L_path hpq hq hR hb.ne' hbAbs hsep hSafe m)
  rw [torusWoundRibbon_selfLinking_eq_torusLk hpq hq hR hb hb1 m hsep hSafe,
    hSplit, hNative, hMeridian, hmer ε hSmall]
  ring

/-- T015 applied to a coherently realized wound torus tube of arbitrary positive
coprime windings. The coherent tube and the thin-tube realization are hypotheses. -/
theorem torus_total_helicity_eq_m_sub_pq {p q : ℕ} (hpq : p.Coprime q) (hp : p ≠ 0)
    (hq : q ≠ 0) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (hb1 : b < 1) :
    ∃ a > 0, ∀ (m : ℤ) {u : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
      {T : Tube} {P : Profile} {Γ ε width : ℝ}, width ∈ Ioo 0 a →
      SelfRealization u region t T P Γ ε → (∀ x : Space, P.measure {x} = 0) →
      CoherentRibbon T P
        (torusWoundRibbon hpq hq hR hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩) m) ε width →
      Helicity.total u region t = Γ ^ 2 * ((m : ℝ) - (p : ℝ) * (q : ℝ)) := by
  obtain ⟨a, ha, hSL⟩ := torusWoundRibbon_selfLinking_eq_m_sub_pq hpq hp hq hR hb hb1
  refine ⟨a, ha, ?_⟩
  intro m u region t T P Γ ε width hw hReal hP hCoherent
  rw [total_eq_ribbonSelfHelicity hReal hP hCoherent, hSL m width hw]

end

end SST.FiniteCore
