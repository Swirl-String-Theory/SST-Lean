import SST.FiniteCore.RubanMeridionalTools
import SST.FiniteCore.RubanMeridionalFlatten
import SST.FiniteCore.TorusRibbon
import SST.Vorticity.SelfHelicity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! T056: the native outward push-off and actual Gauss-linking deformation. -/

namespace SST.FiniteCore

open ThinTube MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Matrix Topology

noncomputable section

private theorem position_vec3 (p q R0 b t : ℝ) :
    torusCenterline p q R0 b t =
      vec3 (R0 * (1 + b * Real.cos (q * t)) * Real.cos (p * t))
        (R0 * (1 + b * Real.cos (q * t)) * Real.sin (p * t))
        (R0 * b * Real.sin (q * t)) := rfl

private theorem nativeNormal_vec3 (p q t : ℝ) :
    torusNativeNormal p q t =
      vec3 (Real.cos (q * t) * Real.cos (p * t)) (Real.cos (q * t) * Real.sin (p * t))
        (Real.sin (q * t)) := rfl

/-- The native outward offset is the torus curve at the expanded minor radius. -/
theorem torusNative_pushOff_position {R0 : ℝ} (hR0 : R0 ≠ 0) (p q b ε t : ℝ) :
    torusCenterline p q R0 b t + ε • torusNativeNormal p q t =
      torusCenterline p q R0 (b + ε / R0) t := by
  simp only [position_vec3, nativeNormal_vec3, vec3_smul, vec3_add, vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hR0] <;> ring

/-- At each regular parameter, the punctured nearby centerline misses the
entire affine normal plane. The neighborhood is independent of normal angle. -/
theorem torusCenterline_eventually_ne_normalPlane {q R0 b : ℝ}
    (hq : q ≠ 0) (hR0 : R0 ≠ 0) (hb : b ≠ 0) (p t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, ∀ n : EulerSpace3, ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n := by
  let v := torusCenterlineVelocity p q R0 b t
  have hv : v ≠ 0 := by
    simpa only [v, (hasDerivAt_torusCenterline p q R0 b t).deriv] using
      torusCenterline_deriv_ne_zero hq hR0 hb p t
  let f := fun s => ⟪torusCenterline p q R0 b s, v⟫_ℝ
  have hDeriv : HasDerivAt f ⟪v, v⟫_ℝ t := by
    simpa only [inner_zero_right, zero_add] using
      HasDerivAt.inner ℝ (hasDerivAt_torusCenterline p q R0 b t) (hasDerivAt_const t v)
  have hNe : ⟪v, v⟫_ℝ ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  filter_upwards [hDeriv.eventually_ne (c := f t) hNe] with s hs n hn hEq
  apply hs
  change ⟪torusCenterline p q R0 b s, v⟫_ℝ = ⟪torusCenterline p q R0 b t, v⟫_ℝ
  rw [hEq, inner_add_left, show ⟪n, v⟫_ℝ = 0 from hn, add_zero]

private theorem radialFactor_pos (x : ℝ) {a : ℝ} (ha : |a| < 1) :
    0 < 1 + a * Real.cos x := by
  have h := mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one x)
  rw [← abs_mul] at h
  linarith [neg_abs_le (a * Real.cos x)]

/-- Distinct nested minor radii in the embedded torus domain give disjoint curves. -/
theorem torusCenterline_ne_of_absAmplitude_lt {R0 a B : ℝ} (hR0 : 0 < R0)
    (ha : |a| < B) (hB : B < 1) (p q p' q' s t : ℝ) :
    torusCenterline p q R0 a s ≠ torusCenterline p' q' R0 B t := by
  intro heq
  have hBpos := (abs_nonneg a).trans_lt ha
  have hBabs : |B| < 1 := by rwa [abs_of_pos hBpos]
  let r := R0 * (1 + a * Real.cos (q * s))
  let r' := R0 * (1 + B * Real.cos (q' * t))
  have hr : 0 < r := mul_pos hR0 (radialFactor_pos _ (ha.trans hB))
  have hr' : 0 < r' := mul_pos hR0 (radialFactor_pos _ hBabs)
  rw [position_vec3, position_vec3, vec3_eq_iff] at heq
  have hCircle (m w : ℝ) :
      (m * Real.cos w) ^ 2 + (m * Real.sin w) ^ 2 = m ^ 2 := by
    linear_combination m ^ 2 * Real.sin_sq_add_cos_sq w
  have hRad : r = r' := (sq_eq_sq₀ hr.le hr'.le).mp <| by
    rw [← hCircle r (p * s), ← hCircle r' (p' * t), heq.1, heq.2.1]
  have hc : a * Real.cos (q * s) = B * Real.cos (q' * t) :=
    add_left_cancel (mul_left_cancel₀ hR0.ne' hRad)
  have hs : a * Real.sin (q * s) = B * Real.sin (q' * t) := by
    apply mul_left_cancel₀ hR0.ne'
    simpa only [mul_assoc] using heq.2.2
  have hSq : a ^ 2 = B ^ 2 := by rw [← hCircle a (q * s), hc, hs, hCircle B (q' * t)]
  have hlt : |a| ^ 2 < B ^ 2 := (sq_lt_sq₀ (abs_nonneg a) hBpos.le).mpr ha
  rw [sq_abs, hSq] at hlt
  exact (lt_irrefl _) hlt

private theorem torusVelocity_continuous (p q R0 b : ℝ) :
    Continuous (torusCenterlineVelocity p q R0 b) := by
  unfold torusCenterlineVelocity
  fun_prop

/-- A fixed regular embedded torus winding admits one positive width for
all nonzero normal displacements. The width is uniform in the label and
the normal direction. -/
theorem torusCenterline_uniform_normal_separation {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    ∃ ε₀ > 0, ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n := by
  let C := torusCenterline p q R0 b
  let V := torusCenterlineVelocity p q R0 b
  have hC (t : ℝ) : HasDerivAt C (V t) t := hasDerivAt_torusCenterline p q R0 b t
  have hCc : Continuous C := continuous_iff_continuousAt.mpr fun t => (hC t).continuousAt
  have hV : Continuous V := torusVelocity_continuous p q R0 b
  have hVne (t : ℝ) : V t ≠ 0 := by
    rw [← (hC t).deriv]
    exact torusCenterline_deriv_ne_zero (Nat.cast_ne_zero.mpr hq) hR0.ne' hb₀ p t
  have hPeriod : Function.Periodic C (2 * Real.pi) := torusCenterline_periodic p q R0 b
  have hVPeriod : Function.Periodic V (2 * Real.pi) := by
    intro t
    rw [← (hC (t + 2 * Real.pi)).deriv, ← (hC t).deriv, ← deriv_comp_add_const,
      funext hPeriod]
  have hPair : Function.Periodic (fun t => (C t, V t)) (2 * Real.pi) := by
    intro t
    change (C (t + 2 * Real.pi), V (t + 2 * Real.pi)) = (C t, V t)
    rw [hPeriod t, hVPeriod t]
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  obtain ⟨tmin, htmin, hmin⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi))).exists_isMinOn
      ⟨0, h0⟩ hV.norm.continuousOn
  let vmin := ‖V tmin‖
  have hvmin : 0 < vmin := norm_pos_iff.mpr (hVne tmin)
  have hnear : UniformContinuousOn V (Icc (-Real.pi) (3 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hV.continuousOn
  obtain ⟨η, hη, hηV⟩ := Metric.uniformContinuousOn_iff.mp hnear vmin hvmin
  let δ := min (η / 2) Real.pi
  have hδ : 0 < δ := lt_min (by positivity) hπ
  have hδπ : δ ≤ Real.pi := min_le_right _ _
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  -- The tangent projection is strictly increasing on a uniform neighborhood.
  have hMonotone (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi)) :
      StrictMonoOn (fun u => ⟪C u, V t⟫_ℝ) (Icc (t - δ) (t + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hCc.inner continuous_const).continuousOn
    intro u hu
    have huI := interior_subset hu
    have htWide : t ∈ Icc (-Real.pi) (3 * Real.pi) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have huWide : u ∈ Icc (-Real.pi) (3 * Real.pi) :=
      ⟨by linarith [ht.1, huI.1], by linarith [ht.2, huI.2]⟩
    have hdist : dist t u < η := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [huI.1, huI.2]
    have hdiff : ‖V t - V u‖ < ‖V t‖ :=
      (by simpa only [dist_eq_norm] using hηV t htWide u huWide hdist :
        ‖V t - V u‖ < vmin).trans_le (hmin ht)
    have herr := (real_inner_le_norm (V t - V u) (V t)).trans_lt
      (mul_lt_mul_of_pos_right hdiff (norm_pos_iff.mpr (hVne t)))
    rw [inner_sub_left, real_inner_self_eq_norm_sq, pow_two] at herr
    rw [((hC u).inner ℝ (hasDerivAt_const u (V t))).deriv, inner_zero_right, zero_add]
    linarith
  -- Away from that neighborhood, compactness gives a positive chord bound.
  let K := Icc (0 : ℝ) (2 * Real.pi) ×ˢ
    (Icc (-Real.pi) Real.pi ∩ {d | δ ≤ |d|})
  let chord (z : ℝ × ℝ) := ‖C (z.1 + z.2) - C z.1‖
  have hK : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs))
  have hKne : K.Nonempty := ⟨(0, Real.pi), h0,
    ⟨by linarith, le_rfl⟩, by simpa [abs_of_pos hπ] using hδπ⟩
  have hChord : Continuous chord :=
    ((hCc.comp (continuous_fst.add continuous_snd)).sub (hCc.comp continuous_fst)).norm
  obtain ⟨z, hz, hzmin⟩ := hK.exists_isMinOn hKne hChord.continuousOn
  have hzpos : 0 < chord z := by
    apply norm_pos_iff.mpr
    intro hzero
    obtain ⟨k, hk⟩ := torusCenterline_period_multiple hpq hR0 hb₀ hb (sub_eq_zero.mp hzero)
    have hcos : Real.cos z.2 = 1 := (Real.cos_eq_one_iff _).mpr ⟨k, by linarith⟩
    have hd0 := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hz.2.1.1]) (by linarith [hz.2.1.2])).mp hcos
    have hδzero : δ ≤ 0 := by simpa [hd0] using hz.2.2
    exact hδ.not_ge hδzero
  refine ⟨chord z, hzpos, ?_⟩
  intro s t n hn hnp hnsmall heq
  obtain ⟨t', ht', htEq⟩ := exists_rep_Ioc_at hPair 0 t
  obtain ⟨s', hs', hsEq⟩ := exists_rep_Ioc_at hPeriod (t' - Real.pi) s
  have hCeq : C t' = C t := congrArg Prod.fst htEq
  have hVeq : V t' = V t := congrArg Prod.snd htEq
  have heq' : C s' = C t' + n := by rwa [hsEq, hCeq]
  have htI : t' ∈ Icc 0 (2 * Real.pi) := ⟨ht'.1.le, by simpa using ht'.2⟩
  by_cases hd : |s' - t'| ≤ δ
  · have hsI : s' ∈ Icc (t' - δ) (t' + δ) :=
      ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩
    have htI' : t' ∈ Icc (t' - δ) (t' + δ) := ⟨by linarith, by linarith⟩
    have hproj : ⟪C s', V t'⟫_ℝ = ⟪C t', V t'⟫_ℝ := by
      rw [heq', inner_add_left, hVeq, hn, add_zero]
    have hst := (hMonotone t' htI).injOn hsI htI' hproj
    have hn0 : n = 0 := add_left_cancel (by simpa [hst] using heq'.symm : C t' + n = C t' + 0)
    simp [hn0] at hnp
  · have hk : (t', s' - t') ∈ K :=
      ⟨htI, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, (lt_of_not_ge hd).le⟩
    have hle : chord z ≤ ‖n‖ := (hzmin hk).trans_eq (by simp [chord, heq'])
    exact (not_lt_of_ge hle) hnsmall

/-- One positive interval of widths separates all smooth phase-framed torus
ribbons with this axis from their push-offs, uniformly in the winding. -/
theorem torus_rotated_ribbon_safe_width {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    ∃ a > 0, ∀ {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {m : ℤ}
      (hEnds : χ (2 * Real.pi) = χ 0 + (m : ℝ) * (2 * Real.pi)),
      let R := torusFramedRibbon hpq hq hR0 hb₀ hb hχ hEnds
      DisjointCoreMotion (fun _ => R.core) R.pushOff (Ioo 0 a) := by
  obtain ⟨a, ha, hsep⟩ := torusCenterline_uniform_normal_separation hpq hq hR0 hb₀ hb
  refine ⟨a, ha, ?_⟩
  intro χ hχ m hEnds
  let R := torusFramedRibbon hpq hq hR0 hb₀ hb hχ hEnds
  change DisjointCoreMotion (fun _ => R.core) R.pushOff (Ioo 0 a)
  intro ε hε
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, _, rfl⟩ ⟨t, ht, heq⟩
  let t' := 2 * Real.pi * t
  let N := torusPhaseNormal p q R0 b χ t'
  have hUnit : ‖N‖ = 1 := R.unit t ht
  have hOrth := R.orthogonal t ht
  change ⟪(2 * Real.pi) • deriv (torusCenterline p q R0 b) t', N⟫_ℝ = 0 at hOrth
  rw [(hasDerivAt_torusCenterline p q R0 b t').deriv, real_inner_smul_left] at hOrth
  have hTurn : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hNV : ⟪N, torusCenterlineVelocity p q R0 b t'⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hOrth).resolve_left hTurn
  have hNorm : ‖ε • N‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε.1.le, hUnit, mul_one]
  exact hsep ((2 * Real.pi) * s) t' (ε • N)
    (by rw [real_inner_smul_left, hNV, mul_zero])
    (by simpa only [hNorm] using hε.1) (by simpa only [hNorm] using hε.2) heq.symm

private theorem torusFramedRibbon_congr_phase {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {χ₀ χ₁ : ℝ → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₁ : ContDiff ℝ ∞ χ₁) {m : ℤ}
    (hEnd₀ : χ₀ (2 * Real.pi) = χ₀ 0 + (m : ℝ) * (2 * Real.pi))
    (hEnd₁ : χ₁ (2 * Real.pi) = χ₁ 0 + (m : ℝ) * (2 * Real.pi)) (h : χ₀ = χ₁) :
    torusFramedRibbon hpq hq hR0 hb₀ hb hχ₀ hEnd₀ =
      torusFramedRibbon hpq hq hR0 hb₀ hb hχ₁ hEnd₁ := by
  subst χ₁
  rfl

private theorem ribbon_selfLinking_eq_of_phase_and_width (R : ℝ → Ribbon) {a ε₀ ε₁ : ℝ}
    (hCore : ContDiff ℝ 2 (coreMotion fun u => (R u).core))
    (hNormal : ContDiff ℝ 2 (coreMotion fun u => (R u).normal))
    (hSafe : ∀ u, DisjointCoreMotion (fun _ => (R u).core) (R u).pushOff (Ioo 0 a))
    (hε₀ : ε₀ ∈ Ioo 0 a) (hε₁ : ε₁ ∈ Ioo 0 a) :
    (R 1).selfLinking ε₁ = (R 0).selfLinking ε₀ := by
  have hEdge : ContDiff ℝ 2 (coreMotion fun u => (R u).pushOff ε₀) :=
    hCore.add (hNormal.const_smul ε₀)
  have hDisjoint : DisjointCoreMotion (fun u => (R u).core) (fun u => (R u).pushOff ε₀) univ :=
    fun u _ => hSafe u ε₀ hε₀
  have hPhase : (R 1).selfLinking ε₀ = (R 0).selfLinking ε₀ :=
    gaussLinking_eq_of_smooth_deformation (C := fun u => (R u).core) (D := fun u => (R u).pushOff ε₀)
      (times := univ) (labels₁ := univ) (labels₂ := univ)
      isOpen_univ isPreconnected_univ isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
      hCore.contDiffOn hEdge.contDiffOn hDisjoint (mem_univ 0) (mem_univ 1)
  have hSlice : ContDiff ℝ 2 (fun s : ℝ => ((1 : ℝ), s)) :=
    contDiff_const.prodMk contDiff_id
  have hWidth := Ribbon.selfLinking_eq_of_widths (R 1) isOpen_Ioo (convex_Ioo 0 a).isPreconnected
    (hCore.comp hSlice) (hNormal.comp hSlice) (hSafe 1) hε₀ hε₁
  exact hWidth.trans hPhase

private theorem torusFramedRibbon_motion_smooth {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {ψ : ℝ → ℝ → ℝ} (hψ : ∀ u, ContDiff ℝ ∞ (ψ u)) {m : ℤ}
    (hEnds : ∀ u, ψ u (2 * Real.pi) = ψ u 0 + (m : ℝ) * (2 * Real.pi))
    (hJoint : ContDiff ℝ 2 (fun z : ℝ × ℝ => ψ z.1 (2 * Real.pi * z.2))) :
    let R u := torusFramedRibbon hpq hq hR0 hb₀ hb (hψ u) (hEnds u)
    ContDiff ℝ 2 (coreMotion fun u => (R u).core) ∧
      ContDiff ℝ 2 (coreMotion fun u => (R u).normal) := by
  let arg (z : ℝ × ℝ) := 2 * Real.pi * z.2
  have hArg : ContDiff ℝ 2 arg := contDiff_const.mul contDiff_snd
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ 2 (fun z => torusCenterline p q R0 b (arg z))
    exact ((torusCenterline_smooth p q R0 b).of_le (by simp)).comp hArg
  · change ContDiff ℝ 2 (fun z : ℝ × ℝ => torusPhaseNormal p q R0 b (ψ z.1) (arg z))
    unfold torusPhaseNormal rotatedNormal
    exact (hJoint.cos.smul (((torusNativeNormal_smooth p q).of_le (by simp)).comp hArg)).add
      (hJoint.sin.smul (((torusBinormal_smooth hR0 (Nat.cast_ne_zero.mpr hq) hb₀ p).of_le
        (by simp)).comp hArg))

/-- At sufficiently small widths, changing a smooth phase within the same
integer winding and changing the width both preserve actual Gauss linking. -/
theorem torusFramedRibbon_selfLinking_eq_of_same_winding {p q : ℕ}
    (hpq : p.Coprime q) (hq : q ≠ 0) {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    ∃ a > 0, ∀ {χ₀ χ₁ : ℝ → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₁ : ContDiff ℝ ∞ χ₁)
      {m : ℤ} (hEnd₀ : χ₀ (2 * Real.pi) = χ₀ 0 + (m : ℝ) * (2 * Real.pi))
      (hEnd₁ : χ₁ (2 * Real.pi) = χ₁ 0 + (m : ℝ) * (2 * Real.pi))
      {ε₀ ε₁ : ℝ} (_ : ε₀ ∈ Ioo 0 a) (_ : ε₁ ∈ Ioo 0 a),
      (torusFramedRibbon hpq hq hR0 hb₀ hb hχ₁ hEnd₁).selfLinking ε₁ =
        (torusFramedRibbon hpq hq hR0 hb₀ hb hχ₀ hEnd₀).selfLinking ε₀ := by
  obtain ⟨a, ha, hSafe⟩ := torus_rotated_ribbon_safe_width hpq hq hR0 hb₀ hb
  refine ⟨a, ha, ?_⟩
  intro χ₀ χ₁ hχ₀ hχ₁ m hEnd₀ hEnd₁ ε₀ ε₁ hε₀ hε₁
  let ψ (u t : ℝ) := (1 - u) * χ₀ t + u * χ₁ t
  have hψ (u : ℝ) : ContDiff ℝ ∞ (ψ u) :=
    (contDiff_const.mul hχ₀).add (contDiff_const.mul hχ₁)
  have hψEnds (u : ℝ) : ψ u (2 * Real.pi) = ψ u 0 + (m : ℝ) * (2 * Real.pi) := by
    simp only [ψ, hEnd₀, hEnd₁]
    ring
  let R (u : ℝ) := torusFramedRibbon hpq hq hR0 hb₀ hb (hψ u) (hψEnds u)
  have hArg : ContDiff ℝ 2 (fun z : ℝ × ℝ => (2 * Real.pi) * z.2) := contDiff_const.mul contDiff_snd
  have hψComp : ContDiff ℝ 2 (fun z : ℝ × ℝ => ψ z.1 ((2 * Real.pi) * z.2)) := by
    unfold ψ
    exact ((contDiff_const.sub contDiff_fst).mul ((hχ₀.of_le (by simp)).comp hArg)).add
      (contDiff_fst.mul ((hχ₁.of_le (by simp)).comp hArg))
  obtain ⟨hCore, hNormal⟩ := torusFramedRibbon_motion_smooth hpq hq hR0 hb₀ hb hψ hψEnds hψComp
  have hEq : (R 1).selfLinking ε₁ = (R 0).selfLinking ε₀ :=
    ribbon_selfLinking_eq_of_phase_and_width R hCore hNormal (fun u => hSafe (hψ u) (hψEnds u)) hε₀ hε₁
  have hR₀ : R 0 = torusFramedRibbon hpq hq hR0 hb₀ hb hχ₀ hEnd₀ :=
    torusFramedRibbon_congr_phase hpq hq hR0 hb₀ hb _ _ _ _ (by funext t; simp [ψ])
  have hR₁ : R 1 = torusFramedRibbon hpq hq hR0 hb₀ hb hχ₁ hEnd₁ :=
    torusFramedRibbon_congr_phase hpq hq hR0 hb₀ hb _ _ _ _ (by funext t; simp [ψ])
  rw [hR₀, hR₁] at hEq
  exact hEq

/-- The angular core retains the actual parametrization at zero amplitude. -/
def torusAngularCore (p q : ℕ) (R0 b : ℝ) : Core :=
  mkCore (torusCenterline p q R0 b) (torusCenterlineVelocity p q R0 b)
    (hasDerivAt_torusCenterline p q R0 b) (torusVelocity_continuous p q R0 b)
    0 (2 * Real.pi) (torusCenterline_periodic p q R0 b).eq.symm

private theorem angularCore_position (p q : ℕ) (R0 b s : ℝ) :
    (torusAngularCore p q R0 b).position s = torusCenterline p q R0 b ((2 * Real.pi) * s) := by
  simp [torusAngularCore]

private theorem coreMotion_torus_smooth (p q : ℕ) {scale amplitude : ℝ → ℝ}
    (hScale : ContDiff ℝ 2 scale) (hAmplitude : ContDiff ℝ 2 amplitude) :
    ContDiff ℝ 2 (coreMotion (fun u => torusAngularCore p q (scale u) (amplitude u))) := by
  change ContDiff ℝ 2 (fun z : ℝ × ℝ => (torusAngularCore p q (scale z.1) (amplitude z.1)).position z.2)
  simp_rw [angularCore_position]
  unfold torusCenterline
  fun_prop

/-- For the stated width the actual native push-off is disjoint from the core. -/
theorem torusNativeRibbon_pushOff_ne {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε : ℝ} (hR0 : 0 < R0) (hb : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) (s t : ℝ) :
    let R := torusNativeRibbon hpq hq hR0 hb.ne' (by rwa [abs_of_pos hb])
    R.core.position s ≠ (R.pushOff ε).position t := by
  change torusCenterline p q R0 b ((2 * Real.pi) * s) ≠
    torusCenterline p q R0 b ((2 * Real.pi) * t) + ε • torusNativeNormal p q ((2 * Real.pi) * t)
  rw [torusNative_pushOff_position hR0.ne']
  have hMinor := (div_lt_iff₀ hR0).mpr (show ε < (1 - b) * R0 by rwa [mul_comm])
  exact torusCenterline_ne_of_absAmplitude_lt hR0
    (by rw [abs_of_pos hb]; exact lt_add_of_pos_right _ (div_pos hε hR0))
    (by linarith) _ _ _ _ _ _

/-- Collapse the inner torus minor radius through actual separated cores. -/
theorem torusAngular_linking_eq_collapsed (p q : ℕ) {R0 b B : ℝ} (hR0 : 0 < R0)
    (hb : |b| < B) (hB : B < 1) :
    gaussLinking (torusAngularCore p q R0 b) (torusAngularCore p q R0 B) =
      gaussLinking (torusAngularCore p q R0 0) (torusAngularCore p q R0 B) := by
  have hD : DisjointCoreMotion (torusAngularCore p q R0) (fun _ => torusAngularCore p q R0 B)
      (Ioo (-B) B) := by
    intro a ha
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
    simp only [angularCore_position] at heq
    exact torusCenterline_ne_of_absAmplitude_lt hR0 (abs_lt.mpr ha) hB _ _ _ _ _ _ heq.symm
  have hBp := (abs_nonneg b).trans_lt hb
  exact gaussLinking_eq_of_smooth_deformation (C := torusAngularCore p q R0)
    (D := fun _ => torusAngularCore p q R0 B) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (coreMotion_torus_smooth p q contDiff_const contDiff_id).contDiffOn
    (coreMotion_torus_smooth p q contDiff_const contDiff_const).contDiffOn hD
    ⟨neg_lt_zero.mpr hBp, hBp⟩ (abs_lt.mp hb)

/-- Actual native ribbon self-linking is the Gauss integral of the collapsed pair. -/
theorem torusNativeRibbon_selfLinking_eq_collapsed {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε : ℝ} (hR0 : 0 < R0) (hb : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) :
    let R := torusNativeRibbon hpq hq hR0 hb.ne' (by rwa [abs_of_pos hb])
    R.selfLinking ε = gaussLinking (torusAngularCore p q R0 0)
      (torusAngularCore p q R0 (b + ε / R0)) := by
  let R := torusNativeRibbon hpq hq hR0 hb.ne' (by rwa [abs_of_pos hb])
  let B := b + ε / R0
  let C := torusAngularCore p q R0 b
  let D := torusAngularCore p q R0 B
  have hMinor := (div_lt_iff₀ hR0).mpr (show ε < (1 - b) * R0 by rwa [mul_comm])
  have hBb : |b| < B := by rw [abs_of_pos hb]; exact lt_add_of_pos_right _ (div_pos hε hR0)
  have hB : B < 1 := by dsimp [B]; linarith
  change gaussLinking R.core (R.pushOff ε) = gaussLinking (torusAngularCore p q R0 0) D
  refine Eq.trans ?_ (torusAngular_linking_eq_collapsed p q hR0 hBb hB)
  have hC : R.core.position = C.position := by
    funext s
    exact (angularCore_position p q R0 b s).symm
  have hD : (R.pushOff ε).position = D.position := by
    funext s
    exact (torusNative_pushOff_position hR0.ne' p q b ε ((2 * Real.pi) * s)).trans
      (angularCore_position p q R0 B s).symm
  unfold gaussLinking
  apply integral_congr_ae
  filter_upwards [ae_parameterSquare] with z hz
  have hdC := R.core.hasDerivAt z.1 hz.1
  have hdD := (R.pushOff ε).hasDerivAt z.2 hz.2
  rw [hC] at hdC
  rw [hD] at hdD
  simp only [coreKernel, hC, hD, hdC.unique (C.hasDerivAt z.1 hz.1),
    hdD.unique (D.hasDerivAt z.2 hz.2)]
  rfl

private theorem collapsedCircle_ne_outer (p q : ℕ) {R0 B s t : ℝ} (hR0 : 0 < R0)
    (hB : B ∈ Ioo (0 : ℝ) 2) :
    torusCenterline p q R0 0 s ≠ torusCenterline p q R0 B t := by
  intro heq
  simp only [position_vec3, vec3_eq_iff, mul_zero, zero_mul, add_zero, mul_one] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hsine : Real.sin (q * t) = 0 := by
    by_contra hn
    exact (mul_ne_zero (mul_ne_zero hR0.ne' hB.1.ne') hn) hz.symm
  have hcosSq : Real.cos (q * t) ^ 2 = 1 := by
    simpa [hsine] using Real.sin_sq_add_cos_sq (q * t)
  have hCircle (r u : ℝ) : (r * Real.cos u) ^ 2 + (r * Real.sin u) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq u
  have hx' := mul_left_cancel₀ hR0.ne' (by simpa only [mul_assoc] using hx)
  have hy' := mul_left_cancel₀ hR0.ne' (by simpa only [mul_assoc] using hy)
  have hRadius : (1 + B * Real.cos (q * t)) ^ 2 = 1 := by
    rw [← hCircle (1 + B * Real.cos (q * t)) (p * t), ← hx', ← hy']
    linarith [Real.sin_sq_add_cos_sq (p * s)]
  have hCos : Real.cos (q * t) - 1 = 0 ∨ Real.cos (q * t) + 1 = 0 :=
    mul_eq_zero.mp (by nlinarith [hcosSq])
  rcases hCos with h | h
  · rw [show Real.cos (q * t) = 1 by linarith] at hRadius
    nlinarith [hB.1, sq_nonneg B]
  · rw [show Real.cos (q * t) = -1 by linarith] at hRadius
    nlinarith [mul_pos hB.1 (sub_pos.mpr hB.2)]

private theorem collapsed_disjoint (p q : ℕ) {scale amplitude : ℝ → ℝ} {times : Set ℝ}
    (hScale : ∀ u ∈ times, 0 < scale u) (hAmp : ∀ u ∈ times, amplitude u ∈ Ioo (0 : ℝ) 2) :
    DisjointCoreMotion (fun u => torusAngularCore p q (scale u) 0)
      (fun u => torusAngularCore p q (scale u) (amplitude u)) times := by
  intro u hu
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
  simp only [angularCore_position] at heq
  exact collapsedCircle_ne_outer p q (hScale u hu) (hAmp u hu) heq.symm

private theorem collapsed_linking_eq_unit (p q : ℕ) {R0 B : ℝ}
    (hR0 : 0 < R0) (hB : B ∈ Ioo (0 : ℝ) 2) :
    gaussLinking (torusAngularCore p q R0 0) (torusAngularCore p q R0 B) =
      gaussLinking (torusAngularCore p q 1 0) (torusAngularCore p q 1 1) := by
  have hScale := gaussLinking_eq_of_smooth_deformation
    (C := fun u => torusAngularCore p q u 0) (D := fun u => torusAngularCore p q u B)
    (times := Ioi 0) isOpen_Ioi (convex_Ioi _).isPreconnected isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _)
    (coreMotion_torus_smooth p q contDiff_id contDiff_const).contDiffOn
    (coreMotion_torus_smooth p q contDiff_id contDiff_const).contDiffOn
    (collapsed_disjoint p q (fun u hu => hu) (fun _ _ => hB))
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show R0 ∈ Ioi 0 from hR0)
  have hAmplitude := gaussLinking_eq_of_smooth_deformation
    (C := fun _ => torusAngularCore p q 1 0) (D := fun u => torusAngularCore p q 1 u)
    (times := Ioo 0 2) isOpen_Ioo (convex_Ioo _ _).isPreconnected isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _)
    (coreMotion_torus_smooth p q contDiff_const contDiff_const).contDiffOn
    (coreMotion_torus_smooth p q contDiff_const contDiff_id).contDiffOn
    (collapsed_disjoint p q (fun _ _ => zero_lt_one) (fun _ hu => hu))
    (show (1 : ℝ) ∈ Ioo 0 2 by norm_num) hB
  exact hScale.trans hAmplitude

private def coveredCore (C : Core) (hPeriod : Function.Periodic C.position 1)
    (hDeriv : ∀ s, HasDerivAt C.position (C.tangent s) s) (n : ℕ) : Core where
  position s := C.position (n * s)
  tangent s := (n : ℝ) • C.tangent (n * s)
  continuous_position := C.continuous_position.comp (continuous_const.mul continuous_id)
  continuous_tangent := (C.continuous_tangent.comp
    (continuous_const.mul continuous_id : Continuous (fun s : ℝ => (n : ℝ) * s))).const_smul (n : ℝ)
  hasDerivAt s _ := (hDeriv _).scomp s (by simpa using (hasDerivAt_id' s).const_mul (n : ℝ))
  closed := by simpa using (hPeriod.nsmul_eq n).symm

private theorem hopfC_periodic : Function.Periodic Hopf.hopfC 1 := by
  intro s
  simp [Hopf.hopfC, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem hopfD_periodic : Function.Periodic Hopf.hopfD 1 := by
  intro t
  simp [Hopf.hopfD, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]


private def coveredCircle (p : ℕ) : Core :=
  coveredCore Hopf.hopfCoreC hopfC_periodic Hopf.hopfC_hasDerivAt p

private def coveredMeridian (q : ℕ) : Core :=
  coveredCore Hopf.hopfCoreD hopfD_periodic Hopf.hopfD_hasDerivAt q

private theorem gaussLinking_iterated {C D : Core} (h : Continuous (coreKernel C D)) :
    gaussLinking C D = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, coreKernel C D (s,t) := by
  change (∫ p, coreKernel C D p ∂parameterArea) = _
  rw [Hopf.parameterArea_eq_restrict_volume]
  exact Hopf.rectangle_integral_iterated zero_le_one zero_le_one h.continuousOn

private theorem gaussLinking_inner_first {C D : Core} (h : Continuous (coreKernel C D)) :
    gaussLinking C D = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, coreKernel C D (s,t) := by
  unfold gaussLinking
  rw [← integral_prod_swap (coreKernel C D)]
  change (∫ p, (fun q => coreKernel C D q.swap) p ∂parameterArea) = _
  rw [Hopf.parameterArea_eq_restrict_volume]
  exact Hopf.rectangle_integral_iterated zero_le_one zero_le_one (h.comp continuous_swap).continuousOn

private theorem integral_period_repeated (f : ℝ → ℝ) (hf : Continuous f)
    (hPeriod : Function.Periodic f 1) (n : ℕ) :
    (∫ s in (0 : ℝ)..1, (n : ℝ) * f (n * s)) = (n : ℝ) * ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_const_mul]
  change ((n : ℝ) • ∫ s in (0 : ℝ)..1, f ((n : ℝ) * s)) = (n : ℝ) * ∫ s in (0 : ℝ)..1, f s
  rw [intervalIntegral.smul_integral_comp_mul_left]
  simpa [zsmul_eq_mul] using hPeriod.intervalIntegral_add_zsmul_eq (n : ℤ) 0
    (fun s t => hf.intervalIntegrable s t)


private theorem covered_linking (p q : ℕ) :
    gaussLinking (coveredCircle p) (coveredMeridian q) = -(p : ℝ) * (q : ℝ) := by
  let K := coreKernel Hopf.hopfCoreC Hopf.hopfCoreD
  have hK : Continuous K := continuous_iff_continuousAt.mpr fun z =>
    continuousAt_coreKernel (fun h => Hopf.hopfDiff_ne_zero z.1 z.2 (sub_eq_zero.mpr h.symm))
  have hFirst (s t : ℝ) : K (s + 1,t) = K (s,t) := by
    simp [K, coreKernel, Hopf.hopfCoreC, Hopf.hopfC, Hopf.hopfCTangent,
      mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hSecond (s t : ℝ) : K (s,t + 1) = K (s,t) := by
    simp [K, coreKernel, Hopf.hopfCoreD, Hopf.hopfD, Hopf.hopfDTangent,
      mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hCover (z : ℝ × ℝ) : coreKernel (coveredCircle p) (coveredMeridian q) z =
      (p : ℝ) * (q : ℝ) * K (p * z.1, q * z.2) := by
    simpa [coveredCircle, coveredMeridian, coveredCore, coreKernel, K,
      Hopf.hopfCoreC, Hopf.hopfCoreD] using
      gaussKernel_smul_both (Hopf.hopfC (p * z.1)) (Hopf.hopfCTangent (p * z.1))
        (Hopf.hopfD (q * z.2)) (Hopf.hopfDTangent (q * z.2)) p q
  let row (s : ℝ) := ∫ t in (0 : ℝ)..1, K (s,t)
  have hRow : Continuous row :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => K (s,t)) hK 0 1
  have hRowPeriod : Function.Periodic row 1 := fun s => by simp only [row, hFirst]
  have hRowCover (s : ℝ) : (∫ t in (0 : ℝ)..1, (p : ℝ) * q * K (p * s,q * t)) =
      (p : ℝ) * (q * row (p * s)) := by
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul,
      integral_period_repeated (fun t => K (p * s,t))
        (hK.comp (continuous_const.prodMk continuous_id)) (hSecond (p * s)) q]
  have hCoveredCont : Continuous (coreKernel (coveredCircle p) (coveredMeridian q)) := by
    rw [funext hCover]
    exact continuous_const.mul (hK.comp (by fun_prop))
  have hMul : gaussLinking (coveredCircle p) (coveredMeridian q) =
      (p : ℝ) * q * gaussLinking Hopf.hopfCoreC Hopf.hopfCoreD := by
    rw [gaussLinking_iterated hCoveredCont, gaussLinking_iterated hK]
    simp_rw [hCover, hRowCover]
    change (∫ s in (0 : ℝ)..1, (p : ℝ) * (q * row (p * s))) =
      (p : ℝ) * q * ∫ s in (0 : ℝ)..1, row s
    simp_rw [show ∀ z : ℝ, (p : ℝ) * (q * z) = q * (p * z) from fun z => by ring]
    rw [intervalIntegral.integral_const_mul, integral_period_repeated row hRow hRowPeriod p]
    ring
  rw [hMul, Hopf.hopf_linking_eq_neg_one]
  ring

private def polarPosition (r z a : ℝ) : Space :=
  (r * Real.cos a) • Hopf.e0 + (r * Real.sin a) • Hopf.e1 + z • Hopf.e2

private def polarTangent (r dr dz azimuthRate a : ℝ) : Space :=
  (dr * Real.cos a - r * azimuthRate * Real.sin a) • Hopf.e0 +
    (dr * Real.sin a + r * azimuthRate * Real.cos a) • Hopf.e1 + dz • Hopf.e2

private def rowDenominator (r u : ℝ) : ℝ :=
  4 * Real.pi * (Real.sqrt (1 + 2 * r * (1 - Real.cos u))) ^ 3

private def meridianKernel (r z dr dz u : ℝ) : ℝ :=
  ((1 - r * Real.cos u) * dz + z * dr * Real.cos u) / rowDenominator r u

private def longitudeKernel (r z azimuthRate u : ℝ) : ℝ :=
  z * (r * azimuthRate * Real.sin u) / rowDenominator r u

/-- Separate the meridional derivative from the azimuthal derivative in the
oriented kernel, with the angular difference as the integration variable. -/
private theorem gaussKernel_polar (r z dr dz azimuthRate a v : ℝ) (hMinor : (1 - r) ^ 2 + z ^ 2 = 1) :
    gaussKernel (polarPosition 1 0 a) (polarTangent 1 0 0 1 a)
      (polarPosition r z v) (polarTangent r dr dz azimuthRate v) =
      meridianKernel r z dr dz (a - v) + longitudeKernel r z azimuthRate (a - v) := by
  have hNorm : ‖polarPosition 1 0 a - polarPosition r z v‖ ^ 2 =
      1 + 2 * r * (1 - Real.cos (a - v)) := by
    rw [Hopf.norm_sq_eq3, Real.cos_sub]
    simp [polarPosition, Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    linear_combination Real.sin_sq_add_cos_sq a + r ^ 2 * Real.sin_sq_add_cos_sq v + hMinor
  have hRoot : ‖polarPosition 1 0 a - polarPosition r z v‖ =
      Real.sqrt (1 + 2 * r * (1 - Real.cos (a - v))) := by
    rw [← hNorm, Real.sqrt_sq (norm_nonneg _)]
  rw [gaussKernel_eq_triple, hRoot, meridianKernel, longitudeKernel, rowDenominator, ← add_div]
  congr 1
  rw [Real.cos_sub, Real.sin_sub]
  simp only [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp [polarPosition, polarTangent, Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply]
  linear_combination dz * Real.sin_sq_add_cos_sq a

private theorem rowDenominator_ne_zero {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    rowDenominator r u ≠ 0 := by
  have hTerm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
    (sub_nonneg.mpr (Real.cos_le_one u))
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (pow_ne_zero _ (Real.sqrt_pos.mpr (by linarith)).ne')

private theorem angular_integral_repeated (f : ℝ → ℝ) (hf : Continuous f)
    (hPeriod : Function.Periodic f (2 * Real.pi)) (n : ℕ) (v : ℝ) :
    (∫ s in (0 : ℝ)..1, ((n : ℝ) * (2 * Real.pi)) * f ((n : ℝ) * (2 * Real.pi) * s - v)) =
      (n : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
  rw [intervalIntegral.integral_const_mul]
  change (((n : ℝ) * (2 * Real.pi)) • ∫ s in (0 : ℝ)..1,
      f ((n : ℝ) * (2 * Real.pi) * s - v)) = _
  rw [intervalIntegral.smul_integral_comp_mul_sub, mul_zero, mul_one, zero_sub]
  have hInt := hPeriod.intervalIntegral_add_zsmul_eq (n : ℤ) (-v)
    (fun s t => hf.intervalIntegrable s t)
  rw [hPeriod.intervalIntegral_add_eq (-v) 0] at hInt
  simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hInt

private theorem longitudeKernel_integral_zero (r z azimuthRate : ℝ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), longitudeKernel r z azimuthRate u) = 0 := by
  let g := longitudeKernel r z azimuthRate
  have hReflect : ∀ u, g (2 * Real.pi - u) = -g u := by
    intro u
    simp [g, longitudeKernel, rowDenominator, Real.sin_sub, Real.cos_sub,
      Real.cos_two_pi, Real.sin_two_pi, neg_div]
  have h := intervalIntegral.integral_comp_sub_left (f := g) (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  simp only [sub_self, sub_zero, hReflect, intervalIntegral.integral_neg] at h
  change (∫ u in (0 : ℝ)..(2 * Real.pi), g u) = 0
  linarith

private theorem gaussRow_rotate (p : ℕ) (r z dr dz azimuthRate v : ℝ) (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..1, ((p : ℝ) * (2 * Real.pi)) *
      (meridianKernel r z dr dz ((p : ℝ) * (2 * Real.pi) * s - v) +
        longitudeKernel r z azimuthRate ((p : ℝ) * (2 * Real.pi) * s - v))) =
    ∫ s in (0 : ℝ)..1, ((p : ℝ) * (2 * Real.pi)) * meridianKernel r z dr dz ((p : ℝ) * (2 * Real.pi) * s) := by
  let f := meridianKernel r z dr dz
  let g := longitudeKernel r z azimuthRate
  have hDen : Continuous (rowDenominator r) := by unfold rowDenominator; fun_prop
  have hf : Continuous f := by
    unfold f meridianKernel
    exact Continuous.div (by fun_prop) hDen (rowDenominator_ne_zero hr)
  have hg : Continuous g := by
    unfold g longitudeKernel
    exact Continuous.div (by fun_prop) hDen (rowDenominator_ne_zero hr)
  have hfp : Function.Periodic f (2 * Real.pi) := fun u => by
    simp [f, meridianKernel, rowDenominator, Real.cos_add_two_pi]
  have hgp : Function.Periodic g (2 * Real.pi) := fun u => by
    simp [g, longitudeKernel, rowDenominator, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsum : Function.Periodic (fun u => f u + g u) (2 * Real.pi) :=
    fun u => by simp only [hfp u, hgp u]
  have hBoth := angular_integral_repeated (fun u => f u + g u) (hf.add hg) hsum p v
  have hOnly := angular_integral_repeated f hf hfp p 0
  simp only [sub_zero] at hBoth hOnly
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    longitudeKernel_integral_zero, add_zero] at hBoth
  exact hBoth.trans hOnly.symm

private theorem polarTangent_smul (c r dr dz k a : ℝ) :
    c • polarTangent r dr dz k a = polarTangent r (c * dr) (c * dz) (c * k) a := by
  simp only [polarTangent, smul_add, smul_smul]
  congr 3 <;> ring


private theorem unitTorus_position (p q : ℕ) (B s : ℝ) :
    (torusAngularCore p q 1 B).position s =
      polarPosition (1 + B * Real.cos (q * ((2 * Real.pi) * s)))
        (B * Real.sin (q * ((2 * Real.pi) * s))) (p * ((2 * Real.pi) * s)) := by
  rw [angularCore_position, position_vec3]
  simp [vec3, polarPosition]

private theorem unitTorus_tangent (p q : ℕ) (B s : ℝ) :
    (torusAngularCore p q 1 B).tangent s =
      polarTangent (1 + B * Real.cos (q * ((2 * Real.pi) * s)))
        (-((q : ℝ) * (2 * Real.pi)) * B * Real.sin (q * ((2 * Real.pi) * s)))
        (((q : ℝ) * (2 * Real.pi)) * B * Real.cos (q * ((2 * Real.pi) * s)))
        ((p : ℝ) * (2 * Real.pi)) (p * ((2 * Real.pi) * s)) := by
  let u := (2 * Real.pi) * s
  have hVelocity : torusCenterlineVelocity p q 1 B u =
      polarTangent (1 + B * Real.cos (q * u)) (-q * B * Real.sin (q * u))
        (q * B * Real.cos (q * u)) p (p * u) := by
    let r := 1 + B * Real.cos (q * u)
    let dr := B * (-Real.sin (q * u) * q)
    change (1 * (dr * Real.cos (p * u) + r * (-Real.sin (p * u) * p))) • Hopf.e0 +
        (1 * (dr * Real.sin (p * u) + r * (Real.cos (p * u) * p))) • Hopf.e1 +
        (1 * (B * (Real.cos (q * u) * q))) • Hopf.e2 = _
    ext i
    fin_cases i <;> simp [r, dr, polarTangent, Hopf.e0, Hopf.e1, Hopf.e2,
      PiLp.add_apply, PiLp.smul_apply] <;> ring
  simp only [torusAngularCore, mkCore_tangent, sub_zero, zero_add]
  change (2 * Real.pi) • torusCenterlineVelocity p q 1 B u = _
  rw [hVelocity, polarTangent_smul]
  dsimp only [u]
  congr 1 <;> ring

private theorem hopfCircle_position (p : ℕ) (s : ℝ) : (coveredCircle p).position s =
    polarPosition 1 0 ((p : ℝ) * (2 * Real.pi) * s) := by
  change Hopf.hopfC ((p : ℝ) * s) = _
  unfold Hopf.hopfC
  rw [show 2 * Real.pi * ((p : ℝ) * s) = (p : ℝ) * (2 * Real.pi) * s by ring]
  simp [polarPosition]

private theorem hopfCircle_tangent (p : ℕ) (s : ℝ) : (coveredCircle p).tangent s =
    ((p : ℝ) * (2 * Real.pi)) • polarTangent 1 0 0 1 ((p : ℝ) * (2 * Real.pi) * s) := by
  change (p : ℝ) • Hopf.hopfCTangent (p * s) = _
  unfold Hopf.hopfCTangent polarTangent
  rw [show 2 * Real.pi * (p * s) = (p : ℝ) * (2 * Real.pi) * s by ring]
  ext i
  fin_cases i <;> simp [Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.smul_apply] <;> ring

private theorem hopfMeridian_position (q : ℕ) (t : ℝ) : (coveredMeridian q).position t =
    polarPosition (1 + Real.cos ((q : ℝ) * (2 * Real.pi) * t)) (Real.sin ((q : ℝ) * (2 * Real.pi) * t)) 0 := by
  change Hopf.hopfD ((q : ℝ) * t) = _
  unfold Hopf.hopfD
  rw [show 2 * Real.pi * (q * t) = (q : ℝ) * (2 * Real.pi) * t by ring]
  simp [polarPosition]

private theorem hopfMeridian_tangent (q : ℕ) (t : ℝ) : (coveredMeridian q).tangent t =
    polarTangent (1 + Real.cos ((q : ℝ) * (2 * Real.pi) * t))
      (-((q : ℝ) * (2 * Real.pi)) * Real.sin ((q : ℝ) * (2 * Real.pi) * t))
      (((q : ℝ) * (2 * Real.pi)) * Real.cos ((q : ℝ) * (2 * Real.pi) * t)) 0 0 := by
  change (q : ℝ) • Hopf.hopfDTangent (q * t) = _
  unfold Hopf.hopfDTangent polarTangent
  rw [show 2 * Real.pi * (q * t) = (q : ℝ) * (2 * Real.pi) * t by ring]
  ext i
  fin_cases i <;> simp [Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.smul_apply] <;> ring

private theorem collapsedUnit_position (p q : ℕ) (s : ℝ) : (torusAngularCore p q 1 0).position s =
    polarPosition 1 0 ((p : ℝ) * (2 * Real.pi) * s) := by
  simpa only [zero_mul, add_zero, ← mul_assoc] using unitTorus_position p q 0 s

private theorem collapsedUnit_tangent (p q : ℕ) (s : ℝ) : (torusAngularCore p q 1 0).tangent s =
    ((p : ℝ) * (2 * Real.pi)) • polarTangent 1 0 0 1 ((p : ℝ) * (2 * Real.pi) * s) := by
  rw [polarTangent_smul]
  simpa only [zero_mul, mul_zero, add_zero, mul_one, ← mul_assoc] using unitTorus_tangent p q 0 s

/-- Averaging each inner-circle row removes the longitudinal derivative and the
outer azimuthal phase. The remaining pair consists of the Hopf meridian traversed
q times and the major circle traversed p times, with their actual tangents. -/
private theorem collapsedUnit_linking_eq_hopfCovered (p q : ℕ) :
    gaussLinking (torusAngularCore p q 1 0) (torusAngularCore p q 1 1) =
      gaussLinking (coveredCircle p) (coveredMeridian q) := by
  have hRuban : Continuous (coreKernel (torusAngularCore p q 1 0) (torusAngularCore p q 1 1)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuousAt_coreKernel (collapsedCircle_ne_outer p q (by norm_num) (by norm_num))
  have hHopf : Continuous (coreKernel (coveredCircle p) (coveredMeridian q)) :=
    continuous_iff_continuousAt.mpr fun z => continuousAt_coreKernel fun heq =>
      Hopf.hopfDiff_ne_zero (p * z.1) (q * z.2) (sub_eq_zero.mpr heq.symm)
  rw [gaussLinking_inner_first hRuban, gaussLinking_inner_first hHopf]
  apply intervalIntegral.integral_congr
  intro t _
  let w := (q : ℝ) * (2 * Real.pi) * t
  let v := (p : ℝ) * (2 * Real.pi) * t
  let d := (p : ℝ) * (2 * Real.pi)
  let r := 1 + Real.cos w
  let z := Real.sin w
  let dr := -((q : ℝ) * (2 * Real.pi)) * Real.sin w
  let dz := ((q : ℝ) * (2 * Real.pi)) * Real.cos w
  have hMinor : (1 - r) ^ 2 + z ^ 2 = 1 := by
    dsimp [r, z]
    linear_combination Real.sin_sq_add_cos_sq w
  have hRadius : 0 ≤ r := by dsimp [r]; linarith [Real.neg_one_le_cos w]
  have hOutPos : (torusAngularCore p q 1 1).position t = polarPosition r z v := by
    simpa only [r, z, v, w, one_mul, ← mul_assoc] using unitTorus_position p q 1 t
  have hOutTan : (torusAngularCore p q 1 1).tangent t = polarTangent r dr dz d v := by
    simpa only [r, dr, dz, d, v, w, mul_one, one_mul, ← mul_assoc] using unitTorus_tangent p q 1 t
  have hRow (s : ℝ) : coreKernel (torusAngularCore p q 1 0) (torusAngularCore p q 1 1) (s,t) =
      d * (meridianKernel r z dr dz (d * s - v) + longitudeKernel r z d (d * s - v)) := by
    change gaussKernel ((torusAngularCore p q 1 0).position s) ((torusAngularCore p q 1 0).tangent s)
      ((torusAngularCore p q 1 1).position t) ((torusAngularCore p q 1 1).tangent t) = _
    rw [collapsedUnit_position p q, collapsedUnit_tangent p q, hOutPos, hOutTan, gaussKernel_smul_left,
      gaussKernel_polar _ _ _ _ _ _ _ hMinor]
  have hRowHopf (s : ℝ) : coreKernel (coveredCircle p) (coveredMeridian q) (s,t) =
      d * meridianKernel r z dr dz (d * s) := by
    change gaussKernel ((coveredCircle p).position s) ((coveredCircle p).tangent s)
      ((coveredMeridian q).position t) ((coveredMeridian q).tangent t) = _
    rw [hopfCircle_position p, hopfCircle_tangent p, hopfMeridian_position q, hopfMeridian_tangent q,
      gaussKernel_smul_left, gaussKernel_polar _ _ _ _ _ _ _ hMinor]
    simp [longitudeKernel, d, dr, dz, w, neg_mul]
  simp_rw [hRow, hRowHopf]
  exact gaussRow_rotate p r z dr dz d v hRadius


/-- The actual native outward Gauss self-linking is minus the product of winding numbers. -/
theorem torusNativeRibbon_selfLinking_eq_neg_mul {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε : ℝ} (hR0 : 0 < R0) (hb : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) :
    let R := torusNativeRibbon hpq hq hR0 hb.ne' (by rwa [abs_of_pos hb])
    R.selfLinking ε = -(p : ℝ) * (q : ℝ) := by
  have hB : b + ε / R0 ∈ Ioo (0 : ℝ) 2 := by
    refine ⟨add_pos hb (div_pos hε hR0), ?_⟩
    have h := (div_lt_iff₀ hR0).mpr (show ε < (1 - b) * R0 by rwa [mul_comm])
    linarith
  exact (torusNativeRibbon_selfLinking_eq_collapsed hpq hq hR0 hb hb1 hε hWidth).trans
    ((collapsed_linking_eq_unit p q hR0 hB).trans
      ((collapsedUnit_linking_eq_hopfCovered p q).trans (covered_linking p q)))

/-- Every smooth zero-winding phase has the actual native Gauss value at
all sufficiently small widths, even when the phase varies along the axis. -/
theorem torusFramedRibbon_selfLinking_eq_neg_mul_of_zero_winding
    {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0) {R0 b : ℝ}
    (hR0 : 0 < R0) (hb : 0 < b) (hb₁ : b < 1) :
    ∃ a > 0, ∀ {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hEnd : χ (2 * Real.pi) = χ 0)
      {ε : ℝ} (_ : ε ∈ Ioo 0 a),
      (torusFramedRibbon hpq hq hR0 hb.ne' (by rwa [abs_of_pos hb]) hχ (m := 0)
        (by simpa using hEnd)).selfLinking ε = -(p : ℝ) * (q : ℝ) := by
  have hbAbs : |b| < 1 := by rwa [abs_of_pos hb]
  obtain ⟨a, ha, hCompare⟩ := torusFramedRibbon_selfLinking_eq_of_same_winding hpq hq hR0 hb.ne' hbAbs
  refine ⟨min a (R0 * (1 - b)), lt_min ha (mul_pos hR0 (sub_pos.mpr hb₁)), ?_⟩
  intro χ hχ hEnd ε hε
  have hεa : ε ∈ Ioo 0 a := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have heq := hCompare (χ₀ := fun _ => 0) (χ₁ := χ) contDiff_const hχ (m := 0)
    (by simp) (by simpa using hEnd) hεa hεa
  rw [torusFramedRibbon_zero_eq_native] at heq
  exact heq.trans (torusNativeRibbon_selfLinking_eq_neg_mul hpq hq hR0 hb hb₁ hε.1
    (hε.2.trans_le (min_le_right _ _)))

/-- A separately realized coherent torus tube with a zero-winding phase
has helicity `-Γ²pq` at sufficiently small reference ribbon widths. -/
theorem torus_total_helicity_eq_neg_mul_of_zero_winding
    {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0) {R0 b : ℝ}
    (hR0 : 0 < R0) (hb : 0 < b) (hb₁ : b < 1) :
    ∃ a > 0, ∀ {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hEnd : χ (2 * Real.pi) = χ 0)
      {u : Velocity} {region : Set Helicity.Coordinates} {t : ℝ} {T : Tube} {P : Profile}
      {Γ ε width : ℝ} (_ : width ∈ Ioo 0 a),
      SelfRealization u region t T P Γ ε → (∀ x : Space, P.measure {x} = 0) →
      CoherentRibbon T P
        (torusFramedRibbon hpq hq hR0 hb.ne' (by rwa [abs_of_pos hb]) hχ (m := 0)
          (by simpa using hEnd)) ε width →
      Helicity.total u region t = Γ ^ 2 * (-(p : ℝ) * (q : ℝ)) := by
  obtain ⟨a, ha, hLink⟩ := torusFramedRibbon_selfLinking_eq_neg_mul_of_zero_winding hpq hq hR0 hb hb₁
  refine ⟨a, ha, ?_⟩
  intro χ hχ hEnd u region t T P Γ ε width hw hReal hP hCoherent
  rw [total_eq_ribbonSelfHelicity hReal hP hCoherent, hLink hχ hEnd hw]

end
end SST.FiniteCore
