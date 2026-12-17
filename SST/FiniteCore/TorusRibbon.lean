import SST.FiniteCore.RubanIntrinsicTwist
import SST.FiniteCore.TorusCenterline
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Actual torus ribbons, their angular twist integral, and smooth framing turns. -/

namespace SST.FiniteCore

open ThinTube MeasureTheory
open scoped ContDiff InnerProductSpace Interval

private theorem fullTurn_pos : 0 < 2 * Real.pi := by positivity

private noncomputable def angularCore {f : ℝ → EulerSpace3}
    (hEnds : f 0 = f (2 * Real.pi)) (hSmooth : ContDiff ℝ 1 f) : Core where
  position s := f ((2 * Real.pi) * s)
  tangent s := (2 * Real.pi) • deriv f ((2 * Real.pi) * s)
  continuous_position := hSmooth.continuous.comp (continuous_const.mul continuous_id)
  continuous_tangent := by
    have hScale : Continuous (fun x : ℝ => (2 * Real.pi) * x) :=
      continuous_const.mul continuous_id
    exact (hSmooth.continuous_deriv_one.comp hScale).const_smul (2 * Real.pi)
  hasDerivAt s _ := by
    have hScale : HasDerivAt (fun x : ℝ => (2 * Real.pi) * x) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
    exact (hSmooth.differentiable_one _).hasDerivAt.scomp s hScale
  closed := by simpa using hEnds

private theorem torusVelocity_norm {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0) (hb : b ≠ 0)
    (p t : ℝ) : ‖torusCenterlineVelocity p q R0 b t‖ = R0 * torusCenterlineSpeed p q b t := by
  have hspeed := torusCenterlineSpeed_pos hq hb p t
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_pos hR0 hspeed).le).mp
  rw [← (hasDerivAt_torusCenterline p q R0 b t).deriv, torusCenterline_deriv_norm_sq,
    mul_pow, torusCenterlineSpeed, Real.sq_sqrt (torusCenterlineSpeedSq_pos hq hb p t).le]

private noncomputable def torusRibbonWithNormal {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {normal : ℝ → EulerSpace3} (hEnds : normal 0 = normal (2 * Real.pi))
    (hSmooth : ContDiff ℝ ∞ normal) (hUnit : ∀ t, ‖normal t‖ = 1)
    (hOrth : ∀ t, ⟪torusUnitTangent p q R0 b t, normal t⟫_ℝ = 0) : Ribbon := by
  let C := angularCore (torusCenterline_periodic p q R0 b).eq.symm
    ((torusCenterline_smooth p q R0 b).of_le (by simp))
  let N := angularCore hEnds (hSmooth.of_le (by simp))
  refine ⟨C, N, ?_, ?_, ?_, ?_⟩
  · intro s _
    change (2 * Real.pi) • deriv (torusCenterline p q R0 b) ((2 * Real.pi) * s) ≠ 0
    exact smul_ne_zero fullTurn_pos.ne'
      (torusCenterline_deriv_ne_zero (Nat.cast_ne_zero.mpr hq) hR0.ne' hb₀ p ((2 * Real.pi) * s))
  · intro s _
    change ‖normal ((2 * Real.pi) * s)‖ = 1
    exact hUnit ((2 * Real.pi) * s)
  · intro s _
    let t := (2 * Real.pi) * s
    change ⟪(2 * Real.pi) • deriv (torusCenterline p q R0 b) t, normal t⟫_ℝ = 0
    have hv := hOrth t
    rw [torusUnitTangent, real_inner_smul_left] at hv
    have hspeed : 0 < R0 * torusCenterlineSpeed p q b t :=
      mul_pos hR0 (torusCenterlineSpeed_pos (Nat.cast_ne_zero.mpr hq) hb₀ p t)
    have hV := (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hspeed.ne')
    rw [(hasDerivAt_torusCenterline p q R0 b t).deriv, real_inner_smul_left, hV, mul_zero]
  · have hInj : Set.InjOn C.position (Set.Ico 0 1) := by
      intro s hs t ht heq
      have hLabel {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
          (2 * Real.pi) * x ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨mul_nonneg fullTurn_pos.le hx.1, by simpa using mul_lt_mul_of_pos_left hx.2 fullTurn_pos⟩
      exact mul_left_cancel₀ fullTurn_pos.ne' <|
        torusCenterline_injOn_period hpq hR0 hb₀ hb (hLabel hs) (hLabel ht) heq
    have hZero : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
    intro s hs t ht heq
    by_cases hsEnd : s = 1
    · subst s
      by_cases htEnd : t = 1
      · exact Or.inl htEnd.symm
      · rw [← C.closed] at heq
        exact Or.inr (Or.inr ⟨rfl, (hInj hZero ⟨ht.1, lt_of_le_of_ne ht.2 htEnd⟩ heq).symm⟩)
    · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hsEnd⟩
      by_cases htEnd : t = 1
      · subst t
        rw [← C.closed] at heq
        exact Or.inr (Or.inl ⟨hInj hs' hZero heq, rfl⟩)
      · exact Or.inl (hInj hs' ⟨ht.1, lt_of_le_of_ne ht.2 htEnd⟩ heq)

private theorem torusRibbonWithNormal_twistDensity {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {normal : ℝ → EulerSpace3} (hEnds : normal 0 = normal (2 * Real.pi))
    (hSmooth : ContDiff ℝ ∞ normal) (hUnit : ∀ t, ‖normal t‖ = 1)
    (hOrth : ∀ t, ⟪torusUnitTangent p q R0 b t, normal t⟫_ℝ = 0) (s : ℝ) :
    (torusRibbonWithNormal hpq hq hR0 hb₀ hb hEnds hSmooth hUnit hOrth).twistDensity s =
      ribbonTriple (torusUnitTangent p q R0 b ((2 * Real.pi) * s))
        (normal ((2 * Real.pi) * s)) (deriv normal ((2 * Real.pi) * s)) := by
  let t := (2 * Real.pi) * s
  let V := torusCenterlineVelocity p q R0 b t
  have hspeed : 0 < R0 * torusCenterlineSpeed p q b t :=
    mul_pos hR0 (torusCenterlineSpeed_pos (Nat.cast_ne_zero.mpr hq) hb₀ p t)
  have hV : ‖V‖ = R0 * torusCenterlineSpeed p q b t :=
    torusVelocity_norm hR0 (Nat.cast_ne_zero.mpr hq) hb₀ p t
  change ribbonTriple
      (‖(2 * Real.pi) • deriv (torusCenterline p q R0 b) t‖⁻¹ •
        ((2 * Real.pi) • deriv (torusCenterline p q R0 b) t))
      (normal t) ((2 * Real.pi) • deriv normal t) / (2 * Real.pi) = _
  rw [(hasDerivAt_torusCenterline p q R0 b t).deriv]
  change ribbonTriple (‖(2 * Real.pi) • V‖⁻¹ • ((2 * Real.pi) • V))
    (normal t) ((2 * Real.pi) • deriv normal t) / (2 * Real.pi) = _
  have hT : ‖(2 * Real.pi) • V‖⁻¹ • ((2 * Real.pi) • V) =
      torusUnitTangent p q R0 b t := by
    change _ = (R0 * torusCenterlineSpeed p q b t)⁻¹ • V
    rw [norm_smul, Real.norm_of_nonneg fullTurn_pos.le, hV, smul_smul]
    congr 1
    field_simp [fullTurn_pos.ne', hspeed.ne']
  rw [hT, ribbonTriple_eq_binormal_inner, real_inner_smul_right,
    ← ribbonTriple_eq_binormal_inner]
  exact mul_div_cancel_left₀ _ fullTurn_pos.ne'

/-- The native ribbon on the unit label interval for coprime torus windings. -/
noncomputable def torusNativeRibbon {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) : Ribbon :=
  torusRibbonWithNormal hpq hq hR0 hb₀ hb (torusNativeNormal_periodic p q).eq.symm
    (torusNativeNormal_smooth p q) (norm_torusNativeNormal p q)
    (torusUnitTangent_inner_normal p q R0 b)

/-- The native centerline and normal are smooth periodic lifts in the unit label. -/
theorem torusNativeRibbon_smooth_periodic {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    let R := torusNativeRibbon hpq hq hR0 hb₀ hb
    ContDiff ℝ ∞ R.core.position ∧ ContDiff ℝ ∞ R.normal.position ∧
      Function.Periodic R.core.position 1 ∧ Function.Periodic R.normal.position 1 := by
  have hScale : ContDiff ℝ ∞ (fun x : ℝ => (2 * Real.pi) * x) := by fun_prop
  refine ⟨(torusCenterline_smooth p q R0 b).comp hScale,
    (torusNativeNormal_smooth p q).comp hScale, ?_, ?_⟩
  · intro s
    change torusCenterline p q R0 b ((2 * Real.pi) * (s + 1)) =
      torusCenterline p q R0 b ((2 * Real.pi) * s)
    rw [mul_add, mul_one]
    exact torusCenterline_periodic p q R0 b _
  · intro s
    change torusNativeNormal p q ((2 * Real.pi) * (s + 1)) =
      torusNativeNormal p q ((2 * Real.pi) * s)
    rw [mul_add, mul_one]
    exact torusNativeNormal_periodic p q _

/-- The angular change of variables cancels the `2π` in the Ribbon density. -/
theorem torusNativeRibbon_twistDensity {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) (s : ℝ) :
    (torusNativeRibbon hpq hq hR0 hb₀ hb).twistDensity s =
      -(p * q : ℝ) / torusCenterlineSpeed p q b ((2 * Real.pi) * s) := by
  rw [torusNativeRibbon, torusRibbonWithNormal_twistDensity, ribbonTriple_eq_binormal_inner]
  simpa only [torusNativeBinormal, neg_mul] using
    torusNativeBinormal_inner_deriv_normal hR0 (Nat.cast_ne_zero.mpr hq) hb₀ p ((2 * Real.pi) * s)

private theorem torusSpeed_smooth {q b : ℝ} (hq : q ≠ 0) (hb₀ : b ≠ 0) (p : ℝ) :
    ContDiff ℝ ∞ (torusCenterlineSpeed p q b) := by
  have hs : ContDiff ℝ ∞ (torusCenterlineSpeedSq p q b) := by
    unfold torusCenterlineSpeedSq
    fun_prop
  exact hs.sqrt (fun t => (torusCenterlineSpeedSq_pos hq hb₀ p t).ne')

theorem torusNativeRibbon_twistDensity_continuous {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    Continuous (torusNativeRibbon hpq hq hR0 hb₀ hb).twistDensity := by
  rw [funext (torusNativeRibbon_twistDensity hpq hq hR0 hb₀ hb)]
  have hSpeed := (torusSpeed_smooth (Nat.cast_ne_zero.mpr hq) hb₀ p).continuous
  exact continuous_const.div (hSpeed.comp (continuous_const.mul continuous_id))
    (fun s => (torusCenterlineSpeed_pos (Nat.cast_ne_zero.mpr hq) hb₀ p _).ne')

theorem torusNativeRibbon_twistDensity_integrable {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    Integrable (torusNativeRibbon hpq hq hR0 hb₀ hb).twistDensity parameterMeasure :=
  (torusNativeRibbon_twistDensity_continuous hpq hq hR0 hb₀ hb).integrableOn_Icc

/-- Actual native ribbon twist equals the scale-free angular integral. -/
theorem torusNativeRibbon_twist_eq_integral {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    (torusNativeRibbon hpq hq hR0 hb₀ hb).twist = torusNativeTwistIntegral p q b := by
  unfold Ribbon.twist parameterMeasure parameterInterval
  simp_rw [torusNativeRibbon_twistDensity hpq hq hR0 hb₀ hb, div_eq_mul_inv]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t => (torusCenterlineSpeed p q b t)⁻¹)
      fullTurn_pos.ne']
  simp [torusNativeTwistIntegral, torusCenterlineSpeed, torusCenterlineSpeedSq,
    div_eq_mul_inv, mul_assoc]

/-- The native twist is invariant under changes of positive torus scale. -/
theorem torusNativeRibbon_twist_scale_invariant {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 R1 b : ℝ} (hR0 : 0 < R0) (hR1 : 0 < R1) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    (torusNativeRibbon hpq hq hR0 hb₀ hb).twist =
      (torusNativeRibbon hpq hq hR1 hb₀ hb).twist := by
  rw [torusNativeRibbon_twist_eq_integral, torusNativeRibbon_twist_eq_integral]

theorem torusBinormal_periodic (p q : ℕ) (R0 b : ℝ) :
    Function.Periodic (torusNativeBinormal p q R0 b) (2 * Real.pi) := by
  intro t
  have hVelocity : torusCenterlineVelocity p q R0 b (t + 2 * Real.pi) =
      torusCenterlineVelocity p q R0 b t := by
    rw [← (hasDerivAt_torusCenterline p q R0 b _).deriv,
      ← (hasDerivAt_torusCenterline p q R0 b t).deriv, ← deriv_comp_add_const,
      funext (torusCenterline_periodic p q R0 b)]
  have hArg : (q : ℝ) * (t + 2 * Real.pi) = q * t + (q : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  have hSpeed : torusCenterlineSpeed p q b (t + 2 * Real.pi) =
      torusCenterlineSpeed p q b t := by
    simp only [torusCenterlineSpeed, torusCenterlineSpeedSq, hArg, Real.cos_add_int_mul_two_pi]
  simp only [torusNativeBinormal, torusUnitTangent, hVelocity, hSpeed,
    torusNativeNormal_periodic p q t]

theorem torusBinormal_smooth {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0) (hb₀ : b ≠ 0)
    (p : ℝ) : ContDiff ℝ ∞ (torusNativeBinormal p q R0 b) := by
  have hVelocity : ContDiff ℝ ∞ (torusCenterlineVelocity p q R0 b) := by
    rw [← funext (fun t => (hasDerivAt_torusCenterline p q R0 b t).deriv)]
    exact (contDiff_infty_iff_deriv.mp (torusCenterline_smooth p q R0 b)).2
  have hScale : ContDiff ℝ ∞ (fun t => (R0 * torusCenterlineSpeed p q b t)⁻¹) :=
    ((contDiff_const (c := R0)).mul (torusSpeed_smooth hq hb₀ p)).inv
      (fun t => (mul_pos hR0 (torusCenterlineSpeed_pos hq hb₀ p t)).ne')
  exact euclidCross_contDiff.comp
    ((hScale.smul hVelocity).prodMk (torusNativeNormal_smooth p q))

/-- Rotate the native normal around the tangent by the given angular phase. -/
noncomputable def torusPhaseNormal (p q R0 b : ℝ) (χ : ℝ → ℝ) (t : ℝ) : EulerSpace3 :=
  rotatedNormal (torusNativeNormal p q t) (torusNativeBinormal p q R0 b t) (χ t)

private theorem torusNormal_inner_binormal (p q R0 b t : ℝ) :
    ⟪torusNativeNormal p q t, torusNativeBinormal p q R0 b t⟫_ℝ = 0 :=
  inner_right_euclidCross_self _ _

/-- A smooth real phase with an integer endpoint increment gives a closed framed ribbon. -/
noncomputable def torusFramedRibbon {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {m : ℤ}
    (hEnds : χ (2 * Real.pi) = χ 0 + (m : ℝ) * (2 * Real.pi)) : Ribbon := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine torusRibbonWithNormal hpq hq hR0 hb₀ hb (normal := torusPhaseNormal p q R0 b χ) ?_ ?_ ?_ ?_
  · simp only [torusPhaseNormal, (torusNativeNormal_periodic p q).eq,
      (torusBinormal_periodic p q R0 b).eq, hEnds, rotatedNormal,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · exact (hχ.cos.smul (torusNativeNormal_smooth p q)).add
      (hχ.sin.smul (torusBinormal_smooth hR0 hq' hb₀ p))
  · intro t
    exact rotatedNormal_unit (norm_torusNativeNormal p q t) (norm_torusNativeBinormal hR0 hq' hb₀ p t)
      (torusNormal_inner_binormal p q R0 b t)
  · intro t
    exact rotatedNormal_orthogonal_tangent (torusUnitTangent_inner_normal p q R0 b t)
      (inner_left_euclidCross_self _ _)

private theorem torusRibbonWithNormal_congr {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {N₀ N₁ : ℝ → EulerSpace3} {hEnds₀ : N₀ 0 = N₀ (2 * Real.pi)}
    {hEnds₁ : N₁ 0 = N₁ (2 * Real.pi)} {hSmooth₀ : ContDiff ℝ ∞ N₀}
    {hSmooth₁ : ContDiff ℝ ∞ N₁} {hUnit₀ : ∀ t, ‖N₀ t‖ = 1} {hUnit₁ : ∀ t, ‖N₁ t‖ = 1}
    {hOrth₀ : ∀ t, ⟪torusUnitTangent p q R0 b t, N₀ t⟫_ℝ = 0}
    {hOrth₁ : ∀ t, ⟪torusUnitTangent p q R0 b t, N₁ t⟫_ℝ = 0} (h : N₀ = N₁) :
    torusRibbonWithNormal hpq hq hR0 hb₀ hb hEnds₀ hSmooth₀ hUnit₀ hOrth₀ =
      torusRibbonWithNormal hpq hq hR0 hb₀ hb hEnds₁ hSmooth₁ hUnit₁ hOrth₁ := by
  subst N₁
  rfl

/-- The phase-zero ribbon has the actual native outward normal. -/
theorem torusFramedRibbon_zero_eq_native {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    torusFramedRibbon hpq hq hR0 hb₀ hb (χ := fun _ => 0) contDiff_const (m := 0) (by simp) =
      torusNativeRibbon hpq hq hR0 hb₀ hb := by
  dsimp only [torusFramedRibbon, torusNativeRibbon]
  apply torusRibbonWithNormal_congr
  funext t
  simp [torusPhaseNormal, rotatedNormal]

private theorem torusPhaseNormal_triple {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0) (hb₀ : b ≠ 0)
    (p : ℝ) {χ : ℝ → ℝ} (t : ℝ) (hχ : DifferentiableAt ℝ χ t) :
    ribbonTriple (torusUnitTangent p q R0 b t) (torusPhaseNormal p q R0 b χ t)
        (deriv (torusPhaseNormal p q R0 b χ) t) =
      ⟪torusNativeBinormal p q R0 b t, deriv (torusNativeNormal p q) t⟫_ℝ + deriv χ t := by
  have hNd := (torusNativeNormal_smooth p q).differentiable (by simp) t
  have hBd := (torusBinormal_smooth hR0 hq hb₀ p).differentiable (by simp) t
  obtain ⟨hNN', hBB', hNB'⟩ := orthonormal_frame_deriv_relations
    (N := torusNativeNormal p q) (B := torusNativeBinormal p q R0 b) (t := t)
    (norm_torusNativeNormal p q) (norm_torusNativeBinormal hR0 hq hb₀ p)
    (torusNormal_inner_binormal p q R0 b) hNd hBd
  unfold torusPhaseNormal
  rw [ribbonTriple_eq_binormal_inner,
    euclidCross_rotatedNormal (rfl : torusNativeBinormal p q R0 b t =
      euclidCross (torusUnitTangent p q R0 b t) (torusNativeNormal p q t))
      (norm_torusUnitTangent hR0 hq hb₀ p t) (torusUnitTangent_inner_normal p q R0 b t),
    deriv_rotatedNormal_path hNd hBd hχ]
  exact rotated_moving_frame_connection (norm_torusNativeNormal p q t)
    (norm_torusNativeBinormal hR0 hq hb₀ p t) (torusNormal_inner_binormal p q R0 b t)
    hNN' hBB' hNB'

/-- Framing contributes the angular phase rate to the unit-label twist density. -/
theorem torusFramedRibbon_twistDensity {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {m : ℤ}
    (hEnds : χ (2 * Real.pi) = χ 0 + (m : ℝ) * (2 * Real.pi)) (s : ℝ) :
    (torusFramedRibbon hpq hq hR0 hb₀ hb hχ hEnds).twistDensity s =
      (torusNativeRibbon hpq hq hR0 hb₀ hb).twistDensity s + deriv χ ((2 * Real.pi) * s) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  erw [torusFramedRibbon, torusRibbonWithNormal_twistDensity]
  rw [torusPhaseNormal_triple hR0 hq' hb₀ p _ (hχ.differentiable (by simp) _),
    torusNativeBinormal_inner_deriv_normal hR0 hq' hb₀, torusNativeRibbon_twistDensity]
  rw [neg_mul]

/-- Integrating a smooth phase with endpoint increment `2πm` adds `m` to actual ribbon twist. -/
theorem torusFramedRibbon_twist_eq_native_add_winding {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {m : ℤ}
    (hEnds : χ (2 * Real.pi) = χ 0 + (m : ℝ) * (2 * Real.pi)) :
    (torusFramedRibbon hpq hq hR0 hb₀ hb hχ hEnds).twist =
      (torusNativeRibbon hpq hq hR0 hb₀ hb).twist + (m : ℝ) := by
  have hRate : Continuous (deriv χ) := (hχ.of_le (by simp)).continuous_deriv_one
  have hRateLabel : Continuous (fun s : ℝ => deriv χ ((2 * Real.pi) * s)) :=
    hRate.comp (continuous_const.mul continuous_id)
  have hRateIntegral : (∫ s, deriv χ ((2 * Real.pi) * s) ∂parameterMeasure) = (m : ℝ) := by
    unfold parameterMeasure parameterInterval
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left (deriv χ) fullTurn_pos.ne']
    simp only [mul_zero, mul_one, smul_eq_mul]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun s _ => hχ.differentiable (by simp) s) (hRate.intervalIntegrable _ _), hEnds]
    field_simp [fullTurn_pos.ne']
    ring
  unfold Ribbon.twist
  simp_rw [torusFramedRibbon_twistDensity hpq hq hR0 hb₀ hb hχ hEnds]
  rw [integral_add (torusNativeRibbon_twistDensity_integrable hpq hq hR0 hb₀ hb)
    hRateLabel.integrableOn_Icc, hRateIntegral]

/-- The uniformly wound ribbon is the specialization to the phase `χ(t) = mt`. -/
noncomputable def torusWoundRibbon {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) (m : ℤ) : Ribbon :=
  torusFramedRibbon hpq hq hR0 hb₀ hb (χ := fun t => (m : ℝ) * t) (by fun_prop) (m := m) (by simp)

theorem torusWoundRibbon_twist_eq_integral_add_winding {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) (m : ℤ) :
    (torusWoundRibbon hpq hq hR0 hb₀ hb m).twist = torusNativeTwistIntegral p q b + (m : ℝ) := by
  rw [torusWoundRibbon, torusFramedRibbon_twist_eq_native_add_winding, torusNativeRibbon_twist_eq_integral]

end SST.FiniteCore
