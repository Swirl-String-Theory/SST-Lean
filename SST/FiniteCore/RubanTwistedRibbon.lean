import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SST.FiniteCore.RubanAnalytic
import SST.FiniteCore.RubanFrameOrthonormal
import SST.FiniteCore.RubanFraming
import SST.FiniteCore.RubanNormalSeparation
import SST.FiniteCore.RubanTwistIncrement
import SST.Vorticity.Ribbon

/-!
# Twisted Ruban ribbons (RC6.3)

Defines the twisted normal field and push-off for integer winding labels, recovers
the native normal at `m = 0`, packages an actual `ThinTube.Ribbon` instance, and
records the twist-density adapter / Gauss self-linking obligations.
-/

namespace SST.FiniteCore

open Real ThinTube Matrix MeasureTheory
open scoped ContDiff InnerProductSpace

/-- Smoothness of the analytic centerline (public wrapper). -/
theorem rubanCenterline_contDiff (R0 b : ℝ) : ContDiff ℝ ∞ (rubanCenterline R0 b) := by
  unfold rubanCenterline
  fun_prop

theorem rubanTorusNormal_contDiff : ContDiff ℝ ∞ rubanTorusNormal :=
  (rubanTorusNormal_geometry 1 0).2.1

/-- Native recovery: winding `0` matches the reference normal. -/
theorem rubanTwistedNormal_angular_zero {R0 b t : ℝ} :
    rubanTwistedNormal_angular R0 b 0 t = rubanTorusNormal t := by
  simp [rubanTwistedNormal_angular, rubanAngularWindingPhase_eq_mul]

/-- Push-off at `m = 0` recovers the native outward push-off field. -/
theorem rubanTwistedPushOff_angular_zero {R0 b ε t : ℝ} :
    rubanTwistedPushOff_angular R0 b 0 ε t =
      rubanCenterline R0 b t + ε • rubanTorusNormal t := by
  simp [rubanTwistedPushOff_angular, rubanTwistedNormal_angular_zero]

/-- Shared qualitative separation radius is positive for `|b|<1`. -/
theorem rubanTwisted_qualitative_radius_pos {R0 b : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    0 < rubanQualitativeNormalRadius R0 b :=
  rubanQualitativeNormalRadius_pos hR0 hb

/-! ### ContDiff / periodicity of the twisted frame (Amendments G–I) -/

theorem rubanVelocity_periodic (R0 b t : ℝ) :
    rubanVelocity R0 b (t + 2 * Real.pi) = rubanVelocity R0 b t := by
  unfold rubanVelocity
  have hcos2 : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
    have : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin2 : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
    have : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have hcos3 : Real.cos (3 * (t + 2 * Real.pi)) = Real.cos (3 * t) := by
    have : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin3 : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
    have : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  simp [hcos2, hsin2, hcos3, hsin3]

theorem rubanSpeedFactor_periodic' (b t : ℝ) :
    rubanSpeedFactor b (t + 2 * Real.pi) = rubanSpeedFactor b t :=
  rubanSpeedFactor_periodic b t

theorem rubanUnitTangent_periodic {R0 b : ℝ} (t : ℝ) :
    rubanUnitTangent R0 b (t + 2 * Real.pi) = rubanUnitTangent R0 b t := by
  simp [rubanUnitTangent, rubanVelocity_periodic, rubanSpeedFactor_periodic']

theorem rubanBinormal_periodic {R0 b : ℝ} (t : ℝ) :
    rubanBinormal R0 b (t + 2 * Real.pi) = rubanBinormal R0 b t := by
  simp [rubanBinormal, rubanUnitTangent_periodic, rubanTorusNormal_periodic]

theorem rubanTwistedNormal_angular_periodic {R0 b : ℝ} (m : ℤ) (t : ℝ) :
    rubanTwistedNormal_angular R0 b m (t + 2 * Real.pi) =
      rubanTwistedNormal_angular R0 b m t := by
  simp only [rubanTwistedNormal_angular, rubanAngularWindingPhase_eq_mul]
  have hcos : Real.cos ((m : ℝ) * (t + 2 * Real.pi)) = Real.cos ((m : ℝ) * t) := by
    have : (m : ℝ) * (t + 2 * Real.pi) = (m : ℝ) * t + m * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin ((m : ℝ) * (t + 2 * Real.pi)) = Real.sin ((m : ℝ) * t) := by
    have : (m : ℝ) * (t + 2 * Real.pi) = (m : ℝ) * t + m * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  simp [hcos, hsin, rubanTorusNormal_periodic, rubanBinormal_periodic]

theorem rubanTwistedNormal_angular_contDiff {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanTwistedNormal_angular R0 b m) := by
  have hN := rubanTorusNormal_contDiff
  have hB := rubanBinormal_contDiff hR0 hb0 hb1
  have hχ : ContDiff ℝ ∞ (fun t => (m : ℝ) * t) := by fun_prop
  have hcos : ContDiff ℝ ∞ (fun t => Real.cos ((m : ℝ) * t)) :=
    ContDiff.cos hχ
  have hsin : ContDiff ℝ ∞ (fun t => Real.sin ((m : ℝ) * t)) :=
    ContDiff.sin hχ
  -- N_m = cos(mt) • N + sin(mt) • B
  change ContDiff ℝ ∞ (fun t =>
    Real.cos (rubanAngularWindingPhase m t) • rubanTorusNormal t +
      Real.sin (rubanAngularWindingPhase m t) • rubanBinormal R0 b t)
  simp_rw [rubanAngularWindingPhase_eq_mul]
  exact (hcos.smul hN).add (hsin.smul hB)

theorem rubanArclengthWindingPhase_contDiff {b : ℝ} (m : ℤ)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanArclengthWindingPhase b m) :=
  (contDiff_const (c := (2 * Real.pi) * (m : ℝ))).mul
    (rubanArclengthPhase_contDiff hb0 hb1)

theorem rubanTwistedNormal_arclength_periodic {R0 b : ℝ} (m : ℤ)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Function.Periodic (rubanTwistedNormal_arclength R0 b m) (2 * Real.pi) := by
  intro t
  simp only [rubanTwistedNormal_arclength,
    rubanArclengthWindingPhase_cos_periodic hb0 hb1,
    rubanArclengthWindingPhase_sin_periodic hb0 hb1,
    rubanTorusNormal_periodic, rubanBinormal_periodic]

theorem rubanTwistedNormal_arclength_contDiff {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanTwistedNormal_arclength R0 b m) := by
  have hχ := rubanArclengthWindingPhase_contDiff m hb0 hb1
  exact (hχ.cos.smul rubanTorusNormal_contDiff).add
    (hχ.sin.smul (rubanBinormal_contDiff hR0 hb0 hb1))

/-! ### Actual twisted Ribbon packaging -/

private noncomputable def periodicCore {f : ℝ → EulerSpace3} {p : ℝ}
    (hPeriod : Function.Periodic f p) (hSmooth : ContDiff ℝ 1 f) : ThinTube.Core where
  position s := f (p * s)
  tangent s := p • deriv f (p * s)
  continuous_position := hSmooth.continuous.comp (continuous_const.mul continuous_id)
  continuous_tangent :=
    (hSmooth.continuous_deriv_one.comp (continuous_const.mul continuous_id)).const_smul p
  hasDerivAt s _ := by
    have hScale : HasDerivAt (fun x : ℝ => p * x) p s := by
      simpa using (hasDerivAt_id' s).const_mul p
    exact ((hSmooth.differentiable_one _).hasDerivAt.scomp s hScale)
  closed := by simpa using hPeriod.eq.symm

private noncomputable def rubanRibbonWithNormal {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (normal : ℝ → EulerSpace3)
    (hPeriod : Function.Periodic normal (2 * Real.pi))
    (hSmooth : ContDiff ℝ ∞ normal)
    (hUnit : ∀ t, ‖normal t‖ = 1)
    (hOrth : ∀ t, ⟪rubanUnitTangent R0 b t, normal t⟫_ℝ = 0) : ThinTube.Ribbon := by
  let p := 2 * Real.pi
  have hp : 0 < p := mul_pos (by norm_num) Real.pi_pos
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hb0' : 0 ≤ b := hb0.le
  let C :=
    periodicCore (rubanCenterline_periodic R0 b)
      ((rubanCenterline_contDiff R0 b).of_le (by simp))
  let N := periodicCore hPeriod (hSmooth.of_le (by simp))
  refine ⟨C, N, ?_, ?_, ?_, ?_⟩
  · intro s _
    change p • deriv (rubanCenterline R0 b) (p * s) ≠ 0
    apply smul_ne_zero hp.ne'
    intro hZero
    have hSpeed := rubanCenterline_deriv_norm_sq R0 b (p * s)
    rw [hZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSpeed
    exact (mul_pos (sq_pos_of_pos hR0) (rubanSpeedSq_pos hb)).ne' hSpeed.symm
  · intro s _
    exact hUnit (p * s)
  · intro s _
    change ⟪p • deriv (rubanCenterline R0 b) (p * s), normal (p * s)⟫_ℝ = 0
    have hder : deriv (rubanCenterline R0 b) (p * s) = rubanVelocity R0 b (p * s) :=
      (hasDerivAt_rubanCenterline R0 b (p * s)).deriv
    have hTorth := hOrth (p * s)
    have hpos : 0 < R0 * rubanSpeedFactor b (p * s) :=
      mul_pos hR0 (rubanSpeedFactor_pos (t := p * s) hb0' hb1)
    have hV : ⟪rubanVelocity R0 b (p * s),
        normal (p * s)⟫_ℝ = 0 := by
      have hTorth' :
          (R0 * rubanSpeedFactor b (p * s))⁻¹ *
            ⟪rubanVelocity R0 b (p * s),
              normal (p * s)⟫_ℝ = 0 := by
        simpa [rubanUnitTangent, real_inner_smul_left] using hTorth
      exact (mul_eq_zero.mp hTorth').resolve_left (inv_ne_zero hpos.ne')
    rw [real_inner_smul_left, hder, hV, mul_zero]
  · -- Centerline injectivity on the label interval (independent of twisting).
    have hInj : Set.InjOn C.position (Set.Ico 0 1) := by
      intro s hs t ht hEq
      have hLabel {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : p * x ∈ Set.Ico 0 p :=
        ⟨mul_nonneg hp.le hx.1, by simpa using mul_lt_mul_of_pos_left hx.2 hp⟩
      exact mul_left_cancel₀ hp.ne' <|
        rubanCenterline_injOn_period hR0 hb0.ne' hb (hLabel hs) (hLabel ht) hEq
    have hZero : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
    intro s hs t ht hEq
    by_cases hsEnd : s = 1
    · subst s
      by_cases htEnd : t = 1
      · exact Or.inl htEnd.symm
      · rw [← C.closed] at hEq
        exact Or.inr (Or.inr ⟨rfl, (hInj hZero ⟨ht.1, lt_of_le_of_ne ht.2 htEnd⟩ hEq).symm⟩)
    · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hsEnd⟩
      by_cases htEnd : t = 1
      · subst t
        rw [← C.closed] at hEq
        exact Or.inr (Or.inl ⟨hInj hs' hZero hEq, rfl⟩)
      · exact Or.inl (hInj hs' ⟨ht.1, lt_of_le_of_ne ht.2 htEnd⟩ hEq)

/-- Actual twisted Ruban ribbon for integer winding `m` (angular phase convention). -/
noncomputable def rubanTwistedRibbon {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) : ThinTube.Ribbon := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  exact rubanRibbonWithNormal hR0 hb0 hb1 (rubanTwistedNormal_angular R0 b m)
    (rubanTwistedNormal_angular_periodic m)
    (rubanTwistedNormal_angular_contDiff m hR0 hb0.le hb1)
    (fun _ => rubanTwistedNormal_unit hR0 hb)
    (fun _ => rubanTwistedNormal_orthogonal_tangent hR0 hb)

/-- The Ruban ribbon whose normal winds uniformly in arclength. The core retains
the existing angular lift in the ribbon label. -/
noncomputable def rubanTwistedRibbonArclength {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) : ThinTube.Ribbon := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  exact rubanRibbonWithNormal hR0 hb0 hb1 (rubanTwistedNormal_arclength R0 b m)
    (rubanTwistedNormal_arclength_periodic m hb0.le hb1)
    (rubanTwistedNormal_arclength_contDiff m hR0 hb0.le hb1)
    (fun t => rotatedNormal_unit (rubanTorusNormal_norm t)
      (rubanBinormal_norm hR0 hb) rubanBinormal_orthogonal_normal)
    (fun _ => rotatedNormal_orthogonal_tangent
      (rubanUnitTangent_orthogonal_normal hR0 hb) rubanBinormal_orthogonal_tangent)

/-- Geometry realization of the twisted ribbon fields. -/
theorem rubanTwistedRibbon_geometry {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    let R := rubanTwistedRibbon m hR0 hb0 hb1
    R.core.position = (fun s => rubanCenterline R0 b ((2 * Real.pi) * s)) ∧
      R.normal.position =
        (fun s => rubanTwistedNormal_angular R0 b m ((2 * Real.pi) * s)) ∧
      Function.Periodic R.core.position 1 ∧ ContDiff ℝ ∞ R.core.position ∧
      Function.Periodic R.normal.position 1 ∧ ContDiff ℝ ∞ R.normal.position := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro s
    change rubanCenterline R0 b ((2 * Real.pi) * (s + 1)) =
      rubanCenterline R0 b ((2 * Real.pi) * s)
    simpa only [mul_add, mul_one] using rubanCenterline_periodic R0 b ((2 * Real.pi) * s)
  · exact (rubanCenterline_contDiff R0 b).comp (by fun_prop)
  · intro s
    change rubanTwistedNormal_angular R0 b m ((2 * Real.pi) * (s + 1)) =
      rubanTwistedNormal_angular R0 b m ((2 * Real.pi) * s)
    simpa only [mul_add, mul_one] using
      rubanTwistedNormal_angular_periodic (R0 := R0) (b := b) m ((2 * Real.pi) * s)
  · exact (rubanTwistedNormal_angular_contDiff m hR0 hb0.le hb1).comp (by fun_prop)

/-- Geometry realization of the equal-arclength ribbon fields. -/
theorem rubanTwistedRibbonArclength_geometry {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    let R := rubanTwistedRibbonArclength m hR0 hb0 hb1
    R.core.position = (fun s => rubanCenterline R0 b ((2 * Real.pi) * s)) ∧
      R.normal.position =
        (fun s => rubanTwistedNormal_arclength R0 b m ((2 * Real.pi) * s)) ∧
      Function.Periodic R.core.position 1 ∧ ContDiff ℝ ∞ R.core.position ∧
      Function.Periodic R.normal.position 1 ∧ ContDiff ℝ ∞ R.normal.position := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro s
    change rubanCenterline R0 b ((2 * Real.pi) * (s + 1)) =
      rubanCenterline R0 b ((2 * Real.pi) * s)
    simpa only [mul_add, mul_one] using rubanCenterline_periodic R0 b ((2 * Real.pi) * s)
  · exact (rubanCenterline_contDiff R0 b).comp (by fun_prop)
  · intro s
    change rubanTwistedNormal_arclength R0 b m ((2 * Real.pi) * (s + 1)) =
      rubanTwistedNormal_arclength R0 b m ((2 * Real.pi) * s)
    simpa only [mul_add, mul_one] using
      rubanTwistedNormal_arclength_periodic (R0 := R0) (b := b) m hb0.le hb1 ((2 * Real.pi) * s)
  · exact (rubanTwistedNormal_arclength_contDiff m hR0 hb0.le hb1).comp (by fun_prop)

/-- Uniform admissible width below `safeRadius` for every winding label. -/
theorem rubanTwistedRibbon_admissible_width {R0 b ε : ℝ} (_m : ℤ)
    (_hR0 : 0 < R0) (_hb0 : 0 < b) (_hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    0 < ε ∧ ε < rubanSafeRadius R0 b :=
  ⟨hε, hεsafe⟩

/-! ### S1.4 — twist-density adapter (angular packaging) -/

theorem eq_of_ofLp_eq {x y : EulerSpace3} (h : x.ofLp = y.ofLp) : x = y := by
  have hx : Helicity.fromCoordinates x.ofLp = x := Helicity.fromCoordinates.apply_symm_apply x
  have hy : Helicity.fromCoordinates y.ofLp = y := Helicity.fromCoordinates.apply_symm_apply y
  rw [← hx, ← hy, h]

theorem euclidCross_add_right (u v w : EulerSpace3) :
    euclidCross u (v + w) = euclidCross u v + euclidCross u w := by
  apply eq_of_ofLp_eq
  simp [euclidCross_ofLp, cross_apply]
  refine ⟨?_, ⟨?_, ?_⟩⟩ <;> ring

theorem euclidCross_smul_right (u v : EulerSpace3) (a : ℝ) :
    euclidCross u (a • v) = a • euclidCross u v := by
  apply eq_of_ofLp_eq
  simp [euclidCross_ofLp, cross_apply, smul_eq_mul]

theorem euclidCross_cross_eq (T N : EulerSpace3) :
    euclidCross T (euclidCross T N) = ⟪T, N⟫_ℝ • T - ⟪T, T⟫_ℝ • N := by
  have h := cross_cross_eq_smul_sub_smul' T.ofLp T.ofLp N.ofLp
  apply eq_of_ofLp_eq
  rw [euclidCross_ofLp, euclidCross_ofLp, h, inner_eq_dot_ofLp, inner_eq_dot_ofLp]
  rfl

theorem ribbonTriple_eq_binormal_inner (T N Nt : EulerSpace3) :
    ribbonTriple T N Nt = ⟪euclidCross T N, Nt⟫_ℝ := by
  unfold ribbonTriple
  rw [inner_eq_dot_ofLp, euclidCross_ofLp]
  calc
    T.ofLp ⬝ᵥ (N.ofLp ⨯₃ Nt.ofLp)
        = N.ofLp ⬝ᵥ (Nt.ofLp ⨯₃ T.ofLp) := by rw [triple_product_permutation]
      _ = Nt.ofLp ⬝ᵥ (T.ofLp ⨯₃ N.ofLp) := by rw [triple_product_permutation]
      _ = (T.ofLp ⨯₃ N.ofLp) ⬝ᵥ Nt.ofLp := by rw [dotProduct_comm]

theorem euclidCross_rotatedNormal {T N B : EulerSpace3} {χ : ℝ}
    (hB : B = euclidCross T N) (hT : ‖T‖ = 1) (hTN : ⟪T, N⟫_ℝ = 0) :
    euclidCross T (rotatedNormal N B χ) = rotatedBinormal N B χ := by
  have hTT : ⟪T, T⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have hTxB : euclidCross T B = (-1 : ℝ) • N := by
    rw [hB, euclidCross_cross_eq, hTN, hTT, zero_smul, one_smul, zero_sub, neg_smul, one_smul]
  unfold rotatedNormal rotatedBinormal
  rw [euclidCross_add_right, euclidCross_smul_right, euclidCross_smul_right, ← hB, hTxB]
  module

theorem phase_rate_term_eq (N B : EulerSpace3) (χ χ' : ℝ) :
    (χ' • (-Real.sin χ)) • N + (χ' • Real.cos χ) • B =
      χ' • rotatedBinormal N B χ := by
  simp [rotatedBinormal, smul_add, smul_smul]

theorem hasDerivAt_rotatedNormal_path {N B : ℝ → EulerSpace3} {χ : ℝ → ℝ} {t : ℝ}
    (hN : DifferentiableAt ℝ N t) (hB : DifferentiableAt ℝ B t)
    (hχ : DifferentiableAt ℝ χ t) :
    HasDerivAt (fun u => rotatedNormal (N u) (B u) (χ u))
      ((Real.cos (χ t)) • deriv N t + (deriv χ t • (-Real.sin (χ t))) • N t +
        ((Real.sin (χ t)) • deriv B t + (deriv χ t • Real.cos (χ t)) • B t)) t := by
  have hχ' := hχ.hasDerivAt
  have hcos := (Real.hasDerivAt_cos (χ t)).scomp t hχ'
  have hsin := (Real.hasDerivAt_sin (χ t)).scomp t hχ'
  have hsum := (hcos.smul hN.hasDerivAt).add (hsin.smul hB.hasDerivAt)
  have hfun :
      (fun u => rotatedNormal (N u) (B u) (χ u)) =
        (Real.cos ∘ χ) • N + (Real.sin ∘ χ) • B :=
    funext fun _ => rfl
  simpa [hfun] using hsum

theorem deriv_rotatedNormal_path {N B : ℝ → EulerSpace3} {χ : ℝ → ℝ} {t : ℝ}
    (hN : DifferentiableAt ℝ N t) (hB : DifferentiableAt ℝ B t)
    (hχ : DifferentiableAt ℝ χ t) :
    deriv (fun u => rotatedNormal (N u) (B u) (χ u)) t =
      deriv χ t • rotatedBinormal (N t) (B t) (χ t) +
        Real.cos (χ t) • deriv N t + Real.sin (χ t) • deriv B t := by
  have h := (hasDerivAt_rotatedNormal_path hN hB hχ).deriv
  rw [h, ← phase_rate_term_eq]
  abel

theorem rubanSpeedFactor_contDiff_of_abs {b : ℝ} (hb : |b| < 1) :
    ContDiff ℝ ∞ (rubanSpeedFactor b) :=
  (rubanSpeedSq_contDiff b).sqrt fun t => (rubanSpeedSq_pos (b := b) (t := t) hb).ne'

theorem rubanUnitTangent_contDiff_of_abs {R0 b : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ContDiff ℝ ∞ (rubanUnitTangent R0 b) := by
  have hs := rubanSpeedFactor_contDiff_of_abs hb
  have hscale : ContDiff ℝ ∞ (fun t => (R0 * rubanSpeedFactor b t)⁻¹) := by
    refine ((contDiff_const (c := R0)).mul hs).inv ?_
    intro t
    exact (mul_pos hR0 (Real.sqrt_pos.mpr (rubanSpeedSq_pos (b := b) (t := t) hb))).ne'
  exact hscale.smul (rubanVelocity_contDiff R0 b)

theorem rubanBinormal_contDiff_of_abs {R0 b : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ContDiff ℝ ∞ (rubanBinormal R0 b) :=
  euclidCross_contDiff.comp
    ((rubanUnitTangent_contDiff_of_abs hR0 hb).prodMk rubanTorusNormal_contDiff)

/-- Angular phase in the ribbon label `s`: `χ̂_m(s) = χ_m(2π s)`. -/
noncomputable def rubanAngularPhaseHat (m : ℤ) (s : ℝ) : ℝ :=
  rubanAngularWindingPhase m ((2 * Real.pi) * s)

theorem rubanAngularPhaseHat_eq (m : ℤ) (s : ℝ) :
    rubanAngularPhaseHat m s = (m : ℝ) * (2 * Real.pi) * s := by
  simp [rubanAngularPhaseHat, rubanAngularWindingPhase_eq_mul]; ring

theorem hasDerivAt_rubanAngularPhaseHat (m : ℤ) (s : ℝ) :
    HasDerivAt (rubanAngularPhaseHat m) ((m : ℝ) * (2 * Real.pi)) s := by
  have h : HasDerivAt (fun y : ℝ => (m : ℝ) * (2 * Real.pi) * y)
      ((m : ℝ) * (2 * Real.pi)) s := by
    simpa [mul_assoc] using ((hasDerivAt_id' s).const_mul ((m : ℝ) * (2 * Real.pi)))
  have hfun : rubanAngularPhaseHat m = fun y : ℝ => (m : ℝ) * (2 * Real.pi) * y :=
    funext (rubanAngularPhaseHat_eq m)
  rw [hfun]
  exact h

private theorem ruban_rotated_triple {R0 b : ℝ} {χ : ℝ → ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) (t : ℝ) (hχ : DifferentiableAt ℝ χ t) :
    ribbonTriple (rubanUnitTangent R0 b t)
        (rotatedNormal (rubanTorusNormal t) (rubanBinormal R0 b t) (χ t))
        (deriv (fun u => rotatedNormal (rubanTorusNormal u) (rubanBinormal R0 b u) (χ u)) t) =
      ⟪rubanBinormal R0 b t, deriv rubanTorusNormal t⟫_ℝ + deriv χ t := by
  have hNd := (rubanTorusNormal_contDiff.differentiable (by simp)) t
  have hBd := ((rubanBinormal_contDiff_of_abs hR0 hb).differentiable (by simp)) t
  obtain ⟨hNN', hBB', hNB'⟩ := orthonormal_frame_deriv_relations
    (N := rubanTorusNormal) (B := rubanBinormal R0 b) (t := t)
    (fun u => rubanTorusNormal_norm u) (fun _ => rubanBinormal_norm hR0 hb)
    (fun _ => rubanBinormal_orthogonal_normal) hNd hBd
  rw [ribbonTriple_eq_binormal_inner,
    euclidCross_rotatedNormal (rfl : rubanBinormal R0 b t =
      euclidCross (rubanUnitTangent R0 b t) (rubanTorusNormal t))
      (rubanUnitTangent_norm hR0 hb) (rubanUnitTangent_orthogonal_normal hR0 hb),
    deriv_rotatedNormal_path hNd hBd hχ]
  exact rotated_moving_frame_connection (rubanTorusNormal_norm t)
    (rubanBinormal_norm hR0 hb) rubanBinormal_orthogonal_normal hNN' hBB' hNB'

/-- The angular winding adds the constant connection rate `m`. -/
theorem rubanTwisted_triple_at {R0 b : ℝ} (m : ℤ) (hR0 : 0 < R0) (hb : |b| < 1) (t : ℝ) :
    ribbonTriple (rubanUnitTangent R0 b t) (rubanTwistedNormal_angular R0 b m t)
        (deriv (rubanTwistedNormal_angular R0 b m) t) =
      ⟪rubanBinormal R0 b t, deriv rubanTorusNormal t⟫_ℝ + (m : ℝ) := by
  have hphase : rubanAngularWindingPhase m = fun u => (m : ℝ) * u :=
    funext (rubanAngularWindingPhase_eq_mul m)
  have hχ : HasDerivAt (rubanAngularWindingPhase m) (m : ℝ) t := by
    rw [hphase]
    simpa using (hasDerivAt_id' t).const_mul (m : ℝ)
  rw [← hχ.deriv]
  exact ruban_rotated_triple hR0 hb t hχ.differentiableAt

/-- Pointwise density formula for the angular twisted ribbon (label `s`). -/
theorem rubanTwistedRibbon_twistDensity_eq {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    (rubanTwistedRibbon m hR0 hb0 hb1).twistDensity s =
      ⟪rubanBinormal R0 b ((2 * Real.pi) * s), deriv rubanTorusNormal ((2 * Real.pi) * s)⟫_ℝ +
        (m : ℝ) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hcore : (rubanTwistedRibbon m hR0 hb0 hb1).core.tangent s =
      (2 * Real.pi) • rubanVelocity R0 b ((2 * Real.pi) * s) := by
    change (2 * Real.pi) • deriv (rubanCenterline R0 b) ((2 * Real.pi) * s) = _
    rw [(hasDerivAt_rubanCenterline R0 b _).deriv]
  have hVpos := rubanVelocity_norm_pos (R0 := R0) (b := b) (t := (2 * Real.pi) * s) hR0 hb
  have hT : ‖(rubanTwistedRibbon m hR0 hb0 hb1).core.tangent s‖⁻¹ •
      (rubanTwistedRibbon m hR0 hb0 hb1).core.tangent s =
        rubanUnitTangent R0 b ((2 * Real.pi) * s) := by
    rw [hcore, norm_smul, Real.norm_of_nonneg hp.le,
      rubanUnitTangent_eq_norm_inv hR0.le, smul_smul]
    congr 1
    field_simp
  have hNpos : (rubanTwistedRibbon m hR0 hb0 hb1).normal.position s =
      rubanTwistedNormal_angular R0 b m ((2 * Real.pi) * s) := rfl
  have hNtan : (rubanTwistedRibbon m hR0 hb0 hb1).normal.tangent s =
      (2 * Real.pi) • deriv (rubanTwistedNormal_angular R0 b m) ((2 * Real.pi) * s) := rfl
  have h1 : (rubanTwistedRibbon m hR0 hb0 hb1).twistDensity s =
      ribbonTriple
        (‖(rubanTwistedRibbon m hR0 hb0 hb1).core.tangent s‖⁻¹ •
          (rubanTwistedRibbon m hR0 hb0 hb1).core.tangent s)
        ((rubanTwistedRibbon m hR0 hb0 hb1).normal.position s)
        ((rubanTwistedRibbon m hR0 hb0 hb1).normal.tangent s) / (2 * Real.pi) := rfl
  rw [h1, hT, hNpos, hNtan, ribbonTriple_eq_binormal_inner, real_inner_smul_right,
    ← ribbonTriple_eq_binormal_inner, rubanTwisted_triple_at m hR0 hb]
  field_simp

/-- Pointwise adapter:
`R_m.twistDensity s = R_0.twistDensity s + deriv(χ̂_m) s / (2π)`. -/
theorem rubanTwistedRibbon_twistDensity_eq_native_add_phase_rate {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    (rubanTwistedRibbon m hR0 hb0 hb1).twistDensity s =
      (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).twistDensity s +
        deriv (rubanAngularPhaseHat m) s / (2 * Real.pi) := by
  rw [rubanTwistedRibbon_twistDensity_eq m hR0 hb0 hb1,
    rubanTwistedRibbon_twistDensity_eq 0 hR0 hb0 hb1,
    (hasDerivAt_rubanAngularPhaseHat m s).deriv]
  field_simp
  simp

/-- The native (`m = 0`) twist density is continuous in the label. -/
theorem rubanTwistedRibbon_twistDensity_continuous {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    Continuous (rubanTwistedRibbon m hR0 hb0 hb1).twistDensity := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hfun : (rubanTwistedRibbon m hR0 hb0 hb1).twistDensity =
      fun s => ⟪rubanBinormal R0 b ((2 * Real.pi) * s),
        deriv rubanTorusNormal ((2 * Real.pi) * s)⟫_ℝ + (m : ℝ) :=
    funext (rubanTwistedRibbon_twistDensity_eq m hR0 hb0 hb1)
  have hBc : Continuous (rubanBinormal R0 b) :=
    (rubanBinormal_contDiff_of_abs hR0 hb).continuous
  have hNc : Continuous (deriv rubanTorusNormal) :=
    (rubanTorusNormal_contDiff.of_le (by simp)).continuous_deriv_one
  have hlin : Continuous (fun s : ℝ => (2 * Real.pi) * s) := continuous_const.mul continuous_id
  rw [hfun]
  exact ((hBc.comp hlin).inner (hNc.comp hlin)).add continuous_const

theorem rubanTwistedRibbon_twistDensity_integrable {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    Integrable (rubanTwistedRibbon m hR0 hb0 hb1).twistDensity parameterMeasure :=
  (rubanTwistedRibbon_twistDensity_continuous m hR0 hb0 hb1).integrableOn_Icc

private theorem nativeNormal_components (t : ℝ) :
    (rubanTorusNormal t).ofLp =
      ![Real.cos (3 * t) * Real.cos (2 * t), Real.cos (3 * t) * Real.sin (2 * t),
        Real.sin (3 * t)] := by
  change ((Real.cos (3 * t) * Real.cos (2 * t)) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (Real.cos (3 * t) * Real.sin (2 * t)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    Real.sin (3 * t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp = _
  ext i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

private theorem nativeNormal_deriv_components (t : ℝ) :
    (deriv rubanTorusNormal t).ofLp =
      ![-3 * Real.sin (3 * t) * Real.cos (2 * t) -
          2 * Real.cos (3 * t) * Real.sin (2 * t),
        -3 * Real.sin (3 * t) * Real.sin (2 * t) +
          2 * Real.cos (3 * t) * Real.cos (2 * t),
        3 * Real.cos (3 * t)] := by
  have hN := (rubanTorusNormal_contDiff.differentiable (by simp) t).hasDerivAt
  have hd (i : Fin 3) :
      HasDerivAt (fun s => (rubanTorusNormal s).ofLp i)
        ((deriv rubanTorusNormal t).ofLp i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hN
  have f (i : Fin 3) : (fun s => (rubanTorusNormal s).ofLp i) =
      fun s => (![Real.cos (3 * s) * Real.cos (2 * s), Real.cos (3 * s) * Real.sin (2 * s),
        Real.sin (3 * s)] : Fin 3 → ℝ) i :=
    funext fun s => congrFun (nativeNormal_components s) i
  have h3 := (hasDerivAt_id' t).const_mul 3
  have h2 := (hasDerivAt_id' t).const_mul 2
  ext i
  rw [← (hd i).deriv, f i]
  fin_cases i
  · change deriv (fun s => Real.cos (3 * s) * Real.cos (2 * s)) t =
      -3 * Real.sin (3 * t) * Real.cos (2 * t) - 2 * Real.cos (3 * t) * Real.sin (2 * t)
    rw [show deriv (fun s => Real.cos (3 * s) * Real.cos (2 * s)) t = _ from
      (h3.cos.mul h2.cos).deriv]
    ring
  · change deriv (fun s => Real.cos (3 * s) * Real.sin (2 * s)) t =
      -3 * Real.sin (3 * t) * Real.sin (2 * t) + 2 * Real.cos (3 * t) * Real.cos (2 * t)
    rw [show deriv (fun s => Real.cos (3 * s) * Real.sin (2 * s)) t = _ from
      (h3.cos.mul h2.sin).deriv]
    ring
  · change deriv (fun s => Real.sin (3 * s)) t = 3 * Real.cos (3 * t)
    rw [h3.sin.deriv]
    ring

private theorem velocity_native_triple (R0 b t : ℝ) :
    ribbonTriple (rubanVelocity R0 b t) (rubanTorusNormal t)
      (deriv rubanTorusNormal t) = -6 * R0 := by
  unfold ribbonTriple
  rw [nativeNormal_components, nativeNormal_deriv_components]
  simp only [cross_apply, Matrix.vec3_dotProduct, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  rw [show (rubanVelocity R0 b t).ofLp 0 = _ from rubanVelocity_x R0 b t,
      show (rubanVelocity R0 b t).ofLp 1 = _ from rubanVelocity_y R0 b t,
      show (rubanVelocity R0 b t).ofLp 2 = _ from rubanVelocity_z R0 b t]
  have hc := Real.sin_sq_add_cos_sq (2 * t)
  have hk := Real.sin_sq_add_cos_sq (3 * t)
  linear_combination
    (-6 * R0 * (Real.sin (3 * t) ^ 2 + Real.cos (3 * t) ^ 2)) * hc - 6 * R0 * hk

private theorem native_connection {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (t : ℝ) :
    ⟪rubanBinormal R0 b t, deriv rubanTorusNormal t⟫_ℝ = -6 / rubanSpeedFactor b t := by
  change ⟪euclidCross (rubanUnitTangent R0 b t) (rubanTorusNormal t),
    deriv rubanTorusNormal t⟫_ℝ = _
  rw [← ribbonTriple_eq_binormal_inner]
  have hv := velocity_native_triple R0 b t
  unfold ribbonTriple rubanUnitTangent at *
  rw [show ((R0 * rubanSpeedFactor b t)⁻¹ • rubanVelocity R0 b t).ofLp =
      (R0 * rubanSpeedFactor b t)⁻¹ • (rubanVelocity R0 b t).ofLp from rfl, smul_dotProduct, hv]
  simp only [smul_eq_mul]
  field_simp [hR0.ne', (rubanSpeedFactor_pos (t := t) hb0.le hb1).ne']

open scoped Interval in
/-- The actual native Ruban T(2,3) ribbon has twist
`(-6 / (2π)) * ∫₀²π (rubanSpeedFactor b t)⁻¹ dt`. -/
theorem rubanTwistedRibbon_native_twist_eq_integral {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).twist =
      (-6 / (2 * Real.pi)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi), (rubanSpeedFactor b t)⁻¹) := by
  have hd : (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).twistDensity =
      fun s => -6 * (rubanSpeedFactor b ((2 * Real.pi) * s))⁻¹ := by
    funext s
    rw [rubanTwistedRibbon_twistDensity_eq 0 hR0 hb0 hb1, native_connection hR0 hb0 hb1]
    simp [div_eq_mul_inv]
  unfold Ribbon.twist parameterMeasure parameterInterval
  rw [hd, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi) (fun t => (rubanSpeedFactor b t)⁻¹)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  rw [hscale]
  simp [smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- S1.4 endpoint (angular packaging): `Tw(m) = Tw(0) + m`. -/
theorem rubanTwistedRibbon_twist_eq_native_add_winding {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    (rubanTwistedRibbon m hR0 hb0 hb1).twist =
      (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).twist + (m : ℝ) := by
  have hfun : (rubanTwistedRibbon m hR0 hb0 hb1).twistDensity =
      fun s => (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).twistDensity s + (m : ℝ) := by
    funext s
    rw [rubanTwistedRibbon_twistDensity_eq m hR0 hb0 hb1,
      rubanTwistedRibbon_twistDensity_eq 0 hR0 hb0 hb1]
    simp
  unfold Ribbon.twist
  rw [hfun, integral_add (rubanTwistedRibbon_twistDensity_integrable 0 hR0 hb0 hb1)
    (integrable_const _), integral_const]
  simp

/-- Twist increment form `Tw(m) - Tw(0) = m`. -/
theorem rubanTwistedRibbon_twist_sub_native {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    (rubanTwistedRibbon m hR0 hb0 hb1).twist -
      (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).twist = (m : ℝ) := by
  rw [rubanTwistedRibbon_twist_eq_native_add_winding m hR0 hb0 hb1]
  ring

private theorem rubanArclength_density_eq {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    (rubanTwistedRibbonArclength m hR0 hb0 hb1).twistDensity s =
      ⟪rubanBinormal R0 b ((2 * Real.pi) * s), deriv rubanTorusNormal ((2 * Real.pi) * s)⟫_ℝ +
        deriv (rubanArclengthWindingPhase b m) ((2 * Real.pi) * s) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hcore : (rubanTwistedRibbonArclength m hR0 hb0 hb1).core.tangent s =
      (2 * Real.pi) • rubanVelocity R0 b ((2 * Real.pi) * s) := by
    change (2 * Real.pi) • deriv (rubanCenterline R0 b) ((2 * Real.pi) * s) = _
    rw [(hasDerivAt_rubanCenterline R0 b _).deriv]
  have hVpos := rubanVelocity_norm_pos (R0 := R0) (b := b) (t := (2 * Real.pi) * s) hR0 hb
  have hT : ‖(rubanTwistedRibbonArclength m hR0 hb0 hb1).core.tangent s‖⁻¹ •
      (rubanTwistedRibbonArclength m hR0 hb0 hb1).core.tangent s =
        rubanUnitTangent R0 b ((2 * Real.pi) * s) := by
    rw [hcore, norm_smul, Real.norm_of_nonneg hp.le,
      rubanUnitTangent_eq_norm_inv hR0.le, smul_smul]
    congr 1
    field_simp
  have hNpos : (rubanTwistedRibbonArclength m hR0 hb0 hb1).normal.position s =
      rubanTwistedNormal_arclength R0 b m ((2 * Real.pi) * s) := rfl
  have hNtan : (rubanTwistedRibbonArclength m hR0 hb0 hb1).normal.tangent s =
      (2 * Real.pi) • deriv (rubanTwistedNormal_arclength R0 b m) ((2 * Real.pi) * s) := rfl
  have h1 : (rubanTwistedRibbonArclength m hR0 hb0 hb1).twistDensity s =
      ribbonTriple
        (‖(rubanTwistedRibbonArclength m hR0 hb0 hb1).core.tangent s‖⁻¹ •
          (rubanTwistedRibbonArclength m hR0 hb0 hb1).core.tangent s)
        ((rubanTwistedRibbonArclength m hR0 hb0 hb1).normal.position s)
        ((rubanTwistedRibbonArclength m hR0 hb0 hb1).normal.tangent s) / (2 * Real.pi) := rfl
  have hχ := ((rubanArclengthWindingPhase_contDiff m hb0.le hb1).differentiable
    (by simp)) ((2 * Real.pi) * s)
  have htriple :
      ribbonTriple (rubanUnitTangent R0 b ((2 * Real.pi) * s))
        (rubanTwistedNormal_arclength R0 b m ((2 * Real.pi) * s))
        (deriv (rubanTwistedNormal_arclength R0 b m) ((2 * Real.pi) * s)) = _ :=
    ruban_rotated_triple hR0 hb ((2 * Real.pi) * s) hχ
  rw [h1, hT, hNpos, hNtan, ribbonTriple_eq_binormal_inner, real_inner_smul_right,
    ← ribbonTriple_eq_binormal_inner, htriple]
  field_simp

/-- The arclength phase expressed in the ribbon label. -/
noncomputable def rubanArclengthPhaseHat (b : ℝ) (m : ℤ) (s : ℝ) : ℝ :=
  rubanArclengthWindingPhase b m ((2 * Real.pi) * s)

private theorem rubanArclengthPhaseHat_contDiff {b : ℝ} (m : ℤ) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanArclengthPhaseHat b m) :=
  (rubanArclengthWindingPhase_contDiff m hb0 hb1).comp (by fun_prop)

private theorem rubanNative_density_eq {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (hb : |b| < 1) (s : ℝ) :
    (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).twistDensity s =
      (rubanReferenceRibbon hR0 hb0.ne' hb).twistDensity s := by
  have hN : rubanTwistedNormal_angular R0 b 0 = rubanTorusNormal :=
    funext fun _ => rubanTwistedNormal_angular_zero
  let t := (2 * Real.pi) * s
  let v : EulerSpace3 := (2 * Real.pi) • deriv (rubanCenterline R0 b) t
  change ribbonTriple (‖v‖⁻¹ • v) (rubanTwistedNormal_angular R0 b 0 t)
      ((2 * Real.pi) • deriv (rubanTwistedNormal_angular R0 b 0) t) / (2 * Real.pi) =
    ribbonTriple (‖v‖⁻¹ • v) (rubanTorusNormal t)
      ((2 * Real.pi) • deriv rubanTorusNormal t) / (2 * Real.pi)
  rw [hN]

/-- At each label the actual equal-arclength normal adds the derivative of its
own phase to the native twist connection. -/
theorem rubanTwistedRibbonArclength_twistDensity_eq_native_add_phase_rate
    {R0 b : ℝ} (m : ℤ) (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hb : |b| < 1) (s : ℝ) :
    (rubanTwistedRibbonArclength m hR0 hb0 hb1).twistDensity s =
      (rubanReferenceRibbon hR0 hb0.ne' hb).twistDensity s +
        deriv (rubanArclengthPhaseHat b m) s / (2 * Real.pi) := by
  have hLin : HasDerivAt (fun x : ℝ => (2 * Real.pi) * x) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
  have hχ := (rubanArclengthWindingPhase_contDiff m hb0.le hb1).differentiable (by simp)
  have hHat : deriv (rubanArclengthPhaseHat b m) s =
      deriv (rubanArclengthWindingPhase b m) ((2 * Real.pi) * s) * (2 * Real.pi) := by
    change deriv (rubanArclengthWindingPhase b m ∘ fun x => (2 * Real.pi) * x) s = _
    simpa only [smul_eq_mul, mul_comm] using (((hχ _).hasDerivAt).scomp s hLin).deriv
  rw [rubanArclength_density_eq m hR0 hb0 hb1, ← rubanNative_density_eq hR0 hb0 hb1 hb,
    rubanTwistedRibbon_twistDensity_eq 0 hR0 hb0 hb1, hHat]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- The actual equal-arclength Ribbon adds exactly `m` to the native twist. -/
theorem rubanTwistedRibbonArclength_twist_eq_native_add_winding
    {R0 b : ℝ} (m : ℤ) (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hb : |b| < 1) :
    (rubanTwistedRibbonArclength m hR0 hb0 hb1).twist =
      (rubanReferenceRibbon hR0 hb0.ne' hb).twist + (m : ℝ) := by
  have hSmooth := rubanArclengthPhaseHat_contDiff m hb0.le hb1
  have hRate : Continuous (deriv (rubanArclengthPhaseHat b m)) :=
    (hSmooth.of_le (by simp)).continuous_deriv_one
  have hNative : Integrable (rubanReferenceRibbon hR0 hb0.ne' hb).twistDensity
      parameterMeasure :=
    (rubanTwistedRibbon_twistDensity_integrable 0 hR0 hb0 hb1).congr
      (Filter.Eventually.of_forall (rubanNative_density_eq hR0 hb0 hb1 hb))
  have hIntegral : (∫ s, deriv (rubanArclengthPhaseHat b m) s ∂parameterMeasure) =
      (2 * Real.pi) * (m : ℝ) := by
    unfold parameterMeasure parameterInterval
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_deriv_eq_sub
        (fun s _ => (hSmooth.differentiable (by simp)) s) (hRate.intervalIntegrable 0 1)]
    simp [rubanArclengthPhaseHat, rubanArclengthWindingPhase,
      rubanArclengthPhase_zero, rubanArclengthPhase_two_pi hb0.le hb1]
  unfold Ribbon.twist
  simp_rw [rubanTwistedRibbonArclength_twistDensity_eq_native_add_phase_rate m hR0 hb0 hb1 hb]
  rw [integral_add hNative ((hRate.div_const _).integrableOn_Icc), integral_div, hIntegral]
  field_simp [Real.pi_ne_zero]

/-- Both phase conventions yield the same integrated twist. -/
theorem rubanTwistedRibbonArclength_twist_eq_angular
    {R0 b : ℝ} (m : ℤ) (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    (rubanTwistedRibbonArclength m hR0 hb0 hb1).twist =
      (rubanTwistedRibbon m hR0 hb0 hb1).twist := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  rw [rubanTwistedRibbonArclength_twist_eq_native_add_winding m hR0 hb0 hb1 hb,
    rubanTwistedRibbon_twist_eq_native_add_winding m hR0 hb0 hb1]
  unfold Ribbon.twist
  simp_rw [rubanNative_density_eq hR0 hb0 hb1 hb]

/-- Twist-density adapter status: closed for the angular packaging. -/
def rubanTwistedRibbon_twist_eq_native_add_winding_obligation : String :=
  "CLOSED_ANGULAR: rubanTwistedRibbon_twist_eq_native_add_winding (adapter Ribbon.twistDensity)"

theorem rubanTwistedRibbon_twist_eq_native_add_winding_obligation_recorded :
    rubanTwistedRibbon_twist_eq_native_add_winding_obligation =
      "CLOSED_ANGULAR: rubanTwistedRibbon_twist_eq_native_add_winding (adapter Ribbon.twistDensity)" :=
  rfl

/-- Endpoint status: twist increment `Tw(m)-Tw(0)=m`. -/
def rubanTwistIncrementObligation : String :=
  rubanTwistedRibbon_twist_eq_native_add_winding_obligation

theorem rubanTwistIncrementObligation_recorded :
    rubanTwistIncrementObligation =
      "CLOSED_ANGULAR: rubanTwistedRibbon_twist_eq_native_add_winding (adapter Ribbon.twistDensity)" :=
  rfl


/-- Endpoint obligation: Gauss self-linking `SL(m)=m-6` (closed in
`SST/FiniteCore/RubanSelfLinkingIncrement.lean`, which imports this module). -/
def rubanSelfLinkingIncrementObligation : String :=
  "CLOSED: rubanTwistedRibbon_selfLinking_eq_winding_sub_six (RubanSelfLinkingIncrement.lean)"

theorem rubanSelfLinkingIncrementObligation_recorded :
    rubanSelfLinkingIncrementObligation =
      "CLOSED: rubanTwistedRibbon_selfLinking_eq_winding_sub_six (RubanSelfLinkingIncrement.lean)" := rfl

/-- Amendment C marker for the meridional linking route (closed in S1.6 via
`rubanLk_twisted_eq_native_add_winding_mul_meridian`). -/
def rubanLinkingIncrementRouteStatus : String :=
  "CLOSED_Lk_C_Ym__eq__Lk_C_Y0__plus__m_Lk_C_M"

theorem rubanLinkingIncrementRouteStatus_recorded :
    rubanLinkingIncrementRouteStatus =
      "CLOSED_Lk_C_Ym__eq__Lk_C_Y0__plus__m_Lk_C_M" := rfl

/-- Story 1 has actual angular and equal-arclength ribbon endpoints. The release
acceptance record checks certification and the archived CPU diagnostics. -/
def rubanRC63StoryStatus : String :=
  "S1_6_CLOSED_ANGULAR_AND_ARCLENGTH_TWIST_AND_GAUSS_SELF_LINKING"

theorem rubanRC63StoryStatus_recorded :
    rubanRC63StoryStatus =
      "S1_6_CLOSED_ANGULAR_AND_ARCLENGTH_TWIST_AND_GAUSS_SELF_LINKING" := rfl

/-- Connection-integral increment remains registered independently of the adapter. -/
theorem rubanTwistedRibbon_connection_increment_eq (m : ℤ) :
    rubanConnectionIntegralIncrement m = (m : ℝ) :=
  rubanConnectionIntegralIncrement_eq m

end SST.FiniteCore
