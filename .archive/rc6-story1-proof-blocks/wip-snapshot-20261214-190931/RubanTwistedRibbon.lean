import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

open Real ThinTube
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

/-- Actual twisted Ruban ribbon for integer winding `m` (angular phase convention). -/
noncomputable def rubanTwistedRibbon {R0 b : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) : ThinTube.Ribbon := by
  let p := 2 * Real.pi
  have hp : 0 < p := mul_pos (by norm_num) Real.pi_pos
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hb0' : 0 ≤ b := hb0.le
  let C :=
    periodicCore (rubanCenterline_periodic R0 b)
      ((rubanCenterline_contDiff R0 b).of_le (by simp))
  let N :=
    periodicCore (rubanTwistedNormal_angular_periodic (R0 := R0) (b := b) m)
      ((rubanTwistedNormal_angular_contDiff m hR0 hb0' hb1).of_le (by simp))
  refine ⟨C, N, ?_, ?_, ?_, ?_⟩
  · intro s _
    change p • deriv (rubanCenterline R0 b) (p * s) ≠ 0
    apply smul_ne_zero hp.ne'
    intro hZero
    have hSpeed := rubanCenterline_deriv_norm_sq R0 b (p * s)
    rw [hZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSpeed
    exact (mul_pos (sq_pos_of_pos hR0) (rubanSpeedSq_pos hb)).ne' hSpeed.symm
  · intro s _
    exact rubanTwistedNormal_unit (R0 := R0) (b := b) (m := m) (t := p * s) hR0 hb
  · intro s _
    change ⟪p • deriv (rubanCenterline R0 b) (p * s),
      rubanTwistedNormal_angular R0 b m (p * s)⟫_ℝ = 0
    have hder : deriv (rubanCenterline R0 b) (p * s) = rubanVelocity R0 b (p * s) :=
      (hasDerivAt_rubanCenterline R0 b (p * s)).deriv
    have hTorth :=
      rubanTwistedNormal_orthogonal_tangent (R0 := R0) (b := b) (m := m)
        (t := p * s) hR0 hb
    have hpos : 0 < R0 * rubanSpeedFactor b (p * s) :=
      mul_pos hR0 (rubanSpeedFactor_pos (t := p * s) hb0' hb1)
    have hV : ⟪rubanVelocity R0 b (p * s),
        rubanTwistedNormal_angular R0 b m (p * s)⟫_ℝ = 0 := by
      have hTorth' :
          (R0 * rubanSpeedFactor b (p * s))⁻¹ *
            ⟪rubanVelocity R0 b (p * s),
              rubanTwistedNormal_angular R0 b m (p * s)⟫_ℝ = 0 := by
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

/-- Uniform admissible width below `safeRadius` for every winding label. -/
theorem rubanTwistedRibbon_admissible_width {R0 b ε : ℝ} (_m : ℤ)
    (_hR0 : 0 < R0) (_hb0 : 0 < b) (_hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    0 < ε ∧ ε < rubanSafeRadius R0 b :=
  ⟨hε, hεsafe⟩

/-- Twist-density adapter obligation: connect connection-integral increment to
`Ribbon.twistDensity` before classifying the twist endpoint as closed. -/
def rubanTwistedRibbon_twist_eq_native_add_winding_obligation : String :=
  "OPEN: rubanTwistedRibbon_twist_eq_native_add_winding (adapter Ribbon.twistDensity)"

theorem rubanTwistedRibbon_twist_eq_native_add_winding_obligation_recorded :
    rubanTwistedRibbon_twist_eq_native_add_winding_obligation =
      "OPEN: rubanTwistedRibbon_twist_eq_native_add_winding (adapter Ribbon.twistDensity)" :=
  rfl

/-- Endpoint obligation: twist increment `Tw(m)-Tw(0)=m`. -/
def rubanTwistIncrementObligation : String :=
  rubanTwistedRibbon_twist_eq_native_add_winding_obligation

theorem rubanTwistIncrementObligation_recorded :
    rubanTwistIncrementObligation =
      "OPEN: rubanTwistedRibbon_twist_eq_native_add_winding (adapter Ribbon.twistDensity)" :=
  rfl

/-- Endpoint obligation: Gauss self-linking `SL(m)=m-6`. -/
def rubanSelfLinkingIncrementObligation : String :=
  "OPEN: rubanTwistedRibbon_selfLinking_eq_winding_sub_six"

theorem rubanSelfLinkingIncrementObligation_recorded :
    rubanSelfLinkingIncrementObligation =
      "OPEN: rubanTwistedRibbon_selfLinking_eq_winding_sub_six" := rfl

/-- Amendment C investigation marker for the meridional linking route. -/
def rubanLinkingIncrementRouteStatus : String :=
  "INVESTIGATING_Lk_C_Ym__eq__Lk_C_Y0__plus__m_Lk_C_M"

theorem rubanLinkingIncrementRouteStatus_recorded :
    rubanLinkingIncrementRouteStatus =
      "INVESTIGATING_Lk_C_Ym__eq__Lk_C_Y0__plus__m_Lk_C_M" := rfl

/-- RC6.3 story status: Ribbon instance packaged; twist adapter + SL still open. -/
def rubanRC63StoryStatus : String :=
  "PARTIAL_RIBBON_INSTANCE_TWIST_ADAPTER_AND_SL_OPEN"

theorem rubanRC63StoryStatus_recorded :
    rubanRC63StoryStatus =
      "PARTIAL_RIBBON_INSTANCE_TWIST_ADAPTER_AND_SL_OPEN" := rfl

/-- Connection-integral increment remains registered independently of the adapter. -/
theorem rubanTwistedRibbon_connection_increment_eq (m : ℤ) :
    rubanConnectionIntegralIncrement m = (m : ℝ) :=
  rubanConnectionIntegralIncrement_eq m

end SST.FiniteCore
