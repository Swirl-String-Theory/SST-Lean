import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import SST.FiniteCore.RubanAnalytic
import SST.FiniteCore.RubanFraming

/-!
# Twisted Ruban ribbons (RC6.3)

Defines the twisted normal field and push-off for integer winding labels, recovers
the native normal at `m = 0`, and records endpoint obligations for twist increment
and Gauss self-linking. Full `Ribbon` packaging and `hLocal` / linking-increment
closure continue in subsequent commits of this story.
-/

namespace SST.FiniteCore

open Real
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

/-- Endpoint obligation: twist increment `Tw(m)-Tw(0)=m`. -/
def rubanTwistIncrementObligation : String :=
  "OPEN: rubanTwistedRibbon_twist_eq_native_add_winding"

theorem rubanTwistIncrementObligation_recorded :
    rubanTwistIncrementObligation =
      "OPEN: rubanTwistedRibbon_twist_eq_native_add_winding" := rfl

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

/-- RC6.3 story status: framing/push-off definitions present; SL endpoint still open. -/
def rubanRC63StoryStatus : String := "PARTIAL_DEFINITIONS_NO_SL_ENDPOINT"

theorem rubanRC63StoryStatus_recorded :
    rubanRC63StoryStatus = "PARTIAL_DEFINITIONS_NO_SL_ENDPOINT" := rfl

end SST.FiniteCore
