import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SST.FiniteCore.RubanAnalytic
import SST.Vorticity.Helicity

/-!
# Ruban Frenet–Serret style framing for twisted ribbons (RC6.3)

Constructs the unit tangent `T`, native normal `N`, and binormal `B = T × N`
for the analytic Ruban centerline, together with integer winding phases and
rotated normals `N_m`.

Angular phase uses `f(t) = t/(2π)` so `f(t+2π)=f(t)+1`.
Equal-arclength phase uses normalized speed measure along one period.
-/

namespace SST.FiniteCore

open Real
open scoped ContDiff InnerProductSpace Matrix

/-- Euclidean cross product matching the T011 / Ribbon convention. -/
noncomputable def euclidCross (v w : EulerSpace3) : EulerSpace3 :=
  Helicity.fromCoordinates (v.ofLp ⨯₃ w.ofLp)

/-- Positive angular speed of the Ruban centerline. -/
theorem rubanVelocity_norm_pos {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    0 < ‖rubanVelocity R0 b t‖ := by
  have hder : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
    (hasDerivAt_rubanCenterline R0 b t).deriv
  have hsq := rubanCenterline_deriv_norm_sq R0 b t
  have hpos : 0 < R0 ^ 2 * rubanSpeedSq b t :=
    mul_pos (sq_pos_of_pos hR0) (rubanSpeedSq_pos (b := b) (t := t) hb)
  have hsq_pos : 0 < ‖deriv (rubanCenterline R0 b) t‖ ^ 2 := by
    rwa [hsq]
  have hne : deriv (rubanCenterline R0 b) t ≠ 0 :=
    norm_ne_zero_iff.mp ((sq_pos_iff).mp hsq_pos)
  have hnorm_pos : 0 < ‖deriv (rubanCenterline R0 b) t‖ :=
    norm_pos_iff.mpr hne
  rwa [hder] at hnorm_pos

/-- Unit tangent of the analytic Ruban centerline. -/
noncomputable def rubanUnitTangent (R0 b t : ℝ) : EulerSpace3 :=
  (‖rubanVelocity R0 b t‖)⁻¹ • rubanVelocity R0 b t

theorem rubanUnitTangent_norm {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanUnitTangent R0 b t‖ = 1 := by
  have hpos := rubanVelocity_norm_pos (R0 := R0) (b := b) (t := t) hR0 hb
  simp [rubanUnitTangent, norm_smul]
  field_simp [hpos.ne']

theorem rubanUnitTangent_orthogonal_normal {R0 b t : ℝ} (_hR0 : 0 < R0) (_hb : |b| < 1) :
    ⟪rubanUnitTangent R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
  have hgeom := (rubanTorusNormal_geometry R0 b).2.2 t
  have hder : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
    (hasDerivAt_rubanCenterline R0 b t).deriv
  have hinter : ⟪rubanVelocity R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    simpa [hder] using hgeom.2
  simp [rubanUnitTangent, real_inner_smul_left, hinter]

/-- Oriented second normal (binormal) `B = T × N`. -/
noncomputable def rubanBinormal (R0 b t : ℝ) : EulerSpace3 :=
  euclidCross (rubanUnitTangent R0 b t) (rubanTorusNormal t)

/-- Angular normalized phase with `f(t+2π)=f(t)+1`. -/
noncomputable def rubanAngularPhase (t : ℝ) : ℝ := t / (2 * Real.pi)

theorem rubanAngularPhase_periodic_increment (t : ℝ) :
    rubanAngularPhase (t + 2 * Real.pi) = rubanAngularPhase t + 1 := by
  unfold rubanAngularPhase
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  calc
    (t + 2 * Real.pi) / (2 * Real.pi)
        = t / (2 * Real.pi) + (2 * Real.pi) / (2 * Real.pi) := by rw [add_div]
      _ = t / (2 * Real.pi) + 1 := by rw [div_self h2pi]
      _ = t / (2 * Real.pi) + 1 := rfl

/-- Winding phase `χ_m = 2π m f` for the angular convention. -/
noncomputable def rubanAngularWindingPhase (m : ℤ) (t : ℝ) : ℝ :=
  (2 * Real.pi) * (m : ℝ) * rubanAngularPhase t

theorem rubanAngularWindingPhase_eq_mul (m : ℤ) (t : ℝ) :
    rubanAngularWindingPhase m t = (m : ℝ) * t := by
  simp [rubanAngularWindingPhase, rubanAngularPhase]
  field_simp [Real.pi_ne_zero]

/-- Twisted normal field under angular winding `m`. -/
noncomputable def rubanTwistedNormal_angular (R0 b : ℝ) (m : ℤ) (t : ℝ) : EulerSpace3 :=
  let χ := rubanAngularWindingPhase m t
  Real.cos χ • rubanTorusNormal t + Real.sin χ • rubanBinormal R0 b t

/-- Angular push-off of the twisted ribbon. -/
noncomputable def rubanTwistedPushOff_angular (R0 b : ℝ) (m : ℤ) (ε t : ℝ) : EulerSpace3 :=
  rubanCenterline R0 b t + ε • rubanTwistedNormal_angular R0 b m t

/-- Equal-arclength phase obligation: normalized cumulative speed over one period.
Angular winding is the primary RC6.3 construction; arclength winding must be
supplied separately without silently identifying local twist densities. -/
def rubanArclengthPhaseObligation : String :=
  "OPEN: rubanArclengthPhase with f(t+2π)=f(t)+1 via ‖X'‖ measure"

theorem rubanArclengthPhaseObligation_recorded :
    rubanArclengthPhaseObligation =
      "OPEN: rubanArclengthPhase with f(t+2π)=f(t)+1 via ‖X'‖ measure" :=
  rfl

/-- Correspondence statement: angular phase increments by 1 per turn; arclength
phase is recorded as a separate obligation (local twist densities need not coincide). -/
theorem ruban_phase_conventions_recorded :
    (∀ t, rubanAngularPhase (t + 2 * Real.pi) = rubanAngularPhase t + 1) ∧
      rubanArclengthPhaseObligation =
        "OPEN: rubanArclengthPhase with f(t+2π)=f(t)+1 via ‖X'‖ measure" :=
  ⟨rubanAngularPhase_periodic_increment, rubanArclengthPhaseObligation_recorded⟩

/-- Shared qualitative normal-separation radius placeholder for general `|b|<1`.
A concrete positive ε-bound for twisted normals is established in `RubanTwistedRibbon`. -/
noncomputable def rubanQualitativeNormalRadius (R0 b : ℝ) : ℝ := R0 * (1 - |b|) / 4

theorem rubanQualitativeNormalRadius_pos {R0 b : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    0 < rubanQualitativeNormalRadius R0 b := by
  have : 0 < 1 - |b| := sub_pos.mpr hb
  simp [rubanQualitativeNormalRadius]
  positivity

end SST.FiniteCore
