import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Basic
import SST.FiniteCore.BiotSavartAsymptotics

/-!
# Analytic Ruban T(2,3) centerline (A008 read-only source)

Formalizes the analytic torus-knot parametrization used by Workbench A008
`Ruban_T23_TwistSweep_v0.3.0` as a Lean mathematical object.

\[
X_b(t) = R_0\bigl((1+b\cos 3t)\cos 2t,\;(1+b\cos 3t)\sin 2t,\;b\sin 3t\bigr).
\]

Native outward torus-normal framing convention (A008, immutable):

- `SL_native(0) = -6`
- `SL_native(m) = m - 6`

These are topological framing labels for the oriented T(2,3) curve with
`|p·q| = 6`. They are **not** proofs that nine winding sectors are physically
selected, and they do not identify reference-frame twist with physical internal
vorticity twist.

The discrete XYZ fixture under T036 remains immutable and
`REFERENCE_NOT_PROMOTED`. Coordinate sampling equivalence is distinct from
raw-file SHA equivalence. Analytic reach bounds for `0.150 ≤ b ≤ 0.156`
remain candidate obligations (not Lean evidence).
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace

private noncomputable def e0 : EulerSpace3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private noncomputable def e1 : EulerSpace3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private noncomputable def e2 : EulerSpace3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Analytic Ruban T(2,3) centerline at amplitude `b` and torus scale `R0`. -/
noncomputable def rubanCenterline (R0 b t : ℝ) : EulerSpace3 :=
  let ρ := 1 + b * Real.cos (3 * t)
  (R0 * ρ * Real.cos (2 * t)) • e0 +
    (R0 * ρ * Real.sin (2 * t)) • e1 +
    (R0 * b * Real.sin (3 * t)) • e2

theorem rubanCenterline_x (R0 b t : ℝ) :
    rubanCenterline R0 b t 0 =
      R0 * ((1 + b * Real.cos (3 * t)) * Real.cos (2 * t)) := by
  simp [rubanCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem rubanCenterline_y (R0 b t : ℝ) :
    rubanCenterline R0 b t 1 =
      R0 * ((1 + b * Real.cos (3 * t)) * Real.sin (2 * t)) := by
  simp [rubanCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem rubanCenterline_z (R0 b t : ℝ) :
    rubanCenterline R0 b t 2 = R0 * (b * Real.sin (3 * t)) := by
  simp [rubanCenterline, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply]
  ring

/-- Periodicity with period `2π` in the angular parameter. -/
theorem rubanCenterline_periodic (R0 b : ℝ) :
    Function.Periodic (rubanCenterline R0 b) (2 * Real.pi) := by
  intro t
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
  simp [rubanCenterline, hcos2, hsin2, hcos3, hsin3]

/-- Speed squared of the analytic curve (A008 formula). -/
noncomputable def rubanSpeedSq (b t : ℝ) : ℝ :=
  4 * (1 + b * Real.cos (3 * t)) ^ 2 + 9 * b ^ 2

/-- Velocity in the angular parametrization, before arclength reparametrization. -/
noncomputable def rubanVelocity (R0 b t : ℝ) : EulerSpace3 :=
  let r := 1 + b * Real.cos (3 * t)
  let dr := b * (-Real.sin (3 * t) * 3)
  (R0 * (dr * Real.cos (2 * t) + r * (-Real.sin (2 * t) * 2))) • e0 +
    (R0 * (dr * Real.sin (2 * t) + r * (Real.cos (2 * t) * 2))) • e1 +
    (R0 * (b * (Real.cos (3 * t) * 3))) • e2

theorem hasDerivAt_rubanCenterline (R0 b t : ℝ) :
    HasDerivAt (rubanCenterline R0 b) (rubanVelocity R0 b t) t := by
  have hArg (k : ℝ) : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have hCos (k : ℝ) :
      HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * t)).comp t (hArg k)
  have hSin (k : ℝ) :
      HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * t)).comp t (hArg k)
  have hr := ((hCos 3).const_mul b).const_add 1
  have hx := ((hr.mul (hCos 2)).const_mul R0).smul_const e0
  have hy := ((hr.mul (hSin 2)).const_mul R0).smul_const e1
  have hz := (((hSin 3).const_mul b).const_mul R0).smul_const e2
  have h := (hx.add hy).add hz
  have hf : rubanCenterline R0 b =
      (fun x => (R0 * ((1 + b * Real.cos (3 * x)) * Real.cos (2 * x))) • e0) +
      (fun x => (R0 * ((1 + b * Real.cos (3 * x)) * Real.sin (2 * x))) • e1) +
      (fun x => (R0 * (b * Real.sin (3 * x))) • e2) := by
    funext x
    simp only [rubanCenterline, Pi.add_apply]
    simp only [mul_assoc]
  rw [hf]
  exact h

theorem rubanCenterline_deriv_norm_sq (R0 b t : ℝ) :
    ‖deriv (rubanCenterline R0 b) t‖ ^ 2 = R0 ^ 2 * rubanSpeedSq b t := by
  rw [(hasDerivAt_rubanCenterline R0 b t).deriv, EuclideanSpace.norm_sq_eq]
  simp [rubanVelocity, rubanSpeedSq, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2]
  linear_combination
    (R0 ^ 2 * ((-3 * b * Real.sin (3 * t)) ^ 2 + 4 * (1 + b * Real.cos (3 * t)) ^ 2)) *
      (Real.sin_sq_add_cos_sq (2 * t)) +
    (R0 ^ 2 * 9 * b ^ 2) * (Real.sin_sq_add_cos_sq (3 * t))

/-- A matched parameter supplies a common witness for a point on a sampled
edge and its analytic counterpart. Endpoint errors and analytic arc variation
give the enclosure for the interpolating segment. -/
theorem ruban_sampled_edge_error (R0 b s t x u δ ε : ℝ) (P Q : EulerSpace3)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hP : ‖P - rubanCenterline R0 b s‖ ≤ δ)
    (hQ : ‖Q - rubanCenterline R0 b t‖ ≤ δ)
    (hs : ‖rubanCenterline R0 b s - rubanCenterline R0 b x‖ ≤ ε)
    (ht : ‖rubanCenterline R0 b t - rubanCenterline R0 b x‖ ≤ ε) :
    ‖(1 - u) • P + u • Q - rubanCenterline R0 b x‖ ≤ δ + ε := by
  let X := rubanCenterline R0 b x
  have hPX : ‖P - X‖ ≤ δ + ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (rubanCenterline R0 b s) _).trans (add_le_add hP hs)
  have hQX : ‖Q - X‖ ≤ δ + ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (rubanCenterline R0 b t) _).trans (add_le_add hQ ht)
  change ‖(1 - u) • P + u • Q - X‖ ≤ _
  rw [show (1 - u) • P + u • Q - X = (1 - u) • (P - X) + u • (Q - X) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu'), Real.norm_of_nonneg hu]
  nlinarith [mul_le_mul_of_nonneg_left hPX (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left hQX hu]

/-- For `|b| < 1` the planar radius factor stays positive. -/
theorem ruban_radius_factor_pos {b t : ℝ} (hb : |b| < 1) :
    0 < 1 + b * Real.cos (3 * t) := by
  have hcos : |Real.cos (3 * t)| ≤ 1 := abs_cos_le_one _
  have hmul : |b * Real.cos (3 * t)| ≤ |b| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hcos (abs_nonneg b)
  have habs : |b * Real.cos (3 * t)| < 1 := lt_of_le_of_lt hmul hb
  have hlt := abs_lt.mp habs
  linarith [hlt.1]

/-- Positive speed lower bound under `|b| < 1`. -/
theorem rubanSpeedSq_pos {b t : ℝ} (hb : |b| < 1) :
    0 < rubanSpeedSq b t := by
  unfold rubanSpeedSq
  have hrad := ruban_radius_factor_pos (b := b) (t := t) hb
  have : 0 < (1 + b * Real.cos (3 * t)) ^ 2 := sq_pos_of_pos hrad
  positivity

/-- Native A008 self-linking label: `SL_native(m) = m - 6`. -/
def slNative (m : ℤ) : ℤ := m - 6

theorem slNative_zero : slNative 0 = -6 := by decide

theorem slNative_add (m : ℤ) : slNative m = m - 6 := rfl

/-- Framing increment: each added turn increases native self-linking by 1. -/
theorem slNative_succ (m : ℤ) : slNative (m + 1) = slNative m + 1 := by
  simp [slNative]; ring

/-- Distinct winding labels remain distinct (do not collapse m=0 to m=3 or m=6). -/
theorem slNative_injective : Function.Injective slNative := by
  intro a b h
  simpa [slNative] using h

/-- Reference self-linking at m=0 is −6 (oriented torus framing of T(2,3)). -/
theorem slNative_ref_eq_neg_six : slNative 0 = -6 := slNative_zero

/-- Selected A008 benchmark labels at B0≈0.154 (topological only). -/
theorem slNative_benchmarks :
    slNative 0 = -6 ∧ slNative 3 = -3 ∧ slNative 6 = 0 ∧
      slNative 9 = 3 ∧ slNative 12 = 6 := by
  decide

/-- Candidate reach lower bound for the A008 amplitude window (obligation only). -/
def rubanReachCandidate (R0 : ℝ) : ℝ := (0.140385 : ℝ) * R0

/-- Explicit unresolved analytic reach obligation for `0.150 ≤ b ≤ 0.156`. -/
def rubanAnalyticReachObligation : String :=
  "UNRESOLVED_A008_ANALYTIC_REACH_0p150_0p156"

theorem ruban_analytic_reach_obligation_recorded :
    rubanAnalyticReachObligation =
      "UNRESOLVED_A008_ANALYTIC_REACH_0p150_0p156" :=
  rfl

/-- Scientific status of the discrete Ruban fixture remains unpromoted. -/
def rubanAnalyticScientificStatus : String := "REFERENCE_NOT_PROMOTED"

theorem ruban_analytic_status_not_promoted :
    rubanAnalyticScientificStatus = "REFERENCE_NOT_PROMOTED" :=
  rfl

/-- Distinguishes analytic curve, sampled polygon, and physical tube objects. -/
inductive RubanGeometryObjectKind
  | analyticCurve
  | sampledPolygon
  | smoothInterpolant
  | framedDiagnosticRibbon
  | embeddedFiniteCoreTube
deriving DecidableEq, Repr

theorem analytic_ne_sampled :
    RubanGeometryObjectKind.analyticCurve ≠ RubanGeometryObjectKind.sampledPolygon := by
  decide

theorem analytic_ne_physical_tube :
    RubanGeometryObjectKind.analyticCurve ≠
      RubanGeometryObjectKind.embeddedFiniteCoreTube := by
  decide

end SST.FiniteCore
