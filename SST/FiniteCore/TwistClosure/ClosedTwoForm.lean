import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import SST.Vorticity.Helicity

/-!
# T049 — Closed two-form / local flux normalization (conditional)

Local flux normalization and axis-smoothness statements under an independently
certified embedded tubular chart hypothesis. Global exterior `d(·)=0` remains an
obligation when Mathlib exterior calculus coverage is insufficient. B007 reach is
**not** transferred to Gilbert/Ruban geometries.
-/

namespace SST.FiniteCore.TwistClosure

/-- Independently certified embedded tubular chart hypothesis (external certificate).

For the analytic Ruban centerline, prefer the concrete
`SST.FiniteCore.RubanEmbeddedTubularCertificate` (RC6.5) and the adapter
`toEmbeddedTubularChart`, which discharges `chartCertified` as `True` while
keeping the historical T049 interface. -/
structure EmbeddedTubularChart (E : Type*) where
  axis : ℝ → E
  radius : ℝ
  radius_pos : 0 < radius
  /-- Geometry-gate certificate. For Ruban RC6.5 this is discharged as `True` via
  `RubanEmbeddedTubularCertificate.toEmbeddedTubularChart`; the substantive
  witnesses live on the concrete certificate. -/
  chartCertified : Prop

/-- Local flux through a circular cross-section, normalized by circulation. -/
noncomputable def localFluxNormalized (Γ flux : ℝ) (_hΓ : Γ ≠ 0) : ℝ :=
  flux / Γ

/-- Under a certified tubular chart, local flux normalization is the identity on
the calibrated circulation (definitional). -/
theorem localFluxNormalized_id (Γ : ℝ) (hΓ : Γ ≠ 0) :
    localFluxNormalized Γ Γ hΓ = 1 :=
  div_self hΓ

/-- Axis smoothness: if the axis path is `C¹`, it is differentiable everywhere. -/
theorem axis_smooth_hasDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (axis : ℝ → E) (h : ContDiff ℝ 1 axis) (t : ℝ) :
    DifferentiableAt ℝ axis t :=
  h.differentiable_one.differentiableAt

/-!
## Axis regularity and closed forms (RC2 / Closure v0.1.2 read-only)

A polar-coordinate two-form closed away from the core axis does **not** establish
a globally smooth vorticity field. Angle-dependent radial normalization with a
nonzero central profile derivative can produce direction-dependent axial limits.

Formalizable fragments below; global Model C smoothness is not claimed.
-/

/-- Positive tubular Jacobian is required for a smooth coordinate chart. -/
def tubularJacobianPositive (h : ℝ) : Prop :=
  0 < h

theorem tubularJacobianPositive_of_lt {h : ℝ} (hh : 0 < h) :
    tubularJacobianPositive h :=
  hh

open Helicity MeasureTheory Set in
/-- A Cartesian curl field has zero net flux through a rectangular box when
the potential is C² and the curl has the box divergence theorem regularity. -/
theorem curl_zero_box_flux {A : VectorField} {a b : Coordinates} {t : ℝ}
    (hab : a ≤ b)
    (hA : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 2 (A i) (t, fromCoordinates x))
    (hF : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (curl A i) (t, fromCoordinates x)) :
    boxBoundaryFlux (curl A) a b t = 0 := by
  rw [← integral_div_eq_boxBoundaryFlux hab hF]
  calc
    _ = ∫ _ in Icc a b, (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact div_curl (hA x hx)
    _ = 0 := integral_zero _ _

/-- Recorded: off-axis closedness does not imply axis smoothness. -/
def axisSmoothnessObligation : String :=
  "UNRESOLVED_AXIS_SMOOTHNESS_FROM_OFF_AXIS_CLOSEDNESS"

theorem axis_smoothness_obligation_recorded :
    axisSmoothnessObligation =
      "UNRESOLVED_AXIS_SMOOTHNESS_FROM_OFF_AXIS_CLOSEDNESS" :=
  rfl

/-- No new physical Model C implementation in SST-Lean RC2. -/
def noNewModelCImplementation : String :=
  "NO_NEW_MODEL_C_IN_SST_LEAN_RC2"

theorem no_new_model_c_recorded :
    noNewModelCImplementation = "NO_NEW_MODEL_C_IN_SST_LEAN_RC2" :=
  rfl

/-!
## Unresolved obligations (registered, not discharged)

* Global `d ω = 0` for a continuum vorticity two-form on a general 3-manifold.
* Transfer of B007 tube-reach certificates to Gilbert or Ruban filament geometries.
* Identification of discrete BEM flux with continuum two-form flux without a chart.
* Global axis regularity for polar Model C profiles with angle-dependent normalization.
-/

end SST.FiniteCore.TwistClosure
