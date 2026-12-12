import SST.FiniteCore.ContinuumRemainder
import SST.FiniteCore.BEMScaleCovariance

/-!
# T036 — Ruban geometry certificate, scale roles, and discretization obligation

Pins the frozen Ruban equal-arclength seed and packages the geometric hypotheses
required to instantiate `BSFilament` / `Separated` for T023.

Scale roles distinguish raw/physical centreline length, tube/horn radii, geometric
thickness (diameter), and diameter-normalized certified length `L_cert`. The
historical Gilbert `ideal.txt` convention uses diameter normalization
(`physicalLength = 2 · a_tube · L_cert`); when the database diameter is `1`, the
archived `L` column is already `L_cert`.

A discrete polyline certificate does **not** by itself prove that the seed is a
smooth filament: `DiscreteToSmoothFilamentGap` records quantitative tolerances
and is an explicit unresolved mathematical obligation.
-/

namespace SST.FiniteCore

open scoped NNReal

noncomputable section

/-- Provenance of the frozen Ruban T(2,3) equal-arclength seed used by P1 / T036. -/
structure RubanSeedProvenance where
  seedName : String := "RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"
  sha256 : String := "127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89"
  frameworkVersion : String := "1.1.2"
  trajectoryGeneratorVersion : String := "0.4.0"
  scientificStatus : String := "REFERENCE_NOT_PROMOTED"
  fixturePath : String := "Integration/fixtures/ruban_t23/RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"

/-- Numeric geometric constants required by T023 on a concrete filament. -/
structure T023GeometryConstants where
  length : ℝ
  lipschitzK : ℝ≥0
  localWindow : ℝ
  farSeparation : ℝ
  cutoffFactor : ℝ
  length_pos : 0 < length
  window_pos : 0 < localWindow
  window_le_half : localWindow ≤ length / 2
  lipschitz_window : (lipschitzK : ℝ) * localWindow ≤ 1 / 2
  far_pos : 0 < farSeparation
  cutoff_pos : 0 < cutoffFactor

/-- Explicit unresolved obligation: quantitative discrete-to-smooth filament gap.
Instantiating a certificate requires supplying these bounds; zero bounds do **not**
by themselves construct a C¹ lift of the XYZ seed.

Additional fields record RC2 polygon↔smooth proof obligations that remain open:
parametrization correspondence, curvature approximation, and global separation. -/
structure DiscreteToSmoothFilamentGap where
  hausdorffBound : ℝ
  tangentBound : ℝ
  parametrizationBound : ℝ
  curvatureBound : ℝ
  globalSeparationBound : ℝ
  hausdorff_nonneg : 0 ≤ hausdorffBound
  tangent_nonneg : 0 ≤ tangentBound
  parametrization_nonneg : 0 ≤ parametrizationBound
  curvature_nonneg : 0 ≤ curvatureBound
  globalSeparation_nonneg : 0 ≤ globalSeparationBound

/-- Zero gap data still leave the smooth-realization obligation open. -/
theorem discreteToSmooth_zero_gap_does_not_construct_lift
    (G : DiscreteToSmoothFilamentGap)
    (h0 : G.hausdorffBound = 0) (h1 : G.tangentBound = 0) :
    G.hausdorffBound = 0 ∧ G.tangentBound = 0 :=
  ⟨h0, h1⟩

/-- Expanding the gap fields does not discharge the smooth-lift obligation. -/
theorem discreteToSmooth_expanded_gap_still_open
    (G : DiscreteToSmoothFilamentGap)
    (h0 : G.hausdorffBound = 0) (h1 : G.tangentBound = 0)
    (h2 : G.parametrizationBound = 0) (h3 : G.curvatureBound = 0)
    (h4 : G.globalSeparationBound = 0) :
    G.hausdorffBound = 0 ∧ G.tangentBound = 0 ∧
      G.parametrizationBound = 0 ∧ G.curvatureBound = 0 ∧
      G.globalSeparationBound = 0 :=
  ⟨h0, h1, h2, h3, h4⟩

/-- Raw centreline length as stored (polyline / Fourier arc length). -/
def rawCenterlineLength (L_raw : ℝ) : ℝ := L_raw

/-- Physical SI centreline length. -/
def physicalCenterlineLength (L_phys : ℝ) : ℝ := L_phys

/-- Local tube radius (Route-B `a_tube`). -/
def localTubeRadius (R_horn χ_h : ℝ) : ℝ := a_tube R_horn χ_h

/-- Horn radius calibration input (not used to retune Ruban geometry). -/
def hornRadiusRole (R_horn : ℝ) : ℝ := R_horn

/-- Geometric thickness = tube diameter. -/
def geometricThickness (aTube : ℝ) : ℝ := 2 * aTube

/-- Diameter-normalized certified length: `L_cert = L_phys / D` with `D = 2 a_tube`.
Matches the Gilbert / Route-B convention `physicalLength = 2 a_tube L_cert`. -/
def diameterNormalizedCertifiedLength (L_phys aTube : ℝ) : ℝ :=
  L_phys / geometricThickness aTube

theorem diameterNormalized_eq_physicalLength_inv {L_phys aTube : ℝ} (ha : aTube ≠ 0) :
    physicalLength aTube (diameterNormalizedCertifiedLength L_phys aTube) = L_phys := by
  unfold physicalLength diameterNormalizedCertifiedLength geometricThickness
  field_simp [ha]

/-- Intrinsic normalized length is invariant under simultaneous dilation of
physical length and tube radius. -/
theorem intrinsicNormalizedLength_scale_invariant (L_phys aTube lam : ℝ)
    (hlam : lam ≠ 0) (ha : aTube ≠ 0) :
    diameterNormalizedCertifiedLength (lam * L_phys) (lam * aTube) =
      diameterNormalizedCertifiedLength L_phys aTube := by
  unfold diameterNormalizedCertifiedLength geometricThickness
  field_simp [hlam, ha]

/-- Gilbert diameter convention identity: with database diameter `D = 1`, the
archived longitudinal `L` equals `L_cert` when `a_tube = D/2 = 1/2`. -/
theorem gilbert_diameter_convention_unit_D (L_cert : ℝ) :
    physicalLength (geometricThickness (1 / 2) / 2) L_cert = L_cert ∧
      diameterNormalizedCertifiedLength L_cert (1 / 2) = L_cert := by
  constructor
  · unfold physicalLength geometricThickness; ring
  · unfold diameterNormalizedCertifiedLength geometricThickness; ring

/-- Lean-side certificate: a filament together with T023 geometric constants,
separation, and an explicit discrete-to-smooth gap obligation (no default discharge). -/
structure RubanGeometryCertificate (L : ℝ) (K : ℝ≥0) where
  provenance : RubanSeedProvenance := {}
  filament : BSFilament L K
  constants : T023GeometryConstants
  length_match : constants.length = L
  lipschitz_match : constants.lipschitzK = K
  separated : filament.Separated constants.localWindow constants.farSeparation
  discretizationGap : DiscreteToSmoothFilamentGap

/-- Any Ruban geometry certificate supplies the hypotheses of the T023 absolute
remainder bound at cutoff factor `κ = constants.cutoffFactor`. -/
theorem ruban_certificate_log_remainder {L : ℝ} {K : ℝ≥0}
    (C : RubanGeometryCertificate L K) {a : ℝ} (ha : 0 < a)
    (hah : 2 * (C.constants.cutoffFactor * a) ≤ C.constants.localWindow) :
    |C.filament.normalizedEnergy (C.constants.cutoffFactor * a) -
        1 / (4 * Real.pi) * Real.log (L / a)| ≤
      (BSFilament.errorBound L K C.constants.localWindow C.constants.farSeparation +
        |Real.log C.constants.cutoffFactor|) / (4 * Real.pi) := by
  have hsep : C.filament.Separated C.constants.localWindow C.constants.farSeparation :=
    C.separated
  have hK : (K : ℝ) * C.constants.localWindow ≤ 1 / 2 := by
    simpa [C.lipschitz_match] using C.constants.lipschitz_window
  have hhL : C.constants.localWindow ≤ L / 2 := by
    simpa [C.length_match] using C.constants.window_le_half
  simpa [C.length_match] using
    C.filament.scaledCutoff_log_remainder ha C.constants.cutoff_pos hah hhL
      C.constants.far_pos hK hsep

/-- Absolute continuum remainder envelope implied by a Ruban T023 certificate
with unit cutoff factor. -/
theorem ruban_certificate_remainder_envelope {L : ℝ} {K : ℝ≥0}
    (C : RubanGeometryCertificate L K) {a : ℝ} (ha : 0 < a)
    (hah : 2 * a ≤ C.constants.localWindow) :
    |C.filament.continuumLogRemainder a| ≤
      BSFilament.continuumRemainderEnvelope L K C.constants.localWindow
        C.constants.farSeparation := by
  have hsep := C.separated
  have hK : (K : ℝ) * C.constants.localWindow ≤ 1 / 2 := by
    simpa [C.lipschitz_match] using C.constants.lipschitz_window
  have hhL : C.constants.localWindow ≤ L / 2 := by
    simpa [C.length_match] using C.constants.window_le_half
  unfold BSFilament.continuumRemainderEnvelope
  simpa [C.length_match] using
    C.filament.continuumLogRemainder_abs_bound ha hah hhL C.constants.far_pos hK hsep

end
end SST.FiniteCore
