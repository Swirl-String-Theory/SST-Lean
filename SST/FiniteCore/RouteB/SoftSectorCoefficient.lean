import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import SST.FiniteCore.TwistClosure.B001SphericalReduction
import SST.FiniteCore.TwistClosure.GPPhaseGradient

/-!
# T043 — Soft-sector coefficient + physical mode admissibility (RC2)

Separates the dimension of the affine harmonic space (`1 + 3 = 4`) from the number
of physically admissible pressure modes.

Keeps the spherical Laplace spectrum `−ℓ(ℓ+1)` as a **distinct** operator from the
B001 surface-variation spectrum `k(ℓ) = (ℓ−1)(ℓ+2)`.

Does **not** promote the four-sector / `16π/3` coefficient beyond the stated
conditional reduction. Physical bridges remain explicit hypotheses.
-/

namespace SST.FiniteCore.RouteB

open SST.FiniteCore.TwistClosure

/-- Affine harmonic space dimension: monopole (1) + translational dipole (3). -/
def affineHarmonicDimension : ℕ := 1 + 3

theorem affineHarmonicDimension_eq_four : affineHarmonicDimension = 4 := rfl

/-- Soft-sector index count used historically by Route-B (model choice). -/
def softSectorCount : ℕ := 4

theorem softSectorCount_eq_affineHarmonicDimension :
    softSectorCount = affineHarmonicDimension := rfl

/-! ## Distinct Laplace spectrum (not the B001 surface-variation operator) -/

/-- Spherical Laplace symbol under the convention `−ℓ(ℓ+1)`. -/
def sphericalLaplaceSymbol (ell : ℕ) : ℝ := -((ell : ℝ) * (ell + 1))

theorem sphericalLaplace_nonpos (ell : ℕ) : sphericalLaplaceSymbol ell ≤ 0 := by
  unfold sphericalLaplaceSymbol
  have : 0 ≤ (ell : ℝ) * (ell + 1) := by positivity
  linarith

/-! ## B001 surface-variation spectrum `k(ℓ) = (ℓ−1)(ℓ+2)` -/

/-- B001 surface-variation eigenvalue used by the pressure-work reduction. -/
def b001SurfaceVariationSpectrum (ell : ℕ) : ℝ :=
  ((ell : ℝ) - 1) * ((ell : ℝ) + 2)

theorem b001SurfaceVariation_eq (ell : ℕ) :
    b001SurfaceVariationSpectrum ell = ((ell : ℝ) - 1) * ((ell : ℝ) + 2) :=
  rfl

theorem b001SurfaceVariation_zero_iff (ell : ℕ) :
    b001SurfaceVariationSpectrum ell = 0 ↔ ell = 1 := by
  unfold b001SurfaceVariationSpectrum
  constructor
  · intro h
    have hmul : (ell : ℝ) - 1 = 0 ∨ (ell : ℝ) + 2 = 0 := mul_eq_zero.mp h
    rcases hmul with h0 | h2
    · have : (ell : ℝ) = 1 := by linarith
      exact_mod_cast this
    · have : (ell : ℝ) = -2 := by linarith
      have : (0 : ℝ) ≤ ell := Nat.cast_nonneg _
      linarith
  · intro h
    subst h
    norm_num

theorem b001SurfaceVariation_nonpos_iff (ell : ℕ) :
    b001SurfaceVariationSpectrum ell ≤ 0 ↔ ell ≤ 1 := by
  unfold b001SurfaceVariationSpectrum
  constructor
  · intro h
    by_contra hne
    have hell : 2 ≤ ell := by omega
    have hpos : (0 : ℝ) < ((ell : ℝ) - 1) * ((ell : ℝ) + 2) := by
      have h1 : (0 : ℝ) < (ell : ℝ) - 1 := by
        have : (1 : ℝ) < ell := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hell)
        linarith
      have h2 : (0 : ℝ) < (ell : ℝ) + 2 := by positivity
      positivity
    linarith
  · intro hell
    have hcases : ell = 0 ∨ ell = 1 := by omega
    rcases hcases with rfl | rfl <;> norm_num

theorem b001SurfaceVariation_pos_of_ge_two {ell : ℕ} (hell : 2 ≤ ell) :
    0 < b001SurfaceVariationSpectrum ell := by
  unfold b001SurfaceVariationSpectrum
  have h1 : (0 : ℝ) < (ell : ℝ) - 1 := by
    have : (1 : ℝ) < ell := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hell)
    linarith
  have h2 : (0 : ℝ) < (ell : ℝ) + 2 := by positivity
  positivity

/-- Spherical-harmonic multiplicity `2ℓ+1` summed over the soft indices `ℓ=0,1`. -/
theorem softMultiplicity_sum_eq_four :
    (2 * (0 : ℕ) + 1) + (2 * 1 + 1) = 4 := by
  decide

/-- Soft multiplicity sum equals the affine harmonic dimension, but this does **not**
by itself identify physically admissible pressure modes. -/
theorem softMultiplicity_eq_affineHarmonicDimension :
    (2 * (0 : ℕ) + 1) + (2 * 1 + 1) = affineHarmonicDimension := by
  simp [affineHarmonicDimension]

/-! ## Unit-ball volume via radial integral (T051) -/

/-- Unit-ball volume from the radial weight `∫₀¹ r² dr = 1/3` and full solid angle `4π`. -/
theorem unitBall_volume_integral :
    (4 : ℝ) * Real.pi * (∫ r in (0 : ℝ)..1, r ^ 2) = (4 : ℝ) / 3 * Real.pi := by
  rw [unitBall_radial_third]
  ring

/-- Conditional four-sector pressure-work normalization `16π/3` under the stated
reduction: four equal sectors times unit-ball volume factor `4π/3`. -/
noncomputable def fourSectorPressureWork : ℝ :=
  (softSectorCount : ℝ) * ((4 : ℝ) / 3 * Real.pi)

theorem fourSectorPressureWork_eq :
    fourSectorPressureWork = (16 : ℝ) / 3 * Real.pi := by
  unfold fourSectorPressureWork softSectorCount
  ring

/-! ## Cycle-averaged oscillator equipartition via ∫ sin² / ∫ cos² -/

/-! ## Cycle-averaged oscillator equipartition via ∫ sin² / ∫ cos² -/

/-- Antiderivative identity: `(t/2 - sin(2t)/4)' = sin² t`. -/
private theorem hasDerivAt_sin_sq_antideriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => u / 2 - Real.sin (2 * u) / 4) (Real.sin t ^ 2) t := by
  have hHalf : HasDerivAt (fun u : ℝ => u / 2) ((1 : ℝ) / 2) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have hSin2 : HasDerivAt (fun u : ℝ => Real.sin (2 * u)) (Real.cos (2 * t) * 2) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
  have hSin4 : HasDerivAt (fun u : ℝ => Real.sin (2 * u) / 4) ((Real.cos (2 * t) * 2) / 4) t :=
    hSin2.div_const (4 : ℝ)
  have hDiff :
      HasDerivAt (fun u : ℝ => u / 2 - Real.sin (2 * u) / 4)
        ((1 : ℝ) / 2 - (Real.cos (2 * t) * 2) / 4) t :=
    hHalf.sub hSin4
  have hEq : (1 : ℝ) / 2 - (Real.cos (2 * t) * 2) / 4 = Real.sin t ^ 2 := by
    have hc : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := by
      simpa [pow_two] using Real.cos_two_mul' t
    nlinarith [Real.cos_sq_add_sin_sq t, hc]
  convert hDiff using 1
  exact hEq.symm

private theorem sin_four_pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
  have : (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
  rw [this, Real.sin_add, Real.sin_two_pi, Real.cos_two_pi]
  ring

private theorem integral_sin_sq_zero_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t ^ 2 = Real.pi := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u : ℝ => u / 2 - Real.sin (2 * u) / 4) (Real.sin t ^ 2) t :=
    fun t _ => hasDerivAt_sin_sq_antideriv t
  have hint : IntervalIntegrable (fun t : ℝ => Real.sin t ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  -- Expand F(b)-F(a) explicitly (note F uses sin(2·0) at the lower limit).
  change
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t ^ 2 =
        ((2 * Real.pi) / 2 - Real.sin (2 * (2 * Real.pi)) / 4) -
          (0 / 2 - Real.sin (2 * (0 : ℝ)) / 4) at h
  have h0 : Real.sin (2 * (0 : ℝ)) = 0 := by simp
  rw [sin_four_pi, h0] at h
  linarith

/-- Mean of `sin²` over one period equals `1/2`. -/
theorem mean_sin_sq_eq_half :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t ^ 2) / (2 * Real.pi) = (1 : ℝ) / 2 := by
  rw [integral_sin_sq_zero_two_pi]
  have hden : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (div_eq_iff hden).2 (by ring)

/-- Antiderivative identity: `(t/2 + sin(2t)/4)' = cos² t`. -/
private theorem hasDerivAt_cos_sq_antideriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => u / 2 + Real.sin (2 * u) / 4) (Real.cos t ^ 2) t := by
  have hHalf : HasDerivAt (fun u : ℝ => u / 2) ((1 : ℝ) / 2) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have hSin2 : HasDerivAt (fun u : ℝ => Real.sin (2 * u)) (Real.cos (2 * t) * 2) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
  have hSin4 : HasDerivAt (fun u : ℝ => Real.sin (2 * u) / 4) ((Real.cos (2 * t) * 2) / 4) t :=
    hSin2.div_const (4 : ℝ)
  have hDiff :
      HasDerivAt (fun u : ℝ => u / 2 + Real.sin (2 * u) / 4)
        ((1 : ℝ) / 2 + (Real.cos (2 * t) * 2) / 4) t :=
    hHalf.add hSin4
  have hEq : (1 : ℝ) / 2 + (Real.cos (2 * t) * 2) / 4 = Real.cos t ^ 2 := by
    have hc : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := by
      simpa [pow_two] using Real.cos_two_mul' t
    nlinarith [Real.cos_sq_add_sin_sq t, hc]
  convert hDiff using 1
  exact hEq.symm

private theorem integral_cos_sq_zero_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2 = Real.pi := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u : ℝ => u / 2 + Real.sin (2 * u) / 4) (Real.cos t ^ 2) t :=
    fun t _ => hasDerivAt_cos_sq_antideriv t
  have hint : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  change
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2 =
        ((2 * Real.pi) / 2 + Real.sin (2 * (2 * Real.pi)) / 4) -
          (0 / 2 + Real.sin (2 * (0 : ℝ)) / 4) at h
  have h0 : Real.sin (2 * (0 : ℝ)) = 0 := by simp
  rw [sin_four_pi, h0] at h
  linarith

/-- Mean of `cos²` over one period equals `1/2`. -/
theorem mean_cos_sq_eq_half :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2) / (2 * Real.pi) = (1 : ℝ) / 2 := by
  rw [integral_cos_sq_zero_two_pi]
  have hden : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (div_eq_iff hden).2 (by ring)

/-- Cycle-averaged equipartition: kinetic and potential quadratic averages each
carry half of `k A²` over a period (explicit trig integrals, not the oscillator
energy definition). -/
theorem cycle_averaged_equipartition (k A : ℝ) :
    k * A ^ 2 * ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t ^ 2) / (2 * Real.pi)) =
      (1 / 2) * (k * A ^ 2) ∧
    k * A ^ 2 * ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2) / (2 * Real.pi)) =
      (1 / 2) * (k * A ^ 2) := by
  constructor
  · rw [mean_sin_sq_eq_half]; ring
  · rw [mean_cos_sq_eq_half]; ring

/-! ## Physical mode admissibility audits (explicit filters, not promotions) -/

/-- Monopole admissibility requires an explicit volume-preserving certificate. -/
def monopoleAdmissible (volumePreservingCertificate : Prop) : Prop :=
  volumePreservingCertificate

/-- Dipole admissibility requires an explicit fixed-center certificate. -/
def dipoleAdmissible (fixedCenterCertificate : Prop) : Prop :=
  fixedCenterCertificate

/-- Unit-amplitude normalization hypothesis for a pressure mode. -/
def unitAmplitudeNormalization (A : ℝ) : Prop := A = 1

/-- Finite-cell ↔ oscillator energy identification is an explicit bridge hypothesis. -/
def finiteCellOscillatorBridge (E_cell E_osc : ℝ) : Prop := E_cell = E_osc

/-- Physically admissible pressure-mode count is at most the affine dimension, and
may be strictly smaller after monopole/dipole filters. -/
theorem admissible_count_le_affine (admissibleCount : ℕ)
    (h : admissibleCount ≤ affineHarmonicDimension) :
    admissibleCount ≤ 4 := by
  simpa [affineHarmonicDimension_eq_four] using h

/-- Without volume and center certificates, soft-sector indices are not promoted. -/
theorem softSector_not_automatically_admissible
    {volCert centerCert : Prop}
    (hMono : ¬ volCert) (hDip : ¬ centerCert) :
    ¬ monopoleAdmissible volCert ∧ ¬ dipoleAdmissible centerCert :=
  ⟨hMono, hDip⟩

/-- Unit amplitude is an explicit hypothesis, not an automatic normalization. -/
theorem unit_amplitude_requires_hypothesis {A : ℝ}
    (h : unitAmplitudeNormalization A) : A = 1 :=
  h

/-- Finite-cell / oscillator identification is an explicit bridge. -/
theorem finite_cell_bridge_requires_hypothesis {E_cell E_osc : ℝ}
    (h : finiteCellOscillatorBridge E_cell E_osc) : E_cell = E_osc :=
  h

/-- GP phase gradient `k` and physical twist `q` remain distinct unresolved types. -/
theorem phase_gradient_not_twist_reuse
    (k : GPPhaseGradientParam) (q : PhysicalTwistParam)
    (hAlias : k.value = q.value → False) :
    ¬ k.value = q.value :=
  gp_phase_not_twist k q hAlias

end SST.FiniteCore.RouteB
