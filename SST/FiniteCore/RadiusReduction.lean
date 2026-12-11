import SST.FiniteCore.ContactBarrier
import SST.Vorticity.Circulation
import SST.Vorticity.HelicityEnergyBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SST.FiniteCore

open MeasureTheory Set
open Helicity (Coordinates fromCoordinates)
open scoped ContDiff

noncomputable section

/-- T017's kinetic density in a cylindrical shell model. The input is the
mean squared speed on a shell and the volume per radial increment is `2π r L`. -/
def shellKineticEnergy (ρ L : ℝ) (speedSq : ℝ → ℝ) (lo hi : ℝ) : ℝ :=
  ∫ r in lo..hi, (ρ * speedSq r / 2) * (2 * Real.pi * r * L)

/-- A constant mean squared core speed gives half the density times the
squared speed times the model core volume. -/
theorem shellKineticEnergy_core (ρ L v a : ℝ) :
    shellKineticEnergy ρ L (fun _ => v ^ 2) 0 a =
      Real.pi / 2 * ρ * v ^ 2 * a ^ 2 * L := by
  have hShell : EqOn (fun r : ℝ => (ρ * v ^ 2 / 2) * (2 * Real.pi * r * L))
      (fun r => (Real.pi * ρ * v ^ 2 * L) * r) (uIcc 0 a) := by
    intro r _
    ring
  rw [shellKineticEnergy, intervalIntegral.integral_congr hShell,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Integrating the line-vortex speed with constant signed circulation gives
the logarithm and the straight-annulus coefficient. -/
theorem shellKineticEnergy_annulus {ρ Γ L a b : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hΓ : ∀ r ∈ Icc a b, 2 * Real.pi * r * w r = Γ) :
    shellKineticEnergy ρ L (fun r => w r ^ 2) a b =
      ρ * Γ ^ 2 * L / (4 * Real.pi) * Real.log (b / a) := by
  have hb := ha.trans_le hab
  have hShell : EqOn (fun r => (ρ * w r ^ 2 / 2) * (2 * Real.pi * r * L))
      (fun r => (ρ * Γ ^ 2 * L / (4 * Real.pi)) * r⁻¹) (uIcc a b) := by
    intro r hr
    rw [uIcc_of_le hab] at hr
    have hrpos := ha.trans_le hr.1
    rw [← hΓ r hr]
    field_simp [Real.pi_ne_zero, hrpos.ne']
    ring
  rw [shellKineticEnergy, intervalIntegral.integral_congr hShell,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

/-- Apply T002 on every meridian of the straight annular model. -/
theorem shellKineticEnergy_annulus_of_circular_flow {ρ Γ L a b : ℝ} {w : ℝ → ℝ}
    (velocity : ℂ → ℂ) (center : ℂ) (ha : 0 < a) (hab : a ≤ b)
    (hΓ : ∀ r ∈ Icc a b, circulationAlong velocity (circleMap center r) 0 (2 * Real.pi) = Γ)
    (hTangent : ∀ r ∈ Icc a b, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      velocity (circleMap center r θ) = w r • circleUnitTangent center r θ) :
    shellKineticEnergy ρ L (fun r => w r ^ 2) a b =
      ρ * Γ ^ 2 * L / (4 * Real.pi) * Real.log (b / a) := by
  apply shellKineticEnergy_annulus ha hab
  intro r hr
  exact (circulation_circle_of_constant_tangent velocity center
    (ha.trans_le hr.1) (hTangent r hr)).symm.trans (hΓ r hr)

/-- The legacy fit multiplies the straight-annulus energy by `4π A` and
adds an offset `ρ Γ² L B` independent of the trial radius. -/
theorem radiusEnergy_eq_shell_model {ρ Γ L A B v a : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (haL : a ≤ L) (hΓ : ∀ r ∈ Icc a L, 2 * Real.pi * r * w r = Γ) :
    radiusEnergy ρ Γ L A B v a =
      shellKineticEnergy ρ L (fun _ => v ^ 2) 0 a +
        (4 * Real.pi * A * shellKineticEnergy ρ L (fun r => w r ^ 2) a L +
          ρ * Γ ^ 2 * L * B) := by
  rw [radiusEnergy_log_ratio ρ Γ L A B v (ha.trans_le haL) ha,
    shellKineticEnergy_core, shellKineticEnergy_annulus ha haL hΓ]
  field_simp [Real.pi_ne_zero]
  ring

/-- T020 applies to the actual shell integrals of T019 on the model domain
`0 < a ≤ L`. The fitted exterior uses the same meridian law at every trial radius. -/
theorem shell_model_unique_min_Ioc {ρ Γ L A B v : ℝ} {w : ℝ → ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hΓ : Γ ≠ 0) (hA : 0 < A) (hv : 0 < v)
    (hCirc : ∀ r ∈ Ioc 0 L, 2 * Real.pi * r * w r = Γ) :
    let shell (a : ℝ) := shellKineticEnergy ρ L (fun _ => v ^ 2) 0 a +
      (4 * Real.pi * A * shellKineticEnergy ρ L (fun r => w r ^ 2) a L + ρ * Γ ^ 2 * L * B)
    let m := min (stationaryRadius Γ A v) L
    m ∈ Ioc 0 L ∧ IsMinOn shell (Ioc 0 L) m ∧
      ∀ a ∈ Ioc 0 L, IsMinOn shell (Ioc 0 L) a → a = m := by
  let shell (a : ℝ) := shellKineticEnergy ρ L (fun _ => v ^ 2) 0 a +
    (4 * Real.pi * A * shellKineticEnergy ρ L (fun r => w r ^ 2) a L + ρ * Γ ^ 2 * L * B)
  let m := min (stationaryRadius Γ A v) L
  change m ∈ Ioc 0 L ∧ IsMinOn shell (Ioc 0 L) m ∧
    ∀ a ∈ Ioc 0 L, IsMinOn shell (Ioc 0 L) a → a = m
  have hEq (a : ℝ) (ha : a ∈ Ioc 0 L) : shell a = radiusEnergy ρ Γ L A B v a :=
    (radiusEnergy_eq_shell_model ha.1 ha.2 (fun r hr => hCirc r ⟨ha.1.trans_le hr.1, hr.2⟩)).symm
  have ⟨hm, hMin, hUnique⟩ := radiusEnergy_existsUnique_min_Ioc (B := B) hρ hL hΓ hA hv hL
  refine ⟨hm, fun a ha => ?_, fun a ha hMinA => hUnique a ha fun b hb => ?_⟩
  · change shell m ≤ shell a
    rw [hEq m hm, hEq a ha]
    exact hMin ha
  · change radiusEnergy ρ Γ L A B v a ≤ radiusEnergy ρ Γ L A B v b
    rw [← hEq a ha, ← hEq b hb]
    exact hMinA hb

/-- T019's radius coordinate expresses the T020 contact-free stationary
radius using only the fitted dimensionless log coefficient. -/
theorem dimensionlessRadius_stationaryRadius {Γ A v : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v) :
    dimensionlessRadius Γ v (stationaryRadius Γ A v) = Real.sqrt (A / Real.pi) := by
  have hAbs : |Γ| ≠ 0 := abs_ne_zero.mpr hΓ
  unfold dimensionlessRadius stationaryRadius
  field_simp

/-- The archived Trefoil Stability function assigns infinite energy at a
nonpositive radius or when the diameter reaches the prescribed clearance. -/
def legacyTrefoilEnergy (ρ Γ L A B v strength d p a : ℝ) : WithTop ℝ :=
  if 0 < a ∧ 2 * a < d then (radiusEnergyWithContact ρ Γ L A B v strength d p a : WithTop ℝ)
  else ⊤

theorem legacyTrefoilEnergy_eq_top_iff (ρ Γ L A B v strength d p a : ℝ) :
    legacyTrefoilEnergy ρ Γ L A B v strength d p a = ⊤ ↔ a ≤ 0 ∨ d ≤ 2 * a := by
  by_cases h : 0 < a ∧ 2 * a < d <;>
    simp [legacyTrefoilEnergy, h, ← not_lt, ← not_and_or]

/-- The finite branch is the radial kinetic model plus the prescribed contact energy. -/
theorem legacyTrefoilEnergy_eq_shell_model {ρ Γ L A B v strength d p a : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (haL : a ≤ L) (hGap : 2 * a < d)
    (hΓ : ∀ r ∈ Icc a L, 2 * Real.pi * r * w r = Γ) :
    legacyTrefoilEnergy ρ Γ L A B v strength d p a =
      ((shellKineticEnergy ρ L (fun _ => v ^ 2) 0 a +
        (4 * Real.pi * A * shellKineticEnergy ρ L (fun r => w r ^ 2) a L +
          ρ * Γ ^ 2 * L * B) +
        (ρ * Γ ^ 2 * L) * (strength * (2 * a / (d - 2 * a)) ^ p) : ℝ) : WithTop ℝ) := by
  unfold legacyTrefoilEnergy
  split_ifs with h
  · rw [radiusEnergyWithContact, radiusEnergy_eq_shell_model ha haL hΓ]
  · exact (h ⟨ha, hGap⟩).elim

/-- In the admissible domain the nonnegative contact penalty preserves
any lower bound on the kinetic part. -/
theorem radiusEnergy_le_radiusEnergyWithContact {ρ Γ L A B v strength d p a : ℝ}
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hStrength : 0 ≤ strength) (ha : 0 < a) (hGap : 2 * a < d) :
    radiusEnergy ρ Γ L A B v a ≤ radiusEnergyWithContact ρ Γ L A B v strength d p a := by
  rw [radiusEnergyWithContact]
  apply le_add_of_nonneg_right
  have hRatio : 0 ≤ 2 * a / (d - 2 * a) := div_nonneg (by positivity) (sub_nonneg.mpr hGap.le)
  exact mul_nonneg (by positivity) (mul_nonneg hStrength (Real.rpow_nonneg hRatio p))

/-- A boundary speed tied to the same fixed circulation at two trial radii
forces those radii to coincide. -/
theorem radius_eq_of_fixed_circulation_and_boundary_speed {Γ v a b : ℝ} (hv : v ≠ 0)
    (ha : 2 * Real.pi * a * v = Γ) (hb : 2 * Real.pi * b * v = Γ) : a = b := by
  have h : (2 * Real.pi * v) * a = (2 * Real.pi * v) * b := by
    linear_combination ha - hb
  exact mul_left_cancel₀ (by positivity) h

/-- T017's physical kinetic energy equals the reduced functional when a
disjoint core and exterior give the stated radial energy integrals. -/
theorem physicalEnergy_eq_radiusEnergy_of_radial_reduction
    {u : ThinTube.Velocity} {core exterior : Set Coordinates} {t ρ Γ L A B v a : ℝ}
    {w : ℝ → ℝ} (ha : 0 < a) (haL : a ≤ L)
    (hΓ : ∀ r ∈ Icc a L, 2 * Real.pi * r * w r = Γ)
    (hExterior : MeasurableSet exterior) (hDisjoint : Disjoint core exterior)
    (hCoreInt : IntegrableOn (fun x => EulerEnergy.density u (t, fromCoordinates x)) core)
    (hExteriorInt : IntegrableOn (fun x => EulerEnergy.density u (t, fromCoordinates x)) exterior)
    (hCoreEnergy : EulerEnergy.total u core t = shellKineticEnergy 1 L (fun _ => v ^ 2) 0 a)
    (hExtEnergy : EulerEnergy.total u exterior t =
      4 * Real.pi * A * shellKineticEnergy 1 L (fun r => w r ^ 2) a L + Γ ^ 2 * L * B) :
    (∫ x in core ∪ exterior, ρ * EulerEnergy.density u (t, fromCoordinates x)) =
      radiusEnergy ρ Γ L A B v a := by
  have hSplit : EulerEnergy.total u (core ∪ exterior) t =
      EulerEnergy.total u core t + EulerEnergy.total u exterior t := by
    unfold EulerEnergy.total
    exact setIntegral_union hDisjoint hExterior hCoreInt hExteriorInt
  have hShell := radiusEnergy_eq_shell_model (ρ := 1) (A := A) (B := B) (v := v) ha haL hΓ
  simp only [one_mul] at hShell
  rw [EulerEnergy.integral_constDensity_mul, hSplit, hCoreEnergy, hExtEnergy, ← hShell]
  simp only [radiusEnergy]
  ring

/-- Transfer the T018 kinetic-helicity bound through a certified error on
the reduced radius energy. An exact radial reduction gives error zero. -/
theorem radiusEnergy_lower_of_helicity {u : ThinTube.Velocity} {region : Set Coordinates}
    {t ρ Γ L A B v a Λ δ : ℝ} (hRegion : IsCompact region)
    (hSmooth : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, fromCoordinates x))
    (hρ : 0 ≤ ρ) (hΛ : 0 < Λ)
    (hCurl : EulerEnergy.enstrophy u region t ≤ Λ ^ 2 * EulerEnergy.total u region t)
    (hError : |ρ * EulerEnergy.total u region t - radiusEnergy ρ Γ L A B v a| ≤ δ) :
    ρ * (|Helicity.total u region t| / (2 * Λ)) ≤ radiusEnergy ρ Γ L A B v a + δ := by
  have hPhysical := mul_le_mul_of_nonneg_left
    (EulerEnergy.energy_lower_of_curl_cap hRegion hSmooth hΛ hCurl) hρ
  have hModel := (abs_le.mp hError).2
  linarith

end
end SST.FiniteCore
