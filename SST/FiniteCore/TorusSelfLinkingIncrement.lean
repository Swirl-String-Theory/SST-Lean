import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import SST.FiniteCore.TorusNativeLinking
import SST.FiniteCore.TorusRibbon
import SST.FiniteCore.RubanFrameOrthonormal
import SST.FiniteCore.RubanMeridionalFlatten
import SST.FiniteCore.RubanMeridionalLinking
import SST.FiniteCore.RubanMeridionalTools
import SST.Vorticity.SelfHelicity

/-!
# RC10 S2: torus normal-circle meridian scaffolding and winding increment

Goal: for a uniform safe width, the Gauss linking of the torus centerline
against the oriented normal circle at a fixed base label equals `+1`, and the
wound push-off splits as

`Lk(C, Y_m) = Lk(C, Y_0) + m · Lk(C, M_ε)`.

Combined with the zero-winding native value `-pq` this yields `SL_m = m - pq`,
and via T015 the coherent-tube helicity `H = Γ²(m - pq)`.

This module lands normal-circle geometry, winding increment (`PO-S2-INC-01`),
odd-`q` meridian `+1` (`PO-S2-MER-01`), odd-`q` `SL_m = m - pq`
(`PO-S2-SL-FINAL`), and odd-`q` helicity (`PO-S3-H-GEN`). Even-`q` NT remains open.
-/

namespace SST.FiniteCore

open ThinTube MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

noncomputable section

/-- Rotated unit normal in the native normal/binormal plane. -/
def torusRotatedNormal (p q R0 b t φ : ℝ) : EulerSpace3 :=
  rotatedNormal (torusNativeNormal p q t) (torusNativeBinormal p q R0 b t) φ

/-- Normal circle of radius `ε` based at the torus centerline label `t`. -/
def torusNormalCircle (p q R0 b ε t φ : ℝ) : EulerSpace3 :=
  torusCenterline p q R0 b t + ε • torusRotatedNormal p q R0 b t φ

theorem torusRotatedNormal_eq_phase (p q R0 b t φ : ℝ) :
    torusRotatedNormal p q R0 b t φ =
      torusPhaseNormal p q R0 b (fun _ => φ) t :=
  rfl

theorem contDiff_torusRotatedNormal (p q R0 b t : ℝ) :
    ContDiff ℝ ∞ (torusRotatedNormal p q R0 b t) := by
  unfold torusRotatedNormal rotatedNormal
  fun_prop

theorem continuous_torusRotatedNormal (p q R0 b t : ℝ) :
    Continuous (torusRotatedNormal p q R0 b t) :=
  (contDiff_torusRotatedNormal p q R0 b t).continuous

theorem contDiff_torusNormalCircle (p q R0 b ε t : ℝ) :
    ContDiff ℝ ∞ (torusNormalCircle p q R0 b ε t) := by
  unfold torusNormalCircle torusRotatedNormal rotatedNormal
  fun_prop

theorem continuous_torusNormalCircle (p q R0 b ε t : ℝ) :
    Continuous (torusNormalCircle p q R0 b ε t) :=
  (contDiff_torusNormalCircle p q R0 b ε t).continuous

theorem torusNormalCircle_periodic_phi (p q R0 b ε t : ℝ) :
    Function.Periodic (torusNormalCircle p q R0 b ε t) (2 * Real.pi) := by
  intro φ
  simp [torusNormalCircle, torusRotatedNormal, rotatedNormal, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

theorem torusNormalCircle_periodic_t (p q : ℕ) (R0 b ε φ t : ℝ) :
    torusNormalCircle p q R0 b ε (t + 2 * Real.pi) φ =
      torusNormalCircle p q R0 b ε t φ := by
  unfold torusNormalCircle torusRotatedNormal rotatedNormal
  rw [torusCenterline_periodic p q R0 b t, torusNativeNormal_periodic p q t,
    torusBinormal_periodic p q R0 b t]

/-- Pathwise smoothness of `t ↦ F(x t, y t)` without a joint ContDiff ∞ of `F`. -/
theorem torusNormalCircle_comp_contDiff {q R0 b ε : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0)
    (hb₀ : b ≠ 0) (p : ℝ) {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun t => torusNormalCircle p q R0 b ε (x t) (y t)) := by
  change ContDiff ℝ ∞ (fun t =>
    torusCenterline p q R0 b (x t) +
      ε • (Real.cos (y t) • torusNativeNormal p q (x t) +
        Real.sin (y t) • torusNativeBinormal p q R0 b (x t)))
  have hC : ContDiff ℝ ∞ (fun t => torusCenterline p q R0 b (x t)) :=
    (torusCenterline_smooth p q R0 b).comp hx
  have hN : ContDiff ℝ ∞ (fun t => torusNativeNormal p q (x t)) :=
    (torusNativeNormal_smooth p q).comp hx
  have hB : ContDiff ℝ ∞ (fun t => torusNativeBinormal p q R0 b (x t)) :=
    (torusBinormal_smooth hR0 hq hb₀ p).comp hx
  have hc : ContDiff ℝ ∞ (fun t => Real.cos (y t)) := Real.contDiff_cos.comp hy
  have hs : ContDiff ℝ ∞ (fun t => Real.sin (y t)) := Real.contDiff_sin.comp hy
  exact hC.add (((hc.smul hN).add (hs.smul hB)).const_smul ε)

/-- Joint ContDiff ∞ of `(μ, t) ↦ F(X(μ,t), Y(μ,t))` via the expanded normal-circle formula. -/
theorem contDiff_torusNormalCircle_comp₂ {q R0 b ε : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0)
    (hb₀ : b ≠ 0) (p : ℝ) {X Y : ℝ × ℝ → ℝ}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => torusNormalCircle p q R0 b ε (X z) (Y z)) := by
  change ContDiff ℝ ∞ (fun z =>
    torusCenterline p q R0 b (X z) +
      ε • (Real.cos (Y z) • torusNativeNormal p q (X z) +
        Real.sin (Y z) • torusNativeBinormal p q R0 b (X z)))
  have hC : ContDiff ℝ ∞ (fun z => torusCenterline p q R0 b (X z)) :=
    (torusCenterline_smooth p q R0 b).comp hX
  have hN : ContDiff ℝ ∞ (fun z => torusNativeNormal p q (X z)) :=
    (torusNativeNormal_smooth p q).comp hX
  have hB : ContDiff ℝ ∞ (fun z => torusNativeBinormal p q R0 b (X z)) :=
    (torusBinormal_smooth hR0 hq hb₀ p).comp hX
  have hc : ContDiff ℝ ∞ (fun z => Real.cos (Y z)) := Real.contDiff_cos.comp hY
  have hs : ContDiff ℝ ∞ (fun z => Real.sin (Y z)) := Real.contDiff_sin.comp hY
  exact hC.add (((hc.smul hN).add (hs.smul hB)).const_smul ε)

theorem torusNormalCircle_closed (p q : ℕ) (R0 b ε : ℝ) (m : ℤ) :
    torusNormalCircle p q R0 b ε (2 * Real.pi) (2 * Real.pi * m) =
      torusNormalCircle p q R0 b ε 0 0 := by
  have h1 := torusNormalCircle_periodic_t p q R0 b ε (2 * Real.pi * m) 0
  rw [zero_add] at h1
  rw [h1]
  have hper : Function.Periodic (fun φ => torusNormalCircle p q R0 b ε 0 φ) (2 * Real.pi) :=
    fun φ => torusNormalCircle_periodic_phi p q R0 b ε 0 φ
  have h2 := (hper.int_mul m) 0
  simp only [zero_add] at h2
  rw [show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring]
  exact h2

/-- Wound push-off positions are the normal-circle map on the line `φ = m t`. -/
theorem torusNormalCircle_line (p q R0 b ε : ℝ) (m : ℤ) (t : ℝ) :
    torusNormalCircle p q R0 b ε t ((m : ℝ) * t) =
      torusCenterline p q R0 b t + ε • torusPhaseNormal p q R0 b (fun s => (m : ℝ) * s) t := by
  simp only [torusNormalCircle, torusRotatedNormal, torusPhaseNormal, rotatedNormal]

theorem norm_torusRotatedNormal {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0) (hb₀ : b ≠ 0)
    (p t φ : ℝ) : ‖torusRotatedNormal p q R0 b t φ‖ = 1 :=
  rotatedNormal_unit (norm_torusNativeNormal p q t) (norm_torusNativeBinormal hR0 hq hb₀ p t)
    (inner_right_euclidCross_self _ _)

theorem torusRotatedNormal_orthogonal_velocity {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0)
    (hb₀ : b ≠ 0) (p t φ : ℝ) :
    ⟪torusRotatedNormal p q R0 b t φ, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 := by
  have hspeed := torusCenterlineSpeed_pos hq hb₀ p t
  have hscale : torusCenterlineVelocity p q R0 b t =
      (R0 * torusCenterlineSpeed p q b t) • torusUnitTangent p q R0 b t := by
    unfold torusUnitTangent
    rw [smul_smul, mul_inv_cancel₀ (mul_pos hR0 hspeed).ne', one_smul]
  have hTN := torusUnitTangent_inner_normal p q R0 b t
  have hTB : ⟪torusUnitTangent p q R0 b t, torusNativeBinormal p q R0 b t⟫_ℝ = 0 :=
    inner_left_euclidCross_self _ _
  have hOrth := rotatedNormal_orthogonal_tangent (T := torusUnitTangent p q R0 b t)
    (N := torusNativeNormal p q t) (B := torusNativeBinormal p q R0 b t) (χ := φ) hTN hTB
  rw [hscale, real_inner_smul_right, torusRotatedNormal, real_inner_comm, hOrth, mul_zero]

/-- Uniform separation implies the centerline never meets the radius-`ε` normal
circle when `0 < ε < ε₀`. -/
theorem torusCenterline_ne_of_normalCircle {p q : ℕ} (_hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε₀ ε : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (_hb : |b| < 1)
    (hε₀ : ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n)
    (hε : ε ∈ Ioo 0 ε₀) (s t φ : ℝ) :
    torusCenterline p q R0 b s ≠ torusNormalCircle p q R0 b ε t φ := by
  intro heq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hOrth := torusRotatedNormal_orthogonal_velocity hR0 hq' hb₀ p t φ
  have hNorm : ‖ε • torusRotatedNormal p q R0 b t φ‖ = ε := by
    rw [norm_smul, Real.norm_of_nonneg hε.1.le, norm_torusRotatedNormal hR0 hq' hb₀ p t φ, mul_one]
  refine hε₀ s t (ε • torusRotatedNormal p q R0 b t φ) ?_ ?_ ?_ ?_
  · rw [real_inner_smul_left, hOrth, mul_zero]
  · simpa [hNorm] using hε.1
  · simpa [hNorm] using hε.2
  · simpa [torusNormalCircle] using heq

/-- Existential packaging: there is a positive width on which every normal circle
is disjoint from the centerline. -/
theorem exists_torus_normalCircle_disjoint {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ s t φ,
      torusCenterline p q R0 b s ≠ torusNormalCircle p q R0 b ε t φ := by
  obtain ⟨ε₀, hε₀, hsep⟩ := torusCenterline_uniform_normal_separation hpq hq hR0 hb₀ hb
  exact ⟨ε₀, hε₀, fun ε hε s t φ =>
    torusCenterline_ne_of_normalCircle hpq hq hR0 hb₀ hb hsep hε s t φ⟩

/-! ### Base-label coordinates (component form, no `vec3`/`Hopf` bridge) -/

theorem torusNativeBinormal_apply_zero_at_zero {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0)
    (hb : b ≠ 0) (p : ℝ) :
    torusNativeBinormal p q R0 b 0 0 = 0 := by
  have hdec := torusNativeBinormal_decompose hR0 hq hb p 0
  rw [hdec, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    torusAzimuth_apply_zero, torusMeridional_apply_zero]
  simp [Real.sin_zero, Real.cos_zero]

theorem torusNativeBinormal_apply_one_at_zero {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0)
    (hb : b ≠ 0) (p : ℝ) :
    torusNativeBinormal p q R0 b 0 1 = (q * b) / torusCenterlineSpeed p q b 0 := by
  have hdec := torusNativeBinormal_decompose hR0 hq hb p 0
  rw [hdec, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    torusAzimuth_apply_one, torusMeridional_apply_one]
  simp [Real.sin_zero, Real.cos_zero, div_eq_inv_mul]

theorem torusNativeBinormal_apply_two_at_zero {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0)
    (hb : b ≠ 0) (p : ℝ) :
    torusNativeBinormal p q R0 b 0 2 = (-(p * (1 + b))) / torusCenterlineSpeed p q b 0 := by
  have hdec := torusNativeBinormal_decompose hR0 hq hb p 0
  rw [hdec, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    torusAzimuth_apply_two, torusMeridional_apply_two]
  simp [Real.cos_zero, div_eq_inv_mul]

/-- At `t = 0`, the normal circle matches the planar `merid3` model coordinatewise. -/
theorem torusNormalCircle_zero_eq_merid3 {q R0 b : ℝ} (hR0 : 0 < R0) (hq : q ≠ 0)
    (hb : b ≠ 0) (p ε σ : ℝ) :
    torusNormalCircle p q R0 b ε 0 (2 * Real.pi * σ) =
      merid3 (R0 * (1 + b)) ε ((q * b) / torusCenterlineSpeed p q b 0)
        (-(p * (1 + b)) / torusCenterlineSpeed p q b 0) σ := by
  refine space_ext_coords ?_ ?_ ?_
  · change (torusCenterline p q R0 b 0 +
        ε • (Real.cos (2 * Real.pi * σ) • torusNativeNormal p q 0 +
          Real.sin (2 * Real.pi * σ) • torusNativeBinormal p q R0 b 0)) 0 =
      merid3 (R0 * (1 + b)) ε ((q * b) / torusCenterlineSpeed p q b 0)
        (-(p * (1 + b)) / torusCenterlineSpeed p q b 0) σ 0
    simp [torusCenterline_apply_zero, torusNativeNormal_apply_zero,
      torusNativeBinormal_apply_zero_at_zero hR0 hq hb, merid3, PiLp.add_apply, PiLp.smul_apply]
  · change (torusCenterline p q R0 b 0 +
        ε • (Real.cos (2 * Real.pi * σ) • torusNativeNormal p q 0 +
          Real.sin (2 * Real.pi * σ) • torusNativeBinormal p q R0 b 0)) 1 =
      merid3 (R0 * (1 + b)) ε ((q * b) / torusCenterlineSpeed p q b 0)
        (-(p * (1 + b)) / torusCenterlineSpeed p q b 0) σ 1
    simp [torusCenterline_apply_one, torusNativeNormal_apply_one,
      torusNativeBinormal_apply_one_at_zero hR0 hq hb, merid3, PiLp.add_apply, PiLp.smul_apply]
    ring
  · change (torusCenterline p q R0 b 0 +
        ε • (Real.cos (2 * Real.pi * σ) • torusNativeNormal p q 0 +
          Real.sin (2 * Real.pi * σ) • torusNativeBinormal p q R0 b 0)) 2 =
      merid3 (R0 * (1 + b)) ε ((q * b) / torusCenterlineSpeed p q b 0)
        (-(p * (1 + b)) / torusCenterlineSpeed p q b 0) σ 2
    simp [torusCenterline_apply_two, torusNativeNormal_apply_two,
      torusNativeBinormal_apply_two_at_zero hR0 hq hb, merid3, PiLp.add_apply, PiLp.smul_apply]
    ring

/-! ### Meridian core (planar model) -/

/-- `yz`-direction cosines of the native binormal at the outer equator. -/
noncomputable def torusMeridianDirY (p q b : ℝ) : ℝ :=
  (q * b) / torusCenterlineSpeed p q b 0

noncomputable def torusMeridianDirZ (p q b : ℝ) : ℝ :=
  (-(p * (1 + b))) / torusCenterlineSpeed p q b 0

/-- Closed planar meridian model for the torus tube at the outer equator. -/
noncomputable def torusMeridianCore (p q R0 b ε : ℝ) : Core :=
  meridCore (R0 * (1 + b)) ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b)

private theorem torusCenterlineSpeed_two_three_zero (b : ℝ) :
    torusCenterlineSpeed 2 3 b 0 = rubanB0norm b := by
  unfold torusCenterlineSpeed torusCenterlineSpeedSq rubanB0norm
  congr 1
  simp [Real.cos_zero]
  ring

theorem torusMeridianDirY_two_three (b : ℝ) :
    torusMeridianDirY 2 3 b = rubanB0y b := by
  unfold torusMeridianDirY rubanB0y
  rw [torusCenterlineSpeed_two_three_zero]

theorem torusMeridianDirZ_two_three (b : ℝ) :
    torusMeridianDirZ 2 3 b = rubanB0z b := by
  unfold torusMeridianDirZ rubanB0z
  rw [torusCenterlineSpeed_two_three_zero]

theorem torusMeridianCore_two_three (R0 b ε : ℝ) :
    torusMeridianCore 2 3 R0 b ε = rubanMeridianCore R0 b ε := by
  simp [torusMeridianCore, rubanMeridianCore, torusMeridianDirY_two_three,
    torusMeridianDirZ_two_three]

private theorem torusAngularCore_two_three_position (R0 b : ℝ) :
    (torusAngularCore 2 3 R0 b).position = (rubanAngularCore R0 b).position := by
  funext s
  -- `mkCore` / `periodicCore` both evaluate `γ (2π s)`.
  simp only [torusAngularCore, mkCore_position, rubanAngularCore, zero_add, sub_zero]
  -- `periodicCore` is private; unfold via the resulting position equation.
  change torusCenterline (↑(2 : ℕ)) (↑(3 : ℕ)) R0 b (2 * Real.pi * s) =
    rubanCenterline R0 b (2 * Real.pi * s)
  simpa using (congrArg (fun f : ℝ → EulerSpace3 => f (2 * Real.pi * s))
    (torusCenterline_two_three R0 b))

private theorem torusAngularCore_two_three_tangent (R0 b : ℝ) :
    (torusAngularCore 2 3 R0 b).tangent = (rubanAngularCore R0 b).tangent := by
  funext s
  have hc := torusCenterline_two_three R0 b
  have h1 := (hasDerivAt_torusCenterline 2 3 R0 b (2 * Real.pi * s)).deriv
  have h2 := (hasDerivAt_rubanCenterline R0 b (2 * Real.pi * s)).deriv
  -- Left: mkCore tangent. Right: periodicCore tangent.
  simp only [torusAngularCore, mkCore_tangent, zero_add, sub_zero, rubanAngularCore]
  -- Both sides are `(2π) • · (2π s)`; identify velocities via shared centerline.
  refine congrArg ((2 * Real.pi) • ·) ?_
  calc
    torusCenterlineVelocity (↑(2 : ℕ)) (↑(3 : ℕ)) R0 b (2 * Real.pi * s)
        = torusCenterlineVelocity 2 3 R0 b (2 * Real.pi * s) := by norm_cast
    _ = deriv (torusCenterline 2 3 R0 b) (2 * Real.pi * s) := h1.symm
    _ = deriv (rubanCenterline R0 b) (2 * Real.pi * s) := by rw [hc]
    _ = rubanVelocity R0 b (2 * Real.pi * s) := h2
    _ = deriv (rubanCenterline R0 b) (2 * Real.pi * s) := h2.symm

/-- Special case of the meridian linking obligation for the Ruban winding `(2,3)`. -/
theorem torusMeridian_linking_eq_one_of_two_three {R0 b ε : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    gaussLinking (torusAngularCore 2 3 R0 b) (torusMeridianCore 2 3 R0 b ε) = 1 := by
  have hC := gaussLinking_congr (torusAngularCore_two_three_position R0 b)
    (torusAngularCore_two_three_tangent R0 b)
    (congrArg Core.position (torusMeridianCore_two_three R0 b ε))
    (congrArg Core.tangent (torusMeridianCore_two_three R0 b ε))
  rw [hC]
  exact rubanMeridian_linking_eq_one hR0 hb0 hb1 hε hεsafe

/-! ### Covering-plane winding increment (`PO-S2-INC-01`)

Port of the Ruban S1.6 path-homotopy / L-path split to the general torus
normal-circle map. The meridian linking value is retained symbolically.
-/

/-- Smooth closed curve as a `Core` on `[0, 2π]`. -/
def torusSmoothCore (Y : ℝ → Space) (hY : ContDiff ℝ ∞ Y) (hcl : Y 0 = Y (2 * Real.pi)) :
    Core :=
  mkCore Y (deriv Y) (fun t => (hY.differentiable (by simp) t).hasDerivAt)
    (hY.continuous_deriv (by simp)) 0 (2 * Real.pi) hcl

theorem torusCenterline_closed_core (p q : ℕ) (R0 b : ℝ) :
    torusCenterline p q R0 b 0 = torusCenterline p q R0 b (2 * Real.pi) := by
  simpa using (torusCenterline_periodic p q R0 b 0).symm

/-- Gauss kernel of a torus centerline against a curve `Y`. -/
def torusKern (p q R0 b : ℝ) (Y : ℝ → Space) (τ σ : ℝ) : ℝ :=
  gk (torusCenterline p q R0 b) (deriv (torusCenterline p q R0 b)) Y (deriv Y) τ σ

/-- Gauss double integral of a torus centerline against `Y` over `[0,2π]²`. -/
def torusLk (p q R0 b : ℝ) (Y : ℝ → Space) : ℝ :=
  ∫ τ in (0 : ℝ)..(2 * Real.pi), ∫ σ in (0 : ℝ)..(2 * Real.pi), torusKern p q R0 b Y τ σ

def torusCenterCore (p q : ℕ) (R0 b : ℝ) : Core :=
  torusSmoothCore (torusCenterline p q R0 b) (torusCenterline_smooth p q R0 b)
    (torusCenterline_closed_core p q R0 b)

theorem torusKern_continuous {p q R0 b : ℝ} {Y : ℝ → Space} (hY : ContDiff ℝ ∞ Y)
    (hne : ∀ τ σ, torusCenterline p q R0 b τ ≠ Y σ) :
    Continuous (fun z : ℝ × ℝ => torusKern p q R0 b Y z.1 z.2) := by
  have hC := torusCenterline_smooth p q R0 b
  exact continuous_gk hC.continuous (hC.continuous_deriv (by simp)) hY.continuous
    (hY.continuous_deriv (by simp)) hne

theorem gaussLinking_torusCenterCore_smoothCore {p q : ℕ} {R0 b : ℝ} {Y : ℝ → Space}
    (hY : ContDiff ℝ ∞ Y) (hcl : Y 0 = Y (2 * Real.pi))
    (hne : ∀ τ σ, torusCenterline p q R0 b τ ≠ Y σ) :
    gaussLinking (torusCenterCore p q R0 b) (torusSmoothCore Y hY hcl) =
      torusLk p q R0 b Y := by
  unfold torusCenterCore torusSmoothCore torusLk torusKern
  exact gaussLinking_mkCore (fun s _ t _ => hne _ _)

/-- Change of variables in the inner Gauss integral under a `C¹` reparametrization. -/
theorem torusKern_integral_reparam {p q R0 b : ℝ} {Y Z : ℝ → Space} {ρ ρ' : ℝ → ℝ}
    {τ c d : ℝ}
    (hk : Continuous (fun σ => torusKern p q R0 b Z τ σ))
    (hρ : ∀ σ, HasDerivAt ρ (ρ' σ) σ) (hρ' : Continuous ρ')
    (hY : ∀ σ ∈ [[c, d]], Y σ = Z (ρ σ))
    (hY' : ∀ σ ∈ [[c, d]], deriv Y σ = ρ' σ • deriv Z (ρ σ)) :
    (∫ σ in c..d, torusKern p q R0 b Y τ σ) =
      ∫ σ in ρ c..ρ d, torusKern p q R0 b Z τ σ := by
  have hcongr : (∫ σ in c..d, torusKern p q R0 b Y τ σ) =
      ∫ σ in c..d, (fun x => torusKern p q R0 b Z τ x) (ρ σ) * ρ' σ := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only [torusKern, gk, hY σ hσ, hY' σ hσ, gaussKernel_smul_right]
    ring
  rw [hcongr]
  exact intervalIntegral.integral_comp_mul_deriv (fun x _ => hρ x) hρ'.continuousOn hk

/-- Periodic integral over `m` periods. -/
theorem torus_integral_periodic_int_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (m : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi * m), f x) = m * ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  have h := hp.intervalIntegral_add_zsmul_eq m 0 (fun s t => hf.intervalIntegrable s t)
  simp only [zero_add, zsmul_eq_mul] at h
  rw [show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring]
  exact h

theorem torus_deriv_periodic_of_periodic {Y : ℝ → Space} {per : ℝ}
    (hp : Function.Periodic Y per) : Function.Periodic (deriv Y) per := by
  intro x
  have h : (fun y => Y (y + per)) = Y := funext hp
  have := deriv_comp_add_const (f := Y) (a := per) (x := x)
  rw [h] at this
  exact this.symm

/-- T013: a smooth family of closed curves avoiding the centerline has constant Gauss integral. -/
theorem torusLk_family_eq (p q : ℕ) (R0 b : ℝ) (Ψ : ℝ → ℝ → Space)
    (hΨ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Ψ z.1 z.2))
    (hcl : ∀ μ, Ψ μ 0 = Ψ μ (2 * Real.pi))
    (hne : ∀ μ τ σ, torusCenterline p q R0 b τ ≠ Ψ μ σ) (μ₀ μ₁ : ℝ) :
    torusLk p q R0 b (Ψ μ₁) = torusLk p q R0 b (Ψ μ₀) := by
  have hΨμ : ∀ μ, ContDiff ℝ ∞ (Ψ μ) := fun μ => hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hC := torusCenterline_smooth p q R0 b
  have hmain := gaussLinking_eq_of_family
    (Φ := fun _ => torusCenterline p q R0 b) (Φ' := fun _ => deriv (torusCenterline p q R0 b))
    (Ψ := Ψ) (Ψ' := fun μ => deriv (Ψ μ))
    (hd := fun _ t => (hC.differentiable (by simp) t).hasDerivAt)
    (hc := fun _ => hC.continuous_deriv (by simp))
    (he := fun μ t => ((hΨμ μ).differentiable (by simp) t).hasDerivAt)
    (hc' := fun μ => (hΨμ μ).continuous_deriv (by simp))
    (a := 0) (b := 2 * Real.pi) (c := 0) (d := 2 * Real.pi)
    (hcl := fun _ => torusCenterline_closed_core p q R0 b) (hcl' := hcl)
    (hC.of_le (by simp) |>.comp contDiff_snd) (hΨ.of_le (by simp))
    (times := Set.univ) isOpen_univ isPreconnected_univ
    (fun μ _ s _ t _ => hne μ _ _) (Set.mem_univ μ₀) (Set.mem_univ μ₁)
  have e0 := gaussLinking_torusCenterCore_smoothCore (hΨμ μ₀) (hcl μ₀) (hne μ₀)
  have e1 := gaussLinking_torusCenterCore_smoothCore (hΨμ μ₁) (hcl μ₁) (hne μ₁)
  rw [← e0, ← e1]
  exact hmain

/-- Longitudinal phase: `0 → 2π` on `[0, 2π/3]`, constant `2π` afterwards. -/
def torusR1 (σ : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition (3 * σ / (2 * Real.pi))

/-- Meridional phase: constant `0` up to `4π/3`, then `0 → 2π m` on `[4π/3, 2π]`. -/
def torusR2 (m : ℤ) (σ : ℝ) : ℝ :=
  2 * Real.pi * m * Real.smoothTransition (3 * σ / (2 * Real.pi) - 2)

private theorem torus_contDiff_arg : ContDiff ℝ ∞ (fun σ : ℝ => 3 * σ / (2 * Real.pi)) :=
  (contDiff_const.mul contDiff_id).div_const _

theorem torusR1_contDiff : ContDiff ℝ ∞ torusR1 := by
  unfold torusR1
  exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp torus_contDiff_arg)

theorem torusR2_contDiff (m : ℤ) : ContDiff ℝ ∞ (torusR2 m) := by
  unfold torusR2
  exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (torus_contDiff_arg.sub contDiff_const))

theorem torusR1_zero : torusR1 0 = 0 := by simp [torusR1]

theorem torusR1_of_ge {σ : ℝ} (h : 2 * Real.pi / 3 ≤ σ) : torusR1 σ = 2 * Real.pi := by
  unfold torusR1
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem torusR2_of_le (m : ℤ) {σ : ℝ} (h : σ ≤ 4 * Real.pi / 3) : torusR2 m σ = 0 := by
  unfold torusR2
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, div_le_iff₀ (by positivity)]
  linarith

theorem torusR2_two_pi (m : ℤ) : torusR2 m (2 * Real.pi) = 2 * Real.pi * m := by
  unfold torusR2
  have : 3 * (2 * Real.pi) / (2 * Real.pi) - 2 = 1 := by field_simp; norm_num
  rw [this, Real.smoothTransition.one, mul_one]

theorem torusR1_two_pi : torusR1 (2 * Real.pi) = 2 * Real.pi :=
  torusR1_of_ge (by linarith [Real.pi_pos])

theorem torusR2_zero (m : ℤ) : torusR2 m 0 = 0 :=
  torusR2_of_le m (by linarith [Real.pi_pos])

/-- Centerline avoids every normal-circle point of admissible width. -/
theorem torusCenterline_ne_normalCircle {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε₀ ε : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    (hsep : ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n)
    (hε : ε ∈ Ioo 0 ε₀) (τ t φ : ℝ) :
    torusCenterline p q R0 b τ ≠ torusNormalCircle p q R0 b ε t φ :=
  torusCenterline_ne_of_normalCircle hpq hq hR0 hb₀ hb hsep hε τ t φ

set_option maxHeartbeats 800000 in
/-- Two smooth paths in the covering plane `(t, φ)` with the same endpoints give the same
Gauss integral (T013 along the straight-line homotopy). -/
theorem torusLk_path_homotopy {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε₀ ε : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    (hsep : ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n)
    (hε : ε ∈ Ioo 0 ε₀) (m : ℤ)
    {x0 y0 x1 y1 : ℝ → ℝ} (hx0 : ContDiff ℝ ∞ x0) (hy0 : ContDiff ℝ ∞ y0)
    (hx1 : ContDiff ℝ ∞ x1) (hy1 : ContDiff ℝ ∞ y1)
    (hx0z : x0 0 = 0) (hy0z : y0 0 = 0) (hx1z : x1 0 = 0) (hy1z : y1 0 = 0)
    (hx0e : x0 (2 * Real.pi) = 2 * Real.pi) (hy0e : y0 (2 * Real.pi) = 2 * Real.pi * m)
    (hx1e : x1 (2 * Real.pi) = 2 * Real.pi) (hy1e : y1 (2 * Real.pi) = 2 * Real.pi * m) :
    torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε (x1 t) (y1 t)) =
      torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε (x0 t) (y0 t)) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  let Ψ : ℝ → ℝ → Space := fun μ t =>
    torusNormalCircle p q R0 b ε ((1 - μ) * x0 t + μ * x1 t) ((1 - μ) * y0 t + μ * y1 t)
  have hΨ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Ψ z.1 z.2) := by
    have hX : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (1 - z.1) * x0 z.2 + z.1 * x1 z.2) :=
      ((contDiff_const.sub contDiff_fst).mul (hx0.comp contDiff_snd)).add
        (contDiff_fst.mul (hx1.comp contDiff_snd))
    have hY : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (1 - z.1) * y0 z.2 + z.1 * y1 z.2) :=
      ((contDiff_const.sub contDiff_fst).mul (hy0.comp contDiff_snd)).add
        (contDiff_fst.mul (hy1.comp contDiff_snd))
    exact contDiff_torusNormalCircle_comp₂ hR0 hq' hb₀ p hX hY
  have hcl : ∀ μ, Ψ μ 0 = Ψ μ (2 * Real.pi) := by
    intro μ
    simp only [Ψ, hx0z, hx1z, hy0z, hy1z, hx0e, hx1e, hy0e, hy1e]
    rw [show (1 - μ) * (2 * Real.pi) + μ * (2 * Real.pi) = 2 * Real.pi by ring,
      show (1 - μ) * (2 * Real.pi * (m : ℝ)) + μ * (2 * Real.pi * (m : ℝ)) =
        2 * Real.pi * (m : ℝ) by ring, torusNormalCircle_closed]
    simp
  have hne : ∀ μ τ σ, torusCenterline p q R0 b τ ≠ Ψ μ σ := fun μ τ σ =>
    torusCenterline_ne_normalCircle hpq hq hR0 hb₀ hb hsep hε τ _ _
  have h := torusLk_family_eq p q R0 b Ψ hΨ hcl hne 0 1
  have e1 : Ψ 1 = fun t => torusNormalCircle p q R0 b ε (x1 t) (y1 t) := by
    funext t; simp [Ψ]
  have e0 : Ψ 0 = fun t => torusNormalCircle p q R0 b ε (x0 t) (y0 t) := by
    funext t; simp [Ψ]
  rw [e1, e0] at h
  exact h

set_option maxHeartbeats 1200000 in
/-- Splitting of the Gauss integral over the flattened L-path:
`Lk(C, Y_L) = Lk(C, F(·,0)) + m · Lk(C, F(0,·))`. -/
theorem torusLk_L_path {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε₀ ε : ℝ} (hR0 : 0 < R0) (hb₀ : b ≠ 0) (hb : |b| < 1)
    (hsep : ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n)
    (hε : ε ∈ Ioo 0 ε₀) (m : ℤ) :
    torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε (torusR1 t) (torusR2 m t)) =
      torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t 0) +
        m * torusLk p q R0 b (fun φ => torusNormalCircle p q R0 b ε 0 φ) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hpi := Real.pi_pos
  set F : ℝ → ℝ → Space := torusNormalCircle p q R0 b ε with hFdef
  set Z : ℝ → Space := fun t => F t 0 with hZdef
  set V : ℝ → Space := fun φ => F 0 φ with hVdef
  set YL : ℝ → Space := fun t => F (torusR1 t) (torusR2 m t) with hYLdef
  have hZs : ContDiff ℝ ∞ Z :=
    torusNormalCircle_comp_contDiff hR0 hq' hb₀ p contDiff_id contDiff_const
  have hVs : ContDiff ℝ ∞ V :=
    torusNormalCircle_comp_contDiff hR0 hq' hb₀ p contDiff_const contDiff_id
  have hYs : ContDiff ℝ ∞ YL :=
    torusNormalCircle_comp_contDiff hR0 hq' hb₀ p torusR1_contDiff (torusR2_contDiff m)
  have hne : ∀ (Y : ℝ → Space), (∀ σ, ∃ t φ, Y σ = F t φ) →
      ∀ τ σ, torusCenterline p q R0 b τ ≠ Y σ := by
    intro Y hY τ σ
    obtain ⟨t, φ, h⟩ := hY σ
    rw [h]
    exact torusCenterline_ne_normalCircle hpq hq hR0 hb₀ hb hsep hε τ t φ
  have hneZ := hne Z (fun σ => ⟨σ, 0, rfl⟩)
  have hneV := hne V (fun σ => ⟨0, σ, rfl⟩)
  have hneY := hne YL (fun σ => ⟨_, _, rfl⟩)
  have hkZ := torusKern_continuous hZs hneZ
  have hkV := torusKern_continuous hVs hneV
  have hkY := torusKern_continuous hYs hneY
  have hrow : ∀ (Y : ℝ → Space) (hk : Continuous (fun z : ℝ × ℝ => torusKern p q R0 b Y z.1 z.2))
      (c d : ℝ), Continuous (fun τ => ∫ σ in c..d, torusKern p q R0 b Y τ σ) := fun Y hk c d =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ σ => torusKern p q R0 b Y τ σ) hk c d
  have hcol : ∀ (Y : ℝ → Space) (hk : Continuous (fun z : ℝ × ℝ => torusKern p q R0 b Y z.1 z.2))
      (τ : ℝ), Continuous (fun σ => torusKern p q R0 b Y τ σ) := by
    intro Y hk τ
    exact Continuous.uncurry_left τ (f := fun τ σ => torusKern p q R0 b Y τ σ) hk
  have hR1d : ∀ σ, HasDerivAt torusR1 (deriv torusR1 σ) σ := fun σ =>
    (torusR1_contDiff.differentiable (by simp) σ).hasDerivAt
  have hR2d : ∀ σ, HasDerivAt (torusR2 m) (deriv (torusR2 m) σ) σ := fun σ =>
    ((torusR2_contDiff m).differentiable (by simp) σ).hasDerivAt
  have hDerivA : ∀ σ, σ < 4 * Real.pi / 3 →
      deriv YL σ = deriv torusR1 σ • deriv Z (torusR1 σ) := by
    intro σ hσ
    have hev : YL =ᶠ[nhds σ] (Z ∘ torusR1) := by
      filter_upwards [Iio_mem_nhds hσ] with s hs
      simp only [hYLdef, hZdef, Function.comp_apply, torusR2_of_le m (le_of_lt hs)]
    rw [hev.deriv_eq]
    exact (((hZs.differentiable (by simp) (torusR1 σ)).hasDerivAt).scomp σ (hR1d σ)).deriv
  have hDerivB : ∀ σ, 2 * Real.pi / 3 < σ →
      deriv YL σ = deriv (torusR2 m) σ • deriv V (torusR2 m σ) := by
    intro σ hσ
    have hev : YL =ᶠ[nhds σ] (V ∘ torusR2 m) := by
      filter_upwards [Ioi_mem_nhds hσ] with s hs
      simp only [hYLdef, hVdef, Function.comp_apply, torusR1_of_ge (le_of_lt hs), hFdef]
      have h := torusNormalCircle_periodic_t p q R0 b ε (torusR2 m s) 0
      rwa [zero_add] at h
    rw [hev.deriv_eq]
    exact (((hVs.differentiable (by simp) (torusR2 m σ)).hasDerivAt).scomp σ (hR2d σ)).deriv
  have hHalf1 : ∀ τ, (∫ σ in (0 : ℝ)..Real.pi, torusKern p q R0 b YL τ σ) =
      ∫ σ in (0 : ℝ)..(2 * Real.pi), torusKern p q R0 b Z τ σ := by
    intro τ
    have h := torusKern_integral_reparam (p := (p : ℝ)) (q := (q : ℝ)) (R0 := R0) (b := b)
      (Y := YL) (Z := Z) (ρ := torusR1) (ρ' := deriv torusR1) (τ := τ) (c := 0) (d := Real.pi)
      (hcol Z hkZ τ) hR1d (torusR1_contDiff.continuous_deriv (by simp))
      (fun σ hσ => by
        rw [Set.uIcc_of_le hpi.le] at hσ
        simp only [hYLdef, hZdef, torusR2_of_le m (by linarith [hσ.2] : σ ≤ 4 * Real.pi / 3)])
      (fun σ hσ => by
        rw [Set.uIcc_of_le hpi.le] at hσ
        exact hDerivA σ (by linarith [hσ.2]))
    rw [h, torusR1_zero, torusR1_of_ge (by linarith : 2 * Real.pi / 3 ≤ Real.pi)]
  have hHalf2 : ∀ τ, (∫ σ in Real.pi..(2 * Real.pi), torusKern p q R0 b YL τ σ) =
      ∫ σ in (0 : ℝ)..(2 * Real.pi * m), torusKern p q R0 b V τ σ := by
    intro τ
    have h := torusKern_integral_reparam (p := (p : ℝ)) (q := (q : ℝ)) (R0 := R0) (b := b)
      (Y := YL) (Z := V) (ρ := torusR2 m) (ρ' := deriv (torusR2 m)) (τ := τ)
      (c := Real.pi) (d := 2 * Real.pi)
      (hcol V hkV τ) hR2d ((torusR2_contDiff m).continuous_deriv (by simp))
      (fun σ hσ => by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        have hev : YL σ = V (torusR2 m σ) := by
          simp only [hYLdef, hVdef, torusR1_of_ge (by linarith [hσ.1] : 2 * Real.pi / 3 ≤ σ),
            hFdef]
          have hh := torusNormalCircle_periodic_t p q R0 b ε (torusR2 m σ) 0
          rwa [zero_add] at hh
        exact hev)
      (fun σ hσ => by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        exact hDerivB σ (by linarith [hσ.1]))
    rw [h, torusR2_two_pi]
    have h0 : torusR2 m Real.pi = 0 := torusR2_of_le m (by linarith)
    rw [h0]
  have hVper : Function.Periodic V (2 * Real.pi) := fun φ =>
    torusNormalCircle_periodic_phi p q R0 b ε 0 φ
  have hkVper : ∀ τ, Function.Periodic (fun σ => torusKern p q R0 b V τ σ) (2 * Real.pi) := by
    intro τ σ
    simp only [torusKern, gk, hVper σ, torus_deriv_periodic_of_periodic hVper σ]
  have hHalf2' : ∀ τ, (∫ σ in Real.pi..(2 * Real.pi), torusKern p q R0 b YL τ σ) =
      m * ∫ σ in (0 : ℝ)..(2 * Real.pi), torusKern p q R0 b V τ σ := fun τ =>
    (hHalf2 τ).trans (torus_integral_periodic_int_mul (hcol V hkV τ) (hkVper τ) m)
  unfold torusLk
  have hsplit : ∀ τ, (∫ σ in (0 : ℝ)..(2 * Real.pi), torusKern p q R0 b YL τ σ) =
      (∫ σ in (0 : ℝ)..(2 * Real.pi), torusKern p q R0 b Z τ σ) +
        m * ∫ σ in (0 : ℝ)..(2 * Real.pi), torusKern p q R0 b V τ σ := by
    intro τ
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
      ((hcol YL hkY τ).intervalIntegrable _ _) ((hcol YL hkY τ).intervalIntegrable _ _),
      hHalf1 τ, hHalf2' τ]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add ((hrow Z hkZ 0 (2 * Real.pi)).intervalIntegrable _ _)
    (((hrow V hkV 0 (2 * Real.pi)).const_mul (m : ℝ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

/-- **Linking increment** (`PO-S2-INC-01`): for every admissible safe width,
`Lk(C, Y_m) = Lk(C, Y_0) + m · Lk(C, M_ε)` along the wound normal-circle path. -/
theorem torusLk_twisted_eq_native_add_winding_mul_meridian {p q : ℕ}
    (hpq : p.Coprime q) (hq : q ≠ 0) {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (m : ℤ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t ((m : ℝ) * t)) =
        torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t 0) +
          m * torusLk p q R0 b (fun φ => torusNormalCircle p q R0 b ε 0 φ) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  obtain ⟨ε₀, hε₀, hsep⟩ := torusCenterline_uniform_normal_separation hpq hq hR0 hb0.ne' hb
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε
  have hhom := torusLk_path_homotopy hpq hq hR0 hb0.ne' hb hsep hε m
    (x0 := fun t => t) (y0 := fun t => (m : ℝ) * t) (x1 := torusR1) (y1 := torusR2 m)
    contDiff_id (contDiff_const.mul contDiff_id) torusR1_contDiff (torusR2_contDiff m)
    rfl (by simp) torusR1_zero (torusR2_zero m) rfl (by ring) torusR1_two_pi (torusR2_two_pi m)
  rw [← torusLk_L_path hpq hq hR0 hb0.ne' hb hsep hε m]
  exact hhom.symm

/-! ### Meridian term ↔ planar meridian core (value still open for general `(p,q)`) -/

/-- The wound-increment meridian factor equals Gauss linking against `torusMeridianCore`. -/
theorem torusLk_meridian_eq_gaussLinking_meridianCore {p q : ℕ}
    (hpq : p.Coprime q) (hq : q ≠ 0) {R0 b ε₀ ε : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hsep : ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n)
    (hε : ε ∈ Ioo 0 ε₀) :
    torusLk p q R0 b (fun φ => torusNormalCircle p q R0 b ε 0 φ) =
      gaussLinking (torusAngularCore p q R0 b) (torusMeridianCore p q R0 b ε) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hVs : ContDiff ℝ ∞ (fun φ => torusNormalCircle p q R0 b ε 0 φ) :=
    torusNormalCircle_comp_contDiff hR0 hq' hb0.ne' p contDiff_const contDiff_id
  have hcl : (fun φ => torusNormalCircle p q R0 b ε 0 φ) 0 =
      (fun φ => torusNormalCircle p q R0 b ε 0 φ) (2 * Real.pi) :=
    (torusNormalCircle_periodic_phi p q R0 b ε 0 0).symm.trans (by rw [zero_add])
  have hne : ∀ τ σ, torusCenterline p q R0 b τ ≠
      (fun φ => torusNormalCircle p q R0 b ε 0 φ) σ :=
    fun τ σ => torusCenterline_ne_normalCircle hpq hq hR0 hb0.ne' hb hsep hε τ 0 σ
  have hVm : ∀ s, torusNormalCircle p q R0 b ε 0 (2 * Real.pi * s) =
      merid3 (R0 * (1 + b)) ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b) s := by
    intro s
    simpa [torusMeridianDirY, torusMeridianDirZ] using
      torusNormalCircle_zero_eq_merid3 hR0 hq' hb0.ne' p ε s
  have hder : ∀ s,
      (2 * Real.pi) • deriv (fun φ => torusNormalCircle p q R0 b ε 0 φ) (2 * Real.pi * s) =
        meridVel3 ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b) s := by
    intro s
    have h1 : HasDerivAt (fun s => torusNormalCircle p q R0 b ε 0 (2 * Real.pi * s))
        ((2 * Real.pi) • deriv (fun φ => torusNormalCircle p q R0 b ε 0 φ) (2 * Real.pi * s)) s := by
      have hh : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
      exact ((hVs.differentiable (by simp) _).hasDerivAt).scomp s hh
    have h2 : HasDerivAt (fun s => torusNormalCircle p q R0 b ε 0 (2 * Real.pi * s))
        (meridVel3 ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b) s) s := by
      rw [show (fun s => torusNormalCircle p q R0 b ε 0 (2 * Real.pi * s)) =
          merid3 (R0 * (1 + b)) ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b) from
        funext hVm]
      exact hasDerivAt_merid3 _ _ _ _ _
    exact h1.unique h2
  rw [← gaussLinking_torusCenterCore_smoothCore hVs hcl hne]
  exact gaussLinking_congr
    (C' := torusAngularCore p q R0 b) (D' := torusMeridianCore p q R0 b ε)
    (funext fun s => by
      simp [torusCenterCore, torusSmoothCore, mkCore_position, torusAngularCore])
    (funext fun s => by
      simp [torusCenterCore, torusSmoothCore, mkCore_tangent, torusAngularCore,
        (hasDerivAt_torusCenterline p q R0 b _).deriv])
    (by
      funext s
      simp only [torusSmoothCore, mkCore_position, torusMeridianCore, meridCore, zero_add,
        sub_zero, one_mul]
      exact hVm s)
    (by
      funext s
      simp only [torusSmoothCore, mkCore_tangent, torusMeridianCore, meridCore, zero_add,
        sub_zero, one_mul, one_smul]
      exact hder s)

theorem torusNormalCircle_phi_zero (p q R0 b ε t : ℝ) :
    torusNormalCircle p q R0 b ε t 0 =
      torusCenterline p q R0 b t + ε • torusNativeNormal p q t := by
  simp [torusNormalCircle, torusRotatedNormal, rotatedNormal, Real.cos_zero, Real.sin_zero]

/-! ### Flatten scaffolding toward general meridian `+1` (`PO-S2-MER-01`)

Generalize Ruban's `μ`-flatten (`z ↦ μ z`) from windings `(2,3)` to coprime `(p,q)`.
Separation/T013 and planar Hopf reduction remain open.
-/

/-- Horizontal / vertical coordinates of the angular torus centerline. -/
def torusFlatX (p q R0 b t : ℝ) : ℝ :=
  R0 * ((1 + b * Real.cos (q * t)) * Real.cos (p * t))
def torusFlatY (p q R0 b t : ℝ) : ℝ :=
  R0 * ((1 + b * Real.cos (q * t)) * Real.sin (p * t))
def torusFlatZ (_p q R0 b t : ℝ) : ℝ := R0 * (b * Real.sin (q * t))

def torusFlatDX (p q R0 b t : ℝ) : ℝ :=
  R0 * ((b * (-Real.sin (q * t) * q)) * Real.cos (p * t) +
    (1 + b * Real.cos (q * t)) * (-Real.sin (p * t) * p))
def torusFlatDY (p q R0 b t : ℝ) : ℝ :=
  R0 * ((b * (-Real.sin (q * t) * q)) * Real.sin (p * t) +
    (1 + b * Real.cos (q * t)) * (Real.cos (p * t) * p))
def torusFlatDZ (_p q R0 b t : ℝ) : ℝ := R0 * (b * (Real.cos (q * t) * q))

/-- Centerline with vertical coordinate scaled by `μ` (`μ = 1`: the torus centerline). -/
def torusFlatCurve (p q R0 b μ t : ℝ) : Space :=
  vec3 (torusFlatX p q R0 b t) (torusFlatY p q R0 b t) (μ * torusFlatZ p q R0 b t)

def torusFlatVel (p q R0 b μ t : ℝ) : Space :=
  vec3 (torusFlatDX p q R0 b t) (torusFlatDY p q R0 b t) (μ * torusFlatDZ p q R0 b t)

theorem torusFlatCurve_one (p q R0 b t : ℝ) :
    torusFlatCurve p q R0 b 1 t = torusCenterline p q R0 b t := by
  refine space_ext_coords ?_ ?_ ?_
  · simp [torusFlatCurve, torusFlatX, torusCenterline_apply_zero]
  · simp [torusFlatCurve, torusFlatY, torusCenterline_apply_one]
  · simp [torusFlatCurve, torusFlatZ, torusCenterline_apply_two]

theorem torusFlatCurve_two_three (R0 b μ t : ℝ) :
    torusFlatCurve 2 3 R0 b μ t = flatCurve R0 b μ t := by
  simp [torusFlatCurve, torusFlatX, torusFlatY, torusFlatZ, flatCurve, flatX, flatY, flatZ]

theorem hasDerivAt_torusFlatX (p q R0 b t : ℝ) :
    HasDerivAt (torusFlatX p q R0 b) (torusFlatDX p q R0 b t) t := by
  have hr := ((hasDerivAt_cos_mul q t).const_mul b).const_add 1
  exact (hr.mul (hasDerivAt_cos_mul p t)).const_mul R0

theorem hasDerivAt_torusFlatY (p q R0 b t : ℝ) :
    HasDerivAt (torusFlatY p q R0 b) (torusFlatDY p q R0 b t) t := by
  have hr := ((hasDerivAt_cos_mul q t).const_mul b).const_add 1
  exact (hr.mul (hasDerivAt_sin_mul p t)).const_mul R0

theorem hasDerivAt_torusFlatZ (p q R0 b t : ℝ) :
    HasDerivAt (torusFlatZ p q R0 b) (torusFlatDZ p q R0 b t) t :=
  ((hasDerivAt_sin_mul q t).const_mul b).const_mul R0

theorem hasDerivAt_torusFlatCurve (p q R0 b μ t : ℝ) :
    HasDerivAt (torusFlatCurve p q R0 b μ) (torusFlatVel p q R0 b μ t) t :=
  hasDerivAt_vec3 (hasDerivAt_torusFlatX p q R0 b t) (hasDerivAt_torusFlatY p q R0 b t)
    ((hasDerivAt_torusFlatZ p q R0 b t).const_mul μ)

theorem torusFlatVel_one (p q R0 b t : ℝ) :
    torusFlatVel p q R0 b 1 t = torusCenterlineVelocity p q R0 b t := by
  have hFlat := hasDerivAt_torusFlatCurve p q R0 b 1 t
  have hC := hasDerivAt_torusCenterline p q R0 b t
  have hcurve : torusFlatCurve p q R0 b 1 = torusCenterline p q R0 b :=
    funext fun u => torusFlatCurve_one p q R0 b u
  rw [← hC.deriv, ← hFlat.deriv, hcurve]

theorem continuous_torusFlatVel (p q R0 b μ : ℝ) : Continuous (torusFlatVel p q R0 b μ) := by
  unfold torusFlatVel torusFlatDX torusFlatDY torusFlatDZ
  exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

theorem contDiff_torusFlatCurve (p q R0 b : ℝ) :
    ContDiff ℝ 2 (fun qμ : ℝ × ℝ => torusFlatCurve p q R0 b qμ.1 qμ.2) := by
  unfold torusFlatCurve torusFlatX torusFlatY torusFlatZ
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

private theorem torusFlat_periodic_trig (k : ℕ) (t : ℝ) :
    Real.cos ((k : ℝ) * (t + 2 * Real.pi)) = Real.cos ((k : ℝ) * t) ∧
      Real.sin ((k : ℝ) * (t + 2 * Real.pi)) = Real.sin ((k : ℝ) * t) := by
  have h : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h]
  exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

theorem torusFlatCurve_periodic (p q : ℕ) (R0 b μ : ℝ) :
    Function.Periodic (torusFlatCurve p q R0 b μ) (2 * Real.pi) := by
  intro t
  have hp := torusFlat_periodic_trig p t
  have hq := torusFlat_periodic_trig q t
  simp [torusFlatCurve, torusFlatX, torusFlatY, torusFlatZ, hp.1, hp.2, hq.1, hq.2]

theorem torusFlatVel_periodic (p q : ℕ) (R0 b μ : ℝ) :
    Function.Periodic (torusFlatVel p q R0 b μ) (2 * Real.pi) := by
  intro t
  have hp := torusFlat_periodic_trig p t
  have hq := torusFlat_periodic_trig q t
  simp [torusFlatVel, torusFlatDX, torusFlatDY, torusFlatDZ, hp.1, hp.2, hq.1, hq.2]

theorem torusFlatCurve_closed (p q : ℕ) (R0 b μ : ℝ) :
    torusFlatCurve p q R0 b μ 0 = torusFlatCurve p q R0 b μ (2 * Real.pi) := by
  have := torusFlatCurve_periodic p q R0 b μ 0
  rw [zero_add] at this
  exact this.symm

/-- Closed core of the `μ`-flattened torus centerline over one period. -/
def torusFlatCore (p q : ℕ) (R0 b μ : ℝ) : Core :=
  mkCore (torusFlatCurve p q R0 b μ) (torusFlatVel p q R0 b μ)
    (hasDerivAt_torusFlatCurve p q R0 b μ) (continuous_torusFlatVel p q R0 b μ)
    0 (2 * Real.pi) (torusFlatCurve_closed p q R0 b μ)

/-- At `μ = 1` the flattened core recovers the angular torus core. -/
theorem torusAngularCore_linking_eq_flat (p q : ℕ) (R0 b : ℝ) (D : Core) :
    gaussLinking (torusAngularCore p q R0 b) D = gaussLinking (torusFlatCore p q R0 b 1) D := by
  refine gaussLinking_congr ?_ ?_ rfl rfl
  · funext s
    simp only [torusAngularCore, torusFlatCore, mkCore_position, zero_add, sub_zero]
    rw [torusFlatCurve_one]
  · funext s
    simp only [torusAngularCore, torusFlatCore, mkCore_tangent, zero_add, sub_zero]
    rw [torusFlatVel_one]

theorem torusCenterlineSpeedSq_pos_at_zero {p q b : ℝ} (hb : 0 < b) (hq : q ≠ 0) :
    0 < torusCenterlineSpeedSq p q b 0 := by
  unfold torusCenterlineSpeedSq
  simp [Real.cos_zero]
  nlinarith [sq_pos_of_ne_zero hq, sq_pos_of_pos hb, sq_nonneg (p * (1 + b))]

/-- Native binormal direction cosines at the outer equator are a unit vector in the `yz`-plane. -/
theorem torusMeridianDir_unit {p q b : ℝ} (hb : 0 < b) (hq : q ≠ 0) :
    torusMeridianDirY p q b ^ 2 + torusMeridianDirZ p q b ^ 2 = 1 := by
  have hpos := torusCenterlineSpeedSq_pos_at_zero (p := p) hb hq
  have hsq : torusCenterlineSpeed p q b 0 ^ 2 = torusCenterlineSpeedSq p q b 0 := by
    unfold torusCenterlineSpeed
    exact Real.sq_sqrt hpos.le
  unfold torusMeridianDirY torusMeridianDirZ
  have hne : torusCenterlineSpeed p q b 0 ≠ 0 := by
    unfold torusCenterlineSpeed
    exact (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  rw [hsq]
  unfold torusCenterlineSpeedSq
  simp [Real.cos_zero]
  ring

/-- Flattening near-field orthogonality: the equator binormal is orthogonal to `(p(1+b), q b)`. -/
theorem torusMeridianDir_orth (p q b : ℝ) :
    p * (1 + b) * torusMeridianDirY p q b + q * b * torusMeridianDirZ p q b = 0 := by
  unfold torusMeridianDirY torusMeridianDirZ
  by_cases h : torusCenterlineSpeed p q b 0 = 0
  · simp [h]
  · field_simp [h]
    ring

/-- Explicit trig form of the near-equator linear probe used in flatten separation. -/
theorem torusFlat_near_form (p q R0 b μ u : ℝ) :
    p * (1 + b) * torusFlatY p q R0 b u + q * b * (μ * torusFlatZ p q R0 b u) =
      R0 *
        (p * (1 + b) * ((1 + b * Real.cos (q * u)) * Real.sin (p * u)) +
          q * b ^ 2 * μ * Real.sin (q * u)) := by
  unfold torusFlatY torusFlatZ
  ring

theorem torusFlatY_neg (p q R0 b u : ℝ) :
    torusFlatY p q R0 b (-u) = -torusFlatY p q R0 b u := by
  simp [torusFlatY, Real.cos_neg, Real.sin_neg]

theorem torusFlatZ_neg (p q R0 b u : ℝ) :
    torusFlatZ p q R0 b (-u) = -torusFlatZ p q R0 b u := by
  simp [torusFlatZ, Real.sin_neg]

/-- Provisional flatten threshold (generalizes Ruban `flattenKappa` with meridional frequency `q`). -/
def torusFlattenKappa (q b : ℝ) : ℝ := (1 - b ^ 2) / (q * b ^ 2)

theorem torusFlattenKappa_pos {q b : ℝ} (hq : 0 < q) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < torusFlattenKappa q b := by
  unfold torusFlattenKappa
  have : 0 < 1 - b ^ 2 := by nlinarith
  positivity

private theorem torusFlat_max_mul_le {p q u : ℝ} (hp : 0 < p) (_hu0 : 0 < u)
    (hu : u ≤ Real.pi / (2 * max p q)) : max p q * u ≤ Real.pi / 2 := by
  have hmax0 : 0 < max p q := lt_max_of_lt_left hp
  calc max p q * u ≤ max p q * (Real.pi / (2 * max p q)) :=
      mul_le_mul_of_nonneg_left hu hmax0.le
    _ = Real.pi / 2 := by field_simp [hmax0.ne']

/-- Jordan window: on `(0, π/(2 max(p,q))]`, `sin(q u) ≤ (π q /(2 p)) sin(p u)`. -/
theorem torusFlat_sine_bound {p q u : ℝ} (hp : 0 < p) (hq : 0 < q) (hu0 : 0 < u)
    (hu : u ≤ Real.pi / (2 * max p q)) :
    Real.sin (q * u) ≤ (Real.pi * q / (2 * p)) * Real.sin (p * u) := by
  have hmax := torusFlat_max_mul_le hp hu0 hu
  have hpu : p * u ≤ Real.pi / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left p q) hu0.le) hmax
  have hsinp : (2 / Real.pi) * (p * u) ≤ Real.sin (p * u) :=
    Real.mul_le_sin (by positivity) hpu
  have hsinq : Real.sin (q * u) ≤ q * u := Real.sin_le (by positivity)
  have hbridge : q * u = (Real.pi * q / (2 * p)) * ((2 / Real.pi) * (p * u)) := by
    field_simp [hp.ne']
  calc Real.sin (q * u) ≤ q * u := hsinq
    _ = (Real.pi * q / (2 * p)) * ((2 / Real.pi) * (p * u)) := hbridge
    _ ≤ (Real.pi * q / (2 * p)) * Real.sin (p * u) :=
      mul_le_mul_of_nonneg_left hsinp (by positivity)

/-- Flatten threshold from the Jordan sine comparison (sufficient for near-equator positivity). -/
def torusFlattenKappaJordan (p q b : ℝ) : ℝ :=
  (2 * p ^ 2 * (1 - b ^ 2)) / (Real.pi * q ^ 2 * b ^ 2)

theorem torusFlattenKappaJordan_pos {p q b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb0 : 0 < b) (hb1 : b < 1) : 0 < torusFlattenKappaJordan p q b := by
  unfold torusFlattenKappaJordan
  have : 0 < 1 - b ^ 2 := by nlinarith
  positivity

/-- Near-equator probe stays positive for `μ` above `-κ` on a Jordan window. -/
theorem torusFlat_near_pos {p q R0 b μ u : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hμ : -torusFlattenKappaJordan p q b < μ)
    (hu0 : 0 < u) (hu : u ≤ Real.pi / (2 * max p q)) :
    0 < p * (1 + b) * torusFlatY p q R0 b u + q * b * (μ * torusFlatZ p q R0 b u) := by
  have hmax := torusFlat_max_mul_le hp hu0 hu
  have hpu : p * u ≤ Real.pi / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left p q) hu0.le) hmax
  have hqu : q * u ≤ Real.pi / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right p q) hu0.le) hmax
  have hs_p : 0 < Real.sin (p * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hu0) (lt_of_le_of_lt hpu (by linarith [Real.pi_pos]))
  have hs_q : 0 ≤ Real.sin (q * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hq.le hu0.le) (by linarith [hqu, Real.pi_pos])
  have hbound := torusFlat_sine_bound hp hq hu0 hu
  have hr : 1 - b ≤ 1 + b * Real.cos (q * u) := by
    nlinarith [Real.neg_one_le_cos (q * u), hb0]
  rw [torusFlat_near_form]
  refine mul_pos hR0 ?_
  set C : ℝ := Real.pi * q / (2 * p)
  have hC0 : 0 < C := by unfold C; positivity
  by_cases hμ0 : 0 ≤ μ
  · have hrad : 0 < 1 + b * Real.cos (q * u) := by
      nlinarith [Real.neg_one_le_cos (q * u), hb0, hb1]
    have : 0 ≤ q * b ^ 2 * μ * Real.sin (q * u) := by positivity
    have : 0 < p * (1 + b) * ((1 + b * Real.cos (q * u)) * Real.sin (p * u)) := by positivity
    linarith
  · rw [not_le] at hμ0
    have h1 : μ * (C * Real.sin (p * u)) ≤ μ * Real.sin (q * u) :=
      mul_le_mul_of_nonpos_left hbound hμ0.le
    have h2 : q * b ^ 2 * (μ * (C * Real.sin (p * u))) ≤
        q * b ^ 2 * (μ * Real.sin (q * u)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hlow : p * (1 - b ^ 2) ≤ p * (1 + b) * (1 + b * Real.cos (q * u)) := by
      calc p * (1 - b ^ 2) = p * (1 + b) * (1 - b) := by ring
        _ ≤ p * (1 + b) * (1 + b * Real.cos (q * u)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
    have hKpos : 0 < p * (1 - b ^ 2) + μ * (q * b ^ 2 * C) := by
      have hμ' : -torusFlattenKappaJordan p q b * (q * b ^ 2 * C) < μ * (q * b ^ 2 * C) :=
        mul_lt_mul_of_pos_right hμ (by positivity)
      have hsimp : torusFlattenKappaJordan p q b * (q * b ^ 2 * C) = p * (1 - b ^ 2) := by
        unfold torusFlattenKappaJordan C
        field_simp [hp.ne', hq.ne', hb0.ne']
      linarith [hμ', hsimp]
    have hbr : 0 < p * (1 + b) * (1 + b * Real.cos (q * u)) + q * b ^ 2 * μ * C := by
      nlinarith [hlow, hKpos]
    have h3 : 0 < Real.sin (p * u) *
        (p * (1 + b) * (1 + b * Real.cos (q * u)) + q * b ^ 2 * μ * C) :=
      mul_pos hs_p hbr
    -- Rewrite the target as `sin(p u) * (...) + (q b² μ sin(q u) - q b² μ C sin(p u))`.
    have hgap : 0 ≤ q * b ^ 2 * μ * Real.sin (q * u) - q * b ^ 2 * μ * (C * Real.sin (p * u)) := by
      linarith [h2]
    nlinarith [h3, hgap]

/-- Coprime windings meet the outer equator only on `2π ℤ`. -/
theorem torusFlat_outer_equator_params {p q : ℕ} {t : ℝ} (hpq : p.Coprime q)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hcos_p : Real.cos ((p : ℝ) * t) = 1) (hcos_q : Real.cos ((q : ℝ) * t) = 1)
    (ht0 : 0 < t) (ht1 : t < 2 * Real.pi) : False := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff ((p : ℝ) * t)).mp hcos_p
  obtain ⟨ℓ, hℓ⟩ := (Real.cos_eq_one_iff ((q : ℝ) * t)).mp hcos_q
  -- `hk : ↑k * (2π) = ↑p * t`, similarly `hℓ`.
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have h2π0 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmul : (k : ℝ) * q = (ℓ : ℝ) * p := by
    have h1 := congrArg (fun x : ℝ => x * (q : ℝ)) hk
    have h2 := congrArg (fun x : ℝ => x * (p : ℝ)) hℓ
    have : (p : ℝ) * t * q = (q : ℝ) * t * p := by ring
    rw [← h1, ← h2] at this
    exact (mul_right_inj' h2π0.ne').mp (by linarith)
  have hkpos : 0 < k := by
    have : 0 < (p : ℝ) * t := mul_pos hp0 ht0
    rw [← hk] at this
    exact_mod_cast pos_of_mul_pos_left this h2π0.le
  have hklt : k < (p : ℤ) := by
    have : (p : ℝ) * t < (p : ℝ) * (2 * Real.pi) := mul_lt_mul_of_pos_left ht1 hp0
    rw [← hk] at this
    exact_mod_cast (lt_of_mul_lt_mul_right this h2π0.le)
  have hℓpos : 0 < ℓ := by
    have : 0 < (q : ℝ) * t := mul_pos hq0 ht0
    rw [← hℓ] at this
    exact_mod_cast pos_of_mul_pos_left this h2π0.le
  have hdiv : p ∣ k.natAbs := by
    have hk0 : 0 ≤ k := hkpos.le
    have hℓ0 : 0 ≤ ℓ := hℓpos.le
    have hN : k.natAbs * q = ℓ.natAbs * p := by
      refine Int.ofNat.inj ?_
      have hZ : (k : ℤ) * q = (ℓ : ℤ) * p := by exact_mod_cast hmul
      simpa [Int.natCast_natAbs, abs_of_nonneg hk0, abs_of_nonneg hℓ0] using hZ
    exact hpq.dvd_of_dvd_mul_left ⟨ℓ.natAbs, by rw [mul_comm, hN, mul_comm]⟩
  obtain ⟨m, hm⟩ := hdiv
  have hmpos : 0 < m := by
    have : 0 < k.natAbs := Int.natAbs_pos.mpr hkpos.ne'
    rw [hm] at this
    exact Nat.pos_of_mul_pos_left this
  have hk_eq : k = (k.natAbs : ℤ) := by
    calc k = |k| := (abs_of_nonneg hkpos.le).symm
      _ = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
  have hp_le_k : (p : ℤ) ≤ k := by
    have : p ≤ k.natAbs := by
      rw [hm]; exact Nat.le_mul_of_pos_right _ hmpos
    rw [hk_eq]; exact Int.ofNat_le.mpr this
  exact not_le_of_gt hklt hp_le_k

/-- Away from the outer equator, the planar `(x,y)` projection misses `(R0(1+b), 0)`. -/
theorem torusFlat_gap_pos {p q : ℕ} {R0 b t : ℝ} (hpq : p.Coprime q)
    (hp : p ≠ 0) (hq : q ≠ 0) (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (ht0 : Real.pi / (2 * max (p : ℝ) q) ≤ t)
    (ht1 : t ≤ 2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)) :
    0 < (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2 := by
  by_contra hcon
  have hx : torusFlatX p q R0 b t = R0 * (1 + b) := by
    nlinarith [sq_nonneg (torusFlatX p q R0 b t - R0 * (1 + b)),
      sq_nonneg (torusFlatY p q R0 b t), not_lt.mp hcon]
  have hy : torusFlatY p q R0 b t = 0 := by
    nlinarith [sq_nonneg (torusFlatX p q R0 b t - R0 * (1 + b)),
      sq_nonneg (torusFlatY p q R0 b t), not_lt.mp hcon]
  set r := 1 + b * Real.cos ((q : ℝ) * t)
  have hr : 0 < r := by nlinarith [Real.neg_one_le_cos ((q : ℝ) * t), hb0, hb1]
  have hs : Real.sin ((p : ℝ) * t) = 0 := by
    have : r * Real.sin ((p : ℝ) * t) = 0 := by
      apply mul_left_cancel₀ hR0.ne'
      simpa [torusFlatY, r] using hy.trans (mul_zero R0).symm
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  have hc : Real.cos ((p : ℝ) * t) = 1 ∨ Real.cos ((p : ℝ) * t) = -1 :=
    (sq_eq_one_iff).mp (by
      have := Real.sin_sq_add_cos_sq ((p : ℝ) * t)
      rw [hs] at this; linarith)
  have hrc : r * Real.cos ((p : ℝ) * t) = 1 + b := by
    apply mul_left_cancel₀ hR0.ne'
    simpa [torusFlatX, r] using hx
  rcases hc with hc | hc
  · rw [hc, mul_one] at hrc
    have hcq : Real.cos ((q : ℝ) * t) = 1 :=
      mul_left_cancel₀ hb0.ne' (by linarith)
    have ht0' : 0 < t :=
      lt_of_lt_of_le (by positivity) ht0
    have ht1' : t < 2 * Real.pi := by
      have hmax0 : 0 < max (p : ℝ) q :=
        lt_max_of_lt_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
      have : 0 < Real.pi / (2 * max (p : ℝ) q) := by positivity
      linarith
    exact torusFlat_outer_equator_params hpq hp hq hc hcq ht0' ht1'
  · rw [hc] at hrc
    nlinarith [hr, hrc]

theorem exists_torusFlat_gap {p q : ℕ} {R0 b : ℝ} (hpq : p.Coprime q)
    (hp : p ≠ 0) (hq : q ≠ 0) (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ δ > 0, ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2 := by
  have hmax0 : 0 < max (p : ℝ) q :=
    lt_max_of_lt_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
  have hmax1 : (1 : ℝ) ≤ max (p : ℝ) q :=
    le_trans (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp)) (le_max_left _ _)
  have hlo : Real.pi / (2 * max (p : ℝ) q) ≤
      2 * Real.pi - Real.pi / (2 * max (p : ℝ) q) := by
    set a := Real.pi / (2 * max (p : ℝ) q)
    have haπ : a ≤ Real.pi := by
      have hden : (2 : ℝ) ≤ 2 * max (p : ℝ) q := by nlinarith
      have : a ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left (by linarith [Real.pi_pos]) (by positivity) hden
      linarith [Real.pi_pos]
    linarith [haπ]
  have hcont : Continuous fun t =>
      (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2 := by
    unfold torusFlatX torusFlatY; fun_prop
  obtain ⟨t0, ht0, hmin⟩ :=
    (isCompact_Icc (a := Real.pi / (2 * max (p : ℝ) q))
      (b := 2 * Real.pi - Real.pi / (2 * max (p : ℝ) q))).exists_isMinOn
      ⟨Real.pi / (2 * max (p : ℝ) q), le_rfl, hlo⟩ hcont.continuousOn
  exact ⟨_, torusFlat_gap_pos hpq hp hq hR0 hb0 hb1 ht0.1 ht0.2, fun t ht => hmin ht⟩

/-- Separation of every admissible `μ`-flattened centerline from the planar meridian. -/
theorem torusFlat_ne_meridian {p q : ℕ} {R0 b μ ε δ : ℝ}
    (_hpq : p.Coprime q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hμ : -torusFlattenKappaJordan (p : ℝ) q b < μ)
    (hε : 0 < ε) (hεδ : ε ^ 2 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2)
    (τ σ : ℝ) :
    torusFlatCurve p q R0 b μ τ ≠
      merid3 (R0 * (1 + b)) ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b) σ := by
  intro h
  set α := Real.pi / (2 * max (p : ℝ) q)
  obtain ⟨t, ht, hteq⟩ :=
    exists_rep_Ioc_at (torusFlatCurve_periodic p q R0 b μ) (-α) τ
  rw [← hteq] at h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [torusFlatCurve, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hB := torusMeridianDir_unit (p := p) (q := q) hb0 (Nat.cast_ne_zero.mpr hq)
  have hGB := torusMeridianDir_orth (p : ℝ) q b
  have hG : (p : ℝ) * (1 + b) * torusFlatY p q R0 b t +
      (q : ℝ) * b * (μ * torusFlatZ p q R0 b t) = 0 := by
    rw [hy, hz]
    linear_combination (ε * Real.sin φ) * hGB
  have hsum : (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2 +
      (μ * torusFlatZ p q R0 b t) ^ 2 = ε ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hy, hz, hx]
    linear_combination ε ^ 2 * hsc + (ε * Real.sin φ) ^ 2 * hB
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  rcases le_or_gt t α with hnear | hfar
  · rcases lt_trichotomy t 0 with hneg | hzero | hpos
    · have hu : 0 < -t := by linarith
      have hu1 : -t ≤ α := by
        have : -α < t := ht.1
        linarith
      have := torusFlat_near_pos hp0 hq0 hR0 hb0 hb1 hμ hu hu1
      rw [torusFlatY_neg, torusFlatZ_neg] at this
      linarith [hG]
    · subst hzero
      have : (torusFlatX p q R0 b 0 - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b 0) ^ 2 +
          (μ * torusFlatZ p q R0 b 0) ^ 2 = 0 := by
        simp [torusFlatX, torusFlatY, torusFlatZ]
      rw [this] at hsum
      nlinarith
    · have hu1 : t ≤ α := hnear
      have := torusFlat_near_pos hp0 hq0 hR0 hb0 hb1 hμ hpos hu1
      linarith [hG]
  · have ht_hi : t ≤ 2 * Real.pi - α := by
      -- `t ∈ Ioc (-α) (-α + 2π)` gives `t ≤ -α + 2π`.
      simpa [α, sub_eq_add_neg, add_comm, add_left_comm] using ht.2
    have hgap := hδ t ⟨hfar.le, ht_hi⟩
    nlinarith [sq_nonneg (μ * torusFlatZ p q R0 b t)]

/-- M3: flattening `z ↦ μ z` with the normal-plane meridian held fixed (T013). -/
theorem torusFlatten_linking_eq {p q : ℕ} {R0 b ε δ : ℝ}
    (hpq : p.Coprime q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεδ : ε ^ 2 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2) :
    gaussLinking (torusFlatCore p q R0 b 0) (torusMeridianCore p q R0 b ε) =
      gaussLinking (torusFlatCore p q R0 b 1) (torusMeridianCore p q R0 b ε) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  exact gaussLinking_eq_of_family (a := 0) (b := 2 * Real.pi) (c := 0) (d := 1)
    (Φ := fun μ => torusFlatCurve p q R0 b μ) (Φ' := fun μ => torusFlatVel p q R0 b μ)
    (Ψ := fun _ => merid3 (R0 * (1 + b)) ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b))
    (Ψ' := fun _ => meridVel3 ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b))
    (hd := fun μ t => hasDerivAt_torusFlatCurve p q R0 b μ t)
    (hc := fun μ => continuous_torusFlatVel p q R0 b μ)
    (he := fun _ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun _ => continuous_meridVel3 ε _ _)
    (hcl := fun μ => torusFlatCurve_closed p q R0 b μ)
    (hcl' := fun _ => merid3_closed _ ε _ _)
    (contDiff_torusFlatCurve p q R0 b)
    (contDiff_merid3_fixed (R0 * (1 + b)) ε (torusMeridianDirY p q b) (torusMeridianDirZ p q b))
    (times := Ioi (-torusFlattenKappaJordan (p : ℝ) q b)) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun μ hμ s _ t _ =>
      torusFlat_ne_meridian hpq hp hq hR0 hb0 hb1 hμ hε hεδ hδ _ _)
    (μ₀ := 1) (μ₁ := 0)
    (show (1 : ℝ) ∈ Ioi (-torusFlattenKappaJordan (p : ℝ) q b) from by
      have := torusFlattenKappaJordan_pos hp0 hq0 hb0 hb1
      simp only [mem_Ioi]; linarith)
    (show (0 : ℝ) ∈ Ioi (-torusFlattenKappaJordan (p : ℝ) q b) from by
      simpa using torusFlattenKappaJordan_pos hp0 hq0 hb0 hb1)

/-- Angular core meridian linking equals the planar (`μ = 0`) flattened linking. -/
theorem torusAngular_meridian_eq_flat0 {p q : ℕ} {R0 b ε δ : ℝ}
    (hpq : p.Coprime q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεδ : ε ^ 2 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2) :
    gaussLinking (torusAngularCore p q R0 b) (torusMeridianCore p q R0 b ε) =
      gaussLinking (torusFlatCore p q R0 b 0) (torusMeridianCore p q R0 b ε) := by
  rw [torusAngularCore_linking_eq_flat]
  exact (torusFlatten_linking_eq hpq hp hq hR0 hb0 hb1 hε hεδ hδ).symm

/-! ### Tilt scaffolding (M2) toward `-e_z` -/

theorem torusMeridianDirZ_bounds {p q b : ℝ} (hp : 0 < p) (hq : 0 < q) (hb0 : 0 < b) :
    -1 < torusMeridianDirZ p q b ∧ torusMeridianDirZ p q b < 0 := by
  have hpos := torusCenterlineSpeedSq_pos_at_zero (p := p) hb0 hq.ne'
  have hspeed : 0 < torusCenterlineSpeed p q b 0 := by
    unfold torusCenterlineSpeed
    exact Real.sqrt_pos.mpr hpos
  unfold torusMeridianDirZ
  constructor
  · -- `-p(1+b)/speed > -1` iff `p(1+b) < speed`.
    rw [neg_div]
    refine (neg_lt_neg_iff).mpr ?_
    rw [div_lt_one hspeed]
    have hsq : torusCenterlineSpeed p q b 0 ^ 2 = torusCenterlineSpeedSq p q b 0 :=
      Real.sq_sqrt hpos.le
    have : (p * (1 + b)) ^ 2 < torusCenterlineSpeed p q b 0 ^ 2 := by
      rw [hsq]
      unfold torusCenterlineSpeedSq
      simp [Real.cos_zero]
      nlinarith [sq_pos_of_pos (mul_pos hq hb0)]
    exact (sq_lt_sq₀ (by positivity) hspeed.le).1 this
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp (by linarith))) hspeed

/-- Sufficient condition for a full `ℓ ∈ (-1,1]` tilt (Jordan-style `-1/2` room). -/
theorem torusMeridianDirZ_lt_neg_half {p q b : ℝ} (hp : 0 < p) (hq : 0 < q) (hb0 : 0 < b)
    (hr : (q * b) ^ 2 < 3 * (p * (1 + b)) ^ 2) :
    torusMeridianDirZ p q b < -1 / 2 := by
  have hpos := torusCenterlineSpeedSq_pos_at_zero (p := p) hb0 hq.ne'
  have hspeed : 0 < torusCenterlineSpeed p q b 0 := by
    unfold torusCenterlineSpeed; exact Real.sqrt_pos.mpr hpos
  have hsq : torusCenterlineSpeed p q b 0 ^ 2 = torusCenterlineSpeedSq p q b 0 :=
    Real.sq_sqrt hpos.le
  have hpow : torusCenterlineSpeed p q b 0 ^ 2 < (2 * (p * (1 + b))) ^ 2 := by
    rw [hsq]
    unfold torusCenterlineSpeedSq
    simp [Real.cos_zero]
    nlinarith
  have hsp : torusCenterlineSpeed p q b 0 < 2 * (p * (1 + b)) :=
    (sq_lt_sq₀ hspeed.le (by positivity)).1 hpow
  have hA : (1 : ℝ) / 2 < p * (1 + b) / torusCenterlineSpeed p q b 0 := by
    rw [lt_div_iff₀ hspeed]
    linarith [hsp]
  simpa [torusMeridianDirZ, neg_div] using neg_lt_neg hA

theorem tilt_torus_vz_neg {p q b ℓ : ℝ} (hp : 0 < p) (hq : 0 < q) (hb0 : 0 < b)
    (hr : (q * b) ^ 2 < 3 * (p * (1 + b)) ^ 2) (hℓ : -1 < ℓ) :
    (1 - ℓ) * torusMeridianDirZ p q b - ℓ < 0 := by
  have ⟨h1, h2⟩ := torusMeridianDirZ_bounds hp hq hb0
  have h3 := torusMeridianDirZ_lt_neg_half hp hq hb0 hr
  nlinarith [mul_pos (by linarith : 0 < ℓ + 1) (by linarith : 0 < torusMeridianDirZ p q b + 1)]

/-- On the planar curve (`μ = 0`), `sin(p τ) = 0` forces the listed `x`-axis candidates. -/
theorem torusFlat0_axis_x {p q R0 b τ : ℝ}
    (h : Real.sin (p * τ) = 0) :
    torusFlatX p q R0 b τ = R0 * (1 + b * Real.cos (q * τ)) ∨
      torusFlatX p q R0 b τ = -(R0 * (1 + b * Real.cos (q * τ))) := by
  have hsc := Real.sin_sq_add_cos_sq (p * τ)
  rw [h] at hsc
  have hc : Real.cos (p * τ) = 1 ∨ Real.cos (p * τ) = -1 :=
    (sq_eq_one_iff).mp (by linarith)
  unfold torusFlatX
  rcases hc with hc | hc
  · left; simp [hc]
  · right; simp [hc]; ring

/-- For integer windings, `sin(p τ)=0` samples only the discrete angles `nπ/p`. -/
theorem torusFlat0_sin_eq_zero_params {p : ℕ} {τ : ℝ} (_hp : p ≠ 0)
    (h : Real.sin ((p : ℝ) * τ) = 0) :
    ∃ n : ℤ, (p : ℝ) * τ = (n : ℝ) * Real.pi := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  exact ⟨n, hn.symm⟩

/-- Odd `q`, coprime `(p,q)`: `n q = 2 k p` implies `2p ∣ n`. -/
theorem torusFlat0_two_p_dvd_of_odd {p q : ℕ} {n k : ℤ} (hpq : p.Coprime q)
    (hp : p ≠ 0) (hq_odd : Odd q) (hmul : n * (q : ℤ) = 2 * k * (p : ℤ)) :
    (2 * (p : ℤ)) ∣ n := by
  have hAbs : n.natAbs * q = (2 * k).natAbs * p := by
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hmul
  have h2 : (2 * k).natAbs = 2 * k.natAbs := by
    simp [Int.natAbs_mul]
  have hp_div : p ∣ n.natAbs := by
    have : p ∣ q * n.natAbs :=
      ⟨2 * k.natAbs, by rw [mul_comm q, hAbs, h2]; ring⟩
    exact hpq.dvd_of_dvd_mul_left this
  obtain ⟨m, hm⟩ := hp_div
  have hmq : m * q = 2 * k.natAbs := by
    apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hp)
    calc p * (m * q) = (p * m) * q := by ring
      _ = n.natAbs * q := by rw [hm]
      _ = 2 * k.natAbs * p := by rw [hAbs, h2]
      _ = p * (2 * k.natAbs) := by ring
  have hm_even : 2 ∣ m :=
    (Nat.coprime_two_left.mpr hq_odd).dvd_of_dvd_mul_right ⟨k.natAbs, hmq⟩
  obtain ⟨m2, hm2⟩ := hm_even
  have : 2 * p ∣ n.natAbs := ⟨m2, by rw [hm, hm2]; ring⟩
  exact Int.dvd_natAbs.mp (by exact_mod_cast this)

theorem torusFlat0_cos_eq_one_odd {p q : ℕ} {n : ℤ} (hpq : p.Coprime q)
    (hp : p ≠ 0) (hq_odd : Odd q)
    (h : Real.cos ((n : ℝ) * Real.pi * q / p) = 1) : (2 * (p : ℤ)) ∣ n := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmulR : (n : ℝ) * q = (2 * k : ℝ) * p := by
    have := hk.symm
    field_simp [hp0, Real.pi_ne_zero] at this
    linarith
  exact torusFlat0_two_p_dvd_of_odd hpq hp hq_odd (by exact_mod_cast hmulR)

/-- Cosine samples are `2p`-periodic in the discrete index `n`. -/
theorem torusFlat0_cos_add_mul {p q : ℕ} (hp : p ≠ 0) (n k : ℤ) :
    Real.cos ((((n + k * (2 * (p : ℤ))) : ℤ) : ℝ) * Real.pi * q / p) =
      Real.cos ((n : ℝ) * Real.pi * q / p) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hshift :
      (((n + k * (2 * (p : ℤ))) : ℤ) : ℝ) * Real.pi * q / p =
        (n : ℝ) * Real.pi * q / p + ((k * (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hp0]
  rw [hshift, Real.cos_add_int_mul_two_pi]

theorem torusFlat0_cos_periodic {p q : ℕ} (hp : p ≠ 0) (n : ℤ) :
    Real.cos (((n + (2 * p : ℕ) : ℤ) : ℝ) * Real.pi * q / p) =
      Real.cos ((n : ℝ) * Real.pi * q / p) := by
  simpa using torusFlat0_cos_add_mul (p := p) (q := q) hp n 1

/-- Strict spectral gap below `1` for axis cosines when `2p ∤ n` (odd `q`). -/
theorem exists_torusFlat0_cos_gap {p q : ℕ} (hpq : p.Coprime q) (hp : p ≠ 0)
    (hq_odd : Odd q) :
    ∃ c : ℝ, c < 1 ∧ ∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
      Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c := by
  let N : ℤ := 2 * (p : ℤ)
  have hNpos : (0 : ℤ) < N := by
    have : (0 : ℤ) < 2 * p :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
    simpa [N] using this
  let f : ℤ → ℝ := fun n => Real.cos ((n : ℝ) * Real.pi * q / p)
  let S : Finset ℤ := Finset.Ico (0 : ℤ) N
  let S' := S.filter fun n => ¬N ∣ n
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have h1mem : (1 : ℤ) ∈ S' := by
    have h1S : (1 : ℤ) ∈ S := by
      refine Finset.mem_Ico.mpr ⟨by norm_num, ?_⟩
      have : (1 : ℤ) < 2 * p := by linarith [hp1]
      simpa [N] using this
    refine Finset.mem_filter.mpr ⟨h1S, ?_⟩
    intro hdiv
    have : N ≤ 1 := Int.le_of_dvd (by norm_num) hdiv
    have : (2 : ℤ) * p ≤ 1 := by simpa [N] using this
    linarith [hp1]
  have hS' : S'.Nonempty := ⟨1, h1mem⟩
  obtain ⟨n0, hn0, hmax⟩ := S'.exists_max_image f hS'
  refine ⟨f n0, ?_, ?_⟩
  · by_contra hge
    have heq : f n0 = 1 := le_antisymm (Real.cos_le_one _) (not_lt.mp hge)
    have hdiv := torusFlat0_cos_eq_one_odd hpq hp hq_odd heq
    have : ¬N ∣ n0 := (Finset.mem_filter.mp hn0).2
    exact this (by simpa [N] using hdiv)
  · intro n hn
    let r : ℤ := n % N
    have hr0 : 0 ≤ r := Int.emod_nonneg n hNpos.ne'
    have hr1 : r < N := Int.emod_lt_of_pos n hNpos
    have hdecomp : n = r + (n / N) * N := by
      linarith [Int.mul_ediv_add_emod n N]
    have hcos : f n = f r := by
      simp only [f]
      have hN : N = 2 * (p : ℤ) := rfl
      rw [hdecomp, hN, torusFlat0_cos_add_mul hp r (n / N)]
    have hrS' : r ∈ S' := by
      have hrS : r ∈ S := Finset.mem_Ico.mpr ⟨hr0, hr1⟩
      refine Finset.mem_filter.mpr ⟨hrS, ?_⟩
      intro hdiv
      have : N ∣ n := by
        rw [← Int.mul_ediv_add_emod n N]
        exact dvd_add (dvd_mul_right _ _) hdiv
      exact hn (by simpa [N] using this)
    have := hmax r hrS'
    simpa [f, ← hcos] using this

/-- If `2p ∣ n` then the sampled axis cosine is exactly `1`. -/
theorem torusFlat0_cos_of_two_p_dvd {p q : ℕ} {n : ℤ} (hp : p ≠ 0)
    (hdiv : (2 * (p : ℤ)) ∣ n) :
    Real.cos ((n : ℝ) * Real.pi * q / p) = 1 := by
  obtain ⟨k, hk⟩ := hdiv
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmul :
      ((n : ℝ) * Real.pi * q / p) = ((k * (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hk]
    push_cast
    field_simp [hp0]
  rw [hmul, Real.cos_int_mul_two_pi]

/-- Separation of the planar (`μ = 0`) centerline from a tilted meridian disk.
Requires odd `q` (spectral gap) and `ε < R0 b (1-c)` for a cosine ceiling `c < 1`. -/
theorem torusFlat0_ne_tilt {p q : ℕ} {R0 b ε ℓ c : ℝ}
    (_hpq : p.Coprime q) (hp : p ≠ 0) (_hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (_hc : c < 1)
    (hgap : ∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
      Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c)
    (hε2 : ε < R0 * b * (1 - c))
    (hpR : 0 < (p : ℝ)) (hqR : 0 < (q : ℝ))
    (hr : (q * b) ^ 2 < 3 * (p * (1 + b)) ^ 2)
    (hℓ : -1 < ℓ) (τ σ : ℝ) :
    torusFlatCurve (p : ℝ) q R0 b 0 τ ≠
      merid3 (R0 * (1 + b)) ε
        ((1 - ℓ) * torusMeridianDirY (p : ℝ) q b)
        ((1 - ℓ) * torusMeridianDirZ (p : ℝ) q b - ℓ) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [torusFlatCurve, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    zero_mul] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hvz := tilt_torus_vz_neg hpR hqR hb0 hr hℓ
  have hsin : Real.sin φ = 0 := by
    have : ε * ((1 - ℓ) * torusMeridianDirZ (p : ℝ) q b - ℓ) * Real.sin φ = 0 := hz.symm
    rcases mul_eq_zero.mp this with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h | h
      · exact hε.ne' h
      · exact hvz.ne h
    · exact h
  have hcosφ : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hrad : 0 < 1 + b * Real.cos ((q : ℝ) * τ) := by
    nlinarith [Real.neg_one_le_cos ((q : ℝ) * τ), hb0, hb1]
  have hy0 : Real.sin ((p : ℝ) * τ) = 0 := by
    have hyz : torusFlatY (p : ℝ) q R0 b τ = 0 := by rw [hy, hsin, mul_zero]
    have : R0 * ((1 + b * Real.cos ((q : ℝ) * τ)) * Real.sin ((p : ℝ) * τ)) = 0 := by
      simpa [torusFlatY] using hyz
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hR0.ne'
    · exact (mul_eq_zero.mp h).resolve_left hrad.ne'
  have hxa := torusFlat0_axis_x (p := (p : ℝ)) (q := (q : ℝ)) (R0 := R0) (b := b) hy0
  have hxb : torusFlatX (p : ℝ) q R0 b τ = R0 * (1 + b) + ε * Real.cos φ := hx
  obtain ⟨n, hn⟩ := torusFlat0_sin_eq_zero_params (p := p) hp hy0
  have hqτ : (q : ℝ) * τ = (n : ℝ) * Real.pi * q / p := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    calc (q : ℝ) * τ = (q : ℝ) * τ * p / p := by field_simp [hp0]
      _ = (q : ℝ) * ((p : ℝ) * τ) / p := by ring
      _ = (q : ℝ) * ((n : ℝ) * Real.pi) / p := by rw [hn]
      _ = (n : ℝ) * Real.pi * q / p := by ring
  have hcosn : Real.cos ((q : ℝ) * τ) = Real.cos ((n : ℝ) * Real.pi * q / p) := by
    rw [hqτ]
  have hc_lo : (-1 : ℝ) ≤ c := by
    have h1ndiv : ¬(2 * (p : ℤ)) ∣ (1 : ℤ) := by
      intro hdiv
      have : (2 * (p : ℤ)) ≤ 1 := Int.le_of_dvd (by norm_num) hdiv
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
      linarith
    have := hgap 1 h1ndiv
    exact le_trans (Real.neg_one_le_cos _) this
  have hε_lt_R : ε < R0 * (1 + b) := by
    have h2b : (2 : ℝ) * b < 1 + b := by linarith [hb1]
    have hbc : b * (1 - c) ≤ (2 : ℝ) * b := by
      have : 1 - c ≤ (2 : ℝ) := by linarith [hc_lo]
      calc b * (1 - c) ≤ b * 2 := mul_le_mul_of_nonneg_left this hb0.le
        _ = 2 * b := by ring
    have hceil : R0 * b * (1 - c) < R0 * (1 + b) := by
      calc R0 * b * (1 - c) = R0 * (b * (1 - c)) := by ring
        _ ≤ R0 * ((2 : ℝ) * b) := mul_le_mul_of_nonneg_left hbc hR0.le
        _ = R0 * (2 * b) := by ring
        _ < R0 * (1 + b) := mul_lt_mul_of_pos_left h2b hR0
    exact hε2.trans hceil
  -- Negative-axis branch: flatX < 0 < meridian x.
  have hneg_sep (hxflat : torusFlatX (p : ℝ) q R0 b τ =
      -(R0 * (1 + b * Real.cos ((q : ℝ) * τ)))) :
      False := by
    have hflat_neg : torusFlatX (p : ℝ) q R0 b τ < 0 := by
      rw [hxflat]
      exact neg_neg_of_pos (mul_pos hR0 hrad)
    have hmer_pos : 0 < R0 * (1 + b) + ε * Real.cos φ := by
      rcases hcosφ with h1 | h1
      · rw [h1]; linarith [hR0, hb0, hε]
      · rw [h1]; linarith [hε_lt_R]
    have : torusFlatX (p : ℝ) q R0 b τ > 0 := by
      rw [hxb]; exact hmer_pos
    exact lt_irrefl _ (hflat_neg.trans this)
  -- Positive-axis branch against meridian x = R0(1+b) ± ε.
  have hpos_sep (hxflat : torusFlatX (p : ℝ) q R0 b τ =
      R0 * (1 + b * Real.cos ((q : ℝ) * τ))) :
      False := by
    rw [hxflat, hcosn] at hxb
    by_cases hdiv : (2 * (p : ℤ)) ∣ n
    · have hcos1 := torusFlat0_cos_of_two_p_dvd (q := q) hp hdiv
      rw [hcos1] at hxb
      rcases hcosφ with h1 | h1
      · rw [h1] at hxb; linarith [hε]
      · rw [h1] at hxb; linarith [hε]
    · have hcle := hgap n hdiv
      set θ : ℝ := Real.cos ((n : ℝ) * Real.pi * q / p)
      have hb_nonneg : 0 ≤ b := hb0.le
      have hθc : 1 + b * θ ≤ 1 + b * c := by
        have : b * θ ≤ b * c := mul_le_mul_of_nonneg_left hcle hb_nonneg
        linarith
      have hflat_le : R0 * (1 + b * θ) ≤ R0 * (1 + b * c) :=
        mul_le_mul_of_nonneg_left hθc hR0.le
      have hmer_ge : R0 * (1 + b) - ε ≤ R0 * (1 + b) + ε * Real.cos φ := by
        rcases hcosφ with h1 | h1 <;> rw [h1] <;> linarith [hε]
      have hstrict : R0 * (1 + b * c) < R0 * (1 + b) - ε := by
        have hε' : ε < R0 * b - R0 * b * c := by
          convert hε2 using 1; ring
        linarith [hε', hR0]
      have hlt : R0 * (1 + b * θ) < R0 * (1 + b) + ε * Real.cos φ :=
        lt_of_le_of_lt hflat_le (lt_of_lt_of_le hstrict hmer_ge)
      exact (ne_of_lt hlt) hxb
  rcases hxa with ha | ha
  · exact hpos_sep ha
  · exact hneg_sep ha

/-- M2: tilt the planar meridian from the native binormal toward `-e_z` (odd `q`). -/
theorem torusTilt_linking_eq {p q : ℕ} {R0 b ε : ℝ}
    (hpq : p.Coprime q) (hp : p ≠ 0) (hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε)
    (hr : ((q : ℝ) * b) ^ 2 < 3 * ((p : ℝ) * (1 + b)) ^ 2)
    (hε_gap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      ε < R0 * b * (1 - c)) :
    gaussLinking (torusFlatCore p q R0 b 0)
        (meridCore (R0 * (1 + b)) ε 0 (-1)) =
      gaussLinking (torusFlatCore p q R0 b 0) (torusMeridianCore p q R0 b ε) := by
  obtain ⟨c, hc, hgap, hε2⟩ := hε_gap
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Odd.pos hq_odd)
  have h := gaussLinking_eq_of_family
    (Φ := fun _ => torusFlatCurve p q R0 b 0)
    (Φ' := fun _ => torusFlatVel p q R0 b 0)
    (Ψ := fun ℓ => merid3 (R0 * (1 + b)) ε
      ((1 - ℓ) * torusMeridianDirY p q b)
      ((1 - ℓ) * torusMeridianDirZ p q b - ℓ))
    (Ψ' := fun ℓ => meridVel3 ε
      ((1 - ℓ) * torusMeridianDirY p q b)
      ((1 - ℓ) * torusMeridianDirZ p q b - ℓ))
    (hd := fun _ t => hasDerivAt_torusFlatCurve p q R0 b 0 t)
    (hc := fun _ => continuous_torusFlatVel p q R0 b 0)
    (he := fun ℓ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun ℓ => continuous_meridVel3 ε _ _)
    (hcl := fun _ => torusFlatCurve_closed p q R0 b 0)
    (hcl' := fun ℓ => merid3_closed _ ε _ _)
    ((contDiff_torusFlatCurve p q R0 b).comp (contDiff_const.prodMk contDiff_snd))
    (by
      unfold merid3
      exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (times := Ioi (-1 : ℝ)) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun ℓ hℓ _ _ _ _ =>
      torusFlat0_ne_tilt hpq hp hq_odd hR0 hb0 hb1 hε hc hgap hε2 hpR hqR hr hℓ _ _)
    (μ₀ := 0) (μ₁ := 1) (by simp) (by simp)
  calc gaussLinking (torusFlatCore p q R0 b 0) (meridCore (R0 * (1 + b)) ε 0 (-1))
      = gaussLinking (torusFlatCore p q R0 b 0)
          (meridCore (R0 * (1 + b)) ε ((1 - (1 : ℝ)) * torusMeridianDirY p q b)
            ((1 - (1 : ℝ)) * torusMeridianDirZ p q b - 1)) := by
        rw [meridCore_congr (px := R0 * (1 + b)) (ε := ε) (vy := 0) (vz := -1)
          (vy' := (1 - (1 : ℝ)) * torusMeridianDirY p q b)
          (vz' := (1 - (1 : ℝ)) * torusMeridianDirZ p q b - 1)
          (by simp) (by simp)]
    _ = gaussLinking (torusFlatCore p q R0 b 0)
          (meridCore (R0 * (1 + b)) ε ((1 - (0 : ℝ)) * torusMeridianDirY p q b)
            ((1 - (0 : ℝ)) * torusMeridianDirZ p q b - 0)) := h
    _ = gaussLinking (torusFlatCore p q R0 b 0) (torusMeridianCore p q R0 b ε) := by
        rw [torusMeridianCore,
          meridCore_congr (px := R0 * (1 + b)) (ε := ε)
            (vy := (1 - (0 : ℝ)) * torusMeridianDirY p q b)
            (vz := (1 - (0 : ℝ)) * torusMeridianDirZ p q b - 0)
            (vy' := torusMeridianDirY p q b)
            (vz' := torusMeridianDirZ p q b)
            (by simp) (by simp)]

/-! ### Planar Hopf scaffolding (M4–M5): outer loop → circle

Generalizes Ruban's outer loop on `[-π/2, π/2]` with angle speed `2`.
For windings `p`, the outer petal is `t ∈ [-π/p, π/p]` with circle angle speed `p`.
The first odd-axis sample `t = π/p` gives the second circle endpoint
`-R0 (1 + b cos(π q / p))`; for `(2,3)` this is `-R0`.
-/

/-- Cosine at the first odd-axis hit `t = π/p`. -/
noncomputable def torusInnerAxisCos (p q : ℕ) : ℝ :=
  Real.cos ((Real.pi * (q : ℝ)) / p)

/-- Horizontal centre of the outer circle through `R0(1+b)` and `-R0(1+b·torusInnerAxisCos)`. -/
noncomputable def torusOuterC (p q : ℕ) (R0 b : ℝ) : ℝ :=
  (R0 / 2) * (b * (1 - torusInnerAxisCos p q))

/-- Radius of that outer circle. -/
noncomputable def torusOuterR (p q : ℕ) (R0 b : ℝ) : ℝ :=
  (R0 / 2) * (2 + b * (1 + torusInnerAxisCos p q))

theorem torusOuterC_add_outerR (p q : ℕ) (R0 b : ℝ) :
    torusOuterC p q R0 b + torusOuterR p q R0 b = R0 * (1 + b) := by
  unfold torusOuterC torusOuterR; ring

theorem torusOuterC_sub_outerR (p q : ℕ) (R0 b : ℝ) :
    torusOuterC p q R0 b - torusOuterR p q R0 b =
      -(R0 * (1 + b * torusInnerAxisCos p q)) := by
  unfold torusOuterC torusOuterR; ring

theorem torusOuterR_pos {p q : ℕ} {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) : 0 < torusOuterR p q R0 b := by
  unfold torusOuterR
  have hcos : -1 ≤ torusInnerAxisCos p q := Real.neg_one_le_cos _
  have : 0 < 2 + b * (1 + torusInnerAxisCos p q) := by nlinarith [hb0, hb1]
  positivity

theorem torusInnerAxisCos_two_three : torusInnerAxisCos 2 3 = 0 := by
  simp only [torusInnerAxisCos, Nat.cast_ofNat]
  have : Real.pi * 3 / 2 = Real.pi + Real.pi / 2 := by ring
  rw [this, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem torusOuter_two_three (R0 b : ℝ) :
    torusOuterC 2 3 R0 b = outerC R0 b ∧ torusOuterR 2 3 R0 b = outerR R0 b := by
  constructor
  · unfold torusOuterC outerC; rw [torusInnerAxisCos_two_three]; ring
  · unfold torusOuterR outerR; rw [torusInnerAxisCos_two_three]; ring

/-- Once-around circle with angle speed `p` on the outer-petal window. -/
def torusCirc (p : ℕ) (c r t : ℝ) : Space :=
  vec3 (c + r * Real.cos ((p : ℝ) * t)) (r * Real.sin ((p : ℝ) * t)) 0

def torusCircVel (p : ℕ) (_c r t : ℝ) : Space :=
  vec3 (r * (-Real.sin ((p : ℝ) * t) * p)) (r * (Real.cos ((p : ℝ) * t) * p)) 0

theorem hasDerivAt_torusCirc (p : ℕ) (c r t : ℝ) :
    HasDerivAt (torusCirc p c r) (torusCircVel p c r t) t := by
  refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const t 0)
  · exact ((hasDerivAt_cos_mul (p : ℝ) t).const_mul r).const_add c
  · exact (hasDerivAt_sin_mul (p : ℝ) t).const_mul r

theorem continuous_torusCircVel (p : ℕ) (c r : ℝ) : Continuous (torusCircVel p c r) := by
  unfold torusCircVel
  exact continuous_vec3 (by fun_prop) (by fun_prop) continuous_const

private theorem cos_p_mul_pi_div_p {p : ℕ} (hp : p ≠ 0) :
    Real.cos ((p : ℝ) * (Real.pi / p)) = -1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  field_simp [hp0]; exact Real.cos_pi

private theorem sin_p_mul_pi_div_p {p : ℕ} (hp : p ≠ 0) :
    Real.sin ((p : ℝ) * (Real.pi / p)) = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  field_simp [hp0]; exact Real.sin_pi

theorem torusCirc_closed {p : ℕ} (hp : p ≠ 0) (c r : ℝ) :
    torusCirc p c r (-(Real.pi / p)) = torusCirc p c r (Real.pi / p) := by
  have hc := cos_p_mul_pi_div_p hp
  have hs := sin_p_mul_pi_div_p hp
  have hc' : Real.cos ((p : ℝ) * (-(Real.pi / p))) = -1 := by
    rw [mul_neg, Real.cos_neg, hc]
  have hs' : Real.sin ((p : ℝ) * (-(Real.pi / p))) = 0 := by
    rw [mul_neg, Real.sin_neg, hs, neg_zero]
  refine space_ext_coords ?_ ?_ ?_
  · simp only [torusCirc, vec3_apply_zero, hc, hc']
  · simp only [torusCirc, vec3_apply_one, hs, hs']
  · simp only [torusCirc, vec3_apply_two]

/-- Outer circle core on the petal window `[-π/p, π/p]`. -/
noncomputable def torusCircCore (p : ℕ) (c r : ℝ) (hp : p ≠ 0) : Core :=
  mkCore (torusCirc p c r) (torusCircVel p c r) (hasDerivAt_torusCirc p c r)
    (continuous_torusCircVel p c r) (-(Real.pi / p)) (Real.pi / p) (torusCirc_closed hp c r)

theorem torusCirc_two_three (c r t : ℝ) :
    torusCirc 2 c r t = circ c r t := by
  simp [torusCirc, circ]

theorem torusFlatX_at_pi_div_p {p q : ℕ} {R0 b : ℝ} (hp : p ≠ 0) :
    torusFlatX (p : ℝ) q R0 b (Real.pi / p) =
      -(R0 * (1 + b * torusInnerAxisCos p q)) := by
  unfold torusFlatX torusInnerAxisCos
  rw [cos_p_mul_pi_div_p hp]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hq : Real.cos ((q : ℝ) * (Real.pi / p)) = Real.cos (Real.pi * q / p) := by
    field_simp [hp0]
  rw [hq]; ring

theorem torusFlatX_at_neg_pi_div_p {p q : ℕ} {R0 b : ℝ} (hp : p ≠ 0) :
    torusFlatX (p : ℝ) q R0 b (-(Real.pi / p)) =
      -(R0 * (1 + b * torusInnerAxisCos p q)) := by
  unfold torusFlatX torusInnerAxisCos
  have hc : Real.cos ((p : ℝ) * (-(Real.pi / p))) = -1 := by
    rw [mul_neg, Real.cos_neg, cos_p_mul_pi_div_p hp]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hq : Real.cos ((q : ℝ) * (-(Real.pi / p))) = Real.cos (Real.pi * q / p) := by
    rw [mul_neg, Real.cos_neg]; field_simp [hp0]
  rw [hc, hq]; ring

theorem torusFlatY_at_pm_pi_div_p {p q : ℕ} {R0 b : ℝ} (hp : p ≠ 0) :
    torusFlatY (p : ℝ) q R0 b (Real.pi / p) = 0 ∧
      torusFlatY (p : ℝ) q R0 b (-(Real.pi / p)) = 0 := by
  constructor
  · unfold torusFlatY; rw [sin_p_mul_pi_div_p hp]; ring
  · unfold torusFlatY
    have hs : Real.sin ((p : ℝ) * (-(Real.pi / p))) = 0 := by
      rw [mul_neg, Real.sin_neg, sin_p_mul_pi_div_p hp, neg_zero]
    rw [hs]; ring

/-- Flat outer petal as a core. -/
noncomputable def torusFlatLoopOuter (p q : ℕ) (R0 b : ℝ) (hp : p ≠ 0) : Core :=
  mkCore (torusFlatCurve p q R0 b 0) (torusFlatVel p q R0 b 0)
    (hasDerivAt_torusFlatCurve p q R0 b 0) (continuous_torusFlatVel p q R0 b 0)
    (-(Real.pi / p)) (Real.pi / p)
    (by
      have hx1 := torusFlatX_at_neg_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
      have hx2 := torusFlatX_at_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
      obtain ⟨hy2, hy1⟩ := torusFlatY_at_pm_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
      refine space_ext_coords ?_ ?_ ?_
      · simp only [torusFlatCurve, vec3_apply_zero, hx1, hx2]
      · simp only [torusFlatCurve, vec3_apply_one, hy1, hy2]
      · simp only [torusFlatCurve, vec3_apply_two, zero_mul])

/-- Straight-line homotopy from the outer petal to `torusCirc`. -/
def torusHomOuter (p q : ℕ) (R0 b μ t : ℝ) : Space :=
  vec3 ((1 - μ) * torusFlatX p q R0 b t +
      μ * (torusOuterC p q R0 b + torusOuterR p q R0 b * Real.cos ((p : ℝ) * t)))
    ((1 - μ) * torusFlatY p q R0 b t +
      μ * (torusOuterR p q R0 b * Real.sin ((p : ℝ) * t))) 0

def torusHomOuterVel (p q : ℕ) (R0 b μ t : ℝ) : Space :=
  vec3 ((1 - μ) * torusFlatDX p q R0 b t +
      μ * (torusOuterR p q R0 b * (-Real.sin ((p : ℝ) * t) * p)))
    ((1 - μ) * torusFlatDY p q R0 b t +
      μ * (torusOuterR p q R0 b * (Real.cos ((p : ℝ) * t) * p))) 0

theorem hasDerivAt_torusHomOuter (p q : ℕ) (R0 b μ t : ℝ) :
    HasDerivAt (torusHomOuter p q R0 b μ) (torusHomOuterVel p q R0 b μ t) t := by
  refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const t 0)
  · exact ((hasDerivAt_torusFlatX p q R0 b t).const_mul (1 - μ)).add
      ((((hasDerivAt_cos_mul (p : ℝ) t).const_mul (torusOuterR p q R0 b)).const_add
          (torusOuterC p q R0 b)).const_mul μ)
  · exact ((hasDerivAt_torusFlatY p q R0 b t).const_mul (1 - μ)).add
      (((hasDerivAt_sin_mul (p : ℝ) t).const_mul (torusOuterR p q R0 b)).const_mul μ)

theorem continuous_torusHomOuterVel (p q : ℕ) (R0 b μ : ℝ) :
    Continuous (torusHomOuterVel p q R0 b μ) := by
  unfold torusHomOuterVel torusFlatDX torusFlatDY
  exact continuous_vec3 (by fun_prop) (by fun_prop) continuous_const

theorem contDiff_torusHomOuter (p q : ℕ) (R0 b : ℝ) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => torusHomOuter p q R0 b z.1 z.2) := by
  unfold torusHomOuter torusFlatX torusFlatY torusOuterC torusOuterR torusInnerAxisCos
  exact contDiff_vec3 (by fun_prop) (by fun_prop) contDiff_const

theorem torusHomOuter_zero (p q : ℕ) (R0 b t : ℝ) :
    torusHomOuter p q R0 b 0 t = torusFlatCurve p q R0 b 0 t := by
  refine space_ext_coords ?_ ?_ ?_ <;> simp [torusHomOuter, torusFlatCurve]

theorem torusHomOuterVel_zero (p q : ℕ) (R0 b t : ℝ) :
    torusHomOuterVel p q R0 b 0 t = torusFlatVel p q R0 b 0 t := by
  refine space_ext_coords ?_ ?_ ?_ <;> simp [torusHomOuterVel, torusFlatVel]

theorem torusHomOuter_one (p q : ℕ) (R0 b t : ℝ) :
    torusHomOuter p q R0 b 1 t =
      torusCirc p (torusOuterC p q R0 b) (torusOuterR p q R0 b) t := by
  refine space_ext_coords ?_ ?_ ?_ <;> simp [torusHomOuter, torusCirc]

theorem torusHomOuterVel_one (p q : ℕ) (R0 b t : ℝ) :
    torusHomOuterVel p q R0 b 1 t =
      torusCircVel p (torusOuterC p q R0 b) (torusOuterR p q R0 b) t := by
  refine space_ext_coords ?_ ?_ ?_ <;> simp [torusHomOuterVel, torusCircVel]

theorem torusHomOuter_closed {p q : ℕ} (hp : p ≠ 0) (R0 b μ : ℝ) :
    torusHomOuter p q R0 b μ (-(Real.pi / p)) =
      torusHomOuter p q R0 b μ (Real.pi / p) := by
  have hx1 := torusFlatX_at_neg_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hx2 := torusFlatX_at_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  obtain ⟨hy2, hy1⟩ := torusFlatY_at_pm_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hc := cos_p_mul_pi_div_p hp
  have hs := sin_p_mul_pi_div_p hp
  have hc' : Real.cos ((p : ℝ) * (-(Real.pi / p))) = -1 := by
    rw [mul_neg, Real.cos_neg, hc]
  have hs' : Real.sin ((p : ℝ) * (-(Real.pi / p))) = 0 := by
    rw [mul_neg, Real.sin_neg, hs, neg_zero]
  have hsub := torusOuterC_sub_outerR p q R0 b
  refine space_ext_coords ?_ ?_ ?_
  · -- Both endpoints evaluate to `(1-μ)*(-(R0(1+b cos))) + μ*(c-r)` and `c-r` matches.
    simp only [torusHomOuter, vec3_apply_zero, hx1, hx2, hc, hc',
      show torusOuterC p q R0 b + torusOuterR p q R0 b * (-1) =
        torusOuterC p q R0 b - torusOuterR p q R0 b by ring, hsub]
  · simp only [torusHomOuter, vec3_apply_one, hy1, hy2, hs, hs']
  · simp only [torusHomOuter, vec3_apply_two]

/-- μ-window half-width (Ruban used `(1-b)/2`; general `β = torusOuterR/R0 ∈ [1,1+b]` needs a tighter room). -/
def torusHomOuterKappa (b : ℝ) : ℝ := (1 - b) / (2 * (2 + b))

theorem torusHomOuterKappa_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < torusHomOuterKappa b := by
  unfold torusHomOuterKappa; positivity

theorem torusOuterR_div_R0_bounds {p q : ℕ} {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (_hb1 : b < 1) :
    1 ≤ torusOuterR p q R0 b / R0 ∧ torusOuterR p q R0 b / R0 ≤ 1 + b := by
  have hlo : -1 ≤ torusInnerAxisCos p q := Real.neg_one_le_cos _
  have hhi : torusInnerAxisCos p q ≤ 1 := Real.cos_le_one _
  constructor
  · unfold torusOuterR; field_simp [hR0.ne']; nlinarith
  · unfold torusOuterR; field_simp [hR0.ne']; nlinarith

/-- Radial factor positivity on an open μ-window containing `[0,1]`. -/
theorem torusHomOuter_rho_pos {p q : ℕ} {R0 b μ c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (hμ0 : -torusHomOuterKappa b < μ) (hμ1 : μ < 1 + torusHomOuterKappa b)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    0 < (1 - μ) * (1 + b * c) + μ * (torusOuterR p q R0 b / R0) := by
  set α := 1 + b * c
  set β := torusOuterR p q R0 b / R0
  obtain ⟨hβlo, hβhi⟩ := torusOuterR_div_R0_bounds (p := p) (q := q) hR0 hb0 hb1
  have hαlo : 1 - b ≤ α := by nlinarith
  have hαhi : α ≤ 1 + b := by nlinarith
  have hαpos : 0 < α := by nlinarith [hb0, hb1, hc1]
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβlo
  set κ := torusHomOuterKappa b
  have hκdef : κ = (1 - b) / (2 * (2 + b)) := rfl
  have hden : 0 < 2 * (2 + b) := by nlinarith [hb0]
  have hκb : 0 < 1 - κ * b := by
    rw [hκdef]
    have hnum : 0 < 2 * (2 + b) - (1 - b) * b := by nlinarith [hb0, hb1]
    have hform : 1 - ((1 - b) / (2 * (2 + b))) * b =
        (2 * (2 + b) - (1 - b) * b) / (2 * (2 + b)) := by
      field_simp [hden.ne']
    rw [hform]
    exact div_pos hnum hden
  rcases le_or_gt μ 0 with hμle | hμgt
  · -- μ ≤ 0: worst α = 1-b, β = 1+b
    have hge : (1 - μ) * (1 - b) + μ * (1 + b) ≤ (1 - μ) * α + μ * β := by
      nlinarith [hαlo, hβhi, hμle]
    have hpos : 0 < (1 - μ) * (1 - b) + μ * (1 + b) := by
      have hrewrite : (1 - μ) * (1 - b) + μ * (1 + b) = (1 - b) + μ * (2 * b) := by ring
      rw [hrewrite]
      have hμκ : 0 < μ + κ := by linarith [hμ0]
      have hexpand : (1 - b) + μ * (2 * b) =
          (1 - b) * (2 / (2 + b)) + (2 * b) * (μ + κ) := by
        rw [hκdef]
        field_simp [hden.ne']
        ring
      rw [hexpand]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (by linarith [hb1]) (div_pos two_pos (by linarith [hb0])))
        (mul_nonneg (by nlinarith [hb0]) hμκ.le)
    nlinarith
  · rcases le_or_gt μ 1 with hμ1le | hμ1gt
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hαpos.le) (mul_pos hμgt hβpos)
    · -- μ > 1: worst α = 1+b, β = 1
      have hge : (1 - μ) * (1 + b) + μ * 1 ≤ (1 - μ) * α + μ * β := by
        nlinarith [hαhi, hβlo, hμ1gt]
      have hpos : 0 < (1 - μ) * (1 + b) + μ := by
        have hrewrite : (1 - μ) * (1 + b) + μ = 1 + b - μ * b := by ring
        rw [hrewrite]
        have hμκ : 0 < 1 + κ - μ := by linarith [hμ1]
        have hexpand : 1 + b - μ * b = (1 - κ * b) + b * (1 + κ - μ) := by ring
        rw [hexpand]
        exact add_pos_of_pos_of_nonneg hκb (mul_nonneg hb0.le hμκ.le)
      nlinarith

theorem torusHomOuter_rho_pos_Icc {p q : ℕ} {R0 b μ c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (hμ : μ ∈ Icc (0 : ℝ) 1) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    0 < (1 - μ) * (1 + b * c) + μ * (torusOuterR p q R0 b / R0) := by
  have hκ := torusHomOuterKappa_pos hb0 hb1
  exact torusHomOuter_rho_pos hR0 hb0 hb1 (by linarith [hμ.1]) (by linarith [hμ.2]) hc1 hc2

/-- On the outer-petal window, `sin(p τ) = 0` forces an endpoint or the outer equator. -/
theorem sin_p_zero_outer_window {p : ℕ} {τ : ℝ} (hp : p ≠ 0)
    (h : Real.sin ((p : ℝ) * τ) = 0)
    (h1 : -(Real.pi / p) ≤ τ) (h2 : τ ≤ Real.pi / p) :
    τ = -(Real.pi / p) ∨ τ = 0 ∨ τ = Real.pi / p := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hπ := Real.pi_pos
  have hlo : (-1 : ℝ) ≤ n := by
    have hmul : (p : ℝ) * (-(Real.pi / p)) ≤ (p : ℝ) * τ :=
      mul_le_mul_of_nonneg_left h1 hppos.le
    have : -(Real.pi) ≤ (p : ℝ) * τ := by
      have heq : (p : ℝ) * (-(Real.pi / p)) = -(Real.pi) := by field_simp [hppos.ne']
      rwa [← heq]
    rw [← hn] at this
    nlinarith
  have hhi : (n : ℝ) ≤ 1 := by
    have hmul : (p : ℝ) * τ ≤ (p : ℝ) * (Real.pi / p) :=
      mul_le_mul_of_nonneg_left h2 hppos.le
    have : (p : ℝ) * τ ≤ Real.pi := by
      have heq : (p : ℝ) * (Real.pi / p) = Real.pi := by field_simp [hppos.ne']
      rwa [← heq]
    rw [← hn] at this
    nlinarith
  have hlo' : (-1 : ℤ) ≤ n := by exact_mod_cast hlo
  have hhi' : n ≤ 1 := by exact_mod_cast hhi
  interval_cases n
  · left
    have : (p : ℝ) * τ = -Real.pi := by
      have hn' : (-1 : ℝ) * Real.pi = (p : ℝ) * τ := by simpa using hn
      linarith
    have hp0 : (p : ℝ) ≠ 0 := hppos.ne'
    apply mul_left_cancel₀ hp0
    field_simp [hp0] at this ⊢
    linarith
  · right; left
    have : (p : ℝ) * τ = 0 := by
      have hn' : (0 : ℝ) * Real.pi = (p : ℝ) * τ := by simpa using hn
      linarith
    exact (mul_eq_zero.mp this).resolve_left hppos.ne'
  · right; right
    have : (p : ℝ) * τ = Real.pi := by
      have hn' : (1 : ℝ) * Real.pi = (p : ℝ) * τ := by simpa using hn
      linarith
    have hp0 : (p : ℝ) ≠ 0 := hppos.ne'
    apply mul_left_cancel₀ hp0
    field_simp [hp0] at this ⊢
    linarith

theorem torusHomOuter_zero_pt (p q : ℕ) (R0 b μ : ℝ) :
    torusHomOuter p q R0 b μ 0 = vec3 (R0 * (1 + b)) 0 0 := by
  have hx : torusFlatX p q R0 b 0 = R0 * (1 + b) := by simp [torusFlatX]
  have hy : torusFlatY p q R0 b 0 = 0 := by simp [torusFlatY]
  unfold torusHomOuter
  rw [hx, hy]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  have hadd := torusOuterC_add_outerR p q R0 b
  refine space_ext_coords ?_ ?_ ?_
  · simp only [vec3_apply_zero]
    linear_combination μ * hadd
  · simp only [vec3_apply_one]; ring
  · simp only [vec3_apply_two]

theorem torusHomOuter_odd_pt {p q : ℕ} (hp : p ≠ 0) (R0 b μ : ℝ) :
    torusHomOuter p q R0 b μ (Real.pi / p) =
      vec3 (-(R0 * (1 + b * torusInnerAxisCos p q))) 0 0 ∧
    torusHomOuter p q R0 b μ (-(Real.pi / p)) =
      vec3 (-(R0 * (1 + b * torusInnerAxisCos p q))) 0 0 := by
  have hx1 := torusFlatX_at_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hx2 := torusFlatX_at_neg_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  obtain ⟨hy1, hy2⟩ := torusFlatY_at_pm_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hc := cos_p_mul_pi_div_p hp
  have hs := sin_p_mul_pi_div_p hp
  have hc' : Real.cos ((p : ℝ) * (-(Real.pi / p))) = -1 := by
    rw [mul_neg, Real.cos_neg, hc]
  have hs' : Real.sin ((p : ℝ) * (-(Real.pi / p))) = 0 := by
    rw [mul_neg, Real.sin_neg, hs, neg_zero]
  have hsub := torusOuterC_sub_outerR p q R0 b
  constructor
  · refine space_ext_coords ?_ ?_ ?_
    · simp only [torusHomOuter, vec3_apply_zero, hx1, hc,
        show torusOuterC p q R0 b + torusOuterR p q R0 b * (-1) =
          torusOuterC p q R0 b - torusOuterR p q R0 b by ring, hsub]
      ring
    · simp only [torusHomOuter, vec3_apply_one, hy1, hs]; ring
    · simp only [torusHomOuter, vec3_apply_two]
  · refine space_ext_coords ?_ ?_ ?_
    · simp only [torusHomOuter, vec3_apply_zero, hx2, hc',
        show torusOuterC p q R0 b + torusOuterR p q R0 b * (-1) =
          torusOuterC p q R0 b - torusOuterR p q R0 b by ring, hsub]
      ring
    · simp only [torusHomOuter, vec3_apply_one, hy2, hs']; ring
    · simp only [torusHomOuter, vec3_apply_two]

theorem torusCirc_eq_circ_reparam (p : ℕ) (c r t : ℝ) :
    torusCirc p c r t = circ c r (((p : ℝ) / 2) * t) := by
  have h : (p : ℝ) * t = 2 * (((p : ℝ) / 2) * t) := by ring
  simp only [torusCirc, circ, h]

theorem torusCircVel_eq_circVel_reparam (p : ℕ) (c r t : ℝ) :
    torusCircVel p c r t = ((p : ℝ) / 2) • circVel c r (((p : ℝ) / 2) * t) := by
  have h : (p : ℝ) * t = 2 * (((p : ℝ) / 2) * t) := by ring
  apply space_ext_coords <;>
    simp only [torusCircVel, circVel, PiLp.smul_apply, smul_eq_mul, h, vec3_apply_zero,
      vec3_apply_one, vec3_apply_two] <;> ring

private theorem torusCirc_param_map {p : ℕ} (hp : p ≠ 0) (s : ℝ) :
    ((p : ℝ) / 2) * (-(Real.pi / p) + (Real.pi / p - -(Real.pi / p)) * s) =
      -(Real.pi / 2) + (Real.pi / 2 - -(Real.pi / 2)) * s := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  field_simp [hp0]

private theorem torusCirc_scale_map {p : ℕ} (hp : p ≠ 0) :
    (Real.pi / p - -(Real.pi / p)) * ((p : ℝ) / 2) =
      Real.pi / 2 - -(Real.pi / 2) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  field_simp [hp0]

theorem torusCircCore_eq_circCore {p : ℕ} {c r : ℝ} (hp : p ≠ 0) :
    (torusCircCore p c r hp).position = (circCore c r).position ∧
      (torusCircCore p c r hp).tangent = (circCore c r).tangent := by
  constructor
  · funext s
    simp only [torusCircCore, circCore, mkCore_position, torusCirc_eq_circ_reparam,
      torusCirc_param_map hp]
  · funext s
    simp only [torusCircCore, circCore, mkCore_tangent, torusCircVel_eq_circVel_reparam]
    rw [smul_smul, torusCirc_param_map hp, torusCirc_scale_map hp]

/-- The general-speed outer circle is the Ruban circle under the linear reparam `φ = (p/2) t`,
so its Gauss linking with the matching meridian is `+1`. -/
theorem torusCircCore_meridian_linking_eq_one {p : ℕ} {c r : ℝ} (hp : p ≠ 0) (hr : 0 < r) :
    gaussLinking (torusCircCore p c r hp) (meridCore (c + r) r 0 (-1)) = 1 := by
  obtain ⟨hpos, htan⟩ := torusCircCore_eq_circCore (p := p) (c := c) (r := r) hp
  rw [gaussLinking_congr hpos htan rfl rfl]
  exact circCore_meridian_linking_eq_one hr

theorem torusCircCore_meridian_linking_width {p : ℕ} {c r ε : ℝ} (hp : p ≠ 0) (hr : 0 < r)
    (hε : ε ∈ Ioo 0 (2 * r)) :
    gaussLinking (torusCircCore p c r hp) (meridCore (c + r) ε 0 (-1)) = 1 := by
  obtain ⟨hpos, htan⟩ := torusCircCore_eq_circCore (p := p) (c := c) (r := r) hp
  rw [gaussLinking_congr hpos htan rfl rfl]
  exact circCore_meridian_linking_width hr hε

/-- Outer-petal homotopy misses the planar `-e_z` meridian. -/
theorem torusHomOuter_ne_meridEz {p q : ℕ} {R0 b ε μ τ σ : ℝ} (hp : p ≠ 0)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε)
    (hε2 : ε < 2 * torusOuterR p q R0 b)
    (hμ0 : -torusHomOuterKappa b < μ) (hμ1 : μ < 1 + torusHomOuterKappa b)
    (hτ : τ ∈ Icc (-(Real.pi / p)) (Real.pi / p)) :
    torusHomOuter p q R0 b μ τ ≠ merid3 (R0 * (1 + b)) ε 0 (-1) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [torusHomOuter, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hsin : Real.sin φ = 0 := by
    have : ε * (-1) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exfalso; nlinarith
    · exact h'
  have hcos : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  have hρ := torusHomOuter_rho_pos (p := p) (q := q) hR0 hb0 hb1 hμ0 hμ1
    (Real.neg_one_le_cos ((q : ℝ) * τ)) (Real.cos_le_one _)
  have hyz : R0 * (((1 - μ) * (1 + b * Real.cos ((q : ℝ) * τ)) +
      μ * (torusOuterR p q R0 b / R0)) * Real.sin ((p : ℝ) * τ)) = 0 := by
    have : (1 - μ) * torusFlatY p q R0 b τ +
        μ * (torusOuterR p q R0 b * Real.sin ((p : ℝ) * τ)) = 0 := by
      rw [hy]; ring
    unfold torusFlatY at this
    have hRne : (R0 : ℝ) ≠ 0 := hR0.ne'
    calc R0 * (((1 - μ) * (1 + b * Real.cos ((q : ℝ) * τ)) +
            μ * (torusOuterR p q R0 b / R0)) * Real.sin ((p : ℝ) * τ))
        = (1 - μ) * (R0 * ((1 + b * Real.cos ((q : ℝ) * τ)) * Real.sin ((p : ℝ) * τ))) +
            μ * (torusOuterR p q R0 b * Real.sin ((p : ℝ) * τ)) := by
          field_simp [hRne]
      _ = 0 := this
  have hs : Real.sin ((p : ℝ) * τ) = 0 := by
    rcases mul_eq_zero.mp hyz with h' | h'
    · exact absurd h' hR0.ne'
    · exact (mul_eq_zero.mp h').resolve_left hρ.ne'
  have hQ : -(R0 * (1 + b * torusInnerAxisCos p q)) ≠
      R0 * (1 + b) + ε * Real.cos φ := by
    have hdist : 2 * torusOuterR p q R0 b =
        R0 * (1 + b) + R0 * (1 + b * torusInnerAxisCos p q) := by
      linarith [torusOuterC_add_outerR p q R0 b, torusOuterC_sub_outerR p q R0 b]
    rcases hcos with hc | hc <;> rw [hc] <;> intro hne <;>
      nlinarith [torusOuterR_pos (p := p) (q := q) hR0 hb0 hb1, hdist]
  have hP : R0 * (1 + b) ≠ R0 * (1 + b) + ε * Real.cos φ := by
    rcases hcos with hc | hc <;> rw [hc] <;> intro hne <;> nlinarith
  rcases sin_p_zero_outer_window hp hs hτ.1 hτ.2 with hτ' | hτ' | hτ'
  · apply hQ
    rw [hτ', (torusHomOuter_odd_pt hp R0 b μ).2] at h
    have hh := congrArg (fun v : Space => v 0) h
    simpa [merid3] using hh
  · apply hP
    rw [hτ', torusHomOuter_zero_pt] at h
    have hh := congrArg (fun v : Space => v 0) h
    simpa [merid3] using hh
  · apply hQ
    rw [hτ', (torusHomOuter_odd_pt hp R0 b μ).1] at h
    have hh := congrArg (fun v : Space => v 0) h
    simpa [merid3] using hh

/-- T013: outer petal and outer circle have the same meridian linking. -/
theorem torusHomOuter_family_linking {p q : ℕ} {R0 b ε : ℝ} (hp : p ≠ 0)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε)
    (hε2 : ε < 2 * torusOuterR p q R0 b) :
    gaussLinking (torusFlatLoopOuter p q R0 b hp) (meridCore (R0 * (1 + b)) ε 0 (-1)) =
      gaussLinking (torusCircCore p (torusOuterC p q R0 b) (torusOuterR p q R0 b) hp)
        (meridCore (R0 * (1 + b)) ε 0 (-1)) := by
  have hκ := torusHomOuterKappa_pos hb0 hb1
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have h := gaussLinking_eq_of_family
    (a := -(Real.pi / p)) (b := Real.pi / p) (c := 0) (d := 1)
    (Φ := fun μ => torusHomOuter p q R0 b μ)
    (Φ' := fun μ => torusHomOuterVel p q R0 b μ)
    (Ψ := fun _ => merid3 (R0 * (1 + b)) ε 0 (-1))
    (Ψ' := fun _ => meridVel3 ε 0 (-1))
    (hd := fun μ t => hasDerivAt_torusHomOuter p q R0 b μ t)
    (hc := fun μ => continuous_torusHomOuterVel p q R0 b μ)
    (he := fun _ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun _ => continuous_meridVel3 ε _ _)
    (hcl := fun μ => torusHomOuter_closed hp R0 b μ)
    (hcl' := fun _ => merid3_closed _ ε _ _)
    (contDiff_torusHomOuter p q R0 b)
    (contDiff_merid3_fixed (R0 * (1 + b)) ε 0 (-1))
    (times := Ioo (-torusHomOuterKappa b) (1 + torusHomOuterKappa b))
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun μ hμ s hs t _ =>
      torusHomOuter_ne_meridEz hp hR0 hb0 hb1 hε hε2 hμ.1 hμ.2
        (mem_Icc_affine (by
          have : (0 : ℝ) < Real.pi / p := div_pos Real.pi_pos hppos
          linarith) hs))
    (μ₀ := 0) (μ₁ := 1)
    (show (0 : ℝ) ∈ Ioo (-torusHomOuterKappa b) (1 + torusHomOuterKappa b) from
      ⟨by linarith, by linarith⟩)
    (show (1 : ℝ) ∈ Ioo (-torusHomOuterKappa b) (1 + torusHomOuterKappa b) from
      ⟨by linarith, by linarith⟩)
  have hOne :
      gaussLinking
        (mkCore (torusHomOuter p q R0 b 1) (torusHomOuterVel p q R0 b 1)
          (hasDerivAt_torusHomOuter p q R0 b 1) (continuous_torusHomOuterVel p q R0 b 1)
          (-(Real.pi / p)) (Real.pi / p) (torusHomOuter_closed hp R0 b 1))
        (meridCore (R0 * (1 + b)) ε 0 (-1)) =
      gaussLinking (torusCircCore p (torusOuterC p q R0 b) (torusOuterR p q R0 b) hp)
        (meridCore (R0 * (1 + b)) ε 0 (-1)) := by
    refine gaussLinking_congr ?_ ?_ rfl rfl
    · funext s
      simp only [mkCore_position, torusCircCore, torusHomOuter_one]
    · funext s
      simp only [mkCore_tangent, torusCircCore, torusHomOuterVel_one]
  have hZero :
      gaussLinking
        (mkCore (torusHomOuter p q R0 b 0) (torusHomOuterVel p q R0 b 0)
          (hasDerivAt_torusHomOuter p q R0 b 0) (continuous_torusHomOuterVel p q R0 b 0)
          (-(Real.pi / p)) (Real.pi / p) (torusHomOuter_closed hp R0 b 0))
        (meridCore (R0 * (1 + b)) ε 0 (-1)) =
      gaussLinking (torusFlatLoopOuter p q R0 b hp)
        (meridCore (R0 * (1 + b)) ε 0 (-1)) := by
    refine gaussLinking_congr ?_ ?_ rfl rfl
    · funext s
      simp only [mkCore_position, torusFlatLoopOuter, torusHomOuter_zero]
    · funext s
      simp only [mkCore_tangent, torusFlatLoopOuter, torusHomOuterVel_zero]
  exact hZero.symm.trans (h.symm.trans hOne)

/-- Outer petal links the planar meridian once (via circle homotopy + Hopf). -/
theorem torusFlatLoopOuter_meridian_linking_eq_one {p q : ℕ} {R0 b ε : ℝ} (hp : p ≠ 0)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε)
    (hε2 : ε < 2 * torusOuterR p q R0 b) :
    gaussLinking (torusFlatLoopOuter p q R0 b hp) (meridCore (R0 * (1 + b)) ε 0 (-1)) = 1 := by
  rw [torusHomOuter_family_linking hp hR0 hb0 hb1 hε hε2]
  have hpx : R0 * (1 + b) = torusOuterC p q R0 b + torusOuterR p q R0 b :=
    (torusOuterC_add_outerR p q R0 b).symm
  have hw : ε ∈ Ioo 0 (2 * torusOuterR p q R0 b) := ⟨hε, hε2⟩
  rw [hpx]
  exact torusCircCore_meridian_linking_width hp (torusOuterR_pos hR0 hb0 hb1) hw

/-! ### Residual loop (complement of the outer petal) -/

/-- Inner-axis abscissa shared by the outer-petal endpoints. -/
noncomputable def torusInnerAxisX (p q : ℕ) (R0 b : ℝ) : ℝ :=
  -(R0 * (1 + b * torusInnerAxisCos p q))

private theorem cos_two_pi_nat (n : ℕ) : Real.cos (2 * Real.pi * n) = 1 := by
  simpa [mul_comm] using Real.cos_int_mul_two_pi (n : ℤ)

private theorem sin_two_pi_nat (n : ℕ) : Real.sin (2 * Real.pi * n) = 0 := by
  have h := Real.sin_add_int_mul_two_pi (0 : ℝ) (n : ℤ)
  simpa [mul_comm] using h.trans (by simp)

theorem torusFlatX_at_two_pi_sub_pi_div_p {p q : ℕ} {R0 b : ℝ} (hp : p ≠ 0) :
    torusFlatX (p : ℝ) q R0 b (2 * Real.pi - Real.pi / p) = torusInnerAxisX p q R0 b := by
  unfold torusFlatX torusInnerAxisX torusInnerAxisCos
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hc : Real.cos ((p : ℝ) * (2 * Real.pi - Real.pi / p)) = -1 := by
    have harg : (p : ℝ) * (2 * Real.pi - Real.pi / p) = 2 * Real.pi * p - Real.pi := by
      field_simp [hp0]
    rw [harg, sub_eq_add_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi,
      Real.sin_pi, cos_two_pi_nat, sin_two_pi_nat]
    ring
  have hq : Real.cos ((q : ℝ) * (2 * Real.pi - Real.pi / p)) =
      Real.cos (Real.pi * (q : ℝ) / p) := by
    have harg : (q : ℝ) * (2 * Real.pi - Real.pi / p) =
        -(Real.pi * q / p) + (q : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hp0]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [hc, hq]; ring

theorem torusFlatY_at_two_pi_sub_pi_div_p {p q : ℕ} {R0 b : ℝ} (hp : p ≠ 0) :
    torusFlatY (p : ℝ) q R0 b (2 * Real.pi - Real.pi / p) = 0 := by
  unfold torusFlatY
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hs : Real.sin ((p : ℝ) * (2 * Real.pi - Real.pi / p)) = 0 := by
    have harg : (p : ℝ) * (2 * Real.pi - Real.pi / p) = 2 * Real.pi * p - Real.pi := by
      field_simp [hp0]
    rw [harg, sub_eq_add_neg, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_pi,
      Real.sin_pi, cos_two_pi_nat, sin_two_pi_nat]
    ring
  rw [hs]; ring

theorem torusFlatLoopResidual_closed {p q : ℕ} (hp : p ≠ 0) (R0 b : ℝ) :
    torusFlatCurve p q R0 b 0 (Real.pi / p) =
      torusFlatCurve p q R0 b 0 (2 * Real.pi - Real.pi / p) := by
  have hx1 := torusFlatX_at_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hx2 := torusFlatX_at_two_pi_sub_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hy1 := (torusFlatY_at_pm_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp).1
  have hy2 := torusFlatY_at_two_pi_sub_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  refine space_ext_coords ?_ ?_ ?_
  · simp only [torusFlatCurve, vec3_apply_zero, hx1, hx2, torusInnerAxisX]
  · simp only [torusFlatCurve, vec3_apply_one, hy1, hy2]
  · simp only [torusFlatCurve, vec3_apply_two, zero_mul]

theorem torusFlatLoopAll_closed {p q : ℕ} (hp : p ≠ 0) (R0 b : ℝ) :
    torusFlatCurve p q R0 b 0 (-(Real.pi / p)) =
      torusFlatCurve p q R0 b 0 (2 * Real.pi - Real.pi / p) := by
  have hx1 := torusFlatX_at_neg_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hx2 := torusFlatX_at_two_pi_sub_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hy1 := (torusFlatY_at_pm_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp).2
  have hy2 := torusFlatY_at_two_pi_sub_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  refine space_ext_coords ?_ ?_ ?_
  · simp only [torusFlatCurve, vec3_apply_zero, hx1, hx2, torusInnerAxisX]
  · simp only [torusFlatCurve, vec3_apply_one, hy1, hy2]
  · simp only [torusFlatCurve, vec3_apply_two, zero_mul]

/-- Residual planar loop on `[π/p, 2π - π/p]`. -/
noncomputable def torusFlatLoopResidual (p q : ℕ) (R0 b : ℝ) (hp : p ≠ 0) : Core :=
  mkCore (torusFlatCurve p q R0 b 0) (torusFlatVel p q R0 b 0)
    (hasDerivAt_torusFlatCurve p q R0 b 0) (continuous_torusFlatVel p q R0 b 0)
    (Real.pi / p) (2 * Real.pi - Real.pi / p) (torusFlatLoopResidual_closed hp R0 b)

/-- Full planar period reparametrized as `[-π/p, 2π - π/p]`. -/
noncomputable def torusFlatLoopAll (p q : ℕ) (R0 b : ℝ) (hp : p ≠ 0) : Core :=
  mkCore (torusFlatCurve p q R0 b 0) (torusFlatVel p q R0 b 0)
    (hasDerivAt_torusFlatCurve p q R0 b 0) (continuous_torusFlatVel p q R0 b 0)
    (-(Real.pi / p)) (2 * Real.pi - Real.pi / p) (torusFlatLoopAll_closed hp R0 b)

/-- Planar (`μ = 0`) centerline misses the `-e_z` meridian (odd-`q` spectral gap). -/
theorem torusFlat0_ne_meridEz {p q : ℕ} {R0 b ε c : ℝ}
    (hpq : p.Coprime q) (hp : p ≠ 0) (hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hc : c < 1)
    (hgap : ∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
      Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c)
    (hε2 : ε < R0 * b * (1 - c))
    (hr : (q * b) ^ 2 < 3 * (p * (1 + b)) ^ 2) (τ σ : ℝ) :
    torusFlatCurve (p : ℝ) q R0 b 0 τ ≠ merid3 (R0 * (1 + b)) ε 0 (-1) σ := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Odd.pos hq_odd).ne')
  have h := torusFlat0_ne_tilt (p := p) (q := q) (R0 := R0) (b := b) (ε := ε) (ℓ := 1)
    (c := c) hpq hp hq_odd hR0 hb0 hb1 hε hc hgap hε2 hpR hqR hr (by norm_num : (-1 : ℝ) < 1)
    τ σ
  simpa using h

/-- Additivity: planar Gauss linking splits into outer petal + residual loop. -/
theorem torusFlat0_linking_split {p q : ℕ} {R0 b ε c : ℝ} (hp : p ≠ 0)
    (hpq : p.Coprime q) (hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hc : c < 1)
    (hgap : ∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
      Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c)
    (hε2 : ε < R0 * b * (1 - c))
    (hr : (q * b) ^ 2 < 3 * (p * (1 + b)) ^ 2) :
    gaussLinking (torusFlatCore p q R0 b 0) (meridCore (R0 * (1 + b)) ε 0 (-1)) =
      gaussLinking (torusFlatLoopOuter p q R0 b hp) (meridCore (R0 * (1 + b)) ε 0 (-1)) +
        gaussLinking (torusFlatLoopResidual p q R0 b hp)
          (meridCore (R0 * (1 + b)) ε 0 (-1)) := by
  have hne := torusFlat0_ne_meridEz hpq hp hq_odd hR0 hb0 hb1 hε hc hgap hε2 hr
  have hshift := gaussLinking_mkCore_periodic_shift
    (X := torusFlatCurve p q R0 b 0) (X' := torusFlatVel p q R0 b 0)
    (hd := hasDerivAt_torusFlatCurve p q R0 b 0) (hc := continuous_torusFlatVel p q R0 b 0)
    (Y := merid3 (R0 * (1 + b)) ε 0 (-1)) (Y' := meridVel3 ε 0 (-1))
    (he := hasDerivAt_merid3 _ ε _ _) (hc' := continuous_meridVel3 ε _ _) (c := 0) (d := 1)
    (hcl' := merid3_closed _ ε _ _) (p := 2 * Real.pi) (a := 0) (a' := -(Real.pi / p))
    (b := 2 * Real.pi) (b' := 2 * Real.pi - Real.pi / p)
    (hcl := torusFlatCurve_closed p q R0 b 0) (hcl2 := torusFlatLoopAll_closed hp R0 b)
    (torusFlatCurve_periodic p q R0 b 0) (torusFlatVel_periodic p q R0 b 0)
    (by ring) (by ring) hne
  have hadd := gaussLinking_mkCore_add
    (X := torusFlatCurve p q R0 b 0) (X' := torusFlatVel p q R0 b 0)
    (hd := hasDerivAt_torusFlatCurve p q R0 b 0) (hc := continuous_torusFlatVel p q R0 b 0)
    (Y := merid3 (R0 * (1 + b)) ε 0 (-1)) (Y' := meridVel3 ε 0 (-1))
    (he := hasDerivAt_merid3 _ ε _ _) (hc' := continuous_meridVel3 ε _ _) (c := 0) (d := 1)
    (hcl' := merid3_closed _ ε _ _) (a := -(Real.pi / p)) (b := Real.pi / p)
    (e := 2 * Real.pi - Real.pi / p)
    (hab := by
      have hx1 := torusFlatX_at_neg_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
      have hx2 := torusFlatX_at_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
      obtain ⟨hy2, hy1⟩ := torusFlatY_at_pm_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
      refine space_ext_coords ?_ ?_ ?_
      · simp only [torusFlatCurve, vec3_apply_zero, hx1, hx2]
      · simp only [torusFlatCurve, vec3_apply_one, hy1, hy2]
      · simp only [torusFlatCurve, vec3_apply_two, zero_mul])
    (hbe := torusFlatLoopResidual_closed hp R0 b)
    (hae := torusFlatLoopAll_closed hp R0 b) hne
  exact hshift.trans hadd

/-- Homothety of the residual loop about the shared inner-axis point. -/
def torusContractResidual (p q : ℕ) (R0 b μ t : ℝ) : Space :=
  vec3 (torusInnerAxisX p q R0 b +
      (1 - μ) * (torusFlatX p q R0 b t - torusInnerAxisX p q R0 b))
    ((1 - μ) * torusFlatY p q R0 b t) 0

def torusContractResidualVel (p q : ℕ) (R0 b μ t : ℝ) : Space :=
  vec3 ((1 - μ) * torusFlatDX p q R0 b t) ((1 - μ) * torusFlatDY p q R0 b t) 0

theorem hasDerivAt_torusContractResidual (p q : ℕ) (R0 b μ t : ℝ) :
    HasDerivAt (torusContractResidual p q R0 b μ) (torusContractResidualVel p q R0 b μ t) t := by
  refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const t 0)
  · exact (((hasDerivAt_torusFlatX p q R0 b t).sub_const
      (torusInnerAxisX p q R0 b)).const_mul (1 - μ)).const_add (torusInnerAxisX p q R0 b)
  · exact (hasDerivAt_torusFlatY p q R0 b t).const_mul (1 - μ)

theorem continuous_torusContractResidualVel (p q : ℕ) (R0 b μ : ℝ) :
    Continuous (torusContractResidualVel p q R0 b μ) := by
  unfold torusContractResidualVel torusFlatDX torusFlatDY
  exact continuous_vec3 (by fun_prop) (by fun_prop) continuous_const

theorem contDiff_torusContractResidual (p q : ℕ) (R0 b : ℝ) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => torusContractResidual p q R0 b z.1 z.2) := by
  unfold torusContractResidual torusFlatX torusFlatY torusInnerAxisX torusInnerAxisCos
  exact contDiff_vec3 (by fun_prop) (by fun_prop) contDiff_const

theorem torusContractResidual_zero (p q : ℕ) (R0 b t : ℝ) :
    torusContractResidual p q R0 b 0 t = torusFlatCurve p q R0 b 0 t := by
  unfold torusContractResidual torusFlatCurve
  congr 1 <;> ring

theorem torusContractResidualVel_zero (p q : ℕ) (R0 b t : ℝ) :
    torusContractResidualVel p q R0 b 0 t = torusFlatVel p q R0 b 0 t := by
  unfold torusContractResidualVel torusFlatVel
  congr 1 <;> ring

theorem torusContractResidual_one (p q : ℕ) (R0 b t : ℝ) :
    torusContractResidual p q R0 b 1 t = vec3 (torusInnerAxisX p q R0 b) 0 0 := by
  unfold torusContractResidual
  congr 1 <;> ring

theorem torusContractResidualVel_one (p q : ℕ) (R0 b t : ℝ) :
    torusContractResidualVel p q R0 b 1 t = 0 := by
  unfold torusContractResidualVel
  rw [← vec3_zero]
  congr 1 <;> ring

theorem torusContractResidual_closed {p q : ℕ} (hp : p ≠ 0) (R0 b μ : ℝ) :
    torusContractResidual p q R0 b μ (Real.pi / p) =
      torusContractResidual p q R0 b μ (2 * Real.pi - Real.pi / p) := by
  have hx1 := torusFlatX_at_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hx2 := torusFlatX_at_two_pi_sub_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  have hy1 := (torusFlatY_at_pm_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp).1
  have hy2 := torusFlatY_at_two_pi_sub_pi_div_p (p := p) (q := q) (R0 := R0) (b := b) hp
  refine space_ext_coords ?_ ?_ ?_
  · simp only [torusContractResidual, vec3_apply_zero, hx1, hx2, torusInnerAxisX]
  · simp only [torusContractResidual, vec3_apply_one, hy1, hy2]
  · simp only [torusContractResidual, vec3_apply_two]

/-- Lower end of admissible contraction parameters (spectral ceiling `c`). -/
noncomputable def torusContractLo (R0 b ε c : ℝ) : ℝ :=
  -((R0 * b * (1 - c) - ε) / (R0 * (2 + b * (1 + c))))

/-- Open upper end so odd residual samples stay strictly left of the meridian. -/
noncomputable def torusContractHi (b : ℝ) : ℝ :=
  1 + (1 - b) / (2 * b)

theorem torusContractLo_den_pos {R0 b c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hc0 : -1 ≤ c) : 0 < R0 * (2 + b * (1 + c)) :=
  mul_pos hR0 (by nlinarith [mul_nonneg hb0.le (show 0 ≤ 1 + c by linarith)])

theorem torusContractLo_lt_zero {R0 b ε c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hc0 : -1 ≤ c) (_hc1 : c < 1) (hε2 : ε < R0 * b * (1 - c)) :
    torusContractLo R0 b ε c < 0 := by
  unfold torusContractLo
  exact neg_neg_of_pos (div_pos (by linarith) (torusContractLo_den_pos hR0 hb0 hc0))

theorem torusContractLo_lt_one {R0 b ε c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hc0 : -1 ≤ c) (hc1 : c < 1) (hε2 : ε < R0 * b * (1 - c)) :
    torusContractLo R0 b ε c < 1 :=
  (torusContractLo_lt_zero hR0 hb0 hc0 hc1 hε2).trans (by norm_num)

theorem torusContractHi_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    1 < torusContractHi b := by
  unfold torusContractHi
  have : 0 < (1 - b) / (2 * b) := div_pos (by linarith) (by nlinarith)
  linarith

/-- `μ > torusContractLo` keeps the even-sample upper envelope left of the meridian. -/
theorem torusContractLo_cond {R0 b ε μ c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hc0 : -1 ≤ c) (_hc1 : c < 1) (_hε2 : ε < R0 * b * (1 - c))
    (hμ : torusContractLo R0 b ε c < μ) :
    (1 - μ) * (R0 * (1 + b * c)) + μ * (-(R0 * (1 + b))) < R0 * (1 + b) - ε := by
  unfold torusContractLo at hμ
  set D := R0 * (2 + b * (1 + c)) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact torusContractLo_den_pos hR0 hb0 hc0
  have hrewrite :
      (1 - μ) * (R0 * (1 + b * c)) + μ * (-(R0 * (1 + b))) =
        R0 * (1 + b * c) - μ * D := by
    rw [hDdef]; ring
  rw [hrewrite]
  have hμ' : -((R0 * b * (1 - c) - ε) / D) < μ := by simpa [hDdef] using hμ
  have hmul : (-((R0 * b * (1 - c) - ε) / D)) * D < μ * D :=
    mul_lt_mul_of_pos_right hμ' hD
  have hleft : (-((R0 * b * (1 - c) - ε) / D)) * D = -(R0 * b * (1 - c) - ε) := by
    field_simp [hD.ne']
  rw [hleft] at hmul
  nlinarith

/-- Odd-sample envelope under `μ > torusContractLo` stays left of the meridian. -/
theorem torusContractLo_odd_cond {R0 b ε μ c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (hc0 : -1 ≤ c) (_hc1 : c < 1) (_hε : 0 < ε)
    (hε2 : ε < R0 * b * (1 - c)) (hμ : torusContractLo R0 b ε c < μ) (_hμ0 : μ ≤ 0) :
    (1 - μ) * (-(R0 * (1 - b))) + μ * (-(R0 * (1 + b))) < R0 * (1 + b) - ε := by
  unfold torusContractLo at hμ
  set D := R0 * (2 + b * (1 + c)) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact torusContractLo_den_pos hR0 hb0 hc0
  have hμ' : -((R0 * b * (1 - c) - ε) / D) < μ := by simpa [hDdef] using hμ
  have hrewrite :
      (1 - μ) * (-(R0 * (1 - b))) + μ * (-(R0 * (1 + b))) =
        -(R0 * (1 - b)) - 2 * μ * b * R0 := by ring
  rw [hrewrite]
  -- Equivalent: -2 μ b R0 < 2 R0 - ε
  have hμneg : -μ < (R0 * b * (1 - c) - ε) / D := by linarith
  have hpos : 0 < 2 * b * R0 := by nlinarith
  have hstep : 2 * b * R0 * (-μ) < 2 * b * R0 * ((R0 * b * (1 - c) - ε) / D) :=
    mul_lt_mul_of_pos_left hμneg hpos
  have hstep' : -2 * μ * b * R0 < 2 * b * R0 * ((R0 * b * (1 - c) - ε) / D) := by
    have : 2 * b * R0 * (-μ) = -2 * μ * b * R0 := by ring
    rwa [← this]
  have hDlo : (2 : ℝ) * R0 ≤ D := by
    rw [hDdef]; nlinarith [mul_nonneg hb0.le (show 0 ≤ 1 + c by linarith)]
  have hnum : 0 ≤ R0 * b * (1 - c) - ε := by linarith
  have hfrac : 2 * b * R0 * ((R0 * b * (1 - c) - ε) / D) ≤
      b * (R0 * b * (1 - c) - ε) := by
    have hle : (R0 * b * (1 - c) - ε) / D ≤ (R0 * b * (1 - c) - ε) / (2 * R0) :=
      div_le_div_of_nonneg_left hnum (by nlinarith) hDlo
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
    have hsimp : 2 * b * R0 * ((R0 * b * (1 - c) - ε) / (2 * R0)) =
        b * (R0 * b * (1 - c) - ε) := by
      field_simp [hR0.ne']
    rwa [hsimp] at hmul
  have hroom : b * (R0 * b * (1 - c) - ε) < 2 * R0 - ε := by
    nlinarith [_hc1, hb1, hR0, _hε, hε2]
  linarith [hstep', hfrac, hroom]

/-- Odd residual samples with `1 < μ < torusContractHi` stay strictly left of `x = 0`. -/
theorem torusContract_odd_hi_lt_zero {R0 b μ X Q : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (_hb1 : b < 1)
    (hXlo : -(R0 * (1 + b)) ≤ X) (hQub : Q ≤ -(R0 * (1 - b)))
    (hμgt : 1 < μ) (hμhi : μ < torusContractHi b) :
    (1 - μ) * X + μ * Q < 0 := by
  have h1μ : 1 - μ < 0 := by linarith
  have hXpart : (1 - μ) * X ≤ (1 - μ) * (-(R0 * (1 + b))) :=
    mul_le_mul_of_nonpos_left hXlo h1μ.le
  have hQpart : μ * Q ≤ μ * (-(R0 * (1 - b))) :=
    mul_le_mul_of_nonneg_left hQub (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 1) hμgt))
  have henv :
      (1 - μ) * (-(R0 * (1 + b))) + μ * (-(R0 * (1 - b))) =
        R0 * (2 * b * (μ - 1) - (1 - b)) := by ring
  have hb2 : 0 < 2 * b := by nlinarith
  have hneg : 2 * b * (μ - 1) < 1 - b := by
    have hκ : μ - 1 < (1 - b) / (2 * b) := by
      unfold torusContractHi at hμhi; linarith
    have := (lt_div_iff₀ hb2).mp hκ
    linarith
  have hle : (1 - μ) * X + μ * Q ≤ R0 * (2 * b * (μ - 1) - (1 - b)) := by
    linarith [hXpart, hQpart, henv]
  have hlt : R0 * (2 * b * (μ - 1) - (1 - b)) < 0 := by nlinarith [hneg, hR0]
  linarith

/-- Meridian leftmost abscissa stays positive under the spectral width bound. -/
theorem torusMeridLeft_pos {R0 b ε c : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (hc0 : -1 ≤ c) (hε2 : ε < R0 * b * (1 - c)) :
    0 < R0 * (1 + b) - ε := by
  have h1c : 1 - c ≤ (2 : ℝ) := by linarith
  have : R0 * b * (1 - c) ≤ 2 * b * R0 := by
    calc R0 * b * (1 - c) ≤ R0 * b * 2 :=
        mul_le_mul_of_nonneg_left h1c (mul_nonneg hR0.le hb0.le)
      _ = 2 * b * R0 := by ring
  nlinarith

/-- Inner-axis point misses the planar meridian for `ε < 2 R0`. -/
theorem torusInnerAxisX_ne_meridEz {p q : ℕ} {R0 b ε : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (_hb1 : b < 1) (hε : 0 < ε)
    (hε2 : ε < 2 * R0) (σ : ℝ) :
    (vec3 (torusInnerAxisX p q R0 b) 0 0 : Space) ≠
      merid3 (R0 * (1 + b)) ε 0 (-1) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [merid3, vec3_apply_zero, vec3_apply_two] at hx hz
  set φ := 2 * Real.pi * σ
  have hsin : Real.sin φ = 0 := by
    have : ε * (-1) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exfalso; nlinarith
    · exact h'
  have hcos : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  -- cos ≥ -1 ⇒ Q = -R0(1+b cos) ≤ -R0(1-b)
  have hclo : -1 ≤ torusInnerAxisCos p q := Real.neg_one_le_cos _
  have hQub : torusInnerAxisX p q R0 b ≤ -(R0 * (1 - b)) := by
    unfold torusInnerAxisX
    have hfac : 1 - b ≤ 1 + b * torusInnerAxisCos p q := by nlinarith [hclo, hb0]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hfac hR0.le)
  have hsep : -(R0 * (1 - b)) < R0 * (1 + b) - ε := by nlinarith
  rcases hcos with hc | hc
  · rw [hc] at hx; nlinarith [hQub, hsep]
  · rw [hc] at hx; nlinarith [hQub, hsep]

/-- Residual `sin(p τ)=0` samples are `τ = n π / p` with `1 ≤ n ≤ 2p - 1`. -/
theorem sin_p_zero_residual_window {p : ℕ} {τ : ℝ} (hp : p ≠ 0)
    (h : Real.sin ((p : ℝ) * τ) = 0)
    (h1 : Real.pi / p ≤ τ) (h2 : τ ≤ 2 * Real.pi - Real.pi / p) :
    ∃ n : ℤ, τ = (n : ℝ) * (Real.pi / p) ∧ 1 ≤ n ∧ n ≤ 2 * (p : ℤ) - 1 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hπ := Real.pi_pos
  have hlo : (1 : ℝ) ≤ n := by
    have : Real.pi ≤ (p : ℝ) * τ := by
      have heq : (p : ℝ) * (Real.pi / p) = Real.pi := by field_simp [hppos.ne']
      have := mul_le_mul_of_nonneg_left h1 hppos.le
      rwa [← heq]
    rw [← hn] at this; nlinarith
  have hhi : (n : ℝ) ≤ 2 * p - 1 := by
    have : (p : ℝ) * τ ≤ 2 * Real.pi * p - Real.pi := by
      have heq : (p : ℝ) * (2 * Real.pi - Real.pi / p) = 2 * Real.pi * p - Real.pi := by
        field_simp [hppos.ne']
      have := mul_le_mul_of_nonneg_left h2 hppos.le
      rwa [← heq]
    rw [← hn] at this; nlinarith
  refine ⟨n, ?_, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hp0 : (p : ℝ) ≠ 0 := hppos.ne'
  apply mul_left_cancel₀ hp0
  have : (p : ℝ) * τ = (n : ℝ) * Real.pi := hn.symm
  field_simp [hp0] at this ⊢
  linarith

set_option maxHeartbeats 800000 in
/-- Residual contraction misses the planar `-e_z` meridian (odd-`q` spectral gap). -/
theorem torusContractResidual_ne_meridEz {p q : ℕ} {R0 b ε μ τ σ c : ℝ}
    (hp : p ≠ 0) (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hc0 : -1 ≤ c) (hc : c < 1)
    (hgap : ∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
      Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c)
    (hε2 : ε < R0 * b * (1 - c))
    (hμ0 : torusContractLo R0 b ε c < μ) (hμ1 : μ < torusContractHi b)
    (hτ : τ ∈ Icc (Real.pi / p) (2 * Real.pi - Real.pi / p)) :
    torusContractResidual p q R0 b μ τ ≠ merid3 (R0 * (1 + b)) ε 0 (-1) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [torusContractResidual, merid3, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hsin : Real.sin φ = 0 := by
    have : ε * (-1) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exfalso; nlinarith
    · exact h'
  have hcosφ : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  have hε2R : ε < 2 * R0 := by
    have h1c : 1 - c ≤ (2 : ℝ) := by linarith
    have : R0 * b * (1 - c) ≤ 2 * b * R0 := by
      calc R0 * b * (1 - c) ≤ R0 * b * 2 := mul_le_mul_of_nonneg_left h1c (mul_nonneg hR0.le hb0.le)
        _ = 2 * b * R0 := by ring
    have : 2 * b * R0 < 2 * R0 := by nlinarith [hb1]
    linarith
  have hQ := torusInnerAxisX_ne_meridEz (p := p) (q := q) hR0 hb0 hb1 hε hε2R σ
  by_cases hμeq : μ = 1
  · apply hQ
    simpa [hμeq, torusContractResidual_one] using h
  · have hμne : (1 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμeq)
    have hy0 : torusFlatY p q R0 b τ = 0 := by
      have : (1 - μ) * torusFlatY p q R0 b τ = 0 := by rw [hy]; ring
      exact (mul_eq_zero.mp this).resolve_left hμne
    have hrad : 0 < 1 + b * Real.cos ((q : ℝ) * τ) := by
      nlinarith [Real.neg_one_le_cos ((q : ℝ) * τ), hb0, hb1]
    have hs : Real.sin ((p : ℝ) * τ) = 0 := by
      have : R0 * ((1 + b * Real.cos ((q : ℝ) * τ)) * Real.sin ((p : ℝ) * τ)) = 0 := by
        simpa [torusFlatY] using hy0
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hR0.ne'
      · exact (mul_eq_zero.mp h').resolve_left hrad.ne'
    obtain ⟨n, hnτ, hn1, hn2⟩ := sin_p_zero_residual_window hp hs hτ.1 hτ.2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hpc : Real.cos ((p : ℝ) * τ) = Real.cos ((n : ℝ) * Real.pi) := by
      rw [hnτ]; field_simp [hp0]
    have hqc : Real.cos ((q : ℝ) * τ) = Real.cos ((n : ℝ) * Real.pi * q / p) := by
      apply congrArg Real.cos
      rw [hnτ]
      field_simp [hp0]
    have hcosn : Real.cos ((n : ℝ) * Real.pi) = 1 ∨ Real.cos ((n : ℝ) * Real.pi) = -1 := by
      have hsn : Real.sin ((n : ℝ) * Real.pi) = 0 := by
        have : Real.sin ((p : ℝ) * τ) = Real.sin ((n : ℝ) * Real.pi) := by
          rw [hnτ]; field_simp [hp0]
        rwa [← this]
      have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi)
      rw [hsn] at hsc
      have : (Real.cos ((n : ℝ) * Real.pi) - 1) * (Real.cos ((n : ℝ) * Real.pi) + 1) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp this with h' | h'
      · left; linarith
      · right; linarith
    set Q := torusInnerAxisX p q R0 b
    set Xτ := torusFlatX p q R0 b τ
    have hx' : Q + (1 - μ) * (Xτ - Q) = R0 * (1 + b) + ε * Real.cos φ := by
      simpa [Q, Xτ] using hx
    have hcombo : Q + (1 - μ) * (Xτ - Q) = (1 - μ) * Xτ + μ * Q := by ring
    have hmer_ge : R0 * (1 + b) - ε ≤ R0 * (1 + b) + ε * Real.cos φ := by
      rcases hcosφ with h1 | h1 <;> rw [h1] <;> linarith [hε]
    have hstrict : R0 * (1 + b * c) < R0 * (1 + b) - ε := by
      have : ε < R0 * b - R0 * b * c := by convert hε2 using 1; ring
      nlinarith [hR0]
    rcases hcosn with hco | hco
    · -- Even sample: `Xτ ≤ R0(1+bc)` by spectral gap
      have hndvd : ¬(2 * (p : ℤ)) ∣ n := by
        intro hdiv
        obtain ⟨k, hk⟩ := hdiv
        have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
        have hnk : n = 2 * (p : ℤ) * k := hk
        rw [hnk] at hn1 hn2
        have hkne : k ≠ 0 := by
          intro hk0; simp [hk0] at hn1
        rcases le_or_gt (0 : ℤ) k with hkpos | hkneg
        · have hk1 : (1 : ℤ) ≤ k := by
            have := Int.one_le_abs hkne
            rwa [abs_of_nonneg hkpos] at this
          have hge : (2 : ℤ) * p ≤ 2 * p * k :=
            le_mul_of_one_le_right (by linarith) hk1
          linarith
        · have hk1 : k ≤ (-1 : ℤ) := Int.le_sub_one_of_lt hkneg
          have hle : 2 * (p : ℤ) * k ≤ -(2 * p) := by
            have : k * (2 * (p : ℤ)) ≤ (-1) * (2 * p) :=
              mul_le_mul_of_nonneg_right hk1 (by linarith)
            linarith [this]
          linarith
      have hcg : Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c := hgap n hndvd
      have hX : Xτ = R0 * (1 + b * Real.cos ((q : ℝ) * τ)) := by
        unfold Xτ torusFlatX; rw [hpc, hco]; ring
      have hXle : Xτ ≤ R0 * (1 + b * c) := by rw [hX, hqc]; nlinarith [hb0, hR0, hcg]
      have hc_ax_le : torusInnerAxisCos p q ≤ (1 : ℝ) := by
        unfold torusInnerAxisCos; exact Real.cos_le_one _
      have hc_ax_ge : (-1 : ℝ) ≤ torusInnerAxisCos p q := by
        unfold torusInnerAxisCos; exact Real.neg_one_le_cos _
      have hQlo : -(R0 * (1 + b)) ≤ Q := by
        unfold Q torusInnerAxisX; nlinarith [hc_ax_le, hb0, hR0]
      have hQ_le_left : Q ≤ -(R0 * (1 - b)) := by
        unfold Q torusInnerAxisX; nlinarith [hc_ax_ge, hb0, hR0]
      have hQub : Q ≤ R0 * (1 + b * c) := by
        have : -(R0 * (1 - b)) ≤ R0 * (1 + b * c) := by nlinarith [hc0, hb0, hR0]
        exact hQ_le_left.trans this
      rw [hcombo] at hx'
      rcases le_or_gt μ 0 with hμle0 | hμgt0
      · have henv := torusContractLo_cond hR0 hb0 hc0 hc hε2 hμ0
        have h1μ : 0 ≤ 1 - μ := by linarith
        have hXpart : (1 - μ) * Xτ ≤ (1 - μ) * (R0 * (1 + b * c)) :=
          mul_le_mul_of_nonneg_left hXle h1μ
        have hQpart : μ * Q ≤ μ * (-(R0 * (1 + b))) :=
          mul_le_mul_of_nonpos_left hQlo hμle0
        nlinarith [hXpart, hQpart, henv, hmer_ge]
      · rcases le_or_gt μ 1 with hμle1 | hμgt1
        · have hxub : (1 - μ) * Xτ + μ * Q ≤ R0 * (1 + b * c) := by
            nlinarith [hXle, hQub]
          nlinarith [hxub, hstrict, hmer_ge]
        · -- μ > 1: moves from positive X toward Q, so combo ≤ Q ≤ -R0(1-b)
          have hXge : R0 * (1 - b) ≤ Xτ := by
            rw [hX]; nlinarith [Real.neg_one_le_cos ((q : ℝ) * τ), hb0, hR0]
          have hXQ : Q ≤ Xτ := hQ_le_left.trans (by nlinarith [hXge])
          have hleQ : (1 - μ) * Xτ + μ * Q ≤ Q := by
            have : (1 - μ) * (Xτ - Q) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hXQ)
            linarith
          have hxub : (1 - μ) * Xτ + μ * Q ≤ -(R0 * (1 - b)) := hleQ.trans hQ_le_left
          have hsep : -(R0 * (1 - b)) < R0 * (1 + b) - ε := by linarith [hε2R]
          linarith [hxub, hsep, hx', hmer_ge]
    · -- Odd sample
      have hX : Xτ = -(R0 * (1 + b * Real.cos ((q : ℝ) * τ))) := by
        unfold Xτ torusFlatX; rw [hpc, hco]; ring
      have hcq_le : Real.cos ((q : ℝ) * τ) ≤ (1 : ℝ) := Real.cos_le_one _
      have hcq_ge : (-1 : ℝ) ≤ Real.cos ((q : ℝ) * τ) := Real.neg_one_le_cos _
      have hXle : Xτ ≤ -(R0 * (1 - b)) := by
        rw [hX]; nlinarith [hcq_ge, hb0, hR0]
      have hc_ax_le : torusInnerAxisCos p q ≤ (1 : ℝ) := by
        unfold torusInnerAxisCos; exact Real.cos_le_one _
      have hc_ax_ge : (-1 : ℝ) ≤ torusInnerAxisCos p q := by
        unfold torusInnerAxisCos; exact Real.neg_one_le_cos _
      have hQub : Q ≤ -(R0 * (1 - b)) := by
        unfold Q torusInnerAxisX; nlinarith [hc_ax_ge, hb0, hR0]
      have hXlo : -(R0 * (1 + b)) ≤ Xτ := by
        rw [hX]; nlinarith [hcq_le, hb0, hR0]
      have hQlo : -(R0 * (1 + b)) ≤ Q := by
        unfold Q torusInnerAxisX; nlinarith [hc_ax_le, hb0, hR0]
      rw [hcombo] at hx'
      have hsep : -(R0 * (1 - b)) < R0 * (1 + b) - ε := by linarith [hε2R]
      rcases le_or_gt μ 1 with hμle1 | hμgt1
      · rcases le_or_gt μ 0 with hμle0 | hμgt0
        · have henv := torusContractLo_odd_cond hR0 hb0 hb1 hc0 hc hε hε2 hμ0 hμle0
          have hXpart : (1 - μ) * Xτ ≤ (1 - μ) * (-(R0 * (1 - b))) :=
            mul_le_mul_of_nonneg_left hXle (by linarith)
          have hQpart : μ * Q ≤ μ * (-(R0 * (1 + b))) :=
            mul_le_mul_of_nonpos_left hQlo hμle0
          linarith [hXpart, hQpart, henv, hx', hmer_ge]
        · have hxub : (1 - μ) * Xτ + μ * Q ≤ -(R0 * (1 - b)) := by
            nlinarith [hXle, hQub]
          linarith [hxub, hsep, hx', hmer_ge]
      · have hxub :=
          torusContract_odd_hi_lt_zero hR0 hb0 hb1 hXlo hQub hμgt1 hμ1
        have hpos_mer := torusMeridLeft_pos hR0 hb0 hb1 hc0 hε2
        linarith [hxub, hx', hmer_ge, hpos_mer]

/-- Residual loop links the planar meridian zero times (T013 contraction). -/
theorem torusFlatLoopResidual_linking_eq_zero {p q : ℕ} {R0 b ε c : ℝ} (hp : p ≠ 0)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hc0 : -1 ≤ c) (hc : c < 1)
    (hgap : ∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
      Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c)
    (hε2 : ε < R0 * b * (1 - c)) :
    gaussLinking (torusFlatLoopResidual p q R0 b hp) (meridCore (R0 * (1 + b)) ε 0 (-1)) = 0 := by
  have hLo := torusContractLo_lt_zero hR0 hb0 hc0 hc hε2
  have hHi := torusContractHi_pos hb0 hb1
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hab : Real.pi / p ≤ 2 * Real.pi - Real.pi / p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
    have : Real.pi / p ≤ Real.pi := (div_le_iff₀ hppos).mpr (by nlinarith [Real.pi_pos])
    linarith
  have h := gaussLinking_eq_of_family
    (a := Real.pi / p) (b := 2 * Real.pi - Real.pi / p) (c := 0) (d := 1)
    (Φ := fun μ => torusContractResidual p q R0 b μ)
    (Φ' := fun μ => torusContractResidualVel p q R0 b μ)
    (Ψ := fun _ => merid3 (R0 * (1 + b)) ε 0 (-1))
    (Ψ' := fun _ => meridVel3 ε 0 (-1))
    (hd := fun μ t => hasDerivAt_torusContractResidual p q R0 b μ t)
    (hc := fun μ => continuous_torusContractResidualVel p q R0 b μ)
    (he := fun _ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun _ => continuous_meridVel3 ε _ _)
    (hcl := fun μ => torusContractResidual_closed hp R0 b μ)
    (hcl' := fun _ => merid3_closed _ ε _ _)
    (contDiff_torusContractResidual p q R0 b)
    (contDiff_merid3_fixed (R0 * (1 + b)) ε 0 (-1))
    (times := Ioo (torusContractLo R0 b ε c) (torusContractHi b))
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun μ hμ s hs t _ =>
      torusContractResidual_ne_meridEz hp hR0 hb0 hb1 hε hc0 hc hgap hε2 hμ.1 hμ.2
        (mem_Icc_affine hab hs))
    (μ₀ := 0) (μ₁ := 1)
    ⟨hLo, lt_trans (by norm_num : (0 : ℝ) < 1) hHi⟩
    ⟨torusContractLo_lt_one hR0 hb0 hc0 hc hε2, hHi⟩
  have hOne : gaussLinking
      (mkCore (torusContractResidual p q R0 b 1) (torusContractResidualVel p q R0 b 1)
        (hasDerivAt_torusContractResidual p q R0 b 1)
        (continuous_torusContractResidualVel p q R0 b 1)
        (Real.pi / p) (2 * Real.pi - Real.pi / p)
        (torusContractResidual_closed hp R0 b 1))
      (meridCore (R0 * (1 + b)) ε 0 (-1)) = 0 := by
    apply gaussLinking_of_tangent_zero
    intro s
    simp [torusContractResidualVel_one]
  have hZero : gaussLinking
      (mkCore (torusContractResidual p q R0 b 0) (torusContractResidualVel p q R0 b 0)
        (hasDerivAt_torusContractResidual p q R0 b 0)
        (continuous_torusContractResidualVel p q R0 b 0)
        (Real.pi / p) (2 * Real.pi - Real.pi / p)
        (torusContractResidual_closed hp R0 b 0))
      (meridCore (R0 * (1 + b)) ε 0 (-1)) =
      gaussLinking (torusFlatLoopResidual p q R0 b hp)
        (meridCore (R0 * (1 + b)) ε 0 (-1)) := by
    refine gaussLinking_congr ?_ ?_ rfl rfl
    · funext s
      simp only [mkCore_position, torusFlatLoopResidual, torusContractResidual_zero]
    · funext s
      simp only [mkCore_tangent, torusFlatLoopResidual, torusContractResidualVel_zero]
  exact hZero.symm.trans (h.symm.trans hOne)

/-- Spectral width implies the outer-circle width bound. -/
theorem torusSpectral_lt_outerR {p q : ℕ} {R0 b ε c : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hc0 : -1 ≤ c)
    (hε2 : ε < R0 * b * (1 - c)) :
    ε < 2 * torusOuterR p q R0 b := by
  have h1c : 1 - c ≤ (2 : ℝ) := by linarith
  have hle : R0 * b * (1 - c) ≤ 2 * b * R0 := by
    calc R0 * b * (1 - c) ≤ R0 * b * 2 :=
        mul_le_mul_of_nonneg_left h1c (mul_nonneg hR0.le hb0.le)
      _ = 2 * b * R0 := by ring
  have hOuter : 2 * torusOuterR p q R0 b = R0 * (2 + b * (1 + torusInnerAxisCos p q)) := by
    unfold torusOuterR; ring
  have hcos : -1 ≤ torusInnerAxisCos p q := Real.neg_one_le_cos _
  have hfac : 0 < 2 - b + b * torusInnerAxisCos p q := by
    -- 2 - b(1 - cos) ≥ 2 - 2b = 2(1-b) > 0
    nlinarith [hb0, hb1, hcos]
  have hlt : 2 * b * R0 < R0 * (2 + b * (1 + torusInnerAxisCos p q)) := by
    have hmul : 2 * b < 2 + b * (1 + torusInnerAxisCos p q) := by nlinarith [hfac]
    calc 2 * b * R0 = R0 * (2 * b) := by ring
      _ < R0 * (2 + b * (1 + torusInnerAxisCos p q)) :=
        mul_lt_mul_of_pos_left hmul hR0
  linarith [hle, hε2, hOuter, hlt]

/-- Cosine ceiling from the gap is at least `-1`. -/
theorem torusFlat0_cos_gap_ge_neg_one {p q : ℕ} {c : ℝ}
    (hp : p ≠ 0)
    (hgap : ∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
      Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) :
    -1 ≤ c := by
  have h1ndiv : ¬(2 * (p : ℤ)) ∣ (1 : ℤ) := by
    intro hdiv
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
    have : (2 : ℤ) * p ≤ 1 := Int.le_of_dvd (by norm_num) hdiv
    linarith
  exact le_trans (Real.neg_one_le_cos _) (hgap 1 h1ndiv)

/-- Planar (`μ = 0`) centerline links the `-e_z` meridian once (odd `q`). -/
theorem torusFlat0_meridian_linking_eq_one {p q : ℕ} {R0 b ε : ℝ}
    (hp : p ≠ 0) (hpq : p.Coprime q) (hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε)
    (hr : (q * b) ^ 2 < 3 * (p * (1 + b)) ^ 2)
    (hε_gap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      ε < R0 * b * (1 - c)) :
    gaussLinking (torusFlatCore p q R0 b 0) (meridCore (R0 * (1 + b)) ε 0 (-1)) = 1 := by
  obtain ⟨c, hc, hgap, hε2⟩ := hε_gap
  have hc0 : -1 ≤ c := torusFlat0_cos_gap_ge_neg_one hp hgap
  have hε2o := torusSpectral_lt_outerR (p := p) (q := q) hR0 hb0 hb1 hc0 hε2
  have hsplit := torusFlat0_linking_split hp hpq hq_odd hR0 hb0 hb1 hε hc hgap hε2 hr
  have houter := torusFlatLoopOuter_meridian_linking_eq_one hp hR0 hb0 hb1 hε hε2o
  have hres := torusFlatLoopResidual_linking_eq_zero hp hR0 hb0 hb1 hε hc0 hc hgap hε2
  linarith [hsplit, houter, hres]

/-- Planar flat0 links the native torus meridian once (odd `q`, via tilt). -/
theorem torusFlat0_native_meridian_linking_eq_one {p q : ℕ} {R0 b ε : ℝ}
    (hp : p ≠ 0) (hpq : p.Coprime q) (hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε)
    (hr : ((q : ℝ) * b) ^ 2 < 3 * ((p : ℝ) * (1 + b)) ^ 2)
    (hε_gap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      ε < R0 * b * (1 - c)) :
    gaussLinking (torusFlatCore p q R0 b 0) (torusMeridianCore p q R0 b ε) = 1 := by
  have hr' : (q * b) ^ 2 < 3 * (p * (1 + b)) ^ 2 := by
    simpa using hr
  rw [← torusTilt_linking_eq hpq hp hq_odd hR0 hb0 hb1 hε hr hε_gap]
  exact torusFlat0_meridian_linking_eq_one hp hpq hq_odd hR0 hb0 hb1 hε hr' hε_gap

/-- Angular torus centerline links its native meridian once (odd `q`). -/
theorem torusLk_meridian_eq_one {p q : ℕ} {R0 b ε δ : ℝ}
    (hp : p ≠ 0) (hpq : p.Coprime q) (hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hε : 0 < ε)
    (hεδ : ε ^ 2 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2)
    (hr : ((q : ℝ) * b) ^ 2 < 3 * ((p : ℝ) * (1 + b)) ^ 2)
    (hε_gap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      ε < R0 * b * (1 - c)) :
    gaussLinking (torusAngularCore p q R0 b) (torusMeridianCore p q R0 b ε) = 1 := by
  have hq : q ≠ 0 := (Odd.pos hq_odd).ne'
  rw [torusAngular_meridian_eq_flat0 hpq hp hq hR0 hb0 hb1 hε hεδ hδ]
  exact torusFlat0_native_meridian_linking_eq_one hp hpq hq_odd hR0 hb0 hb1 hε hr hε_gap

/-! ### Ribbon ↔ `torusLk` bridge and `SL_m = m − pq` (odd `q`) -/

/-- Gauss self-linking of a ribbon whose fields are `2π`-scaled lifts of `C` and `N`
is the explicit double integral of the push-off curve `C + ε N`. -/
theorem ribbon_pushOff_linking_eq_torusLk {p q : ℕ} {R0 b ε : ℝ} (R : Ribbon)
    (N : ℝ → Space) (hN : ContDiff ℝ ∞ N)
    (hCp : ∀ s, R.core.position s = torusCenterline p q R0 b (2 * Real.pi * s))
    (hCt : ∀ s, R.core.tangent s =
      (2 * Real.pi) • deriv (torusCenterline p q R0 b) (2 * Real.pi * s))
    (hNp : ∀ s, R.normal.position s = N (2 * Real.pi * s))
    (hNt : ∀ s, R.normal.tangent s = (2 * Real.pi) • deriv N (2 * Real.pi * s))
    (hne : ∀ τ σ, torusCenterline p q R0 b τ ≠
      torusCenterline p q R0 b σ + ε • N σ) :
    gaussLinking R.core (R.pushOff ε) =
      torusLk p q R0 b (fun t => torusCenterline p q R0 b t + ε • N t) := by
  have hC := torusCenterline_smooth p q R0 b
  have hY : ContDiff ℝ ∞ (fun t => torusCenterline p q R0 b t + ε • N t) :=
    hC.add (hN.const_smul ε)
  have hNcl : N 0 = N (2 * Real.pi) := by
    have h := R.normal.closed
    rw [hNp, hNp] at h
    simpa using h
  have hcl : (fun t => torusCenterline p q R0 b t + ε • N t) 0 =
      (fun t => torusCenterline p q R0 b t + ε • N t) (2 * Real.pi) := by
    show torusCenterline p q R0 b 0 + ε • N 0 =
      torusCenterline p q R0 b (2 * Real.pi) + ε • N (2 * Real.pi)
    rw [torusCenterline_closed_core p q R0 b, hNcl]
  have hderiv : ∀ t, deriv (fun t => torusCenterline p q R0 b t + ε • N t) t =
      deriv (torusCenterline p q R0 b) t + ε • deriv N t := fun t =>
    (((hC.differentiable (by simp) t).hasDerivAt).add
      (((hN.differentiable (by simp) t).hasDerivAt).const_smul ε)).deriv
  rw [← gaussLinking_torusCenterCore_smoothCore hY hcl hne]
  apply gaussLinking_congr
  · funext s
    rw [hCp s]
    show _ = torusCenterline p q R0 b (0 + (2 * Real.pi - 0) * s)
    congr 1; ring
  · funext s
    rw [hCt s]
    show _ = (2 * Real.pi - 0) •
      deriv (torusCenterline p q R0 b) (0 + (2 * Real.pi - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring, sub_zero]
  · funext s
    show R.core.position s + ε • R.normal.position s = _
    rw [hCp s, hNp s]
    show _ = torusCenterline p q R0 b (0 + (2 * Real.pi - 0) * s) +
      ε • N (0 + (2 * Real.pi - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring]
  · funext s
    show R.core.tangent s + ε • R.normal.tangent s = _
    rw [hCt s, hNt s]
    show _ = (2 * Real.pi - 0) •
      deriv (fun t => torusCenterline p q R0 b t + ε • N t)
        (0 + (2 * Real.pi - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring, sub_zero,
      hderiv, smul_add, smul_comm]

/-- Native longitude: `Lk(C, F(·,0)) = -pq` (A008-style outward push-off). -/
theorem torusLk_native_eq_neg_mul {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) :
    torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t 0) =
      -(p : ℝ) * (q : ℝ) := by
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hne : ∀ τ σ,
      torusCenterline p q R0 b τ ≠
        torusCenterline p q R0 b σ + ε • torusNativeNormal p q σ := by
    intro τ σ
    rw [torusNative_pushOff_position hR0.ne']
    have hMinor := (div_lt_iff₀ hR0).mpr (show ε < (1 - b) * R0 by rwa [mul_comm])
    exact torusCenterline_ne_of_absAmplitude_lt hR0
      (by rw [abs_of_pos hb0]; exact lt_add_of_pos_right _ (div_pos hε hR0))
      (by linarith) _ _ _ _ _ _
  have hlink := ribbon_pushOff_linking_eq_torusLk (p := p) (q := q) (R0 := R0) (b := b)
    (ε := ε) (torusNativeRibbon hpq hq hR0 hb0.ne' hbAbs) (torusNativeNormal p q)
    (torusNativeNormal_smooth p q) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) hne
  have hSL := torusNativeRibbon_selfLinking_eq_neg_mul hpq hq hR0 hb0 hb1 hε hWidth
  have hfun : (fun t => torusNormalCircle p q R0 b ε t 0) =
      fun t => torusCenterline p q R0 b t + ε • torusNativeNormal p q t :=
    funext fun t => torusNormalCircle_phi_zero p q R0 b ε t
  rw [hfun, ← hlink]
  exact hSL

/-- Wound ribbon Gauss self-linking equals the normal-circle integral on `φ = m t`. -/
theorem torusWoundRibbon_selfLinking_eq_torusLk {p q : ℕ} (hpq : p.Coprime q) (hq : q ≠ 0)
    {R0 b ε₀ ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (m : ℤ)
    (hsep : ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n)
    (hε : ε ∈ Ioo 0 ε₀) :
    (torusWoundRibbon hpq hq hR0 hb0.ne' (abs_lt.mpr ⟨by linarith, hb1⟩) m).selfLinking ε =
      torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t ((m : ℝ) * t)) := by
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set χ : ℝ → ℝ := fun t => (m : ℝ) * t
  have hχ : ContDiff ℝ ∞ χ := by fun_prop
  have hN : ContDiff ℝ ∞ (torusPhaseNormal p q R0 b χ) :=
    (hχ.cos.smul (torusNativeNormal_smooth p q)).add
      (hχ.sin.smul (torusBinormal_smooth hR0 hq' hb0.ne' p))
  have hne : ∀ τ σ, torusCenterline p q R0 b τ ≠
      torusCenterline p q R0 b σ + ε • torusPhaseNormal p q R0 b χ σ := by
    intro τ σ
    rw [← torusNormalCircle_line]
    exact torusCenterline_ne_normalCircle hpq hq hR0 hb0.ne' hbAbs hsep hε τ σ _
  have hlink := ribbon_pushOff_linking_eq_torusLk (p := p) (q := q) (R0 := R0) (b := b)
    (ε := ε) (torusWoundRibbon hpq hq hR0 hb0.ne' hbAbs m)
    (torusPhaseNormal p q R0 b χ) hN (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) hne
  have hfun : (fun t => torusNormalCircle p q R0 b ε t ((m : ℝ) * t)) =
      fun t => torusCenterline p q R0 b t + ε • torusPhaseNormal p q R0 b χ t :=
    funext fun t => torusNormalCircle_line p q R0 b ε m t
  rw [hfun, ← hlink]
  rfl

/-- Normal-circle meridian factor equals `+1` (odd `q`). -/
theorem torusLk_meridian_path_eq_one {p q : ℕ} {R0 b ε₀ ε δ : ℝ}
    (hp : p ≠ 0) (hpq : p.Coprime q) (hq_odd : Odd q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hsep : ∀ (s t : ℝ) (n : EulerSpace3),
      ⟪n, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < ε₀ →
      torusCenterline p q R0 b s ≠ torusCenterline p q R0 b t + n)
    (hε : ε ∈ Ioo 0 ε₀) (hεδ : ε ^ 2 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2)
    (hr : ((q : ℝ) * b) ^ 2 < 3 * ((p : ℝ) * (1 + b)) ^ 2)
    (hε_gap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      ε < R0 * b * (1 - c)) :
    torusLk p q R0 b (fun φ => torusNormalCircle p q R0 b ε 0 φ) = 1 := by
  have hq : q ≠ 0 := (Odd.pos hq_odd).ne'
  rw [torusLk_meridian_eq_gaussLinking_meridianCore hpq hq hR0 hb0 hb1 hsep hε]
  exact torusLk_meridian_eq_one hp hpq hq_odd hR0 hb0 hb1 hε.1 hεδ hδ hr hε_gap

/-- **`PO-S2-SL-FINAL` (odd `q`)**: wound normal-circle linking is `m − pq`. -/
theorem torusLk_twisted_eq_m_sub_pq_odd {p q : ℕ} (hp : p ≠ 0) (hpq : p.Coprime q)
    (hq_odd : Odd q) {R0 b δ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hδpos : 0 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2)
    (hr : ((q : ℝ) * b) ^ 2 < 3 * ((p : ℝ) * (1 + b)) ^ 2)
    (hgap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      0 < R0 * b * (1 - c)) :
    ∃ ε₀ > 0, ∀ (m : ℤ), ∀ ε ∈ Ioo 0 ε₀,
      torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t ((m : ℝ) * t)) =
        (m : ℝ) - (p : ℝ) * (q : ℝ) := by
  have hq : q ≠ 0 := (Odd.pos hq_odd).ne'
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  obtain ⟨ε_sep, hε_sep, hsep⟩ :=
    torusCenterline_uniform_normal_separation hpq hq hR0 hb0.ne' hbAbs
  obtain ⟨c, hc1, hcos, hgap_pos⟩ := hgap
  have hWidth_pos : 0 < R0 * (1 - b) := mul_pos hR0 (sub_pos.mpr hb1)
  have hsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδpos
  let ε₀ := min (min ε_sep (R0 * (1 - b))) (min (R0 * b * (1 - c)) (Real.sqrt δ))
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min hε_sep hWidth_pos) (lt_min hgap_pos hsqrt)
  refine ⟨ε₀, hε₀, ?_⟩
  intro m ε hε
  have hε_sep' : ε ∈ Ioo 0 ε_sep :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hWidth : ε < R0 * (1 - b) :=
    hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_gap_bound : ε < R0 * b * (1 - c) :=
    hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ : ε ^ 2 < δ := by
    have hlt : ε < Real.sqrt δ :=
      hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have : ε ^ 2 < (Real.sqrt δ) ^ 2 :=
      (sq_lt_sq₀ hε.1.le (Real.sqrt_nonneg _)).mpr hlt
    rwa [Real.sq_sqrt hδpos.le] at this
  have hhom := torusLk_path_homotopy hpq hq hR0 hb0.ne' hbAbs hsep hε_sep' m
    (x0 := fun t => t) (y0 := fun t => (m : ℝ) * t) (x1 := torusR1) (y1 := torusR2 m)
    contDiff_id (contDiff_const.mul contDiff_id) torusR1_contDiff (torusR2_contDiff m)
    rfl (by simp) torusR1_zero (torusR2_zero m) rfl (by ring) torusR1_two_pi (torusR2_two_pi m)
  have hsplit :
      torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t ((m : ℝ) * t)) =
        torusLk p q R0 b (fun t => torusNormalCircle p q R0 b ε t 0) +
          m * torusLk p q R0 b (fun φ => torusNormalCircle p q R0 b ε 0 φ) := by
    rw [← torusLk_L_path hpq hq hR0 hb0.ne' hbAbs hsep hε_sep' m]
    exact hhom.symm
  have hnative := torusLk_native_eq_neg_mul hpq hq hR0 hb0 hb1 hε.1 hWidth
  have hmer := torusLk_meridian_path_eq_one hp hpq hq_odd hR0 hb0 hb1 hsep hε_sep'
    hεδ hδ hr ⟨c, hc1, hcos, hε_gap_bound⟩
  rw [hsplit, hnative, hmer]
  ring

/-- Odd-`q` wound ribbon self-linking is `m − pq` at sufficiently small width. -/
theorem torusWoundRibbon_selfLinking_eq_m_sub_pq_odd {p q : ℕ} (hp : p ≠ 0)
    (hpq : p.Coprime q) (hq_odd : Odd q) {R0 b δ : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hδpos : 0 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2)
    (hr : ((q : ℝ) * b) ^ 2 < 3 * ((p : ℝ) * (1 + b)) ^ 2)
    (hgap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      0 < R0 * b * (1 - c)) :
    ∃ ε₀ > 0, ∀ (m : ℤ), ∀ ε ∈ Ioo 0 ε₀,
      (torusWoundRibbon hpq (Odd.pos hq_odd).ne' hR0 hb0.ne'
          (abs_lt.mpr ⟨by linarith [hb0], hb1⟩) m).selfLinking ε =
        (m : ℝ) - (p : ℝ) * (q : ℝ) := by
  have hq : q ≠ 0 := (Odd.pos hq_odd).ne'
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith [hb0], hb1⟩
  obtain ⟨ε_lk, hε_lk, hLk⟩ :=
    torusLk_twisted_eq_m_sub_pq_odd hp hpq hq_odd hR0 hb0 hb1 hδpos hδ hr hgap
  obtain ⟨ε_sep, hε_sep, hsep⟩ :=
    torusCenterline_uniform_normal_separation hpq hq hR0 hb0.ne' hbAbs
  refine ⟨min ε_lk ε_sep, lt_min hε_lk hε_sep, ?_⟩
  intro m ε hε
  have hε_lk' : ε ∈ Ioo 0 ε_lk := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_sep' : ε ∈ Ioo 0 ε_sep := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  rw [torusWoundRibbon_selfLinking_eq_torusLk hpq hq hR0 hb0 hb1 m hsep hε_sep']
  exact hLk m ε hε_lk'

/-- **`PO-S3-H-GEN` (odd `q`)**: a separately realized coherent wound torus tube has
helicity `Γ²(m − pq)` at sufficiently small ribbon widths (T015 + SL). -/
theorem torus_total_helicity_eq_m_sub_pq_odd {p q : ℕ} (hp : p ≠ 0)
    (hpq : p.Coprime q) (hq_odd : Odd q) {R0 b δ : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hδpos : 0 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / (2 * max (p : ℝ) q))
        (2 * Real.pi - Real.pi / (2 * max (p : ℝ) q)),
      δ ≤ (torusFlatX p q R0 b t - R0 * (1 + b)) ^ 2 + (torusFlatY p q R0 b t) ^ 2)
    (hr : ((q : ℝ) * b) ^ 2 < 3 * ((p : ℝ) * (1 + b)) ^ 2)
    (hgap : ∃ c : ℝ, c < 1 ∧
      (∀ n : ℤ, ¬(2 * (p : ℤ)) ∣ n →
        Real.cos ((n : ℝ) * Real.pi * q / p) ≤ c) ∧
      0 < R0 * b * (1 - c)) :
    ∃ a > 0, ∀ (m : ℤ) {u : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
      {T : Tube} {P : Profile} {Γ ε width : ℝ} (_ : width ∈ Ioo 0 a),
      SelfRealization u region t T P Γ ε → (∀ x : Space, P.measure {x} = 0) →
      CoherentRibbon T P
        (torusWoundRibbon hpq (Odd.pos hq_odd).ne' hR0 hb0.ne'
          (abs_lt.mpr ⟨by linarith [hb0], hb1⟩) m) ε width →
      Helicity.total u region t = Γ ^ 2 * ((m : ℝ) - (p : ℝ) * (q : ℝ)) := by
  obtain ⟨a, ha, hSL⟩ :=
    torusWoundRibbon_selfLinking_eq_m_sub_pq_odd hp hpq hq_odd hR0 hb0 hb1 hδpos hδ hr hgap
  refine ⟨a, ha, ?_⟩
  intro m u region t T P Γ ε width hw hReal hP hCoherent
  rw [total_eq_ribbonSelfHelicity hReal hP hCoherent, hSL m width hw]

/-! ### Remaining open

* Even-`q` meridian `+1` (NT / tilt spectral gap) still open.
* Odd-`q` `SL_m = m − pq` and `H = Γ²(m − pq)` are KERNEL_VERIFIED under gap/`δ`/width hyps.
-/

end
end SST.FiniteCore
