import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SST.FiniteCore.RubanFiniteCoreGeometry

/-!
# RC7-V1: smooth radial finite-core profile

Unnormalized density `ρ(ξ) = expNegInvGlue(1 − ξ)`:

* `ρ(ξ) > 0` for `ξ < 1`
* `ρ(ξ) = 0` for `ξ ≥ 1`
* `ContDiff` globally (flat across `ξ = 1`)

Normalize by the actual positive integral `Z = ∫₀¹ ρ`, set

```
F'(ξ) = ρ(ξ) / Z
F(ξ)  = ∫₀^ξ F'
G(ξ)  = Γ / (π aStar²) · F'(ξ)
```

Then `F(1) − F(0) = 1`. `F` may remain constant for `ξ ≥ 1`; only `F'` vanishes
outside the support. Support is in the normal disk / compact on the
quotient-circle × disk — **not** claimed on the unwrapped longitudinal ℝ domain.
-/

namespace SST.FiniteCore

open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Interval

/-- Unnormalized radial density `ρ(ξ) = expNegInvGlue(1 − ξ)`. -/
noncomputable def rubanFiniteCoreRho (ξ : ℝ) : ℝ :=
  expNegInvGlue (1 - ξ)

theorem rubanFiniteCoreRho_nonneg (ξ : ℝ) : 0 ≤ rubanFiniteCoreRho ξ :=
  expNegInvGlue.nonneg _

theorem rubanFiniteCoreRho_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ ξ) :
    rubanFiniteCoreRho ξ = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h)

theorem rubanFiniteCoreRho_pos_of_lt_one {ξ : ℝ} (h : ξ < 1) :
    0 < rubanFiniteCoreRho ξ :=
  expNegInvGlue.pos_of_pos (sub_pos.mpr h)

theorem rubanFiniteCoreRho_contDiff : ContDiff ℝ ∞ rubanFiniteCoreRho :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem rubanFiniteCoreRho_continuous : Continuous rubanFiniteCoreRho :=
  rubanFiniteCoreRho_contDiff.continuous

theorem rubanFiniteCoreRho_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable rubanFiniteCoreRho volume a b :=
  rubanFiniteCoreRho_continuous.intervalIntegrable a b

/-- Normalizing constant `Z = ∫₀¹ ρ(ξ) dξ`. -/
noncomputable def rubanFiniteCoreZ : ℝ :=
  ∫ ξ in (0 : ℝ)..(1 : ℝ), rubanFiniteCoreRho ξ

theorem rubanFiniteCoreZ_pos : 0 < rubanFiniteCoreZ :=
  intervalIntegral_pos_of_pos_on
    (rubanFiniteCoreRho_intervalIntegrable 0 1)
    (fun _ξ hξ => rubanFiniteCoreRho_pos_of_lt_one hξ.2)
    (by norm_num : (0 : ℝ) < 1)

theorem rubanFiniteCoreZ_ne_zero : rubanFiniteCoreZ ≠ 0 :=
  rubanFiniteCoreZ_pos.ne'

/-- Normalized density `F'(ξ) = ρ(ξ) / Z`. -/
noncomputable def rubanFiniteCoreFderiv (ξ : ℝ) : ℝ :=
  rubanFiniteCoreRho ξ / rubanFiniteCoreZ

theorem rubanFiniteCoreFderiv_nonneg (ξ : ℝ) : 0 ≤ rubanFiniteCoreFderiv ξ :=
  div_nonneg (rubanFiniteCoreRho_nonneg ξ) rubanFiniteCoreZ_pos.le

theorem rubanFiniteCoreFderiv_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ ξ) :
    rubanFiniteCoreFderiv ξ = 0 := by
  simp [rubanFiniteCoreFderiv, rubanFiniteCoreRho_eq_zero_of_one_le h]

theorem rubanFiniteCoreFderiv_pos_of_lt_one {ξ : ℝ} (h : ξ < 1) :
    0 < rubanFiniteCoreFderiv ξ :=
  div_pos (rubanFiniteCoreRho_pos_of_lt_one h) rubanFiniteCoreZ_pos

theorem rubanFiniteCoreFderiv_contDiff : ContDiff ℝ ∞ rubanFiniteCoreFderiv :=
  rubanFiniteCoreRho_contDiff.div_const _

theorem rubanFiniteCoreFderiv_continuous : Continuous rubanFiniteCoreFderiv :=
  rubanFiniteCoreFderiv_contDiff.continuous

theorem rubanFiniteCoreFderiv_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable rubanFiniteCoreFderiv volume a b :=
  rubanFiniteCoreFderiv_continuous.intervalIntegrable a b

/-- Cumulative profile `F(ξ) = ∫₀^ξ F'`. -/
noncomputable def rubanFiniteCoreF (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, rubanFiniteCoreFderiv s

theorem rubanFiniteCoreF_zero : rubanFiniteCoreF 0 = 0 := by
  simp [rubanFiniteCoreF]

theorem rubanFiniteCoreF_one : rubanFiniteCoreF 1 = 1 := by
  -- ∫₀¹ (ρ · Z⁻¹) = Z⁻¹ · ∫₀¹ ρ = Z⁻¹ · Z = 1
  have hfun :
      rubanFiniteCoreFderiv = fun s => rubanFiniteCoreZ⁻¹ * rubanFiniteCoreRho s := by
    funext s
    simp [rubanFiniteCoreFderiv, div_eq_inv_mul]
  have hmul :
      (∫ s in (0 : ℝ)..(1 : ℝ), rubanFiniteCoreFderiv s) =
        rubanFiniteCoreZ⁻¹ * ∫ s in (0 : ℝ)..(1 : ℝ), rubanFiniteCoreRho s := by
    rw [hfun]
    exact intervalIntegral.integral_const_mul (rubanFiniteCoreZ⁻¹) rubanFiniteCoreRho
  calc
    rubanFiniteCoreF 1 = ∫ s in (0 : ℝ)..(1 : ℝ), rubanFiniteCoreFderiv s := rfl
    _ = rubanFiniteCoreZ⁻¹ * rubanFiniteCoreZ := by rw [hmul, rubanFiniteCoreZ]
    _ = 1 := inv_mul_cancel₀ rubanFiniteCoreZ_ne_zero

theorem rubanFiniteCoreF_one_sub_zero : rubanFiniteCoreF 1 - rubanFiniteCoreF 0 = 1 := by
  simp [rubanFiniteCoreF_one, rubanFiniteCoreF_zero]

/-- For `ξ ≥ 1`, `F'` vanishes on `[1, ξ]`, so `F(ξ) = F(1) = 1`. -/
theorem rubanFiniteCoreF_eq_one_of_one_le {ξ : ℝ} (hξ : 1 ≤ ξ) :
    rubanFiniteCoreF ξ = 1 := by
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals
      (rubanFiniteCoreFderiv_intervalIntegrable 0 1)
      (rubanFiniteCoreFderiv_intervalIntegrable 1 ξ)
  have htail :
      (∫ s in (1 : ℝ)..ξ, rubanFiniteCoreFderiv s) = ∫ _s in (1 : ℝ)..ξ, (0 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    intro s hs
    have hsI : s ∈ uIcc (1 : ℝ) ξ := hs
    have : 1 ≤ s := (uIcc_of_le hξ ▸ hsI).1
    exact rubanFiniteCoreFderiv_eq_zero_of_one_le this
  have htail0 : (∫ s in (1 : ℝ)..ξ, rubanFiniteCoreFderiv s) = 0 := by
    rw [htail, intervalIntegral.integral_zero]
  calc
    rubanFiniteCoreF ξ = ∫ s in (0 : ℝ)..ξ, rubanFiniteCoreFderiv s := rfl
    _ = (∫ s in (0 : ℝ)..(1 : ℝ), rubanFiniteCoreFderiv s) +
          ∫ s in (1 : ℝ)..ξ, rubanFiniteCoreFderiv s := hadd.symm
    _ = rubanFiniteCoreF 1 + 0 := by simp [rubanFiniteCoreF, htail0]
    _ = 1 := by simp [rubanFiniteCoreF_one]

/-- Dimensionless radial coordinate `ξ = (u² + v²) / aStar²`. -/
noncomputable def rubanFiniteCoreXi (aStar u v : ℝ) : ℝ :=
  (u ^ 2 + v ^ 2) / aStar ^ 2

theorem rubanFiniteCoreXi_nonneg (aStar u v : ℝ) :
    0 ≤ rubanFiniteCoreXi aStar u v :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- Amplitude density `G(ξ) = Γ / (π aStar²) · F'(ξ)`. -/
noncomputable def rubanFiniteCoreG (Γ aStar ξ : ℝ) : ℝ :=
  Γ / (Real.pi * aStar ^ 2) * rubanFiniteCoreFderiv ξ

theorem rubanFiniteCoreG_eq_zero_of_one_le (Γ aStar : ℝ) {ξ : ℝ} (h : 1 ≤ ξ) :
    rubanFiniteCoreG Γ aStar ξ = 0 := by
  simp [rubanFiniteCoreG, rubanFiniteCoreFderiv_eq_zero_of_one_le h]

theorem rubanFiniteCoreG_contDiff_xi (Γ aStar : ℝ) :
    ContDiff ℝ ∞ (rubanFiniteCoreG Γ aStar) :=
  contDiff_const.mul rubanFiniteCoreFderiv_contDiff

/-- Profile evaluated in Cartesian normal coordinates `(u,v)`. -/
noncomputable def rubanFiniteCoreG_uv (Γ aStar u v : ℝ) : ℝ :=
  rubanFiniteCoreG Γ aStar (rubanFiniteCoreXi aStar u v)

theorem rubanFiniteCoreG_uv_eq_zero_outside
    {Γ aStar u v : ℝ} (ha : 0 < aStar)
    (h : aStar ^ 2 ≤ u ^ 2 + v ^ 2) :
    rubanFiniteCoreG_uv Γ aStar u v = 0 := by
  have hξ : 1 ≤ rubanFiniteCoreXi aStar u v := by
    have ha2 : 0 < aStar ^ 2 := pow_pos ha 2
    simp only [rubanFiniteCoreXi]
    rwa [le_div_iff₀ ha2, one_mul]
  exact rubanFiniteCoreG_eq_zero_of_one_le Γ aStar hξ

theorem rubanFiniteCoreG_uv_contDiff {Γ aStar : ℝ} (ha : aStar ≠ 0) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => rubanFiniteCoreG_uv Γ aStar p.1 p.2) := by
  have hξ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rubanFiniteCoreXi aStar p.1 p.2) := by
    unfold rubanFiniteCoreXi
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div
      (contDiff_const (c := aStar ^ 2)) fun _ => pow_ne_zero 2 ha
  exact (rubanFiniteCoreG_contDiff_xi Γ aStar).comp hξ

/-- Support note: compact support is claimed on the quotient-circle × disk, not on
unwrapped longitudinal ℝ. -/
def rubanFiniteCoreSupportNote : String :=
  "SUPPORT_ON_QUOTIENT_CIRCLE_TIMES_DISK; \
NOT_COMPACT_ON_UNWRAPPED_LONGITUDINAL_REAL_LINE"

theorem rubanFiniteCoreSupportNote_recorded :
    rubanFiniteCoreSupportNote =
      "SUPPORT_ON_QUOTIENT_CIRCLE_TIMES_DISK; \
NOT_COMPACT_ON_UNWRAPPED_LONGITUDINAL_REAL_LINE" :=
  rfl

end SST.FiniteCore
