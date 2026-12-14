import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import SST.FiniteCore.RubanLinking
import SST.FiniteCore.RubanMeridionalLinking
import SST.FiniteCore.RubanTwistedRibbon

/-!
# S1.6 — Gauss self-linking increment for twisted Ruban ribbons (RC6.3)

Normal-circle map `F(t, φ) = C(t) + ε (cos φ · N(t) + sin φ · B(t))`.  The twisted push-off
is the path `t ↦ F(t, m t)`.  A T013 homotopy in the covering plane `(t, φ)` (fixed endpoints
`(0,0)` and `(2π, 2π m)`) replaces it by a smooth flattened concatenation: native longitudinal
traversal `t ↦ F(t, 0)` followed by `m` signed meridional traversals `φ ↦ F(0, φ)`.
Reparametrization and integral additivity then split the Gauss integral:

`Lk(C, Y_m) = Lk(C, Y_0) + m · Lk(C, M_ε)`.

No linking value is assumed: `Lk(C, Y_0) = -6` is the native A008 push-off (RubanLinking) and
`Lk(C, M_ε) = 1` is S1.5.
-/

namespace SST.FiniteCore

open SST.ThinTube MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

noncomputable section

/-! ### Generic integral tools -/

/-- Smooth closed curve as a `Core` on `[0, 2π]`. -/
def smoothCore (Y : ℝ → Space) (hY : ContDiff ℝ ∞ Y) (hcl : Y 0 = Y (2 * Real.pi)) : Core :=
  mkCore Y (deriv Y) (fun t => (hY.differentiable (by simp) t).hasDerivAt)
    (hY.continuous_deriv (by simp)) 0 (2 * Real.pi) hcl

/-- Gauss kernel of the Ruban centerline against a curve `Y`. -/
def rubanKern (R0 b : ℝ) (Y : ℝ → Space) (τ σ : ℝ) : ℝ :=
  gk (rubanCenterline R0 b) (deriv (rubanCenterline R0 b)) Y (deriv Y) τ σ

/-- Gauss double integral of the Ruban centerline against `Y` over `[0,2π]²`. -/
def rubanLk (R0 b : ℝ) (Y : ℝ → Space) : ℝ :=
  ∫ τ in (0 : ℝ)..(2 * Real.pi), ∫ σ in (0 : ℝ)..(2 * Real.pi), rubanKern R0 b Y τ σ

theorem rubanCenterline_closed_core (R0 b : ℝ) :
    rubanCenterline R0 b 0 = rubanCenterline R0 b (2 * Real.pi) := by
  have := rubanCenterline_periodic R0 b 0
  rw [zero_add] at this
  exact this.symm

/-- The centerline as a `Core` on `[0, 2π]`. -/
def rubanCenterCore (R0 b : ℝ) : Core :=
  smoothCore (rubanCenterline R0 b) (rubanCenterline_contDiff R0 b)
    (rubanCenterline_closed_core R0 b)

theorem rubanKern_continuous {R0 b : ℝ} {Y : ℝ → Space} (hY : ContDiff ℝ ∞ Y)
    (hne : ∀ τ σ, rubanCenterline R0 b τ ≠ Y σ) :
    Continuous (fun p : ℝ × ℝ => rubanKern R0 b Y p.1 p.2) := by
  have hC := rubanCenterline_contDiff R0 b
  exact continuous_gk hC.continuous (hC.continuous_deriv (by simp)) hY.continuous
    (hY.continuous_deriv (by simp)) hne

/-- Gauss linking of two smooth closed curves is the explicit double integral. -/
theorem gaussLinking_rubanCenterCore_smoothCore {R0 b : ℝ} {Y : ℝ → Space}
    (hY : ContDiff ℝ ∞ Y) (hcl : Y 0 = Y (2 * Real.pi))
    (hne : ∀ τ σ, rubanCenterline R0 b τ ≠ Y σ) :
    gaussLinking (rubanCenterCore R0 b) (smoothCore Y hY hcl) = rubanLk R0 b Y := by
  unfold rubanCenterCore smoothCore rubanLk rubanKern
  exact gaussLinking_mkCore (fun s _ t _ => hne _ _)

/-- Change of variables in the inner Gauss integral under a `C¹` reparametrization. -/
theorem rubanKern_integral_reparam {R0 b : ℝ} {Y Z : ℝ → Space} {ρ ρ' : ℝ → ℝ}
    {τ c d : ℝ}
    (hk : Continuous (fun σ => rubanKern R0 b Z τ σ))
    (hρ : ∀ σ, HasDerivAt ρ (ρ' σ) σ) (hρ' : Continuous ρ')
    (hY : ∀ σ ∈ [[c, d]], Y σ = Z (ρ σ))
    (hY' : ∀ σ ∈ [[c, d]], deriv Y σ = ρ' σ • deriv Z (ρ σ)) :
    (∫ σ in c..d, rubanKern R0 b Y τ σ) = ∫ σ in ρ c..ρ d, rubanKern R0 b Z τ σ := by
  have hcongr : (∫ σ in c..d, rubanKern R0 b Y τ σ) =
      ∫ σ in c..d, (fun x => rubanKern R0 b Z τ x) (ρ σ) * ρ' σ := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only [rubanKern, gk, hY σ hσ, hY' σ hσ, gaussKernel_smul_right]
    ring
  rw [hcongr]
  exact intervalIntegral.integral_comp_mul_deriv (fun x _ => hρ x) hρ'.continuousOn hk

/-- Periodic integral over `m` periods. -/
theorem integral_periodic_int_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (m : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi * m), f x) = m * ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  have h := hp.intervalIntegral_add_zsmul_eq m 0 (fun s t => hf.intervalIntegrable s t)
  simp only [zero_add, zsmul_eq_mul] at h
  rw [show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring]
  exact h

theorem deriv_periodic_of_periodic {Y : ℝ → Space} {p : ℝ} (hp : Function.Periodic Y p) :
    Function.Periodic (deriv Y) p := by
  intro x
  have h : (fun y => Y (y + p)) = Y := funext hp
  have := deriv_comp_add_const (f := Y) (a := p) (x := x)
  rw [h] at this
  exact this.symm

/-! ### The normal-circle map -/

/-- `F(t, φ) = C(t) + ε (cos φ · N(t) + sin φ · B(t))`. -/
def rubanNormalCircle (R0 b ε t φ : ℝ) : Space :=
  rubanCenterline R0 b t + ε • rotatedNormal (rubanTorusNormal t) (rubanBinormal R0 b t) φ

theorem rubanNormalCircle_contDiff {R0 b ε : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => rubanNormalCircle R0 b ε p.1 p.2) := by
  have hC : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rubanCenterline R0 b p.1) :=
    (rubanCenterline_contDiff R0 b).comp contDiff_fst
  have hN : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rubanTorusNormal p.1) :=
    rubanTorusNormal_contDiff.comp contDiff_fst
  have hB : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rubanBinormal R0 b p.1) :=
    (rubanBinormal_contDiff_of_abs hR0 hb).comp contDiff_fst
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.2) := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin p.2) := Real.contDiff_sin.comp contDiff_snd
  unfold rubanNormalCircle rotatedNormal
  exact hC.add (((hc.smul hN).add (hs.smul hB)).const_smul ε)

theorem rubanNormalCircle_periodic_t (R0 b ε φ t : ℝ) :
    rubanNormalCircle R0 b ε (t + 2 * Real.pi) φ = rubanNormalCircle R0 b ε t φ := by
  simp only [rubanNormalCircle, rubanCenterline_periodic R0 b t, rubanTorusNormal_periodic,
    rubanBinormal_periodic]

theorem rubanNormalCircle_periodic_phi (R0 b ε t φ : ℝ) :
    rubanNormalCircle R0 b ε t (φ + 2 * Real.pi) = rubanNormalCircle R0 b ε t φ := by
  simp only [rubanNormalCircle, rotatedNormal, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The twisted push-off positions are the normal-circle map on the line `φ = m t`. -/
theorem rubanNormalCircle_line (R0 b ε : ℝ) (m : ℤ) (t : ℝ) :
    rubanNormalCircle R0 b ε t ((m : ℝ) * t) =
      rubanCenterline R0 b t + ε • rubanTwistedNormal_angular R0 b m t := by
  simp only [rubanNormalCircle, rotatedNormal, rubanTwistedNormal_angular,
    rubanAngularWindingPhase_eq_mul]

/-- The centerline never meets any normal-circle point of admissible width. -/
theorem rubanCenterline_ne_normalCircle {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) (τ t φ : ℝ) :
    rubanCenterline R0 b τ ≠ rubanNormalCircle R0 b ε t φ := by
  intro hEq
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  set n : EulerSpace3 := ε • rotatedNormal (rubanTorusNormal t) (rubanBinormal R0 b t) φ with hn
  have hnorm : ‖n‖ = ε := by
    rw [hn, norm_smul, rotatedNormal_unit (rubanTorusNormal_norm t) (rubanBinormal_norm hR0 hb)
      rubanBinormal_orthogonal_normal, Real.norm_of_nonneg hε.le, mul_one]
  have horth : ⟪n, rubanVelocity R0 b t⟫_ℝ = 0 := by
    have hT := rotatedNormal_orthogonal_tangent (χ := φ)
      (rubanUnitTangent_orthogonal_normal hR0 hb) (rubanBinormal_orthogonal_tangent (R0 := R0) (b := b) (t := t))
    have hpos : 0 < R0 * rubanSpeedFactor b t :=
      mul_pos hR0 (rubanSpeedFactor_pos hb0.le hb1)
    have hV : ⟪rubanVelocity R0 b t,
        rotatedNormal (rubanTorusNormal t) (rubanBinormal R0 b t) φ⟫_ℝ = 0 := by
      have h' : (R0 * rubanSpeedFactor b t)⁻¹ *
          ⟪rubanVelocity R0 b t,
            rotatedNormal (rubanTorusNormal t) (rubanBinormal R0 b t) φ⟫_ℝ = 0 := by
        simpa [rubanUnitTangent, real_inner_smul_left] using hT
      exact (mul_eq_zero.mp h').resolve_left (inv_ne_zero hpos.ne')
    rw [hn, real_inner_smul_left, real_inner_comm, hV, mul_zero]
  have hlt : ‖n‖ < rubanSafeRadius R0 b := by rwa [hnorm]
  obtain ⟨τ', hτ', hτeq⟩ := exists_rep_Ioc_at (rubanCenterline_periodic R0 b) (t - Real.pi) τ
  have hEq' : rubanCenterline R0 b τ' = rubanCenterline R0 b t + n := by
    rw [hτeq]; exact hEq
  by_cases h0 : τ' = t
  · rw [h0] at hEq'
    have : n = 0 := by simpa using hEq'.symm
    rw [this, norm_zero] at hnorm
    exact hε.ne hnorm
  · have hd : |t - τ'| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hτ'.1, hτ'.2]
    have hnear := rubanNormal_all_nearest_point (R0 := R0) (b := b) (s := t) (t := τ')
      (n := n) hR0 hb0 hb1 horth hlt (Ne.symm h0) (d := |t - τ'|) rfl hd
    rw [← hEq', sub_self, norm_zero] at hnear
    nlinarith [sq_nonneg ‖n‖, hnorm, hε]

/-! ### T013 homotopy of smooth closed curves in the complement of the centerline -/

/-- T013: a smooth family of closed curves avoiding the centerline has constant Gauss integral. -/
theorem rubanLk_family_eq {R0 b : ℝ} (Ψ : ℝ → ℝ → Space)
    (hΨ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Ψ q.1 q.2))
    (hcl : ∀ μ, Ψ μ 0 = Ψ μ (2 * Real.pi))
    (hne : ∀ μ τ σ, rubanCenterline R0 b τ ≠ Ψ μ σ) (μ₀ μ₁ : ℝ) :
    rubanLk R0 b (Ψ μ₁) = rubanLk R0 b (Ψ μ₀) := by
  have hΨμ : ∀ μ, ContDiff ℝ ∞ (Ψ μ) := fun μ => hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hC := rubanCenterline_contDiff R0 b
  have hmain := gaussLinking_eq_of_family
    (Φ := fun _ => rubanCenterline R0 b) (Φ' := fun _ => deriv (rubanCenterline R0 b))
    (Ψ := Ψ) (Ψ' := fun μ => deriv (Ψ μ))
    (hd := fun _ t => (hC.differentiable (by simp) t).hasDerivAt)
    (hc := fun _ => hC.continuous_deriv (by simp))
    (he := fun μ t => ((hΨμ μ).differentiable (by simp) t).hasDerivAt)
    (hc' := fun μ => (hΨμ μ).continuous_deriv (by simp))
    (a := 0) (b := 2 * Real.pi) (c := 0) (d := 2 * Real.pi)
    (hcl := fun _ => rubanCenterline_closed_core R0 b) (hcl' := hcl)
    (hC.of_le (by simp) |>.comp contDiff_snd) (hΨ.of_le (by simp))
    (times := Set.univ) isOpen_univ isPreconnected_univ
    (fun μ _ s _ t _ => hne μ _ _) (Set.mem_univ μ₀) (Set.mem_univ μ₁)
  have e0 := gaussLinking_rubanCenterCore_smoothCore (hΨμ μ₀) (hcl μ₀) (hne μ₀)
  have e1 := gaussLinking_rubanCenterCore_smoothCore (hΨμ μ₁) (hcl μ₁) (hne μ₁)
  rw [← e0, ← e1]
  exact hmain

theorem rubanNormalCircle_closed (R0 b ε : ℝ) (m : ℤ) :
    rubanNormalCircle R0 b ε (2 * Real.pi) (2 * Real.pi * m) = rubanNormalCircle R0 b ε 0 0 := by
  have h1 := rubanNormalCircle_periodic_t R0 b ε (2 * Real.pi * m) 0
  rw [zero_add] at h1
  rw [h1]
  have hper : Function.Periodic (fun φ => rubanNormalCircle R0 b ε 0 φ) (2 * Real.pi) :=
    fun φ => rubanNormalCircle_periodic_phi R0 b ε 0 φ
  have h2 := (hper.int_mul m) 0
  simp only [zero_add] at h2
  rw [show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring]
  exact h2

/-- Two smooth paths in the covering plane `(t, φ)` with the same endpoints give the same
Gauss integral (T013 along the straight-line homotopy). -/
theorem rubanLk_path_homotopy {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) (m : ℤ)
    {x0 y0 x1 y1 : ℝ → ℝ} (hx0 : ContDiff ℝ ∞ x0) (hy0 : ContDiff ℝ ∞ y0)
    (hx1 : ContDiff ℝ ∞ x1) (hy1 : ContDiff ℝ ∞ y1)
    (hx0z : x0 0 = 0) (hy0z : y0 0 = 0) (hx1z : x1 0 = 0) (hy1z : y1 0 = 0)
    (hx0e : x0 (2 * Real.pi) = 2 * Real.pi) (hy0e : y0 (2 * Real.pi) = 2 * Real.pi * m)
    (hx1e : x1 (2 * Real.pi) = 2 * Real.pi) (hy1e : y1 (2 * Real.pi) = 2 * Real.pi * m) :
    rubanLk R0 b (fun t => rubanNormalCircle R0 b ε (x1 t) (y1 t)) =
      rubanLk R0 b (fun t => rubanNormalCircle R0 b ε (x0 t) (y0 t)) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  let Ψ : ℝ → ℝ → Space := fun μ t =>
    rubanNormalCircle R0 b ε ((1 - μ) * x0 t + μ * x1 t) ((1 - μ) * y0 t + μ * y1 t)
  have hΨ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Ψ q.1 q.2) := by
    have hX : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (1 - q.1) * x0 q.2 + q.1 * x1 q.2) :=
      ((contDiff_const.sub contDiff_fst).mul (hx0.comp contDiff_snd)).add
        (contDiff_fst.mul (hx1.comp contDiff_snd))
    have hY : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (1 - q.1) * y0 q.2 + q.1 * y1 q.2) :=
      ((contDiff_const.sub contDiff_fst).mul (hy0.comp contDiff_snd)).add
        (contDiff_fst.mul (hy1.comp contDiff_snd))
    have hcomp : ContDiff ℝ ∞ ((fun p : ℝ × ℝ => rubanNormalCircle R0 b ε p.1 p.2) ∘
        (fun q : ℝ × ℝ => ((1 - q.1) * x0 q.2 + q.1 * x1 q.2,
          (1 - q.1) * y0 q.2 + q.1 * y1 q.2))) :=
      (rubanNormalCircle_contDiff (ε := ε) hR0 hb).comp (hX.prodMk hY)
    exact hcomp
  have hcl : ∀ μ, Ψ μ 0 = Ψ μ (2 * Real.pi) := by
    intro μ
    simp only [Ψ, hx0z, hx1z, hy0z, hy1z, hx0e, hx1e, hy0e, hy1e]
    rw [show (1 - μ) * (2 * Real.pi) + μ * (2 * Real.pi) = 2 * Real.pi by ring,
      show (1 - μ) * (2 * Real.pi * (m : ℝ)) + μ * (2 * Real.pi * (m : ℝ)) =
        2 * Real.pi * (m : ℝ) by ring, rubanNormalCircle_closed]
    simp
  have hne : ∀ μ τ σ, rubanCenterline R0 b τ ≠ Ψ μ σ := fun μ τ σ =>
    rubanCenterline_ne_normalCircle hR0 hb0 hb1 hε hεsafe τ _ _
  have h := rubanLk_family_eq Ψ hΨ hcl hne 0 1
  have e1 : Ψ 1 = fun t => rubanNormalCircle R0 b ε (x1 t) (y1 t) := by
    funext t; simp [Ψ]
  have e0 : Ψ 0 = fun t => rubanNormalCircle R0 b ε (x0 t) (y0 t) := by
    funext t; simp [Ψ]
  rw [e1, e0] at h
  exact h

/-! ### Flattened L-path: longitude first, then `m` meridional traversals -/

/-- Longitudinal phase: `0 → 2π` on `[0, 2π/3]`, constant `2π` afterwards. -/
def rubanR1 (σ : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition (3 * σ / (2 * Real.pi))

/-- Meridional phase: constant `0` up to `4π/3`, then `0 → 2π m` on `[4π/3, 2π]`. -/
def rubanR2 (m : ℤ) (σ : ℝ) : ℝ :=
  2 * Real.pi * m * Real.smoothTransition (3 * σ / (2 * Real.pi) - 2)

private theorem contDiff_arg : ContDiff ℝ ∞ (fun σ : ℝ => 3 * σ / (2 * Real.pi)) :=
  (contDiff_const.mul contDiff_id).div_const _

theorem rubanR1_contDiff : ContDiff ℝ ∞ rubanR1 := by
  unfold rubanR1
  exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_arg)

theorem rubanR2_contDiff (m : ℤ) : ContDiff ℝ ∞ (rubanR2 m) := by
  unfold rubanR2
  exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_arg.sub contDiff_const))

theorem rubanR1_zero : rubanR1 0 = 0 := by
  simp [rubanR1]

theorem rubanR1_of_ge {σ : ℝ} (h : 2 * Real.pi / 3 ≤ σ) : rubanR1 σ = 2 * Real.pi := by
  unfold rubanR1
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem rubanR2_of_le (m : ℤ) {σ : ℝ} (h : σ ≤ 4 * Real.pi / 3) : rubanR2 m σ = 0 := by
  unfold rubanR2
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, div_le_iff₀ (by positivity)]
  linarith

theorem rubanR2_two_pi (m : ℤ) : rubanR2 m (2 * Real.pi) = 2 * Real.pi * m := by
  unfold rubanR2
  have : 3 * (2 * Real.pi) / (2 * Real.pi) - 2 = 1 := by
    field_simp
    norm_num
  rw [this, Real.smoothTransition.one, mul_one]

theorem rubanR1_two_pi : rubanR1 (2 * Real.pi) = 2 * Real.pi :=
  rubanR1_of_ge (by linarith [Real.pi_pos])

theorem rubanR2_zero (m : ℤ) : rubanR2 m 0 = 0 :=
  rubanR2_of_le m (by linarith [Real.pi_pos])

theorem rubanNormalCircle_comp_contDiff {R0 b ε : ℝ} (hR0 : 0 < R0) (hb : |b| < 1)
    {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun t => rubanNormalCircle R0 b ε (x t) (y t)) := by
  have hcomp : ContDiff ℝ ∞ ((fun p : ℝ × ℝ => rubanNormalCircle R0 b ε p.1 p.2) ∘
      (fun t : ℝ => (x t, y t))) :=
    (rubanNormalCircle_contDiff (ε := ε) hR0 hb).comp (hx.prodMk hy)
  exact hcomp

/-- Splitting of the Gauss integral over the flattened L-path:
`Lk(C, Y_L) = Lk(C, F(·,0)) + m · Lk(C, F(0,·))`. -/
theorem rubanLk_L_path {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) (m : ℤ) :
    rubanLk R0 b (fun t => rubanNormalCircle R0 b ε (rubanR1 t) (rubanR2 m t)) =
      rubanLk R0 b (fun t => rubanNormalCircle R0 b ε t 0) +
        m * rubanLk R0 b (fun φ => rubanNormalCircle R0 b ε 0 φ) := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hpi := Real.pi_pos
  set F : ℝ → ℝ → Space := rubanNormalCircle R0 b ε with hFdef
  set Z : ℝ → Space := fun t => F t 0 with hZdef
  set V : ℝ → Space := fun φ => F 0 φ with hVdef
  set YL : ℝ → Space := fun t => F (rubanR1 t) (rubanR2 m t) with hYLdef
  have hZs : ContDiff ℝ ∞ Z :=
    rubanNormalCircle_comp_contDiff (ε := ε) hR0 hb contDiff_id contDiff_const
  have hVs : ContDiff ℝ ∞ V :=
    rubanNormalCircle_comp_contDiff (ε := ε) hR0 hb contDiff_const contDiff_id
  have hYs : ContDiff ℝ ∞ YL :=
    rubanNormalCircle_comp_contDiff (ε := ε) hR0 hb rubanR1_contDiff (rubanR2_contDiff m)
  have hne : ∀ (Y : ℝ → Space), (∀ σ, ∃ t φ, Y σ = F t φ) →
      ∀ τ σ, rubanCenterline R0 b τ ≠ Y σ := by
    intro Y hY τ σ
    obtain ⟨t, φ, h⟩ := hY σ
    rw [h]
    exact rubanCenterline_ne_normalCircle hR0 hb0 hb1 hε hεsafe τ t φ
  have hneZ := hne Z (fun σ => ⟨σ, 0, rfl⟩)
  have hneV := hne V (fun σ => ⟨0, σ, rfl⟩)
  have hneY := hne YL (fun σ => ⟨_, _, rfl⟩)
  have hkZ := rubanKern_continuous hZs hneZ
  have hkV := rubanKern_continuous hVs hneV
  have hkY := rubanKern_continuous hYs hneY
  have hrow : ∀ (Y : ℝ → Space) (hk : Continuous (fun p : ℝ × ℝ => rubanKern R0 b Y p.1 p.2))
      (c d : ℝ), Continuous (fun τ => ∫ σ in c..d, rubanKern R0 b Y τ σ) := fun Y hk c d =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ σ => rubanKern R0 b Y τ σ) hk c d
  have hcol : ∀ (Y : ℝ → Space) (hk : Continuous (fun p : ℝ × ℝ => rubanKern R0 b Y p.1 p.2))
      (τ : ℝ), Continuous (fun σ => rubanKern R0 b Y τ σ) := by
    intro Y hk τ
    exact Continuous.uncurry_left τ (f := fun τ σ => rubanKern R0 b Y τ σ) hk
  -- derivative identities for the L-path
  have hR1d : ∀ σ, HasDerivAt rubanR1 (deriv rubanR1 σ) σ := fun σ =>
    (rubanR1_contDiff.differentiable (by simp) σ).hasDerivAt
  have hR2d : ∀ σ, HasDerivAt (rubanR2 m) (deriv (rubanR2 m) σ) σ := fun σ =>
    ((rubanR2_contDiff m).differentiable (by simp) σ).hasDerivAt
  have hDerivA : ∀ σ, σ < 4 * Real.pi / 3 →
      deriv YL σ = deriv rubanR1 σ • deriv Z (rubanR1 σ) := by
    intro σ hσ
    have hev : YL =ᶠ[nhds σ] (Z ∘ rubanR1) := by
      filter_upwards [Iio_mem_nhds hσ] with s hs
      simp only [hYLdef, hZdef, Function.comp_apply, rubanR2_of_le m (le_of_lt hs)]
    rw [hev.deriv_eq]
    exact (((hZs.differentiable (by simp) (rubanR1 σ)).hasDerivAt).scomp σ (hR1d σ)).deriv
  have hDerivB : ∀ σ, 2 * Real.pi / 3 < σ →
      deriv YL σ = deriv (rubanR2 m) σ • deriv V (rubanR2 m σ) := by
    intro σ hσ
    have hev : YL =ᶠ[nhds σ] (V ∘ rubanR2 m) := by
      filter_upwards [Ioi_mem_nhds hσ] with s hs
      simp only [hYLdef, hVdef, Function.comp_apply, rubanR1_of_ge (le_of_lt hs), hFdef]
      have h := rubanNormalCircle_periodic_t R0 b ε (rubanR2 m s) 0
      rwa [zero_add] at h
    rw [hev.deriv_eq]
    exact (((hVs.differentiable (by simp) (rubanR2 m σ)).hasDerivAt).scomp σ (hR2d σ)).deriv
  -- first half: longitude
  have hHalf1 : ∀ τ, (∫ σ in (0 : ℝ)..Real.pi, rubanKern R0 b YL τ σ) =
      ∫ σ in (0 : ℝ)..(2 * Real.pi), rubanKern R0 b Z τ σ := by
    intro τ
    have h := rubanKern_integral_reparam (R0 := R0) (b := b) (Y := YL) (Z := Z)
      (ρ := rubanR1) (ρ' := deriv rubanR1) (τ := τ) (c := 0) (d := Real.pi)
      (hcol Z hkZ τ) hR1d (rubanR1_contDiff.continuous_deriv (by simp))
      (fun σ hσ => by
        rw [Set.uIcc_of_le hpi.le] at hσ
        simp only [hYLdef, hZdef, rubanR2_of_le m (by linarith [hσ.2] : σ ≤ 4 * Real.pi / 3)])
      (fun σ hσ => by
        rw [Set.uIcc_of_le hpi.le] at hσ
        exact hDerivA σ (by linarith [hσ.2]))
    rw [h, rubanR1_zero, rubanR1_of_ge (by linarith : 2 * Real.pi / 3 ≤ Real.pi)]
  -- second half: `m` meridional traversals
  have hHalf2 : ∀ τ, (∫ σ in Real.pi..(2 * Real.pi), rubanKern R0 b YL τ σ) =
      ∫ σ in (0 : ℝ)..(2 * Real.pi * m), rubanKern R0 b V τ σ := by
    intro τ
    have h := rubanKern_integral_reparam (R0 := R0) (b := b) (Y := YL) (Z := V)
      (ρ := rubanR2 m) (ρ' := deriv (rubanR2 m)) (τ := τ) (c := Real.pi) (d := 2 * Real.pi)
      (hcol V hkV τ) hR2d ((rubanR2_contDiff m).continuous_deriv (by simp))
      (fun σ hσ => by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        have h1 := hDerivB σ (by linarith [hσ.1])
        have hev : YL σ = V (rubanR2 m σ) := by
          simp only [hYLdef, hVdef, rubanR1_of_ge (by linarith [hσ.1] : 2 * Real.pi / 3 ≤ σ), hFdef]
          have h := rubanNormalCircle_periodic_t R0 b ε (rubanR2 m σ) 0
          rwa [zero_add] at h
        exact hev)
      (fun σ hσ => by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        exact hDerivB σ (by linarith [hσ.1]))
    rw [h, rubanR2_two_pi]
    have h0 : rubanR2 m Real.pi = 0 := rubanR2_of_le m (by linarith)
    rw [h0]
  -- periodicity of the meridional kernel
  have hVper : Function.Periodic V (2 * Real.pi) := fun φ =>
    rubanNormalCircle_periodic_phi R0 b ε 0 φ
  have hkVper : ∀ τ, Function.Periodic (fun σ => rubanKern R0 b V τ σ) (2 * Real.pi) := by
    intro τ σ
    simp only [rubanKern, gk, hVper σ, deriv_periodic_of_periodic hVper σ]
  have hHalf2' : ∀ τ, (∫ σ in Real.pi..(2 * Real.pi), rubanKern R0 b YL τ σ) =
      m * ∫ σ in (0 : ℝ)..(2 * Real.pi), rubanKern R0 b V τ σ := fun τ =>
    (hHalf2 τ).trans (integral_periodic_int_mul (hcol V hkV τ) (hkVper τ) m)
  -- assemble
  unfold rubanLk
  have hsplit : ∀ τ, (∫ σ in (0 : ℝ)..(2 * Real.pi), rubanKern R0 b YL τ σ) =
      (∫ σ in (0 : ℝ)..(2 * Real.pi), rubanKern R0 b Z τ σ) +
        m * ∫ σ in (0 : ℝ)..(2 * Real.pi), rubanKern R0 b V τ σ := by
    intro τ
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
      ((hcol YL hkY τ).intervalIntegrable _ _) ((hcol YL hkY τ).intervalIntegrable _ _),
      hHalf1 τ, hHalf2' τ]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add ((hrow Z hkZ 0 (2 * Real.pi)).intervalIntegrable _ _)
    (((hrow V hkV 0 (2 * Real.pi)).const_mul (m : ℝ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

/-! ### Meridian, native longitude and the endpoint -/

theorem rubanTorusNormal_zero : rubanTorusNormal 0 = vec3 1 0 0 := by
  change (Real.cos (3 * 0) * Real.cos (2 * 0)) • Hopf.e0 +
    (Real.cos (3 * 0) * Real.sin (2 * 0)) • Hopf.e1 + Real.sin (3 * 0) • Hopf.e2 = vec3 1 0 0
  simp [vec3]

theorem rubanBinormal_zero {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) :
    rubanBinormal R0 b 0 = vec3 0 (rubanB0y b) (rubanB0z b) := by
  have hsf : rubanSpeedFactor b 0 = rubanB0norm b := by
    unfold rubanSpeedFactor rubanSpeedSq rubanB0norm
    congr 1
    simp
  have hn := (rubanB0norm_pos hb0).ne'
  unfold rubanBinormal rubanUnitTangent
  rw [rubanTorusNormal_zero, rubanVelocity_zero, hsf]
  apply eq_of_ofLp_eq
  rw [euclidCross_ofLp]
  ext i
  fin_cases i <;> simp [cross_apply, vec3, Hopf.e0, Hopf.e1, Hopf.e2, rubanB0y, rubanB0z] <;>
    field_simp

theorem rubanNormalCircle_zero_eq {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (φ : ℝ) :
    rubanNormalCircle R0 b ε 0 φ =
      vec3 (R0 * (1 + b) + ε * Real.cos φ) (ε * rubanB0y b * Real.sin φ)
        (ε * rubanB0z b * Real.sin φ) := by
  unfold rubanNormalCircle rotatedNormal
  rw [rubanCenterline_zero, rubanTorusNormal_zero, rubanBinormal_zero hR0 hb0, vec3_smul,
    vec3_smul, vec3_add, vec3_smul, vec3_add]
  exact vec3_eq_iff.mpr ⟨by ring, by ring, by ring⟩

/-- The meridional Gauss integral: Lk(C, F(0,·)) = 1. -/
theorem rubanLk_meridian_eq_one {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    rubanLk R0 b (fun φ => rubanNormalCircle R0 b ε 0 φ) = 1 := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hVs : ContDiff ℝ ∞ (fun φ => rubanNormalCircle R0 b ε 0 φ) :=
    rubanNormalCircle_comp_contDiff (ε := ε) hR0 hb contDiff_const contDiff_id
  have hcl : (fun φ => rubanNormalCircle R0 b ε 0 φ) 0 =
      (fun φ => rubanNormalCircle R0 b ε 0 φ) (2 * Real.pi) :=
    (rubanNormalCircle_periodic_phi R0 b ε 0 0).symm.trans (by rw [zero_add])
  have hne : ∀ τ σ, rubanCenterline R0 b τ ≠ (fun φ => rubanNormalCircle R0 b ε 0 φ) σ :=
    fun τ σ => rubanCenterline_ne_normalCircle hR0 hb0 hb1 hε hεsafe τ 0 σ
  have hVm : ∀ s, rubanNormalCircle R0 b ε 0 (2 * Real.pi * s) =
      merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b) s := by
    intro s
    rw [rubanNormalCircle_zero_eq hR0 hb0]
    rfl
  have hder : ∀ s, (2 * Real.pi) • deriv (fun φ => rubanNormalCircle R0 b ε 0 φ) (2 * Real.pi * s) =
      meridVel3 ε (rubanB0y b) (rubanB0z b) s := by
    intro s
    have h1 : HasDerivAt (fun s => rubanNormalCircle R0 b ε 0 (2 * Real.pi * s))
        ((2 * Real.pi) • deriv (fun φ => rubanNormalCircle R0 b ε 0 φ) (2 * Real.pi * s)) s := by
      have hh : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
      exact ((hVs.differentiable (by simp) _).hasDerivAt).scomp s hh
    have h2 : HasDerivAt (fun s => rubanNormalCircle R0 b ε 0 (2 * Real.pi * s))
        (meridVel3 ε (rubanB0y b) (rubanB0z b) s) s := by
      rw [show (fun s => rubanNormalCircle R0 b ε 0 (2 * Real.pi * s)) =
        merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b) from funext hVm]
      exact hasDerivAt_merid3 _ _ _ _ _
    exact h1.unique h2
  rw [← gaussLinking_rubanCenterCore_smoothCore hVs hcl hne,
    ← rubanMeridian_linking_eq_one hR0 hb0 hb1 hε hεsafe]
  apply gaussLinking_congr
  · funext s
    show rubanCenterline R0 b (0 + (2 * Real.pi - 0) * s) = rubanCenterline R0 b (2 * Real.pi * s)
    congr 1; ring
  · funext s
    show (2 * Real.pi - 0) • deriv (rubanCenterline R0 b) (0 + (2 * Real.pi - 0) * s) =
      (2 * Real.pi) • deriv (rubanCenterline R0 b) (2 * Real.pi * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring, sub_zero]
  · funext s
    show rubanNormalCircle R0 b ε 0 (0 + (2 * Real.pi - 0) * s) =
      merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b) (0 + (1 - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring, hVm]
    congr 1; ring
  · funext s
    show (2 * Real.pi - 0) • deriv (fun φ => rubanNormalCircle R0 b ε 0 φ)
        (0 + (2 * Real.pi - 0) * s) =
      (1 - 0 : ℝ) • meridVel3 ε (rubanB0y b) (rubanB0z b) (0 + (1 - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring, sub_zero,
      show (0 : ℝ) + (1 - 0) * s = s by ring, hder, sub_zero, one_smul]


/-- Gauss self-linking of a ribbon whose fields are 2π-scaled lifts of C and N
is the explicit double integral of the push-off curve C + ε N. -/
theorem ribbon_pushOff_linking_eq_rubanLk {R0 b ε : ℝ} (R : Ribbon) (N : ℝ → Space)
    (hN : ContDiff ℝ ∞ N)
    (hCp : ∀ s, R.core.position s = rubanCenterline R0 b (2 * Real.pi * s))
    (hCt : ∀ s, R.core.tangent s =
      (2 * Real.pi) • deriv (rubanCenterline R0 b) (2 * Real.pi * s))
    (hNp : ∀ s, R.normal.position s = N (2 * Real.pi * s))
    (hNt : ∀ s, R.normal.tangent s = (2 * Real.pi) • deriv N (2 * Real.pi * s))
    (hne : ∀ τ σ, rubanCenterline R0 b τ ≠ rubanCenterline R0 b σ + ε • N σ) :
    gaussLinking R.core (R.pushOff ε) =
      rubanLk R0 b (fun t => rubanCenterline R0 b t + ε • N t) := by
  have hC := rubanCenterline_contDiff R0 b
  have hY : ContDiff ℝ ∞ (fun t => rubanCenterline R0 b t + ε • N t) :=
    hC.add (hN.const_smul ε)
  have hNcl : N 0 = N (2 * Real.pi) := by
    have h := R.normal.closed
    rw [hNp, hNp] at h
    simpa using h
  have hcl : (fun t => rubanCenterline R0 b t + ε • N t) 0 =
      (fun t => rubanCenterline R0 b t + ε • N t) (2 * Real.pi) := by
    show rubanCenterline R0 b 0 + ε • N 0 = rubanCenterline R0 b (2 * Real.pi) + ε • N (2 * Real.pi)
    rw [rubanCenterline_closed_core R0 b, hNcl]
  have hderiv : ∀ t, deriv (fun t => rubanCenterline R0 b t + ε • N t) t =
      deriv (rubanCenterline R0 b) t + ε • deriv N t := fun t =>
    (((hC.differentiable (by simp) t).hasDerivAt).add
      (((hN.differentiable (by simp) t).hasDerivAt).const_smul ε)).deriv
  rw [← gaussLinking_rubanCenterCore_smoothCore hY hcl hne]
  apply gaussLinking_congr
  · funext s
    rw [hCp s]
    show _ = rubanCenterline R0 b (0 + (2 * Real.pi - 0) * s)
    congr 1; ring
  · funext s
    rw [hCt s]
    show _ = (2 * Real.pi - 0) • deriv (rubanCenterline R0 b) (0 + (2 * Real.pi - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring, sub_zero]
  · funext s
    show R.core.position s + ε • R.normal.position s = _
    rw [hCp s, hNp s]
    show _ = rubanCenterline R0 b (0 + (2 * Real.pi - 0) * s) +
      ε • N (0 + (2 * Real.pi - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring]
  · funext s
    show R.core.tangent s + ε • R.normal.tangent s = _
    rw [hCt s, hNt s]
    show _ = (2 * Real.pi - 0) • deriv (fun t => rubanCenterline R0 b t + ε • N t)
      (0 + (2 * Real.pi - 0) * s)
    rw [show (0 : ℝ) + (2 * Real.pi - 0) * s = 2 * Real.pi * s by ring, sub_zero, hderiv,
      smul_add, smul_comm]

theorem rubanNormalCircle_phi_zero (R0 b ε t : ℝ) :
    rubanNormalCircle R0 b ε t 0 = rubanCenterline R0 b t + ε • rubanTorusNormal t := by
  simp [rubanNormalCircle, rotatedNormal]

/-- Native longitude: Lk(C, F(·,0)) = -6 (A008 reference push-off). -/
theorem rubanLk_native_eq_neg_six {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    rubanLk R0 b (fun t => rubanNormalCircle R0 b ε t 0) = -6 := by
  have hbAbs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hWidth : ε < R0 * (1 - b) := by
    have hq := rubanSafeRadius_le_quad (R0 := R0) (b := b) hR0.le
    have h1 : 0 < 1 - b := sub_pos.mpr hb1
    have h2 : R0 * ((1 - b) ^ 2 / 10) < R0 * (1 - b) := by
      apply mul_lt_mul_of_pos_left _ hR0
      nlinarith
    linarith
  have hne : ∀ τ σ, rubanCenterline R0 b τ ≠ rubanCenterline R0 b σ + ε • rubanTorusNormal σ := by
    intro τ σ
    rw [← rubanNormalCircle_phi_zero]
    exact rubanCenterline_ne_normalCircle hR0 hb0 hb1 hε hεsafe τ σ 0
  have hlink := ribbon_pushOff_linking_eq_rubanLk (R0 := R0) (b := b) (ε := ε)
    (rubanReferenceRibbon hR0 hb0.ne' hbAbs) rubanTorusNormal rubanTorusNormal_contDiff
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hne
  have hSL := rubanReferenceRibbon_selfLinking_eq_neg_six hR0 hb0 hb1 hε hWidth
  have hfun : (fun t => rubanNormalCircle R0 b ε t 0) =
      fun t => rubanCenterline R0 b t + ε • rubanTorusNormal t :=
    funext fun t => rubanNormalCircle_phi_zero R0 b ε t
  rw [hfun, ← hlink]
  exact hSL

/-- The twisted ribbon's Gauss self-linking is the Gauss integral along 	 ↦ F(t, m t). -/
theorem rubanTwistedRibbon_selfLinking_eq_rubanLk {R0 b ε : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    (rubanTwistedRibbon m hR0 hb0 hb1).selfLinking ε =
      rubanLk R0 b (fun t => rubanNormalCircle R0 b ε t ((m : ℝ) * t)) := by
  have hne : ∀ τ σ, rubanCenterline R0 b τ ≠
      rubanCenterline R0 b σ + ε • rubanTwistedNormal_angular R0 b m σ := by
    intro τ σ
    rw [← rubanNormalCircle_line]
    exact rubanCenterline_ne_normalCircle hR0 hb0 hb1 hε hεsafe τ σ _
  have hlink := ribbon_pushOff_linking_eq_rubanLk (R0 := R0) (b := b) (ε := ε)
    (rubanTwistedRibbon m hR0 hb0 hb1) (rubanTwistedNormal_angular R0 b m)
    (rubanTwistedNormal_angular_contDiff m hR0 hb0.le hb1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hne
  have hfun : (fun t => rubanNormalCircle R0 b ε t ((m : ℝ) * t)) =
      fun t => rubanCenterline R0 b t + ε • rubanTwistedNormal_angular R0 b m t :=
    funext fun t => rubanNormalCircle_line R0 b ε m t
  rw [hfun, ← hlink]
  rfl

/-- **Linking increment**: Lk(C, Y_m) = Lk(C, Y_0) + m · Lk(C, M_ε) for the actual twisted
phase path Y_m(t) = F(t, m t). -/
theorem rubanLk_twisted_eq_native_add_winding_mul_meridian {R0 b ε : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    rubanLk R0 b (fun t => rubanNormalCircle R0 b ε t ((m : ℝ) * t)) =
      rubanLk R0 b (fun t => rubanNormalCircle R0 b ε t 0) +
        m * rubanLk R0 b (fun φ => rubanNormalCircle R0 b ε 0 φ) := by
  have hpi := Real.pi_pos
  have hhom := rubanLk_path_homotopy (R0 := R0) (b := b) (ε := ε) hR0 hb0 hb1 hε hεsafe m
    (x0 := fun t => t) (y0 := fun t => (m : ℝ) * t) (x1 := rubanR1) (y1 := rubanR2 m)
    contDiff_id (contDiff_const.mul contDiff_id) rubanR1_contDiff (rubanR2_contDiff m)
    rfl (by simp) rubanR1_zero (rubanR2_zero m) rfl (by ring) rubanR1_two_pi (rubanR2_two_pi m)
  rw [← rubanLk_L_path hR0 hb0 hb1 hε hεsafe m]
  exact hhom.symm

/-- **S1.6 endpoint.** For every integer winding m and every certified admissible positive
width   < ε < rubanSafeRadius R0 b, the Gauss self-linking of the twisted Ruban ribbon is
m - 6. -/
theorem rubanTwistedRibbon_selfLinking_eq_winding_sub_six {R0 b ε : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    (rubanTwistedRibbon m hR0 hb0 hb1).selfLinking ε = (m : ℝ) - 6 := by
  rw [rubanTwistedRibbon_selfLinking_eq_rubanLk m hR0 hb0 hb1 hε hεsafe,
    rubanLk_twisted_eq_native_add_winding_mul_meridian m hR0 hb0 hb1 hε hεsafe,
    rubanLk_native_eq_neg_six hR0 hb0 hb1 hε hεsafe,
    rubanLk_meridian_eq_one hR0 hb0 hb1 hε hεsafe]
  ring


/-- Native label form: `SL(m) = slNative m` as a real number. -/
theorem rubanTwistedRibbon_selfLinking_eq_slNative {R0 b ε : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    (rubanTwistedRibbon m hR0 hb0 hb1).selfLinking ε = (slNative m : ℝ) := by
  rw [rubanTwistedRibbon_selfLinking_eq_winding_sub_six m hR0 hb0 hb1 hε hεsafe]
  simp [slNative]

/-- Native framing: the `m = 0` twisted ribbon has self-linking `-6`. -/
theorem rubanTwistedRibbon_selfLinking_zero {R0 b ε : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    (rubanTwistedRibbon (0 : ℤ) hR0 hb0 hb1).selfLinking ε = -6 := by
  rw [rubanTwistedRibbon_selfLinking_eq_winding_sub_six 0 hR0 hb0 hb1 hε hεsafe]
  simp

/-- Self-linking increments by exactly one per unit of winding. -/
theorem rubanTwistedRibbon_selfLinking_succ {R0 b ε : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    (rubanTwistedRibbon (m + 1) hR0 hb0 hb1).selfLinking ε =
      (rubanTwistedRibbon m hR0 hb0 hb1).selfLinking ε + 1 := by
  rw [rubanTwistedRibbon_selfLinking_eq_winding_sub_six (m + 1) hR0 hb0 hb1 hε hεsafe,
    rubanTwistedRibbon_selfLinking_eq_winding_sub_six m hR0 hb0 hb1 hε hεsafe]
  push_cast
  ring

/-- Different windings have different self-linking. -/
theorem rubanTwistedRibbon_selfLinking_injective {R0 b ε : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    Function.Injective (fun m : ℤ => (rubanTwistedRibbon m hR0 hb0 hb1).selfLinking ε) := by
  intro m n h
  simp only [rubanTwistedRibbon_selfLinking_eq_winding_sub_six _ hR0 hb0 hb1 hε hεsafe] at h
  exact_mod_cast sub_left_injective h

/-- S1.6 status. -/
def rubanS16Status : String :=
  "S1.6_SELF_LINKING_EQ_WINDING_SUB_SIX_CLOSED_NORMAL_CIRCLE_T013_ROUTE"

theorem rubanS16Status_recorded :
    rubanS16Status = "S1.6_SELF_LINKING_EQ_WINDING_SUB_SIX_CLOSED_NORMAL_CIRCLE_T013_ROUTE" := rfl

end

/-- The two actual push-off edges have equal Gauss self-linking. Their lifted
normal-circle paths have identical endpoints, and the homotopy stays within
the uniformly separated radius. -/
theorem rubanTwistedRibbonArclength_selfLinking_eq_angular {R0 b ε : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    (rubanTwistedRibbonArclength m hR0 hb0 hb1).selfLinking ε =
      (rubanTwistedRibbon m hR0 hb0 hb1).selfLinking ε := by
  have hne (τ σ : ℝ) : rubanCenterline R0 b τ ≠
      rubanCenterline R0 b σ + ε • rubanTwistedNormal_arclength R0 b m σ :=
    rubanCenterline_ne_normalCircle hR0 hb0 hb1 hε hεsafe τ σ
      (rubanArclengthWindingPhase b m σ)
  have hlink := ribbon_pushOff_linking_eq_rubanLk
    (rubanTwistedRibbonArclength m hR0 hb0 hb1) (rubanTwistedNormal_arclength R0 b m)
    (rubanTwistedNormal_arclength_contDiff m hR0 hb0.le hb1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hne
  have h0 : rubanArclengthWindingPhase b m 0 = 0 := by
    simp [rubanArclengthWindingPhase, rubanArclengthPhase_zero]
  have h1 : rubanArclengthWindingPhase b m (2 * Real.pi) = 2 * Real.pi * m := by
    simp [rubanArclengthWindingPhase, rubanArclengthPhase_two_pi hb0.le hb1]
  have hphase : ContDiff ℝ ∞ (fun t : ℝ => (m : ℝ) * t) := by fun_prop
  rw [rubanTwistedRibbon_selfLinking_eq_rubanLk m hR0 hb0 hb1 hε hεsafe]
  change gaussLinking _ _ = _
  rw [hlink]
  exact rubanLk_path_homotopy hR0 hb0 hb1 hε hεsafe m contDiff_id hphase contDiff_id
    (rubanArclengthWindingPhase_contDiff m hb0.le hb1)
    rfl (mul_zero _) rfl h0 rfl (mul_comm _ _) rfl h1

/-- The equal-arclength ribbon has exact Gauss self-linking `m - 6`. -/
theorem rubanTwistedRibbonArclength_selfLinking_eq_winding_sub_six {R0 b ε : ℝ} (m : ℤ)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    (rubanTwistedRibbonArclength m hR0 hb0 hb1).selfLinking ε = (m : ℝ) - 6 :=
  (rubanTwistedRibbonArclength_selfLinking_eq_angular m hR0 hb0 hb1 hε hεsafe).trans
    (rubanTwistedRibbon_selfLinking_eq_winding_sub_six m hR0 hb0 hb1 hε hεsafe)

end SST.FiniteCore
