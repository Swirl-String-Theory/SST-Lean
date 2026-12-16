import SST.Vorticity.FilamentLinking
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Newtonian vector kernel on Euclidean three-space

The free-space Biot–Savart kernel is `K(z) = z / (4π‖z‖³)`, which is `-∇(1/(4π‖z‖))` off the
origin. This file proves the two weak identities used for whole-space Biot–Savart velocities:

* `integral_inner_newtonKernel_mul_fderiv_symm`: `∫ ⟪w, K⟫ ∂ᵥψ = ∫ ⟪v, K⟫ ∂_wψ` (weak `curl K = 0`);
* `integral_fderiv_apply_newtonKernel`: `∫ ∇ψ · K = -ψ(0)` (weak `div K = δ₀`),

for `ψ ∈ C¹_c(ℝ³)`. The singular kernel is never differentiated. Both identities are proved for the
smooth Plummer regularization `K_ε(t) = t / (4π(‖t‖² + ε²)^{3/2})` by whole-space integration by
parts, then passed to `ε → 0` by dominated convergence with the locally integrable majorant
`‖w‖ ‖K‖ |φ|`. The delta mass is the exact Plummer normalization `∫ η₁ = 1`, computed from
`volume_ball_fin_three` and a radial primitive.
-/

namespace SST.FiniteCore

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace Topology

noncomputable section

/-- Newtonian field kernel `K(z) = z / (4π‖z‖³)`, with `K(0) = 0`. -/
def newtonKernel (z : EulerSpace3) : EulerSpace3 := (4 * Real.pi * ‖z‖ ^ 3)⁻¹ • z

theorem norm_newtonKernel (z : EulerSpace3) :
    ‖newtonKernel z‖ = (4 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [newtonKernel]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [newtonKernel, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

theorem measurable_newtonKernel : Measurable newtonKernel := by
  unfold newtonKernel
  fun_prop

/-- The `1/r²` singularity is integrable on balls of `ℝ³` (radial integration). -/
theorem integrableOn_ball_newtonKernel (r : ℝ) :
    IntegrableOn newtonKernel (ball (0 : EulerSpace3) r) := by
  have hrad : IntegrableOn (fun z : EulerSpace3 => (4 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹)
      (ball (0 : EulerSpace3) r) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => (4 * Real.pi)⁻¹ * (y ^ 2)⁻¹)]
    have hdim : Module.finrank ℝ EulerSpace3 - 1 = 2 := by simp
    rw [hdim]
    refine (integrableOn_const (C := (4 * Real.pi)⁻¹) ?_).congr_fun ?_ measurableSet_Ioo
    · simp
    · intro y hy
      have : y ≠ 0 := hy.1.ne'
      simp only [smul_eq_mul]
      field_simp
  refine hrad.mono' measurable_newtonKernel.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => (norm_newtonKernel z).le

theorem locallyIntegrable_newtonKernel : LocallyIntegrable newtonKernel := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_ball 0
  exact (integrableOn_ball_newtonKernel R).mono_set hR

theorem integrable_smul_newtonKernel {φ : EulerSpace3 → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun t => φ t • newtonKernel t) :=
  locallyIntegrable_newtonKernel.integrable_smul_left_of_hasCompactSupport hφ hc

theorem integrable_inner_newtonKernel_mul (w : EulerSpace3) {φ : EulerSpace3 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => ⟪w, newtonKernel t⟫_ℝ * φ t) := by
  refine ((integrable_smul_newtonKernel hφ hc).const_inner w).congr ?_
  exact ae_of_all _ fun t => by simp [inner_smul_right, mul_comm]

theorem norm_sq_rpow_neg_three_halves (t : EulerSpace3) :
    (‖t‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (‖t‖ ^ 3)⁻¹ := by
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast ‖t‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-! ### Plummer regularization -/

/-- Component `⟪w, K_ε(t)⟫` of the Plummer kernel `K_ε(t) = t / (4π(‖t‖² + ε²)^{3/2})`. -/
def regKernelComp (ε : ℝ) (w t : EulerSpace3) : ℝ :=
  (4 * Real.pi)⁻¹ * ((‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪w, t⟫_ℝ)

/-- Derivative of `regKernelComp ε w` at `t` in direction `v`. -/
def regKernelLineDeriv (ε : ℝ) (v w t : EulerSpace3) : ℝ :=
  (4 * Real.pi)⁻¹ * ((-(3 / 2 : ℝ)) * (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ) - 1) * (2 * ⟪t, v⟫_ℝ) *
    ⟪w, t⟫_ℝ + (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪w, v⟫_ℝ)

/-- At `ε = 0` the regularized component is the Newtonian one, including at the origin. -/
theorem regKernelComp_zero (w t : EulerSpace3) :
    regKernelComp 0 w t = ⟪w, newtonKernel t⟫_ℝ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [regKernelComp, newtonKernel]
  rw [regKernelComp, newtonKernel, inner_smul_right, zero_pow two_ne_zero, add_zero,
    norm_sq_rpow_neg_three_halves, mul_inv]
  ring

/-- `K_ε` is a gradient field: its Jacobian is symmetric. -/
theorem regKernelLineDeriv_symm (ε : ℝ) (v w t : EulerSpace3) :
    regKernelLineDeriv ε v w t = regKernelLineDeriv ε w v t := by
  unfold regKernelLineDeriv
  rw [real_inner_comm t w, real_inner_comm t v, real_inner_comm v w]
  ring

theorem hasLineDerivAt_regKernelComp {ε : ℝ} (hε : ε ≠ 0) (v w t : EulerSpace3) :
    HasLineDerivAt ℝ (regKernelComp ε w) (regKernelLineDeriv ε v w t) t v := by
  have hpos : 0 < ‖t‖ ^ 2 + ε ^ 2 := by positivity
  have hA : HasFDerivAt (fun y : EulerSpace3 => ‖y‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ t) t :=
    (hasStrictFDerivAt_norm_sq t).hasFDerivAt.add_const _
  have hB := hA.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hpos.ne')
  have hC : HasFDerivAt (fun y : EulerSpace3 => ⟪w, y⟫_ℝ) (innerSL ℝ w) t :=
    (innerSL ℝ w).hasFDerivAt
  have hD := (hB.mul hC).const_mul (4 * Real.pi)⁻¹
  refine HasDerivAt.congr_deriv (hD.hasLineDerivAt v) ?_
  simp only [regKernelLineDeriv, FunLike.coe_smul, FunLike.coe_add,
    Pi.smul_apply, Pi.add_apply, innerSL_apply_apply, smul_eq_mul, two_smul]
  ring

theorem continuous_regKernelComp {ε : ℝ} (hε : ε ≠ 0) (w : EulerSpace3) :
    Continuous (regKernelComp ε w) := by
  have hA : Continuous (fun t : EulerSpace3 => ‖t‖ ^ 2 + ε ^ 2) := by fun_prop
  have h2 := hA.rpow_const (p := -(3 / 2 : ℝ)) (fun t => Or.inl (by positivity))
  exact continuous_const.mul (h2.mul (continuous_const.inner continuous_id))

theorem continuous_regKernelLineDeriv {ε : ℝ} (hε : ε ≠ 0) (v w : EulerSpace3) :
    Continuous (regKernelLineDeriv ε v w) := by
  have hA : Continuous (fun t : EulerSpace3 => ‖t‖ ^ 2 + ε ^ 2) := by fun_prop
  have h1 := hA.rpow_const (p := -(3 / 2 : ℝ) - 1) (fun t => Or.inl (by positivity))
  have h2 := hA.rpow_const (p := -(3 / 2 : ℝ)) (fun t => Or.inl (by positivity))
  exact continuous_const.mul ((((continuous_const.mul h1).mul
    (continuous_const.mul (continuous_id.inner continuous_const))).mul
      (continuous_const.inner continuous_id)).add (h2.mul continuous_const))

/-- Whole-space integration by parts for the smooth regularized kernel. -/
theorem integral_regKernelComp_mul_fderiv {ε : ℝ} (hε : ε ≠ 0) (v w : EulerSpace3)
    {ψ : EulerSpace3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ t, regKernelComp ε w t * fderiv ℝ ψ t v =
      -∫ t, regKernelLineDeriv ε v w t * ψ t := by
  have hdψ : Continuous (fun t => fderiv ℝ ψ t v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcdψ : HasCompactSupport (fun t => fderiv ℝ ψ t v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : EulerSpace3 →L[ℝ] ℝ => L v) (by simp)
  have h1 : Integrable (fun t => ContinuousLinearMap.mul ℝ ℝ (regKernelLineDeriv ε v w t) (ψ t)) :=
    ((continuous_regKernelLineDeriv hε v w).mul hψ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have h2 : Integrable (fun t => ContinuousLinearMap.mul ℝ ℝ (regKernelComp ε w t)
      (fderiv ℝ ψ t v)) :=
    ((continuous_regKernelComp hε w).mul hdψ).integrable_of_hasCompactSupport hcdψ.mul_left
  have h3 : Integrable (fun t => ContinuousLinearMap.mul ℝ ℝ (regKernelComp ε w t) (ψ t)) :=
    ((continuous_regKernelComp hε w).mul hψ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := regKernelComp ε w)
    (f' := regKernelLineDeriv ε v w) (g := ψ) (g' := fun t => fderiv ℝ ψ t v) (v := v)
    h1 h2 h3 (fun t _ => hasLineDerivAt_regKernelComp hε v w t)
    (fun t _ => ((hψ.differentiable one_ne_zero) t).hasFDerivAt.hasLineDerivAt v)
  simpa using h

/-! ### Removing the regularization -/

/-- Uniform majorant: `|⟪w, K_ε(t)⟫| ≤ ‖w‖ ‖K(t)‖` for every `ε`. -/
theorem abs_regKernelComp_le (ε : ℝ) (w t : EulerSpace3) :
    |regKernelComp ε w t| ≤ ‖w‖ * ‖newtonKernel t‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [regKernelComp]
    positivity
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hmono : (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (‖t‖ ^ 3)⁻¹ := by
    rw [← norm_sq_rpow_neg_three_halves]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right (sq_nonneg ε))
      (by norm_num)
  have hnn : 0 ≤ (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  rw [regKernelComp, norm_newtonKernel, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (4 * Real.pi)⁻¹), abs_of_nonneg hnn]
  calc (4 * Real.pi)⁻¹ * ((‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) * |⟪w, t⟫_ℝ|)
      ≤ (4 * Real.pi)⁻¹ * ((‖t‖ ^ 3)⁻¹ * (‖w‖ * ‖t‖)) := by
        gcongr
        exact abs_real_inner_le_norm w t
    _ = ‖w‖ * ((4 * Real.pi)⁻¹ * (‖t‖ ^ 2)⁻¹) := by
        field_simp

theorem tendsto_regKernelComp_of_ne {t : EulerSpace3} (ht : t ≠ 0) (w : EulerSpace3)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => regKernelComp (ε n) w t) atTop (𝓝 ⟪w, newtonKernel t⟫_ℝ) := by
  rw [← regKernelComp_zero]
  have hn : ‖t‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simp [ht]
  have hsq : Tendsto (fun n => ‖t‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖t‖ ^ 2 + (0 : ℝ) ^ 2)) :=
    tendsto_const_nhds.add (hε.pow 2)
  have hrp := ((Real.continuousAt_rpow_const _ (-(3 / 2 : ℝ)) (Or.inl hn)).tendsto).comp hsq
  unfold regKernelComp
  exact (hrp.mul tendsto_const_nhds).const_mul _

/-- Dominated convergence along `ε_n = 1/(n+1)` against a compactly supported continuous `φ`. -/
theorem tendsto_integral_regKernelComp_mul (w : EulerSpace3) {φ : EulerSpace3 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n : ℕ => ∫ t, regKernelComp (1 / ((n : ℝ) + 1)) w t * φ t) atTop
      (𝓝 (∫ t, ⟪w, newtonKernel t⟫_ℝ * φ t)) := by
  have hε : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ≠ 0 := fun n => (Nat.one_div_pos_of_nat).ne'
  refine tendsto_integral_of_dominated_convergence (fun t => ‖w‖ * ‖φ t • newtonKernel t‖)
    (fun n => ((continuous_regKernelComp (hε n) w).mul hφ).aestronglyMeasurable)
    ((integrable_smul_newtonKernel hφ hc).norm.const_mul _) (fun n => ae_of_all _ fun t => ?_) ?_
  · rw [norm_mul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |regKernelComp _ w t| * |φ t| ≤ (‖w‖ * ‖newtonKernel t‖) * |φ t| := by
          gcongr
          exact abs_regKernelComp_le _ w t
      _ = ‖w‖ * (|φ t| * ‖newtonKernel t‖) := by ring
  · filter_upwards [Measure.ae_ne volume 0] with t ht
    exact (tendsto_regKernelComp_of_ne ht w tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _

private theorem continuous_fderiv_apply {ψ : EulerSpace3 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (u : EulerSpace3) : Continuous (fun t => fderiv ℝ ψ t u) :=
  (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem hasCompactSupport_fderiv_apply {ψ : EulerSpace3 → ℝ}
    (hc : HasCompactSupport ψ) (u : EulerSpace3) :
    HasCompactSupport (fun t => fderiv ℝ ψ t u) :=
  (hc.fderiv ℝ).comp_left (g := fun L : EulerSpace3 →L[ℝ] ℝ => L u) (by simp)

/-- Weak form of `curl K = 0`: `∫ ⟪w, K⟫ ∂ᵥψ = ∫ ⟪v, K⟫ ∂_wψ` for `ψ ∈ C¹_c(ℝ³)`. -/
theorem integral_inner_newtonKernel_mul_fderiv_symm (v w : EulerSpace3) {ψ : EulerSpace3 → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ t, ⟪w, newtonKernel t⟫_ℝ * fderiv ℝ ψ t v =
      ∫ t, ⟪v, newtonKernel t⟫_ℝ * fderiv ℝ ψ t w := by
  have hε : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ≠ 0 := fun n => (Nat.one_div_pos_of_nat).ne'
  refine tendsto_nhds_unique
    (tendsto_integral_regKernelComp_mul w (continuous_fderiv_apply hψ v)
      (hasCompactSupport_fderiv_apply hc v))
    ((tendsto_integral_regKernelComp_mul v (continuous_fderiv_apply hψ w)
      (hasCompactSupport_fderiv_apply hc w)).congr fun n => ?_)
  rw [integral_regKernelComp_mul_fderiv (hε n) w v hψ hc,
    integral_regKernelComp_mul_fderiv (hε n) v w hψ hc]
  simp_rw [regKernelLineDeriv_symm _ w v]

/-! ### Plummer approximate identity and the delta identity -/

/-- Plummer approximate identity `η_ε(t) = 3ε²/(4π(‖t‖²+ε²)^{5/2})`, the divergence of `K_ε`. -/
def regDelta (ε : ℝ) (t : EulerSpace3) : ℝ :=
  (4 * Real.pi)⁻¹ * (3 * ε ^ 2 * (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ) - 1))

local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem norm_sq_eq_coords (t : EulerSpace3) : ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [sq_abs]

theorem regKernelLineDeriv_trace {ε : ℝ} (hε : ε ≠ 0) (t : EulerSpace3) :
    regKernelLineDeriv ε (e3 0) (e3 0) t + regKernelLineDeriv ε (e3 1) (e3 1) t +
      regKernelLineDeriv ε (e3 2) (e3 2) t = regDelta ε t := by
  have ha : ‖t‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hA : (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) =
      (‖t‖ ^ 2 + ε ^ 2) * (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one ha]
    field_simp
  simp only [regKernelLineDeriv, regDelta, hA, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp only [PiLp.single_apply, ite_true, map_one, one_mul, mul_one,
    starRingEnd_apply, star_trivial]
  generalize (‖t‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ) - 1) = B
  rw [norm_sq_eq_coords]
  ring

theorem continuous_regDelta {ε : ℝ} (hε : ε ≠ 0) : Continuous (regDelta ε) := by
  have hA : Continuous (fun t : EulerSpace3 => ‖t‖ ^ 2 + ε ^ 2) := by fun_prop
  have h1 := hA.rpow_const (p := -(3 / 2 : ℝ) - 1) (fun t => Or.inl (by positivity))
  exact continuous_const.mul (continuous_const.mul h1)

theorem regDelta_nonneg (ε : ℝ) (t : EulerSpace3) : 0 ≤ regDelta ε t := by
  unfold regDelta
  have := Real.rpow_nonneg (by positivity : 0 ≤ ‖t‖ ^ 2 + ε ^ 2) (-(3 / 2 : ℝ) - 1)
  positivity

theorem sq_rpow_neg_five_halves {ε : ℝ} (hε : 0 < ε) :
    (ε ^ 2) ^ (-(3 / 2 : ℝ) - 1) = (ε ^ 5)⁻¹ := by
  rw [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
  norm_num

theorem regDelta_scale {ε : ℝ} (hε : 0 < ε) (s : EulerSpace3) :
    ε ^ 3 * regDelta ε (ε • s) = regDelta 1 s := by
  have hsplit : ‖ε • s‖ ^ 2 + ε ^ 2 = ε ^ 2 * (‖s‖ ^ 2 + 1 ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    ring
  rw [regDelta, regDelta, hsplit, Real.mul_rpow (by positivity) (by positivity),
    sq_rpow_neg_five_halves hε]
  field_simp

/-- Radial primitive `y³/(3(y²+1)^{3/2})` of `y²(y²+1)^{-5/2}`. -/
def plummerRadialPrimitive (y : ℝ) : ℝ := (1 / 3) * (y ^ 3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ)))

theorem hasDerivAt_plummerRadialPrimitive (y : ℝ) :
    HasDerivAt plummerRadialPrimitive (y ^ 2 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1)) y := by
  have hb : y ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const 1
  have h2 := h1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hb)
  have h3 := ((hasDerivAt_pow 3 y).mul h2).const_mul (1 / 3 : ℝ)
  refine h3.congr_deriv ?_
  have hA : (y ^ 2 + 1) ^ (-(3 / 2 : ℝ)) = (y ^ 2 + 1) * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one hb]
    field_simp
  rw [hA]
  push_cast
  ring

theorem tendsto_plummerRadialPrimitive :
    Tendsto plummerRadialPrimitive atTop (𝓝 (1 / 3)) := by
  have hden : Tendsto (fun y : ℝ => y ^ 2 + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop two_ne_zero)
  have hfrac : Tendsto (fun y : ℝ => y ^ 2 / (y ^ 2 + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hden.inv_tendsto_atTop
    rw [sub_zero] at h
    refine h.congr fun y => ?_
    have : y ^ 2 + 1 ≠ 0 := by positivity
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hpow :=
    ((Real.continuousAt_rpow_const 1 (3 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto).comp hfrac
  rw [Real.one_rpow] at hpow
  have h := hpow.const_mul (1 / 3 : ℝ)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  simp only [Function.comp_apply, plummerRadialPrimitive]
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast y 2,
    ← Real.rpow_mul hy, Real.rpow_neg (by positivity)]
  norm_num
  ring

private theorem plummerRadial_nonneg (y : ℝ) : 0 ≤ y ^ 2 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1) := by
  have := Real.rpow_nonneg (by positivity : 0 ≤ y ^ 2 + 1) (-(3 / 2 : ℝ) - 1)
  positivity

theorem integrableOn_plummerRadial :
    IntegrableOn (fun y : ℝ => y ^ 2 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_plummerRadialPrimitive 0).continuousAt.continuousWithinAt
    (fun y _ => hasDerivAt_plummerRadialPrimitive y) (fun y _ => plummerRadial_nonneg y)
    tendsto_plummerRadialPrimitive

theorem integral_plummerRadial :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1) = 1 / 3 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_plummerRadialPrimitive 0).continuousAt.continuousWithinAt
    (fun y _ => hasDerivAt_plummerRadialPrimitive y) (fun y _ => plummerRadial_nonneg y)
    tendsto_plummerRadialPrimitive]
  simp [plummerRadialPrimitive]

private theorem regDelta_one_eq_radial (s : EulerSpace3) :
    regDelta 1 s =
      (fun y : ℝ => (4 * Real.pi)⁻¹ * (3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1))) ‖s‖ := by
  simp [regDelta]

theorem integrable_regDelta_one : Integrable (regDelta 1) := by
  have hfun : regDelta 1 = fun s : EulerSpace3 =>
      (fun y : ℝ => (4 * Real.pi)⁻¹ * (3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1))) ‖s‖ :=
    funext regDelta_one_eq_radial
  rw [hfun]
  refine (integrable_fun_norm_addHaar volume
    (f := fun y : ℝ => (4 * Real.pi)⁻¹ * (3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1)))).mpr ?_
  have hdim : Module.finrank ℝ EulerSpace3 - 1 = 2 := by simp
  rw [hdim]
  refine IntegrableOn.congr_fun (Integrable.const_mul integrableOn_plummerRadial
    ((4 * Real.pi)⁻¹ * 3)) (fun y _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  ring

/-- Exact normalization `∫ η₁ = 1`; the factor `4π` comes from `|B³| = 4π/3`. -/
theorem integral_regDelta_one : ∫ s, regDelta 1 s = 1 := by
  have hfun : regDelta 1 = fun s : EulerSpace3 =>
      (fun y : ℝ => (4 * Real.pi)⁻¹ * (3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1))) ‖s‖ :=
    funext regDelta_one_eq_radial
  rw [hfun, integral_fun_norm_addHaar volume]
  have hdim : Module.finrank ℝ EulerSpace3 - 1 = 2 := by simp
  have hrad :
      ∫ y in Ioi (0 : ℝ), y ^ 2 • ((4 * Real.pi)⁻¹ * (3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ) - 1))) =
        (4 * Real.pi)⁻¹ * 3 * (1 / 3) := by
    rw [← integral_plummerRadial, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hdim, hrad]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three]
  have hpi : (0 : ℝ) ≤ Real.pi * 4 / 3 := by positivity
  simp [ENNReal.toReal_ofReal hpi]
  field_simp

theorem integral_regDelta_mul_eq_scaled {ε : ℝ} (hε : 0 < ε) (ψ : EulerSpace3 → ℝ) :
    ∫ t, regDelta ε t * ψ t = ∫ s, regDelta 1 s * ψ (ε • s) := by
  have h := Measure.integral_comp_smul volume (fun t => regDelta ε t * ψ t) ε
  have hdim : Module.finrank ℝ EulerSpace3 = 3 := by simp
  rw [hdim] at h
  have hε3 : (0 : ℝ) < ε ^ 3 := by positivity
  rw [abs_of_pos (inv_pos.mpr hε3), smul_eq_mul] at h
  calc ∫ t, regDelta ε t * ψ t = ε ^ 3 * ∫ s, regDelta ε (ε • s) * ψ (ε • s) := by
        rw [h]
        field_simp
    _ = ∫ s, regDelta 1 s * ψ (ε • s) := by
        rw [← integral_const_mul]
        congr 1
        funext s
        rw [← regDelta_scale hε s]
        ring

/-- `η_ε ⇀ δ₀` along `ε_n = 1/(n+1)` against continuous compactly supported test functions. -/
theorem tendsto_integral_regDelta_mul {ψ : EulerSpace3 → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) :
    Tendsto (fun n : ℕ => ∫ t, regDelta (1 / ((n : ℝ) + 1)) t * ψ t) atTop (𝓝 (ψ 0)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have heq : (fun n : ℕ => ∫ t, regDelta (1 / ((n : ℝ) + 1)) t * ψ t) =
      fun n : ℕ => ∫ s, regDelta 1 s * ψ ((1 / ((n : ℝ) + 1)) • s) :=
    funext fun n => integral_regDelta_mul_eq_scaled (hpos n) ψ
  have hlim : ∫ s, regDelta 1 s * ψ 0 = ψ 0 := by
    rw [integral_mul_const, integral_regDelta_one, one_mul]
  rw [heq, ← hlim]
  refine tendsto_integral_of_dominated_convergence (fun s => regDelta 1 s * C)
    (fun n => ((continuous_regDelta one_ne_zero).mul
      (hψ.comp (continuous_const_smul (1 / ((n : ℝ) + 1))))).aestronglyMeasurable)
    (integrable_regDelta_one.mul_const C) (fun n => ae_of_all _ fun s => ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (regDelta_nonneg 1 s)]
    exact mul_le_mul_of_nonneg_left (hC _) (regDelta_nonneg 1 s)
  · refine ae_of_all _ fun s => ?_
    have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • s) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const s
    exact (hψ.continuousAt.tendsto.comp h0).const_mul _

/-- Coordinate form of the delta identity: `Σⱼ ∫ Kⱼ ∂ⱼψ = -ψ(0)`. -/
theorem integral_newtonKernel_fderiv_trace {ψ : EulerSpace3 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    (∫ t, ⟪e3 0, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 0)) +
      (∫ t, ⟪e3 1, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 1)) +
      (∫ t, ⟪e3 2, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 2)) = -ψ 0 := by
  have hε : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ≠ 0 := fun n => (Nat.one_div_pos_of_nat).ne'
  have hT (j : Fin 3) := tendsto_integral_regKernelComp_mul (e3 j)
    (continuous_fderiv_apply hψ (e3 j)) (hasCompactSupport_fderiv_apply hc (e3 j))
  refine tendsto_nhds_unique (((hT 0).add (hT 1)).add (hT 2))
    ((tendsto_integral_regDelta_mul hψ.continuous hc).neg.congr fun n => ?_)
  set ε := 1 / ((n : ℝ) + 1)
  have hint (j : Fin 3) :
      Integrable (fun t => regKernelLineDeriv ε (e3 j) (e3 j) t * ψ t) :=
    ((continuous_regKernelLineDeriv (hε n) _ _).mul hψ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have hsum : ∫ t, regDelta ε t * ψ t =
      (∫ t, regKernelLineDeriv ε (e3 0) (e3 0) t * ψ t) +
        (∫ t, regKernelLineDeriv ε (e3 1) (e3 1) t * ψ t) +
        (∫ t, regKernelLineDeriv ε (e3 2) (e3 2) t * ψ t) := by
    have h01 : Integrable (fun t => regKernelLineDeriv ε (e3 0) (e3 0) t * ψ t +
        regKernelLineDeriv ε (e3 1) (e3 1) t * ψ t) := (hint 0).add (hint 1)
    rw [← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← regKernelLineDeriv_trace (hε n : ε ≠ 0) t]
    ring
  rw [integral_regKernelComp_mul_fderiv (hε n) _ _ hψ hc,
    integral_regKernelComp_mul_fderiv (hε n) _ _ hψ hc,
    integral_regKernelComp_mul_fderiv (hε n) _ _ hψ hc, hsum]
  ring

/-- Weak form of `div K = δ₀`: `∫ ∇ψ(t) · K(t) dt = -ψ(0)` for `ψ ∈ C¹_c(ℝ³)`. -/
theorem integral_fderiv_apply_newtonKernel {ψ : EulerSpace3 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    ∫ t, fderiv ℝ ψ t (newtonKernel t) = -ψ 0 := by
  have hint (j : Fin 3) : Integrable (fun t => ⟪e3 j, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 j)) :=
    integrable_inner_newtonKernel_mul (e3 j) (continuous_fderiv_apply hψ (e3 j))
      (hasCompactSupport_fderiv_apply hc (e3 j))
  have hexp (t : EulerSpace3) : fderiv ℝ ψ t (newtonKernel t) =
      ⟪e3 0, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 0) +
        ⟪e3 1, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 1) +
        ⟪e3 2, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 2) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' (newtonKernel t)]
    simp [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul]
  have h01 : Integrable (fun t => ⟪e3 0, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 0) +
      ⟪e3 1, newtonKernel t⟫_ℝ * fderiv ℝ ψ t (e3 1)) := (hint 0).add (hint 1)
  simp_rw [hexp]
  rw [integral_add h01 (hint 2), integral_add (hint 0) (hint 1)]
  exact integral_newtonKernel_fderiv_trace hψ hc

end

end SST.FiniteCore
