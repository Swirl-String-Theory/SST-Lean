import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Verification.IsovorticalEnergyPairing
import Verification.RubanPressureResidual
import Verification.FreeBoundaryCorrection

/-!
# Story 02 · Material Energy–Impulse Derivative, Weak-Pressure Converse, and Candidate Test

Closes the two open variational bridges after RC10 P4/P5 and applies the resulting
criterion to concrete Ruban candidates:

1. **Nonlinear material derivative (`material-derivative`).**
   Establishes explicit uniform `C⁰(B̄_R)` continuity bounds for whole-space
   Biot–Savart kinetic energy, cross-energy, and both hydrodynamic impulses on
   vorticities supported in `closedBall 0 R`. Proves exact differentiation of
   `kineticEnergy`, `hydrodynamicImpulse`, `hydrodynamicAngularImpulse`, and
   `constrainedEnergyImpulse` along any nonlinear path with a uniform `o(s)`
   tangent, and specializes to actual smooth finite-time T049 material
   push-forwards `ω_mat(s)(y) = D_x Φ(s, Ψ(s, y)) (ω₀(Ψ(s, y)))`.
2. **Weak-pressure converse (`weak-pressure-converse`).**
   Constructs compactly supported solenoidal curl-bump tests
   `η = curl(φ e_k) : SolenoidalVariation` from Mathlib's `ContDiffBump`.
   Integrates by parts to show that vanishing of the weak relative Lamb pairing
   on all `SolenoidalVariation` forces `spatialCurl (relativeLambVector M v ω) = 0`
   pointwise on `ℝ³`, which yields a global smooth Bernoulli potential `Φ` via the
   convex Poincaré lemma and therefore a global smooth T064 body pressure `P` and
   classical whole-space Euler solution `IncompressibleEulerOn`.
3. **Concrete candidate test (`candidate-pressure-test`).**
   Upgrades the P1 native circular-core (`m = 0`) obstruction to explicit
   variational non-stationarity (`∃ η : SolenoidalVariation` with nonzero first
   variation), instantiates the T064 variational–pressure equivalence on the
   distinct P3 `m = 3` angularly twisted Ruban `T(2,3)` candidate (`H = -3`),
   and certifies global tubular injectivity and positive Jacobian for the
   concrete P4A quadrupole-deformed Ruban `T(2,3)` geometry (`ε = 3/250`, `φ₀ = 0`).

Research verification module only; no new `SST_T…` registry ID is allocated here,
and global existence of a pressure-admissible equilibrium remains OPEN.
-/

namespace SST.Verification.MaterialEnergyPressure

open FiniteCore MeasureTheory Set Filter Metric
open VariationalEulerBridge WindingEnergyBridge ImpulseActionSpin
open RubanPressureResidual FreeBoundaryCorrection
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "E" => EulerSpace3
local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem spatialCurl_coords (q : E → E) (x : E) :
    spatialCurl q x 0 = fderiv ℝ q x (e3 1) 2 - fderiv ℝ q x (e3 2) 1 ∧
    spatialCurl q x 1 = fderiv ℝ q x (e3 2) 0 - fderiv ℝ q x (e3 0) 2 ∧
    spatialCurl q x 2 = fderiv ℝ q x (e3 0) 1 - fderiv ℝ q x (e3 1) 0 := by
  simp only [EuclideanSpace.basisFun_apply]
  exact ⟨rfl, rfl, rfl⟩

private theorem cross_norm_le (a b : E) : ‖ThinTube.cross a b‖ ≤ ‖crossCLM‖ * ‖a‖ * ‖b‖ :=
  crossCLM.le_opNorm₂ a b

/-! ### 1. Uniform `C⁰(B̄_R)` topology bounds for Biot–Savart energy and impulses -/

private theorem hasCompactSupport_of_support_ball {g : E → E} {R : ℝ}
    (hsupp : ∀ x, R < ‖x‖ → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun x hx => by
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    exact hx (hsupp x (lt_of_not_ge hgt))

private theorem integral_norm_le_of_ball {g : E → E} {R M : ℝ}
    (hg : Continuous g) (_hM : 0 ≤ M)
    (hsupp : ∀ x, R < ‖x‖ → g x = 0) (hbound : ∀ x, ‖g x‖ ≤ M) :
    ∫ y, ‖g y‖ ≤ M * (volume (closedBall (0 : E) R)).toReal := by
  have hcb : MeasurableSet (closedBall (0 : E) R) := measurableSet_closedBall
  have hfin : volume (closedBall (0 : E) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hind : Integrable (Set.indicator (closedBall (0 : E) R) (fun _ : E => M)) :=
    (integrableOn_const hfin).integrable_indicator hcb
  have hgn : Integrable (fun y => ‖g y‖) :=
    hg.norm.integrable_of_hasCompactSupport (hasCompactSupport_of_support_ball hsupp).norm
  calc ∫ y, ‖g y‖
      ≤ ∫ y, Set.indicator (closedBall (0 : E) R) (fun _ : E => M) y := by
        refine integral_mono hgn hind fun y => ?_
        by_cases hy : y ∈ closedBall (0 : E) R
        · rw [Set.indicator_of_mem hy]
          exact hbound y
        · rw [Set.indicator_of_notMem hy]
          rw [mem_closedBall_zero_iff] at hy
          rw [hsupp y (lt_of_not_ge hy), norm_zero]
    _ = M * (volume (closedBall (0 : E) R)).toReal := by
        rw [integral_indicator hcb, setIntegral_const, smul_eq_mul, mul_comm]
        rfl

private theorem norm_biotSavartVelocity_inner_le {g : E → E} {R M : ℝ}
    (hg : Continuous g) (_hR : 0 < R) (hM : 0 ≤ M)
    (hsupp : ∀ x, R < ‖x‖ → g x = 0) (hbound : ∀ x, ‖g x‖ ≤ M)
    {x : E} (hx : ‖x‖ ≤ 2 * R) :
    ‖biotSavartVelocity g x‖ ≤
      (‖crossCLM‖ * ∫ t in closedBall (0 : E) (3 * R), ‖newtonKernel t‖) * M := by
  have hc := hasCompactSupport_of_support_ball hsupp
  rw [biotSavartVelocity_eq_convolution, convolution_def]
  have hkern : IntegrableOn (fun t : E => ‖newtonKernel t‖) (closedBall (0 : E) (3 * R)) volume :=
    (locallyIntegrable_newtonKernel.integrableOn_isCompact (isCompact_closedBall (0 : E) (3 * R))).norm
  have hcb : MeasurableSet (closedBall (0 : E) (3 * R)) := measurableSet_closedBall
  have hdom : Integrable (Set.indicator (closedBall (0 : E) (3 * R))
      (fun t => (‖crossCLM‖ * M) * ‖newtonKernel t‖)) :=
    IntegrableOn.integrable_indicator (hkern.const_mul (‖crossCLM‖ * M)) hcb
  have hconv := hc.convolutionExists_right crossCLM.flip locallyIntegrable_newtonKernel hg x
  have hpt : ∀ t : E, ‖(crossCLM.flip (newtonKernel t)) (g (x - t))‖ ≤
      Set.indicator (closedBall (0 : E) (3 * R))
        (fun t => (‖crossCLM‖ * M) * ‖newtonKernel t‖) t := by
    intro t
    by_cases hgt : g (x - t) = 0
    · simp only [hgt, map_zero, norm_zero]
      by_cases ht : t ∈ closedBall (0 : E) (3 * R)
      · rw [Set.indicator_of_mem ht]; positivity
      · rw [Set.indicator_of_notMem ht]
    · have hxt : ‖x - t‖ ≤ R := by
        by_contra h
        exact hgt (hsupp (x - t) (lt_of_not_ge h))
      have ht3 : t ∈ closedBall (0 : E) (3 * R) := by
        rw [mem_closedBall_zero_iff]
        have htri : ‖t‖ ≤ ‖x‖ + ‖x - t‖ := by
          calc ‖t‖ = ‖x - (x - t)‖ := by congr 1; abel
            _ ≤ ‖x‖ + ‖x - t‖ := norm_sub_le _ _
        linarith
      rw [Set.indicator_of_mem ht3]
      change ‖ThinTube.cross (g (x - t)) (newtonKernel t)‖ ≤ _
      calc ‖ThinTube.cross (g (x - t)) (newtonKernel t)‖
          ≤ ‖crossCLM‖ * ‖g (x - t)‖ * ‖newtonKernel t‖ := cross_norm_le _ _
        _ ≤ ‖crossCLM‖ * M * ‖newtonKernel t‖ := by
            gcongr
            exact hbound (x - t)
  calc ‖∫ t, (crossCLM.flip (newtonKernel t)) (g (x - t))‖
      ≤ ∫ t, ‖(crossCLM.flip (newtonKernel t)) (g (x - t))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, Set.indicator (closedBall (0 : E) (3 * R))
          (fun t => (‖crossCLM‖ * M) * ‖newtonKernel t‖) t := integral_mono hconv.norm hdom hpt
    _ = (‖crossCLM‖ * ∫ t in closedBall (0 : E) (3 * R), ‖newtonKernel t‖) * M := by
        rw [integral_indicator hcb, integral_const_mul]
        ring

/-- **Uniform Biot–Savart kinetic energy bound on `C⁰(B̄_R)`:**
There exists a constant `C ≥ 0` depending only on the support radius `R > 0` such that
`kineticEnergy g ≤ C * M²` for every continuous `g` supported in `closedBall 0 R` with
`‖g x‖ ≤ M`. -/
theorem exists_biotSavart_kineticEnergy_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E → E) (M : ℝ), Continuous g → 0 ≤ M →
      (∀ x, R < ‖x‖ → g x = 0) → (∀ x, ‖g x‖ ≤ M) →
      kineticEnergy g ≤ C * M ^ 2 := by
  let I_in : ℝ := ‖crossCLM‖ * ∫ t in closedBall (0 : E) (3 * R), ‖newtonKernel t‖
  let V_R : ℝ := (volume (closedBall (0 : E) R)).toReal
  let C_out : ℝ := ‖crossCLM‖ / Real.pi * V_R
  let R₁ : ℝ := 2 * R
  have hR₁ : 0 < R₁ := by positivity
  have hIin : 0 ≤ I_in := mul_nonneg (norm_nonneg crossCLM) (setIntegral_nonneg measurableSet_closedBall
    fun _ _ => norm_nonneg _)
  have hVR : 0 ≤ V_R := ENNReal.toReal_nonneg
  have hCout : 0 ≤ C_out := by positivity
  let B₀ : ℝ := I_in ^ 2 * (1 + R₁) ^ 4 + (1 + 1 / R₁) ^ 4 * C_out ^ 2
  have hB₀ : 0 ≤ B₀ := add_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 4))
    (mul_nonneg (pow_nonneg (by positivity) 4) (sq_nonneg _))
  have hpow (x : E) : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  have hbase : Integrable (fun x : E => ((1 + ‖x‖) ^ 4)⁻¹) := by
    have h : Integrable (fun x : E => (1 + ‖x‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (by simp; norm_num)
    simpa only [hpow] using h
  let J : ℝ := ∫ x : E, ((1 + ‖x‖) ^ 4)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  refine ⟨B₀ * J / 2, by positivity, fun g M hg hM hsupp hbound => ?_⟩
  have hc := hasCompactSupport_of_support_ball hsupp
  have hpt : ∀ x : E, ‖biotSavartVelocity g x‖ ^ 2 ≤ (B₀ * M ^ 2) * ((1 + ‖x‖) ^ 4)⁻¹ := by
    intro x
    have hpos : 0 < (1 + ‖x‖) ^ 4 := by positivity
    by_cases hx : ‖x‖ ≤ R₁
    · have hu := norm_biotSavartVelocity_inner_le hg hR hM hsupp hbound hx
      have h1 : ‖biotSavartVelocity g x‖ ^ 2 ≤ (I_in * M) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu 2
      have h2 : (1 : ℝ) ≤ (1 + R₁) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hpos]
        gcongr
      have h3 : (I_in * M) ^ 2 ≤ (I_in ^ 2 * (1 + R₁) ^ 4 * M ^ 2) * ((1 + ‖x‖) ^ 4)⁻¹ := by
        calc (I_in * M) ^ 2 = (I_in * M) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (I_in * M) ^ 2 * ((1 + R₁) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = (I_in ^ 2 * (1 + R₁) ^ 4 * M ^ 2) * ((1 + ‖x‖) ^ 4)⁻¹ := by ring
      have h4 : I_in ^ 2 * (1 + R₁) ^ 4 ≤ B₀ :=
        le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by positivity) 4) (sq_nonneg _))
      calc ‖biotSavartVelocity g x‖ ^ 2
          ≤ (I_in * M) ^ 2 := h1
        _ ≤ (I_in ^ 2 * (1 + R₁) ^ 4 * M ^ 2) * ((1 + ‖x‖) ^ 4)⁻¹ := h3
        _ ≤ (B₀ * M ^ 2) * ((1 + ‖x‖) ^ 4)⁻¹ := by gcongr
    · replace hx := not_le.mp hx
      have hx0 : 0 < ‖x‖ := hR₁.trans hx
      have hsupp' : ∀ y, g y ≠ 0 → ‖y‖ ≤ R := fun y hy => by
        by_contra hgt
        exact hy (hsupp y (lt_of_not_ge hgt))
      have hu := norm_biotSavartVelocity_le hg hc hsupp' hx.le hx0
      have hint_g := integral_norm_le_of_ball hg hM hsupp hbound
      have hu2 : ‖biotSavartVelocity g x‖ ≤ C_out * M / ‖x‖ ^ 2 := by
        calc ‖biotSavartVelocity g x‖
            ≤ ‖crossCLM‖ / Real.pi * (∫ y, ‖g y‖) / ‖x‖ ^ 2 := hu
          _ ≤ ‖crossCLM‖ / Real.pi * (M * V_R) / ‖x‖ ^ 2 := by gcongr
          _ = C_out * M / ‖x‖ ^ 2 := by dsimp only [C_out]; ring
      have hratio : 1 + ‖x‖ ≤ (1 + 1 / R₁) * ‖x‖ := by
        have h1 : 1 ≤ (1 / R₁) * ‖x‖ := by
          rw [one_div, inv_mul_eq_div, one_le_div hR₁]
          exact hx.le
        linarith
      have hpow4 : (1 + ‖x‖) ^ 4 ≤ (1 + 1 / R₁) ^ 4 * ‖x‖ ^ 4 := by
        calc (1 + ‖x‖) ^ 4 ≤ ((1 + 1 / R₁) * ‖x‖) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hratio 4
          _ = (1 + 1 / R₁) ^ 4 * ‖x‖ ^ 4 := mul_pow _ _ 4
      have hinv : (‖x‖ ^ 4)⁻¹ ≤ (1 + 1 / R₁) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      have h1 : ‖biotSavartVelocity g x‖ ^ 2 ≤ (C_out * M) ^ 2 * (‖x‖ ^ 4)⁻¹ := by
        calc ‖biotSavartVelocity g x‖ ^ 2
            ≤ (C_out * M / ‖x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu2 2
          _ = (C_out * M) ^ 2 * (‖x‖ ^ 4)⁻¹ := by
              rw [div_pow, ← pow_mul, div_eq_mul_inv]
      have h2 : (1 + 1 / R₁) ^ 4 * C_out ^ 2 ≤ B₀ :=
        le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 4))
      calc ‖biotSavartVelocity g x‖ ^ 2
          ≤ (C_out * M) ^ 2 * (‖x‖ ^ 4)⁻¹ := h1
        _ ≤ (C_out * M) ^ 2 * ((1 + 1 / R₁) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = ((1 + 1 / R₁) ^ 4 * C_out ^ 2 * M ^ 2) * ((1 + ‖x‖) ^ 4)⁻¹ := by ring
        _ ≤ (B₀ * M ^ 2) * ((1 + ‖x‖) ^ 4)⁻¹ := by gcongr
  unfold kineticEnergy
  have hint := integral_mono (integrable_kineticEnergy_density hg hc)
    (hbase.const_mul (B₀ * M ^ 2)) hpt
  rw [integral_const_mul] at hint
  calc (∫ x, ‖biotSavartVelocity g x‖ ^ 2) / 2
      ≤ (B₀ * M ^ 2 * J) / 2 := div_le_div_of_nonneg_right hint (by norm_num)
    _ = (B₀ * J / 2) * M ^ 2 := by ring

/-- Cauchy–Schwarz inequality for whole-space Biot–Savart cross-energy from nonnegativity
of the quadratic energy polynomial `E(f + t g) ≥ 0`. -/
theorem abs_biotSavartCrossEnergy_le {f g : E → E}
    (hf : Continuous f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (hcg : HasCompactSupport g) :
    |biotSavartCrossEnergy f g| ≤ 2 * Real.sqrt (kineticEnergy f) * Real.sqrt (kineticEnergy g) := by
  have hEf : 0 ≤ kineticEnergy f := kineticEnergy_nonneg hf hcf
  have hEg : 0 ≤ kineticEnergy g := kineticEnergy_nonneg hg hcg
  have hquad (t : ℝ) : 0 ≤ kineticEnergy f + t * biotSavartCrossEnergy f g +
      t ^ 2 * kineticEnergy g := by
    rw [← biotSavart_affine_kineticEnergy hf hcf hg hcg t]
    exact kineticEnergy_nonneg (hf.add (continuous_const.smul hg))
      (HasCompactSupport.add hcf (hcg.smul_left))
  have hdisc : biotSavartCrossEnergy f g ^ 2 ≤ 4 * kineticEnergy f * kineticEnergy g := by
    by_cases h0 : kineticEnergy g = 0
    · rw [h0, mul_zero]
      have hlin (t : ℝ) : 0 ≤ kineticEnergy f + t * biotSavartCrossEnergy f g := by
        simpa [h0] using hquad t
      have hzero : biotSavartCrossEnergy f g = 0 := by
        by_contra hne
        have hbad := hlin (-(kineticEnergy f + 1) / biotSavartCrossEnergy f g)
        have hsimp : -(kineticEnergy f + 1) / biotSavartCrossEnergy f g *
            biotSavartCrossEnergy f g = -(kineticEnergy f + 1) := div_mul_cancel₀ _ hne
        linarith
      rw [hzero]; norm_num
    · have hEgpos : 0 < kineticEnergy g := lt_of_le_of_ne hEg (Ne.symm h0)
      have hmin := hquad (-biotSavartCrossEnergy f g / (2 * kineticEnergy g))
      have hmul : 0 ≤ 4 * kineticEnergy g * (kineticEnergy f +
          (-biotSavartCrossEnergy f g / (2 * kineticEnergy g)) * biotSavartCrossEnergy f g +
          (-biotSavartCrossEnergy f g / (2 * kineticEnergy g)) ^ 2 * kineticEnergy g) :=
        mul_nonneg (by positivity) hmin
      have halg : 4 * kineticEnergy g * (kineticEnergy f +
          (-biotSavartCrossEnergy f g / (2 * kineticEnergy g)) * biotSavartCrossEnergy f g +
          (-biotSavartCrossEnergy f g / (2 * kineticEnergy g)) ^ 2 * kineticEnergy g) =
          4 * kineticEnergy f * kineticEnergy g - biotSavartCrossEnergy f g ^ 2 := by
        field_simp [hEgpos.ne']
        ring
      linarith
  have hrhs_sq : (2 * Real.sqrt (kineticEnergy f) * Real.sqrt (kineticEnergy g)) ^ 2 =
      4 * kineticEnergy f * kineticEnergy g := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hEf, Real.sq_sqrt hEg]
    ring
  exact (abs_le_of_sq_le_sq' (by rwa [sq_abs, hrhs_sq]) (by positivity)).2

/-- Uniform `C⁰(B̄_R)` bound on hydrodynamic linear impulse. -/
theorem norm_hydrodynamicImpulse_le_of_support_ball {g : E → E} {R M : ℝ}
    (hg : Continuous g) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hsupp : ∀ x, R < ‖x‖ → g x = 0) (hbound : ∀ x, ‖g x‖ ≤ M) :
    ‖hydrodynamicImpulse g‖ ≤
      ((1 / 2 : ℝ) * ‖crossCLM‖ * R * (volume (closedBall (0 : E) R)).toReal) * M := by
  have hc := hasCompactSupport_of_support_ball hsupp
  have hint := integrable_hydrodynamicImpulseDensity hg hc
  have hgn : Integrable (fun y => ‖g y‖) := hg.norm.integrable_of_hasCompactSupport hc.norm
  have hpt : ∀ y : E, ‖ThinTube.cross y (g y)‖ ≤ (‖crossCLM‖ * R) * ‖g y‖ := fun y => by
    by_cases hy : g y = 0
    · simp [hy, ← crossCLM_apply]
    · have hyR : ‖y‖ ≤ R := by
        by_contra hgt
        exact hy (hsupp y (lt_of_not_ge hgt))
      calc ‖ThinTube.cross y (g y)‖
          ≤ ‖crossCLM‖ * ‖y‖ * ‖g y‖ := cross_norm_le y (g y)
        _ ≤ ‖crossCLM‖ * R * ‖g y‖ := by gcongr
  unfold hydrodynamicImpulse
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖∫ y, ThinTube.cross y (g y)‖
      ≤ (1 / 2 : ℝ) * ∫ y, ‖ThinTube.cross y (g y)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * ∫ y, (‖crossCLM‖ * R) * ‖g y‖ :=
        mul_le_mul_of_nonneg_left (integral_mono hint.norm (hgn.const_mul _) hpt) (by positivity)
    _ = (1 / 2 : ℝ) * (‖crossCLM‖ * R) * ∫ y, ‖g y‖ := by rw [integral_const_mul]; ring
    _ ≤ (1 / 2 : ℝ) * (‖crossCLM‖ * R) * (M * (volume (closedBall (0 : E) R)).toReal) := by
        gcongr
        exact integral_norm_le_of_ball hg hM hsupp hbound
    _ = ((1 / 2 : ℝ) * ‖crossCLM‖ * R * (volume (closedBall (0 : E) R)).toReal) * M := by ring

/-- Uniform `C⁰(B̄_R)` bound on hydrodynamic angular impulse. -/
theorem norm_hydrodynamicAngularImpulse_le_of_support_ball {g : E → E} {R M : ℝ}
    (hg : Continuous g) (_hR : 0 ≤ R) (hM : 0 ≤ M)
    (hsupp : ∀ x, R < ‖x‖ → g x = 0) (hbound : ∀ x, ‖g x‖ ≤ M) :
    ‖VariationalEulerBridge.hydrodynamicAngularImpulse g‖ ≤
      ((1 / 2 : ℝ) * R ^ 2 * (volume (closedBall (0 : E) R)).toReal) * M := by
  have hc := hasCompactSupport_of_support_ball hsupp
  have hint := integrable_hydrodynamicAngularImpulseDensity hg hc
  have hgn : Integrable (fun y => ‖g y‖) := hg.norm.integrable_of_hasCompactSupport hc.norm
  have hpt : ∀ y : E, ‖‖y‖ ^ 2 • g y‖ ≤ R ^ 2 * ‖g y‖ := fun y => by
    by_cases hy : g y = 0
    · simp [hy]
    · have hyR : ‖y‖ ≤ R := by
        by_contra hgt
        exact hy (hsupp y (lt_of_not_ge hgt))
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
  unfold VariationalEulerBridge.hydrodynamicAngularImpulse
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖∫ y, ‖y‖ ^ 2 • g y‖
      ≤ (1 / 2 : ℝ) * ∫ y, ‖‖y‖ ^ 2 • g y‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * ∫ y, R ^ 2 * ‖g y‖ :=
        mul_le_mul_of_nonneg_left (integral_mono hint.norm (hgn.const_mul _) hpt) (by positivity)
    _ = (1 / 2 : ℝ) * R ^ 2 * ∫ y, ‖g y‖ := by rw [integral_const_mul]; ring
    _ ≤ (1 / 2 : ℝ) * R ^ 2 * (M * (volume (closedBall (0 : E) R)).toReal) := by
        gcongr
        exact integral_norm_le_of_ball hg hM hsupp hbound
    _ = ((1 / 2 : ℝ) * R ^ 2 * (volume (closedBall (0 : E) R)).toReal) * M := by ring

/-! ### 2. Exact differentiation along nonlinear paths and T049 material push-forwards -/

/-- A nonlinear path `path : ℝ → E → E` of continuous vorticities uniformly supported in
`closedBall 0 R` with uniform `o(s)` tangent `δ` at `s = 0` in `C⁰(B̄_R)`. -/
structure UniformTangentPath where
  path : ℝ → E → E
  δ : E → E
  R : ℝ
  hR : 0 < R
  continuous_path : ∀ s, Continuous (path s)
  continuous_δ : Continuous δ
  support_path : ∀ s x, R < ‖x‖ → path s x = 0
  support_δ : ∀ x, R < ‖x‖ → δ x = 0
  uniform_o : ∀ ε > 0, ∃ ρ > 0, ∀ s, |s| < ρ →
    ∀ x, ‖path s x - path 0 x - s • δ x‖ ≤ ε * |s|

private def UniformTangentPath.rem (P : UniformTangentPath) (s : ℝ) : E → E :=
  fun x => P.path s x - P.path 0 x - s • P.δ x

private theorem UniformTangentPath.rem_continuous (P : UniformTangentPath) (s : ℝ) :
    Continuous (P.rem s) :=
  ((P.continuous_path s).sub (P.continuous_path 0)).sub (P.continuous_δ.const_smul s)

private theorem UniformTangentPath.rem_support (P : UniformTangentPath) (s : ℝ) (x : E)
    (hx : P.R < ‖x‖) : P.rem s x = 0 := by
  simp [UniformTangentPath.rem, P.support_path s x hx, P.support_path 0 x hx, P.support_δ x hx]

private theorem UniformTangentPath.path_eq_affine_add_rem (P : UniformTangentPath) (s : ℝ) :
    P.path s = (P.path 0 + s • P.δ) + P.rem s := by
  funext x
  simp [UniformTangentPath.rem]

private theorem hasDerivAt_zero_of_remainder_isLittleO {F : ℝ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∃ ρ > 0, ∀ s, |s| < ρ → |F s - F 0 - s * L| ≤ ε * |s|) :
    HasDerivAt F L 0 := by
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨ρ, hρ, hbound⟩ := h c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  simpa only [sub_zero, smul_eq_mul, Real.norm_eq_abs] using hbound s hs

/-- Exact derivative of whole-space Biot–Savart kinetic energy along a nonlinear
`UniformTangentPath`. -/
theorem kineticEnergy_hasDerivAt_of_uniformTangent (P : UniformTangentPath) :
    HasDerivAt (fun s => kineticEnergy (P.path s)) (biotSavartCrossEnergy (P.path 0) P.δ) 0 := by
  obtain ⟨C, hC, hCE⟩ := exists_biotSavart_kineticEnergy_bound P.hR
  have hc0 := hasCompactSupport_of_support_ball (P.support_path 0)
  have hcδ := hasCompactSupport_of_support_ball P.support_δ
  have hE0 := kineticEnergy_nonneg (P.continuous_path 0) hc0
  have hEδ := kineticEnergy_nonneg P.continuous_δ hcδ
  apply hasDerivAt_zero_of_remainder_isLittleO
  intro ε hε
  let A : ℝ := 2 * Real.sqrt (kineticEnergy (P.path 0) + |biotSavartCrossEnergy (P.path 0) P.δ| +
    kineticEnergy P.δ) * Real.sqrt C + C + 1
  have hA : 0 < A := by positivity
  let η : ℝ := min 1 (ε / (2 * A))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨ρ₀, hρ₀, hrem⟩ := P.uniform_o η hη
  let ρ : ℝ := min (min ρ₀ 1) (ε / (2 * (kineticEnergy P.δ + 1)))
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ zero_lt_one) (div_pos hε (by positivity))
  refine ⟨ρ, hρ, fun s hs => ?_⟩
  have hs_ρ₀ : |s| < ρ₀ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_one : |s| ≤ 1 := (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hs_quad : |s| * kineticEnergy P.δ ≤ ε / 2 := by
    have h1 : |s| ≤ ε / (2 * (kineticEnergy P.δ + 1)) := (hs.trans_le (min_le_right _ _)).le
    have h2 : |s| * (kineticEnergy P.δ + 1) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ kineticEnergy P.δ + 1)
      calc |s| * (kineticEnergy P.δ + 1)
          ≤ ε / (2 * (kineticEnergy P.δ + 1)) * (kineticEnergy P.δ + 1) := this
        _ = ε / 2 := by field_simp [(by positivity : kineticEnergy P.δ + 1 ≠ 0)]
    linarith [abs_nonneg s]
  have haff_c : Continuous (P.path 0 + s • P.δ) :=
    (P.continuous_path 0).add (continuous_const.smul P.continuous_δ)
  have haff_s : HasCompactSupport (P.path 0 + s • P.δ) := HasCompactSupport.add hc0 hcδ.smul_left
  have hrem_c := P.rem_continuous s
  have hrem_s := hasCompactSupport_of_support_ball (P.rem_support s)
  have hErem : kineticEnergy (P.rem s) ≤ C * (η * |s|) ^ 2 :=
    hCE (P.rem s) (η * |s|) hrem_c (by positivity) (P.rem_support s) (hrem s hs_ρ₀)
  have hEaff : kineticEnergy (P.path 0 + s • P.δ) ≤
      kineticEnergy (P.path 0) + |biotSavartCrossEnergy (P.path 0) P.δ| + kineticEnergy P.δ := by
    rw [biotSavart_affine_kineticEnergy (P.continuous_path 0) hc0 P.continuous_δ hcδ s]
    have h1 : s * biotSavartCrossEnergy (P.path 0) P.δ ≤ |biotSavartCrossEnergy (P.path 0) P.δ| := by
      calc s * biotSavartCrossEnergy (P.path 0) P.δ
          ≤ |s * biotSavartCrossEnergy (P.path 0) P.δ| := le_abs_self _
        _ = |s| * |biotSavartCrossEnergy (P.path 0) P.δ| := abs_mul _ _
        _ ≤ 1 * |biotSavartCrossEnergy (P.path 0) P.δ| := mul_le_mul_of_nonneg_right hs_one (abs_nonneg _)
        _ = |biotSavartCrossEnergy (P.path 0) P.δ| := one_mul _
    have h2 : s ^ 2 * kineticEnergy P.δ ≤ kineticEnergy P.δ := by
      have hs2 : s ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg s]
      nlinarith
    linarith
  have hsqrt_rem : Real.sqrt (kineticEnergy (P.rem s)) ≤ Real.sqrt C * (η * |s|) := by
    calc Real.sqrt (kineticEnergy (P.rem s))
        ≤ Real.sqrt (C * (η * |s|) ^ 2) := Real.sqrt_le_sqrt hErem
      _ = Real.sqrt C * Real.sqrt ((η * |s|) ^ 2) := Real.sqrt_mul hC _
      _ = Real.sqrt C * (η * |s|) := by rw [Real.sqrt_sq (by positivity)]
  have hcross : |biotSavartCrossEnergy (P.path 0 + s • P.δ) (P.rem s)| ≤
      (2 * Real.sqrt (kineticEnergy (P.path 0) + |biotSavartCrossEnergy (P.path 0) P.δ| +
        kineticEnergy P.δ) * Real.sqrt C) * (η * |s|) := by
    calc |biotSavartCrossEnergy (P.path 0 + s • P.δ) (P.rem s)|
        ≤ 2 * Real.sqrt (kineticEnergy (P.path 0 + s • P.δ)) * Real.sqrt (kineticEnergy (P.rem s)) :=
          abs_biotSavartCrossEnergy_le haff_c haff_s hrem_c hrem_s
      _ ≤ 2 * Real.sqrt (kineticEnergy (P.path 0) + |biotSavartCrossEnergy (P.path 0) P.δ| +
            kineticEnergy P.δ) * (Real.sqrt C * (η * |s|)) := by
          gcongr
      _ = _ := by ring
  have hsplit : kineticEnergy (P.path s) - kineticEnergy (P.path 0) -
      s * biotSavartCrossEnergy (P.path 0) P.δ =
      s ^ 2 * kineticEnergy P.δ + biotSavartCrossEnergy (P.path 0 + s • P.δ) (P.rem s) +
        kineticEnergy (P.rem s) := by
    have h1 := biotSavart_affine_kineticEnergy haff_c haff_s hrem_c hrem_s 1
    rw [one_smul, one_mul, one_pow, one_mul, ← P.path_eq_affine_add_rem s] at h1
    rw [h1, biotSavart_affine_kineticEnergy (P.continuous_path 0) hc0 P.continuous_δ hcδ s]
    ring
  rw [hsplit]
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_eps : η * A ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * A))) hA.le
    calc η * A ≤ ε / (2 * A) * A := this
      _ = ε / 2 := by field_simp [hA.ne']
  have hErem_lin : kineticEnergy (P.rem s) ≤ C * (η * |s|) := by
    have hle : η * |s| ≤ 1 := by nlinarith [abs_nonneg s]
    have hsq : (η * |s|) ^ 2 ≤ η * |s| := by nlinarith [mul_nonneg hη.le (abs_nonneg s)]
    exact hErem.trans (mul_le_mul_of_nonneg_left hsq hC)
  have hquad_abs : |s ^ 2 * kineticEnergy P.δ| ≤ (ε / 2) * |s| := by
    rw [abs_of_nonneg (by positivity), ← sq_abs, sq, mul_assoc, mul_comm |s| (|s| * kineticEnergy P.δ)]
    exact mul_le_mul_of_nonneg_right hs_quad (abs_nonneg s)
  have hrem_abs : |kineticEnergy (P.rem s)| ≤ C * (η * |s|) := by
    rwa [abs_of_nonneg (kineticEnergy_nonneg hrem_c hrem_s)]
  calc |s ^ 2 * kineticEnergy P.δ + biotSavartCrossEnergy (P.path 0 + s • P.δ) (P.rem s) +
          kineticEnergy (P.rem s)|
      ≤ |s ^ 2 * kineticEnergy P.δ| + |biotSavartCrossEnergy (P.path 0 + s • P.δ) (P.rem s)| +
          |kineticEnergy (P.rem s)| := by
        linarith [abs_add_le (s ^ 2 * kineticEnergy P.δ + biotSavartCrossEnergy (P.path 0 + s • P.δ) (P.rem s))
            (kineticEnergy (P.rem s)),
          abs_add_le (s ^ 2 * kineticEnergy P.δ) (biotSavartCrossEnergy (P.path 0 + s • P.δ) (P.rem s))]
    _ ≤ (ε / 2) * |s| + (2 * Real.sqrt (kineticEnergy (P.path 0) +
          |biotSavartCrossEnergy (P.path 0) P.δ| + kineticEnergy P.δ) * Real.sqrt C) * (η * |s|) +
          C * (η * |s|) := by linarith
    _ ≤ (ε / 2) * |s| + (η * A) * |s| := by
        have : 0 ≤ η * |s| := by positivity
        dsimp only [A]
        nlinarith
    _ ≤ (ε / 2) * |s| + (ε / 2) * |s| := by gcongr
    _ = ε * |s| := by ring

/-- Exact derivative of hydrodynamic linear impulse along a nonlinear `UniformTangentPath`. -/
theorem hydrodynamicImpulse_hasDerivAt_of_uniformTangent (P : UniformTangentPath) :
    HasDerivAt (fun s => hydrodynamicImpulse (P.path s)) (hydrodynamicImpulse P.δ) 0 := by
  have hc0 := hasCompactSupport_of_support_ball (P.support_path 0)
  have hcδ := hasCompactSupport_of_support_ball P.support_δ
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let K : ℝ := (1 / 2 : ℝ) * ‖crossCLM‖ * P.R * (volume (closedBall (0 : E) P.R)).toReal + 1
  have hK : 0 < K := by
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖crossCLM‖ * P.R * (volume (closedBall (0 : E) P.R)).toReal :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg crossCLM)) P.hR.le)
        ENNReal.toReal_nonneg
    dsimp only [K]; linarith
  obtain ⟨ρ, hρ, hrem⟩ := P.uniform_o (c / K) (div_pos hc hK)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  have hrc := P.rem_continuous s
  have hrs := hasCompactSupport_of_support_ball (P.rem_support s)
  have hdiff : hydrodynamicImpulse (P.path s) - hydrodynamicImpulse (P.path 0) -
      s • hydrodynamicImpulse P.δ = hydrodynamicImpulse (P.rem s) := by
    have h1 : P.path s = (P.path 0 + s • P.δ) + P.rem s := P.path_eq_affine_add_rem s
    have hpt1 : (fun x => ThinTube.cross x ((P.path s) x)) =
        fun x => ThinTube.cross x ((P.path 0) x) + s • ThinTube.cross x (P.δ x) +
          ThinTube.cross x (P.rem s x) := by
      funext x
      rw [h1]
      change crossCLM x (P.path 0 x + s • P.δ x + P.rem s x) = _
      rw [map_add, map_add, map_smul, crossCLM_apply, crossCLM_apply, crossCLM_apply]
    have hi0 := integrable_hydrodynamicImpulseDensity (P.continuous_path 0) hc0
    have hiδ := integrable_hydrodynamicImpulseDensity P.continuous_δ hcδ
    have hir := integrable_hydrodynamicImpulseDensity hrc hrs
    have hi_sδ : Integrable (fun x => s • ThinTube.cross x (P.δ x)) := hiδ.smul s
    have hi_sum : Integrable (fun x => ThinTube.cross x ((P.path 0) x) +
        s • ThinTube.cross x (P.δ x)) := hi0.add hi_sδ
    unfold hydrodynamicImpulse
    rw [hpt1, integral_add hi_sum hir, integral_add hi0 hi_sδ,
      integral_smul, smul_add, smul_add, smul_comm (1 / 2 : ℝ) s]
    abel
  simp only [sub_zero, Real.norm_eq_abs]
  rw [hdiff]
  calc ‖hydrodynamicImpulse (P.rem s)‖
      ≤ ((1 / 2 : ℝ) * ‖crossCLM‖ * P.R * (volume (closedBall (0 : E) P.R)).toReal) *
          ((c / K) * |s|) :=
        norm_hydrodynamicImpulse_le_of_support_ball hrc P.hR.le (by positivity)
          (P.rem_support s) (hrem s hs)
    _ ≤ K * ((c / K) * |s|) := by
        gcongr
        dsimp only [K]; linarith
    _ = c * |s| := by field_simp [hK.ne']

/-- Exact derivative of hydrodynamic angular impulse along a nonlinear `UniformTangentPath`. -/
theorem hydrodynamicAngularImpulse_hasDerivAt_of_uniformTangent (P : UniformTangentPath) :
    HasDerivAt (fun s => VariationalEulerBridge.hydrodynamicAngularImpulse (P.path s))
      (VariationalEulerBridge.hydrodynamicAngularImpulse P.δ) 0 := by
  have hc0 := hasCompactSupport_of_support_ball (P.support_path 0)
  have hcδ := hasCompactSupport_of_support_ball P.support_δ
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let K : ℝ := (1 / 2 : ℝ) * P.R ^ 2 * (volume (closedBall (0 : E) P.R)).toReal + 1
  have hK : 0 < K := by positivity
  obtain ⟨ρ, hρ, hrem⟩ := P.uniform_o (c / K) (div_pos hc hK)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  have hrc := P.rem_continuous s
  have hrs := hasCompactSupport_of_support_ball (P.rem_support s)
  have hdiff : VariationalEulerBridge.hydrodynamicAngularImpulse (P.path s) -
      VariationalEulerBridge.hydrodynamicAngularImpulse (P.path 0) -
      s • VariationalEulerBridge.hydrodynamicAngularImpulse P.δ =
      VariationalEulerBridge.hydrodynamicAngularImpulse (P.rem s) := by
    have h1 : P.path s = (P.path 0 + s • P.δ) + P.rem s := P.path_eq_affine_add_rem s
    have hpt1 : (fun x => ‖x‖ ^ 2 • (P.path s) x) =
        fun x => ‖x‖ ^ 2 • (P.path 0) x + s • (‖x‖ ^ 2 • P.δ x) + ‖x‖ ^ 2 • P.rem s x := by
      funext x
      rw [h1]
      change ‖x‖ ^ 2 • (P.path 0 x + s • P.δ x + P.rem s x) = _
      rw [smul_add, smul_add, smul_comm (‖x‖ ^ 2) s]
    have hi0 := integrable_hydrodynamicAngularImpulseDensity (P.continuous_path 0) hc0
    have hiδ := integrable_hydrodynamicAngularImpulseDensity P.continuous_δ hcδ
    have hir := integrable_hydrodynamicAngularImpulseDensity hrc hrs
    have hi_sδ : Integrable (fun x => s • (‖x‖ ^ 2 • P.δ x)) := hiδ.smul s
    have hi_sum : Integrable (fun x => ‖x‖ ^ 2 • (P.path 0) x + s • (‖x‖ ^ 2 • P.δ x)) :=
      hi0.add hi_sδ
    unfold VariationalEulerBridge.hydrodynamicAngularImpulse
    rw [hpt1, integral_add hi_sum hir, integral_add hi0 hi_sδ,
      integral_smul, smul_add, smul_add, smul_comm (-(1 / 2 : ℝ)) s]
    abel
  simp only [sub_zero, Real.norm_eq_abs]
  rw [hdiff]
  calc ‖VariationalEulerBridge.hydrodynamicAngularImpulse (P.rem s)‖
      ≤ ((1 / 2 : ℝ) * P.R ^ 2 * (volume (closedBall (0 : E) P.R)).toReal) *
          ((c / K) * |s|) :=
        norm_hydrodynamicAngularImpulse_le_of_support_ball hrc P.hR.le (by positivity)
          (P.rem_support s) (hrem s hs)
    _ ≤ K * ((c / K) * |s|) := by
        gcongr
        dsimp only [K]; linarith
    _ = c * |s| := by field_simp [hK.ne']

/-- Exact derivative of the constrained energy–impulse functional along any nonlinear
`UniformTangentPath`. -/
theorem constrainedEnergyImpulse_hasDerivAt_of_uniformTangent
    (P : UniformTangentPath) (d Ω : E) :
    HasDerivAt (fun s => constrainedEnergyImpulse (P.path s) d Ω)
      (biotSavartCrossEnergy (P.path 0) P.δ - ⟪d, hydrodynamicImpulse P.δ⟫_ℝ -
        ⟪Ω, VariationalEulerBridge.hydrodynamicAngularImpulse P.δ⟫_ℝ) 0 := by
  have hE := kineticEnergy_hasDerivAt_of_uniformTangent P
  have hP := ((innerSL ℝ d).hasFDerivAt.comp_hasDerivAt 0
    (hydrodynamicImpulse_hasDerivAt_of_uniformTangent P))
  have hJ := ((innerSL ℝ Ω).hasFDerivAt.comp_hasDerivAt 0
    (hydrodynamicAngularImpulse_hasDerivAt_of_uniformTangent P))
  exact (hE.sub hP).sub hJ

/-- Smooth finite-time material flow `(Φ, Ψ)` generating a T049 Cauchy push-forward
`ω_mat(s)(y) = D_x Φ(s, Ψ(s, y)) (ω₀(Ψ(s, y)))` with initial velocity `η`. -/
structure MaterialPushForward (η : SolenoidalVariation) where
  Φ : ℝ × E → E
  Ψ : ℝ × E → E
  smooth_Φ : ContDiff ℝ 2 Φ
  smooth_Ψ : ContDiff ℝ 1 Ψ
  init_Φ : ∀ x, Φ (0, x) = x
  init_Ψ : ∀ y, Ψ (0, y) = y
  right_inv : ∀ s y, Φ (s, Ψ (s, y)) = y
  vel_zero : ∀ x, fderiv ℝ Φ (0, x) (1, 0) = η.eta x

/-- Nonlinear T049 Cauchy push-forward vorticity along a `MaterialPushForward`. -/
def MaterialPushForward.vorticity {η : SolenoidalVariation} (F : MaterialPushForward η)
    (ω₀ : E → E) (s : ℝ) (y : E) : E :=
  fderiv ℝ (fun x => F.Φ (s, x)) (F.Ψ (s, y)) (ω₀ (F.Ψ (s, y)))

private theorem MaterialPushForward.fderiv_Φ_zero {η : SolenoidalVariation}
    (F : MaterialPushForward η) (x : E) :
    fderiv ℝ (fun z => F.Φ (0, z)) x = ContinuousLinearMap.id ℝ E := by
  have hfun : (fun z : E => F.Φ (0, z)) = id := funext F.init_Φ
  rw [hfun, fderiv_id]

private theorem MaterialPushForward.deriv_Ψ_zero {η : SolenoidalVariation}
    (F : MaterialPushForward η) (y : E) :
    HasDerivAt (fun s => F.Ψ (s, y)) (-η.eta y) 0 := by
  have hΨ : HasDerivAt (fun s => F.Ψ (s, y)) (fderiv ℝ F.Ψ (0, y) (1, 0)) 0 :=
    (F.smooth_Ψ.differentiable one_ne_zero (0, y)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 y))
  have hΦ : HasFDerivAt F.Φ (fderiv ℝ F.Φ (0, y)) (0, F.Ψ (0, y)) := by
    rw [F.init_Ψ]
    exact (F.smooth_Φ.differentiable (by norm_num) (0, y)).hasFDerivAt
  have hpair : HasDerivAt (fun s => (s, F.Ψ (s, y))) (1, fderiv ℝ F.Ψ (0, y) (1, 0)) 0 :=
    (hasDerivAt_id' 0).prodMk hΨ
  have hcomp : HasDerivAt (fun s => F.Φ (s, F.Ψ (s, y)))
      (fderiv ℝ F.Φ (0, y) (1, fderiv ℝ F.Ψ (0, y) (1, 0))) 0 :=
    hΦ.comp_hasDerivAt 0 hpair
  have hconst : HasDerivAt (fun s => F.Φ (s, F.Ψ (s, y))) 0 0 := by
    simp_rw [F.right_inv]
    exact hasDerivAt_const 0 y
  have hzero := hcomp.unique hconst
  have hsplit : (1, fderiv ℝ F.Ψ (0, y) (1, 0)) =
      ((1 : ℝ), (0 : E)) + ((0 : ℝ), fderiv ℝ F.Ψ (0, y) (1, 0)) := by ext <;> simp
  have hspace : fderiv ℝ F.Φ (0, y) (0, fderiv ℝ F.Ψ (0, y) (1, 0)) =
      fderiv ℝ F.Ψ (0, y) (1, 0) := by
    have hs : HasFDerivAt (fun z : E => F.Φ (0, z))
        ((fderiv ℝ F.Φ (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      (F.smooth_Φ.differentiable (by norm_num) (0, y)).hasFDerivAt.comp y
        ((hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y))
    have hfeq := hs.fderiv.symm.trans (F.fderiv_Φ_zero y)
    exact congrArg (fun L : E →L[ℝ] E => L (fderiv ℝ F.Ψ (0, y) (1, 0))) hfeq
  rw [hsplit, map_add, F.vel_zero y, hspace] at hzero
  have heq : fderiv ℝ F.Ψ (0, y) (1, 0) = -η.eta y := eq_neg_of_add_eq_zero_right hzero
  rwa [heq] at hΨ

private theorem MaterialPushForward.vorticity_zero {η : SolenoidalVariation}
    (F : MaterialPushForward η) (ω₀ : E → E) (y : E) :
    F.vorticity ω₀ 0 y = ω₀ y := by
  unfold MaterialPushForward.vorticity
  rw [F.init_Ψ, F.fderiv_Φ_zero]
  rfl

private theorem MaterialPushForward.vorticity_contDiff {η : SolenoidalVariation}
    (F : MaterialPushForward η) {ω₀ : E → E} (hω : ContDiff ℝ 1 ω₀) :
    ContDiff ℝ 1 (fun q : ℝ × E => F.vorticity ω₀ q.1 q.2) := by
  have hD : ContDiff ℝ 1 (fun p : ℝ × E =>
      (fderiv ℝ F.Φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E |>.flip (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp
      (F.smooth_Φ.fderiv_right (m := 1) (by norm_num))
  have hmap : ContDiff ℝ 1 (fun q : ℝ × E => (q.1, F.Ψ q)) :=
    contDiff_fst.prodMk F.smooth_Ψ
  have heq : (fun q : ℝ × E => F.vorticity ω₀ q.1 q.2) =
      fun q => ((fderiv ℝ F.Φ (q.1, F.Ψ q)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (ω₀ (F.Ψ q)) := by
    funext ⟨s, y⟩
    unfold MaterialPushForward.vorticity
    have hs : HasFDerivAt (fun z : E => F.Φ (s, z))
        ((fderiv ℝ F.Φ (s, F.Ψ (s, y))).comp (ContinuousLinearMap.inr ℝ ℝ E)) (F.Ψ (s, y)) :=
      (F.smooth_Φ.differentiable (by norm_num) (s, F.Ψ (s, y))).hasFDerivAt.comp (F.Ψ (s, y))
        ((hasFDerivAt_const s (F.Ψ (s, y))).prodMk (hasFDerivAt_id (F.Ψ (s, y))))
    rw [hs.fderiv]
  rw [heq]
  exact (hD.comp hmap).clm_apply (hω.comp F.smooth_Ψ)

/-- **Exact infinitesimal tangent of the nonlinear T049 Cauchy push-forward:**
At `s = 0`, `∂_s (D_x Φ(s, Ψ(s, y)) ω₀(Ψ(s, y))) = Dη(y) ω₀(y) - Dω₀(y) η(y)`. -/
theorem MaterialPushForward.vorticity_hasDerivAt_zero {η : SolenoidalVariation}
    (F : MaterialPushForward η) {ω₀ : E → E} (hω : ContDiff ℝ 1 ω₀) (y : E) :
    HasDerivAt (fun s => F.vorticity ω₀ s y) (isovorticalVariation ω₀ η.eta y) 0 := by
  let L (p : ℝ × E) : E →L[ℝ] E := (fderiv ℝ F.Φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hL_cd : ContDiff ℝ 1 L :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E |>.flip (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp
      (F.smooth_Φ.fderiv_right (m := 1) (by norm_num))
  have hL_apply (s : ℝ) (z : E) : L (s, z) = fderiv ℝ (fun x => F.Φ (s, x)) z := by
    have hs : HasFDerivAt (fun x : E => F.Φ (s, x)) (L (s, z)) z :=
      (F.smooth_Φ.differentiable (by norm_num) (s, z)).hasFDerivAt.comp z
        ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))
    exact hs.fderiv.symm
  have hL_zero_x (z : E) : L (0, z) = ContinuousLinearMap.id ℝ E := by
    rw [hL_apply, F.fderiv_Φ_zero]
  have hDL_space : fderiv ℝ L (0, y) (0, -η.eta y) = 0 := by
    have hconst : (fun z : E => L (0, z)) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext hL_zero_x
    have h1 : HasFDerivAt (fun z : E => L (0, z))
        ((fderiv ℝ L (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      (hL_cd.differentiable one_ne_zero (0, y)).hasFDerivAt.comp y
        ((hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y))
    have h2 : HasFDerivAt (fun z : E => L (0, z)) (0 : E →L[ℝ] (E →L[ℝ] E)) y := by
      rw [hconst]; exact hasFDerivAt_const (ContinuousLinearMap.id ℝ E) y
    exact congrArg (fun T : E →L[ℝ] (E →L[ℝ] E) => T (-η.eta y)) (h1.unique h2)
  have hDL_time : fderiv ℝ L (0, y) (1, 0) = fderiv ℝ η.eta y := by
    ext v
    have hΦ2 : ContDiffAt ℝ 2 F.Φ (0, y) := F.smooth_Φ.contDiffAt
    have hsym := hΦ2.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : E)) ((0 : ℝ), v)
    have hdt : HasFDerivAt (fun p : ℝ × E => fderiv ℝ F.Φ p (0, v))
        ((fderiv ℝ (fderiv ℝ F.Φ) (0, y)).flip (0, v)) (0, y) :=
      (((F.smooth_Φ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        (0, y)).hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) (0, y))).congr_fderiv
        (by simp)
    have hL_eval : HasFDerivAt (fun p : ℝ × E => L p v)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ L (0, y))) (0, y) :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp (0, y)
        (hL_cd.differentiable one_ne_zero (0, y)).hasFDerivAt
    have heq_f : (fun p : ℝ × E => L p v) = fun p => fderiv ℝ F.Φ p (0, v) := rfl
    rw [heq_f] at hL_eval
    have h1 := congrArg (fun T : (ℝ × E) →L[ℝ] E => T (1, 0)) (hL_eval.unique hdt)
    change fderiv ℝ L (0, y) (1, 0) v = fderiv ℝ (fderiv ℝ F.Φ) (0, y) (1, 0) (0, v) at h1
    have hdx : HasFDerivAt (fun x : E => fderiv ℝ F.Φ (0, x) (1, 0))
        (((fderiv ℝ (fderiv ℝ F.Φ) (0, y)).flip (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := by
      have hp : HasFDerivAt (fun p : ℝ × E => fderiv ℝ F.Φ p (1, 0))
          ((fderiv ℝ (fderiv ℝ F.Φ) (0, y)).flip (1, 0)) (0, y) :=
        (((F.smooth_Φ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
          (0, y)).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (0, y))).congr_fderiv
          (by simp)
      exact hp.comp y ((hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y))
    have hη_eq : (fun x : E => fderiv ℝ F.Φ (0, x) (1, 0)) = η.eta := funext F.vel_zero
    rw [hη_eq] at hdx
    have h2 := congrArg (fun T : E →L[ℝ] E => T v) hdx.fderiv
    change fderiv ℝ η.eta y v = fderiv ℝ (fderiv ℝ F.Φ) (0, y) (0, v) (1, 0) at h2
    rw [h1, h2, hsym]
  have hΨ := F.deriv_Ψ_zero y
  have hL_path : HasDerivAt (fun s => L (s, F.Ψ (s, y))) (fderiv ℝ η.eta y) 0 := by
    have hAt : HasFDerivAt L (fderiv ℝ L (0, y)) (0, F.Ψ (0, y)) := by
      rw [F.init_Ψ]; exact (hL_cd.differentiable one_ne_zero (0, y)).hasFDerivAt
    have hcomp := hAt.comp_hasDerivAt 0 ((hasDerivAt_id' 0).prodMk hΨ)
    refine hcomp.congr_deriv ?_
    rw [show ((1 : ℝ), -η.eta y) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), -η.eta y) by ext <;> simp,
      map_add, hDL_time, hDL_space, add_zero]
  have hω_path : HasDerivAt (fun s => ω₀ (F.Ψ (s, y))) (-(fderiv ℝ ω₀ y (η.eta y))) 0 := by
    have hAt : HasFDerivAt ω₀ (fderiv ℝ ω₀ y) (F.Ψ (0, y)) := by
      rw [F.init_Ψ]; exact (hω.differentiable one_ne_zero y).hasFDerivAt
    exact (hAt.comp_hasDerivAt 0 hΨ).congr_deriv (map_neg _ _)
  have hprod := hL_path.clm_apply hω_path
  have hfun : (fun s => L (s, F.Ψ (s, y)) (ω₀ (F.Ψ (s, y)))) = fun s => F.vorticity ω₀ s y := by
    funext s; unfold MaterialPushForward.vorticity; rw [hL_apply]
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [F.init_Ψ, hL_zero_x]
  simp [isovorticalVariation, sub_eq_add_neg]

/-- Any `MaterialPushForward` keeping the pushed-forward vorticity inside a common compact
ball `closedBall 0 R` induces a `UniformTangentPath` with tangent
`isovorticalVariation ω₀ η.eta`. -/
def MaterialPushForward.toUniformTangentPath {η : SolenoidalVariation}
    (F : MaterialPushForward η) {ω₀ : E → E} (hω : ContDiff ℝ ∞ ω₀)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ s x, R < ‖x‖ → F.vorticity ω₀ s x = 0) :
    UniformTangentPath where
  path := F.vorticity ω₀
  δ := isovorticalVariation ω₀ η.eta
  R := R
  hR := hR
  continuous_path := fun s =>
    (F.vorticity_contDiff (hω.of_le (by simp))).continuous.comp
      (continuous_const.prodMk continuous_id)
  continuous_δ := (isovorticalVariation_contDiff hω η).continuous
  support_path := hsupp
  support_δ := fun x hx => by
    have h1 := F.vorticity_hasDerivAt_zero (hω.of_le (by simp)) x
    have h2 : HasDerivAt (fun s => F.vorticity ω₀ s x) 0 0 := by
      simp_rw [hsupp _ x hx]
      exact hasDerivAt_const 0 (0 : E)
    exact h1.unique h2
  uniform_o := by
    intro ε hε
    let G : ℝ × E → E := fun q => F.vorticity ω₀ q.1 q.2
    have hG : ContDiff ℝ 1 G := F.vorticity_contDiff (hω.of_le (by simp))
    let dG : ℝ × E → E := fun q => fderiv ℝ G q (1, 0)
    have hdG_cont : Continuous dG :=
      (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
    let K : Set (ℝ × E) := closedBall (0 : ℝ) 1 ×ˢ closedBall (0 : E) R
    have hK : IsCompact K := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 R)
    have huc := hK.uniformContinuousOn_of_continuous hdG_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨ρ₀, hρ₀, hclose⟩ := huc ε hε
    let ρ : ℝ := min ρ₀ 1
    have hρ : 0 < ρ := lt_min hρ₀ zero_lt_one
    refine ⟨ρ, hρ, fun s hs x => ?_⟩
    by_cases hx : R < ‖x‖
    · have hδ0 : isovorticalVariation ω₀ η.eta x = 0 := by
        have h1 := F.vorticity_hasDerivAt_zero (hω.of_le (by simp)) x
        have h2 : HasDerivAt (fun t => F.vorticity ω₀ t x) 0 0 := by
          simp_rw [hsupp _ x hx]; exact hasDerivAt_const 0 (0 : E)
        exact h1.unique h2
      rw [hsupp s x hx, hsupp 0 x hx, hδ0]
      simp [mul_nonneg hε.le (abs_nonneg s)]
    · replace hx := not_lt.mp hx
      have hδx : dG (0, x) = isovorticalVariation ω₀ η.eta x := by
        have h1 : HasDerivAt (fun t : ℝ => G (t, x)) (dG (0, x)) 0 := by
          simpa only [Function.comp_def, dG] using
            (hG.differentiable one_ne_zero ((0 : ℝ), x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
        exact h1.unique (F.vorticity_hasDerivAt_zero (hω.of_le (by simp)) x)
      let f : ℝ → E := fun t => G (t, x) - G (0, x) - t • dG (0, x)
      have hf0 : f 0 = 0 := by simp [f]
      have hf_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivWithinAt f (dG (t, x) - dG (0, x)) (Set.uIcc (0 : ℝ) s) t := by
        intro t _
        have hGt : HasDerivAt (fun r : ℝ => G (r, x)) (dG (t, x)) t := by
          simpa only [Function.comp_def, dG] using
            (hG.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
        have hlin : HasDerivAt (fun r : ℝ => r • dG (0, x)) (dG (0, x)) t := by
          simpa using (hasDerivAt_id' t).smul_const (dG (0, x))
        exact ((hGt.sub_const (G (0, x))).sub hlin).hasDerivWithinAt
      have hf_bound : ∀ t ∈ Set.uIcc (0 : ℝ) s, ‖dG (t, x) - dG (0, x)‖ ≤ ε := by
        intro t ht
        have ht_abs : |t| ≤ |s| := by
          rcases le_total 0 s with h0s | hs0
          · rw [Set.uIcc_of_le h0s] at ht
            rw [abs_of_nonneg ht.1, abs_of_nonneg h0s]; exact ht.2
          · rw [Set.uIcc_of_ge hs0] at ht
            rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]; linarith [ht.1]
        have ht_ρ : |t| < ρ := lt_of_le_of_lt ht_abs hs
        have ht_K : (t, x) ∈ K := ⟨by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact (ht_ρ.trans_le (min_le_right _ _)).le,
          mem_closedBall_zero_iff.mpr hx⟩
        have h0_K : (0, x) ∈ K := ⟨mem_closedBall_self zero_le_one, mem_closedBall_zero_iff.mpr hx⟩
        have hdist : dist (t, x) (0, x) < ρ₀ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right, Real.norm_eq_abs]
          exact ht_ρ.trans_le (min_le_left _ _)
        exact (hclose (t, x) ht_K (0, x) h0_K hdist).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hf_bound
        (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      simpa only [f, G, hδx] using hmvt

/-- **Story 02 Part 1 endpoint (nonlinear material push-forward energy–impulse derivative):**
Along an actual smooth finite-time T049 material push-forward generated by `η`, the
derivative of `constrainedEnergyImpulse (F.vorticity ω₀ s) d Ω` at `s = 0` equals the
relative Biot–Savart Lamb pairing. -/
theorem materialPushForward_constrainedEnergyImpulse_hasDerivAt_zero
    {ω₀ : E → E} (hω : ContDiff ℝ ∞ ω₀) (hc : HasCompactSupport ω₀)
    (hdiv : ∀ x, rubanFiniteCore_div_x ω₀ x = 0)
    {η : SolenoidalVariation} (F : MaterialPushForward η)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ s x, R < ‖x‖ → F.vorticity ω₀ s x = 0)
    (d Ω : E) :
    HasDerivAt (fun s => constrainedEnergyImpulse (F.vorticity ω₀ s) d Ω)
      (∫ x, ⟪biotSavartVelocity ω₀ x - d - ThinTube.cross Ω x,
        ThinTube.cross (η.eta x) (ω₀ x)⟫_ℝ) 0 := by
  let P := F.toUniformTangentPath hω hR hsupp
  have h1 := constrainedEnergyImpulse_hasDerivAt_of_uniformTangent P d Ω
  have h0 : P.path 0 = ω₀ := funext (F.vorticity_zero ω₀)
  have h2 := constrainedEnergyImpulse_isovortical_hasDerivAt_zero hω hc η d Ω
  have h3 := constrainedEnergyImpulse_hasDerivAt_zero_relative_pairing hω hc hdiv η d Ω
  have hval : biotSavartCrossEnergy ω₀ (isovorticalVariation ω₀ η.eta) -
      ⟪d, hydrodynamicImpulse (isovorticalVariation ω₀ η.eta)⟫_ℝ -
      ⟪Ω, VariationalEulerBridge.hydrodynamicAngularImpulse (isovorticalVariation ω₀ η.eta)⟫_ℝ =
      ∫ x, ⟪biotSavartVelocity ω₀ x - d - ThinTube.cross Ω x,
        ThinTube.cross (η.eta x) (ω₀ x)⟫_ℝ :=
    h2.unique h3
  rw [h0] at h1
  simpa only [P, MaterialPushForward.toUniformTangentPath, hval] using h1

/-! ### 3. Weak-pressure converse via compactly supported curl-bump tests -/

private theorem spatialCurl_contDiff {q : E → E} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (spatialCurl q) := by
  have hpart (j i : Fin 3) : ContDiff ℝ ∞ (fun y : E => fderiv ℝ q y (e3 j) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((hq.fderiv_right (by simp)).clm_apply contDiff_const)
  have hcoord (k : Fin 3) : ContDiff ℝ ∞ (fun y : E => spatialCurl q y k) := by
    rcases finThree k with rfl | rfl | rfl
    · simpa only [(funext fun y => (spatialCurl_coords q y).1)] using (hpart 1 2).sub (hpart 2 1)
    · simpa only [(funext fun y => (spatialCurl_coords q y).2.1)] using (hpart 2 0).sub (hpart 0 2)
    · simpa only [(funext fun y => (spatialCurl_coords q y).2.2)] using (hpart 0 1).sub (hpart 1 0)
  have hlin : ContDiff ℝ ∞ (Helicity.fromCoordinates : (Fin 3 → ℝ) → E) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  exact hlin.comp (contDiff_pi.mpr hcoord)

private theorem spatialCurl_hasCompactSupport {q : E → E} (hc : HasCompactSupport q) :
    HasCompactSupport (spatialCurl q) := by
  refine HasCompactSupport.of_support_subset_isCompact hc fun y hy => ?_
  by_contra hnot
  have hzero : q =ᶠ[𝓝 y] 0 := by
    have hopen : IsOpen (tsupport q)ᶜ := isClosed_tsupport q |>.isOpen_compl
    filter_upwards [hopen.mem_nhds hnot] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hfd : fderiv ℝ q y = 0 := by
    rw [hzero.fderiv_eq]
    exact fderiv_const_apply (0 : E)
  apply hy
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp [(spatialCurl_coords q y).1, (spatialCurl_coords q y).2.1, (spatialCurl_coords q y).2.2, hfd]

private theorem div_spatialCurl_eq_zero {q : E → E} (hq : ContDiff ℝ ∞ q) (y : E) :
    rubanFiniteCore_div_x (spatialCurl q) y = 0 := by
  have hcur : ContDiff ℝ ∞ (spatialCurl q) := spatialCurl_contDiff hq
  have hcomm (i j k : Fin 3) :
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 j) i) y (e3 k) =
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 k) i) y (e3 j) := by
    have hq2 : ContDiffAt ℝ 2 q y := (hq.of_le (by norm_num)).contDiffAt
    have hsym := hq2.isSymmSndFDerivAt (by simp) (e3 j) (e3 k)
    have hq_fd : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (m := 1) (by simp)
    have hp (v : E) : HasFDerivAt (fun z : E => fderiv ℝ q z v i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ (fderiv ℝ q) y).flip v)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
        (((hq_fd.differentiable one_ne_zero y).hasFDerivAt.clm_apply
          (hasFDerivAt_const v y)).congr_fderiv (by simp))
    rw [(hp (e3 j)).fderiv, (hp (e3 k)).fderiv]
    change fderiv ℝ (fderiv ℝ q) y (e3 k) (e3 j) i = fderiv ℝ (fderiv ℝ q) y (e3 j) (e3 k) i
    rw [hsym]
  have hfd_coord (a b : Fin 3) :
      fderiv ℝ (spatialCurl q) y (e3 b) a =
      fderiv ℝ (fun z : E => spatialCurl q z a) y (e3 b) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp y
      (hcur.differentiable (by simp) y).hasFDerivAt
    change _ = fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) a) ∘ spatialCurl q) y (e3 b)
    rw [h.fderiv]
    rfl
  have hsub (i j k m : Fin 3) :
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 j) i - fderiv ℝ q z (e3 k) m) y =
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 j) i) y -
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 k) m) y := by
    have hd (a b : Fin 3) : DifferentiableAt ℝ (fun z : E => fderiv ℝ q z (e3 b) a) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp
        ((hq.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)).differentiable
        one_ne_zero y
    exact fderiv_sub (hd i j) (hd m k)
  have hsum : fderiv ℝ (spatialCurl q) y (e3 0) 0 + fderiv ℝ (spatialCurl q) y (e3 1) 1 +
      fderiv ℝ (spatialCurl q) y (e3 2) 2 = 0 := by
    rw [hfd_coord 0 0, hfd_coord 1 1, hfd_coord 2 2]
    have c0 : (fun z : E => spatialCurl q z 0) =
        fun z => fderiv ℝ q z (e3 1) 2 - fderiv ℝ q z (e3 2) 1 :=
      funext fun z => (spatialCurl_coords q z).1
    have c1 : (fun z : E => spatialCurl q z 1) =
        fun z => fderiv ℝ q z (e3 2) 0 - fderiv ℝ q z (e3 0) 2 :=
      funext fun z => (spatialCurl_coords q z).2.1
    have c2 : (fun z : E => spatialCurl q z 2) =
        fun z => fderiv ℝ q z (e3 0) 1 - fderiv ℝ q z (e3 1) 0 :=
      funext fun z => (spatialCurl_coords q z).2.2
    rw [c0, c1, c2, hsub, hsub, hsub]
    simp only [sub_apply]
    linarith [hcomm 2 1 0, hcomm 1 2 0, hcomm 0 2 1]
  unfold rubanFiniteCore_div_x
  have htr' := LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fderiv ℝ (spatialCurl q) y).toLinearMap
  rw [htr', Matrix.trace_fin_three]
  simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using hsum

/-- Explicit compactly supported solenoidal test field `η = curl(φ e_k)` built from a
smooth scalar bump function `φ` supported in `ball x₀ r`. -/
def curlBumpVariation (x₀ : E) {r : ℝ} (hr : 0 < r) (k : Fin 3) : SolenoidalVariation :=
  let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let q : E → E := fun y => (φ : E → ℝ) y • e3 k
  have hq : ContDiff ℝ ∞ q := φ.contDiff.smul contDiff_const
  have hcq : HasCompactSupport q := φ.hasCompactSupport.smul_right
  { eta := spatialCurl q
    smooth := spatialCurl_contDiff hq
    compactSupport := spatialCurl_hasCompactSupport hcq
    div_free := div_spatialCurl_eq_zero hq }

/-- Integration by parts for a `C¹` vector field against a compactly supported curl test:
`∫ ⟨F, curl(φ e_k)⟩ = ∫ φ · (curl F)_k`. -/
theorem integral_inner_spatialCurl_smul_axis {F : E → E} (hF : ContDiff ℝ 1 F)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (k : Fin 3) :
    (∫ x, ⟪F x, spatialCurl (fun y => φ y • e3 k) x⟫_ℝ) =
      ∫ x, φ x * spatialCurl F x k := by
  have hfd_q (y : E) (j a : Fin 3) :
      fderiv ℝ (fun z : E => φ z • e3 k) y (e3 j) a =
        fderiv ℝ φ y (e3 j) * (if a = k then 1 else 0) := by
    have h := (hφ.differentiable one_ne_zero y).hasFDerivAt.smul_const (e3 k)
    rw [h.fderiv]
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  have hpair (a b : Fin 3) :
      (∫ x, F x a * fderiv ℝ φ x (e3 b)) = -(∫ x, fderiv ℝ F x (e3 b) a * φ x) := by
    let f (x : E) := F x a
    have hf : ContDiff ℝ 1 f := (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hF
    have hfc (x : E) : fderiv ℝ f x (e3 b) = fderiv ℝ F x (e3 b) a := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x
        (hF.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) a) ∘ F) x (e3 b) = _
      rw [h.fderiv]; rfl
    have h1 : Integrable (fun x => fderiv ℝ f x (e3 b) * φ x) :=
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hφ.continuous)
        |>.integrable_of_hasCompactSupport hcφ.mul_left
    have h2 : Integrable (fun x => f x * fderiv ℝ φ x (e3 b)) :=
      (hf.continuous.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport
          ((hcφ.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (e3 b)) (by simp)).mul_left
    have h3 : Integrable (fun x => f x * φ x) :=
      (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
    simpa only [f, hfc] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      h1 h2 h3 (fun x _ => hf.differentiable one_ne_zero x)
      (fun x _ => hφ.differentiable one_ne_zero x)
  have hint_d (a b : Fin 3) : Integrable (fun x => F x a * fderiv ℝ φ x (e3 b)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hF.continuous).mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport
        ((hcφ.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (e3 b)) (by simp)).mul_left
  have hint_F (a b : Fin 3) : Integrable (fun x => fderiv ℝ F x (e3 b) a * φ x) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul hφ.continuous)
      |>.integrable_of_hasCompactSupport hcφ.mul_left
  rcases finThree k with rfl | rfl | rfl
  · have hpt : (fun x => ⟪F x, spatialCurl (fun y => φ y • e3 0) x⟫_ℝ) =
        fun x => F x 1 * fderiv ℝ φ x (e3 2) - F x 2 * fderiv ℝ φ x (e3 1) := by
      funext x
      obtain ⟨c0, c1, c2⟩ := spatialCurl_coords (fun y => φ y • e3 0) x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, c0, c1, c2, hfd_q]
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
      ring
    have hrhs : (fun x => φ x * spatialCurl F x 0) =
        fun x => fderiv ℝ F x (e3 1) 2 * φ x - fderiv ℝ F x (e3 2) 1 * φ x := by
      funext x
      rw [(spatialCurl_coords F x).1]
      ring
    rw [hpt, hrhs, integral_sub (hint_d 1 2) (hint_d 2 1), hpair 1 2, hpair 2 1,
      integral_sub (hint_F 2 1) (hint_F 1 2)]
    ring
  · have hpt : (fun x => ⟪F x, spatialCurl (fun y => φ y • e3 1) x⟫_ℝ) =
        fun x => F x 2 * fderiv ℝ φ x (e3 0) - F x 0 * fderiv ℝ φ x (e3 2) := by
      funext x
      obtain ⟨c0, c1, c2⟩ := spatialCurl_coords (fun y => φ y • e3 1) x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, c0, c1, c2, hfd_q]
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      ring
    have hrhs : (fun x => φ x * spatialCurl F x 1) =
        fun x => fderiv ℝ F x (e3 2) 0 * φ x - fderiv ℝ F x (e3 0) 2 * φ x := by
      funext x
      rw [(spatialCurl_coords F x).2.1]
      ring
    rw [hpt, hrhs, integral_sub (hint_d 2 0) (hint_d 0 2), hpair 2 0, hpair 0 2,
      integral_sub (hint_F 0 2) (hint_F 2 0)]
    ring
  · have hpt : (fun x => ⟪F x, spatialCurl (fun y => φ y • e3 2) x⟫_ℝ) =
        fun x => F x 0 * fderiv ℝ φ x (e3 1) - F x 1 * fderiv ℝ φ x (e3 0) := by
      funext x
      obtain ⟨c0, c1, c2⟩ := spatialCurl_coords (fun y => φ y • e3 2) x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, c0, c1, c2, hfd_q]
      norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
      ring
    have hrhs : (fun x => φ x * spatialCurl F x 2) =
        fun x => fderiv ℝ F x (e3 0) 1 * φ x - fderiv ℝ F x (e3 1) 0 * φ x := by
      funext x
      rw [(spatialCurl_coords F x).2.2]
      ring
    rw [hpt, hrhs, integral_sub (hint_d 0 1) (hint_d 1 0), hpair 0 1, hpair 1 0,
      integral_sub (hint_F 1 0) (hint_F 0 1)]
    ring

/-- **Fundamental lemma for compactly supported solenoidal tests:**
If a `C¹` vector field `F : ℝ³ → ℝ³` is weakly orthogonal to every `SolenoidalVariation`,
then `spatialCurl F x = 0` for every `x ∈ ℝ³`. -/
theorem spatialCurl_eq_zero_of_weak_solenoidal {F : E → E} (hF : ContDiff ℝ 1 F)
    (hweak : ∀ η : SolenoidalVariation, (∫ x, ⟪F x, η.eta x⟫_ℝ) = 0) (x₀ : E) :
    spatialCurl F x₀ = 0 := by
  have hcurl_cont : Continuous (spatialCurl F) := by
    have hpart (j i : Fin 3) : Continuous (fun y : E => fderiv ℝ F y (e3 j) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcoord (k : Fin 3) : Continuous (fun y : E => spatialCurl F y k) := by
      rcases finThree k with rfl | rfl | rfl
      · simp_rw [(spatialCurl_coords F _).1]; exact (hpart 1 2).sub (hpart 2 1)
      · simp_rw [(spatialCurl_coords F _).2.1]; exact (hpart 2 0).sub (hpart 0 2)
      · simp_rw [(spatialCurl_coords F _).2.2]; exact (hpart 0 1).sub (hpart 1 0)
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi hcoord)
  ext k
  change spatialCurl F x₀ k = 0
  by_contra hne
  have hcoord_cont : Continuous (fun y : E => spatialCurl F y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hcurl_cont
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcoord_cont continuous_const) x₀ hneg
    let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hzero := hweak (curlBumpVariation x₀ hr k)
    change (∫ x, ⟪F x, spatialCurl (fun y => φ y • e3 k) x⟫_ℝ) = 0 at hzero
    rw [integral_inner_spatialCurl_smul_axis hF (φ.contDiff (n := 1)) φ.hasCompactSupport k] at hzero
    have hneg_int : 0 < ∫ x, φ x * (-spatialCurl F x k) := by
      refine integral_pos_of_integrable_nonneg_nonzero (x := x₀)
        (φ.continuous.mul hcoord_cont.neg)
        ((φ.continuous.mul hcoord_cont.neg).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_right) (fun x => ?_) ?_
      · by_cases hx : x ∈ Metric.ball x₀ r
        · exact mul_nonneg φ.nonneg (neg_nonneg.mpr (hball hx).le)
        · have hφ0 : φ x = 0 := by
            by_contra hnz
            have hmem : x ∈ Function.support (φ : E → ℝ) := hnz
            rw [φ.support_eq] at hmem
            exact hx hmem
          simp [hφ0]
      · have h1 : φ x₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
        rw [h1, one_mul]
        exact (neg_pos.mpr hneg).ne'
    have hneg_eq : (∫ x, φ x * (-spatialCurl F x k)) = -(∫ x, φ x * spatialCurl F x k) := by
      simp_rw [mul_neg]
      exact integral_neg _
    linarith
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcoord_cont) x₀ hpos
    let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hzero := hweak (curlBumpVariation x₀ hr k)
    change (∫ x, ⟪F x, spatialCurl (fun y => φ y • e3 k) x⟫_ℝ) = 0 at hzero
    rw [integral_inner_spatialCurl_smul_axis hF (φ.contDiff (n := 1)) φ.hasCompactSupport k] at hzero
    have hpos_int : 0 < ∫ x, φ x * spatialCurl F x k := by
      refine integral_pos_of_integrable_nonneg_nonzero (x := x₀)
        (φ.continuous.mul hcoord_cont)
        ((φ.continuous.mul hcoord_cont).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_right) (fun x => ?_) ?_
      · by_cases hx : x ∈ Metric.ball x₀ r
        · exact mul_nonneg φ.nonneg (hball hx).le
        · have hφ0 : φ x = 0 := by
            by_contra hnz
            have hmem : x ∈ Function.support (φ : E → ℝ) := hnz
            rw [φ.support_eq] at hmem
            exact hx hmem
          simp [hφ0]
      · have h1 : φ x₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
        rw [h1, one_mul]
        exact hpos.ne'
    linarith

/-- A `C^∞` curl-free vector field on `ℝ³` is globally a `C^∞` gradient (convex Poincaré lemma). -/
theorem exists_smooth_potential_of_spatialCurl_eq_zero {F : E → E} (hF : ContDiff ℝ ∞ F)
    (hcurl : ∀ y, spatialCurl F y = 0) :
    ∃ Φ : E → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ y w, fderiv ℝ Φ y w = ⟪F y, w⟫_ℝ := by
  let α : E → E →L[ℝ] ℝ := fun y => innerSL ℝ (F y)
  have hα : ContDiff ℝ ∞ α := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.comp hF
  have hsym : ∀ y ∈ (univ : Set E), ∀ w z : E, fderiv ℝ α y w z = fderiv ℝ α y z w := by
    intro y _ w z
    have hDα : fderiv ℝ α y = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (fderiv ℝ F y) :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp y
        (hF.differentiable (by simp) y).hasFDerivAt).fderiv
    have hdiff := inner_fderiv_sub_inner_fderiv (hF.differentiable (by simp) y) 0 w z
    have hcurl_eq : ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift F) (0, y) =
        spatialCurl F y := by
      ext i
      rcases finThree i with rfl | rfl | rfl
      · rw [(spatialCurl_coords F y).1]
        simp [ThinTube.vorticity, Helicity.fromCoordinates, Helicity.curl,
          spacePartial_timeIndependentLift 0 (hF.differentiable (by simp) y),
          EuclideanSpace.basisFun_apply]
      · rw [(spatialCurl_coords F y).2.1]
        simp [ThinTube.vorticity, Helicity.fromCoordinates, Helicity.curl,
          spacePartial_timeIndependentLift 0 (hF.differentiable (by simp) y),
          EuclideanSpace.basisFun_apply]
      · rw [(spatialCurl_coords F y).2.2]
        simp [ThinTube.vorticity, Helicity.fromCoordinates, Helicity.curl,
          spacePartial_timeIndependentLift 0 (hF.differentiable (by simp) y),
          EuclideanSpace.basisFun_apply]
    rw [hcurl_eq, hcurl y, inner_zero_left] at hdiff
    change fderiv ℝ α y w z = fderiv ℝ α y z w
    rw [hDα]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    linarith
  obtain ⟨Φ, hΦ⟩ := (convex_univ : Convex ℝ (univ : Set E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hα.differentiable (by simp)).differentiableOn hsym
  have hd (y : E) := hΦ y (mem_univ y)
  have hderiv : fderiv ℝ Φ = α := funext fun y => (hd y).fderiv
  refine ⟨Φ, contDiff_infty_iff_fderiv.mpr ⟨fun y => (hd y).differentiableAt, ?_⟩, fun y w => ?_⟩
  · rwa [hderiv]
  · rw [(hd y).fderiv]; rfl

/-- **Story 02 Part 2 endpoint (exact weak-pressure converse on `ℝ³`):**
For smooth `v` with `curl v = ω` and any `M : EulerRigidMotion`, existence of a global
smooth T064 body pressure `P` is equivalent to vanishing of the weak relative Lamb pairing
against all compactly supported solenoidal tests `SolenoidalVariation`. -/
theorem bodyPressure_iff_weak_relativeLamb_zero (M : EulerRigidMotion)
    {v omega : E → E} (hv : ContDiff ℝ ∞ v) (hω : ContDiff ℝ ∞ omega)
    (hcurl : ∀ y, spatialCurl v y = omega y) :
    (∃ P : E → ℝ, ContDiff ℝ ∞ P ∧ ∀ y, HasFDerivAt P (M.pressureForm v y) y) ↔
    (∀ η : SolenoidalVariation, (∫ y, ⟪relativeLambVector M v omega y, η.eta y⟫_ℝ) = 0) := by
  constructor
  · exact fun hp η => integral_relativeLambVector_eq_zero_of_bodyPressure M hv hcurl hp η
  · intro hweak
    have hlamb_cd : ContDiff ℝ ∞ (relativeLambVector M v omega) :=
      (crossCLM.contDiff.comp hω).clm_apply ((hv.sub contDiff_const).sub M.spin.contDiff)
    have hcurl0 := spatialCurl_eq_zero_of_weak_solenoidal (hlamb_cd.of_le (by simp)) hweak
    exact (bodyPressure_iff_lamb_is_gradient M hv hcurl).mpr
      (exists_smooth_potential_of_spatialCurl_eq_zero hlamb_cd hcurl0)

private theorem biotSavart_spatialCurl_eq {ω₀ : E → E} (hω : ContDiff ℝ 1 ω₀)
    (hc : HasCompactSupport ω₀) (hdiv : ∀ x, rubanFiniteCore_div_x ω₀ x = 0) (x : E) :
    spatialCurl (biotSavartVelocity ω₀) x = ω₀ x := by
  obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords hω hc
    (fun y => fderiv_trace_coords_of_div_x (hω.differentiable one_ne_zero y) (hdiv y)) x
  ext i
  rcases finThree i with rfl | rfl | rfl
  · rw [(spatialCurl_coords (biotSavartVelocity ω₀) x).1]; exact h0
  · rw [(spatialCurl_coords (biotSavartVelocity ω₀) x).2.1]; exact h1
  · rw [(spatialCurl_coords (biotSavartVelocity ω₀) x).2.2]; exact h2

private theorem biotSavart_div_x_eq_zero {ω₀ : E → E} (hω : ContDiff ℝ 1 ω₀)
    (hc : HasCompactSupport ω₀) (x : E) :
    rubanFiniteCore_div_x (biotSavartVelocity ω₀) x = 0 := by
  unfold rubanFiniteCore_div_x
  have htr' := LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fderiv ℝ (biotSavartVelocity ω₀) x).toLinearMap
  rw [htr', Matrix.trace_fin_three]
  simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using
    biotSavartVelocity_div_coords hω hc x

private theorem relativeLamb_pairing_eq_relativeVelocity_pairing
    (M : EulerRigidMotion) (Ω : E) (hspin : ∀ x, M.spin x = ThinTube.cross Ω x)
    (ω₀ : E → E) (η : SolenoidalVariation) :
    (∫ x, ⟪biotSavartVelocity ω₀ x - M.drift - ThinTube.cross Ω x,
      ThinTube.cross (η.eta x) (ω₀ x)⟫_ℝ) =
    ∫ x, ⟪relativeLambVector M (biotSavartVelocity ω₀) ω₀ x, η.eta x⟫_ℝ := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪biotSavartVelocity ω₀ x - M.drift - ThinTube.cross Ω x,
    ThinTube.cross (η.eta x) (ω₀ x)⟫_ℝ =
    ⟪ThinTube.cross (ω₀ x) (biotSavartVelocity ω₀ x - M.drift - M.spin x), η.eta x⟫_ℝ
  rw [hspin x]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- **Full equivalence on whole-space Biot–Savart fields (Parts 1 + 2 combined):**
For any smooth compactly supported solenoidal `ω₀` and any `M : EulerRigidMotion` with
`M.spin x = Ω × x`, existence of a global smooth Euler pressure (`IncompressibleEulerOn`),
existence of a T064 body pressure, vanishing of the weak relative Lamb pairing, and
vanishing of the P4 affine (and hence nonlinear material) energy–impulse first variation
on all `SolenoidalVariation` are all equivalent. -/
theorem eulerPressure_iff_variational_stationarity
    {ω₀ : E → E} (hω : ContDiff ℝ ∞ ω₀) (hc : HasCompactSupport ω₀)
    (hdiv : ∀ x, rubanFiniteCore_div_x ω₀ x = 0)
    (M : EulerRigidMotion) (Ω : E) (hspin : ∀ x, M.spin x = ThinTube.cross Ω x) :
    (∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity (biotSavartVelocity ω₀)) p univ univ) ↔
    (∀ η : SolenoidalVariation,
      HasDerivAt (fun s : ℝ => constrainedEnergyImpulse
        (ω₀ + s • isovorticalVariation ω₀ η.eta) M.drift Ω) 0 0) := by
  have hv : ContDiff ℝ ∞ (biotSavartVelocity ω₀) := biotSavartVelocity_contDiff hω hc
  have hdiv_v : ∀ x, rubanFiniteCore_div_x (biotSavartVelocity ω₀) x = 0 :=
    fun x => biotSavart_div_x_eq_zero (hω.of_le (by simp)) hc x
  have hcurl_v : ∀ x, spatialCurl (biotSavartVelocity ω₀) x = ω₀ x :=
    biotSavart_spatialCurl_eq (hω.of_le (by simp)) hc hdiv
  constructor
  · intro hEuler η
    have hclosed := (M.exists_eulerPressure_iff_closed hv hdiv_v).mp hEuler
    have hbp := M.exists_bodyPressure_of_closed hv hclosed
    exact constrainedEnergyImpulse_hasDerivAt_zero_of_bodyPressure hω hc hdiv η M Ω hspin hbp
  · intro hstat
    have hweak : ∀ η : SolenoidalVariation,
        (∫ x, ⟪relativeLambVector M (biotSavartVelocity ω₀) ω₀ x, η.eta x⟫_ℝ) = 0 := by
      intro η
      have hpair := constrainedEnergyImpulse_hasDerivAt_zero_relative_pairing hω hc hdiv η M.drift Ω
      have h0 := hpair.unique (hstat η)
      rwa [relativeLamb_pairing_eq_relativeVelocity_pairing M Ω hspin ω₀ η]
        at h0
    obtain ⟨P, hP_cd, hP_der⟩ :=
      (bodyPressure_iff_weak_relativeLamb_zero M hv hω hcurl_v).mpr hweak
    have hclosed : ∀ y w z, fderiv ℝ (M.pressureForm (biotSavartVelocity ω₀)) y w z =
        fderiv ℝ (M.pressureForm (biotSavartVelocity ω₀)) y z w := by
      intro y w z
      have hPf : fderiv ℝ P = M.pressureForm (biotSavartVelocity ω₀) :=
        funext fun x => (hP_der x).fderiv
      rw [← hPf]
      exact hP_cd.contDiffAt.isSymmSndFDerivAt (by simp) w z
    exact (M.exists_eulerPressure_iff_closed hv hdiv_v).mpr hclosed

/-! ### 4. Concrete candidate pressure tests and P1 variational obstruction control -/

/-- Variational non-stationarity upgrade: whenever a smooth compactly supported solenoidal
field `ω₀` admits no global smooth Euler pressure for `M`, there exists an explicit
compactly supported solenoidal test `η` with strictly nonzero energy–impulse first variation. -/
theorem exists_nonzero_firstVariation_of_no_eulerPressure
    {ω₀ : E → E} (hω : ContDiff ℝ ∞ ω₀) (hc : HasCompactSupport ω₀)
    (hdiv : ∀ x, rubanFiniteCore_div_x ω₀ x = 0)
    (M : EulerRigidMotion) (Ω : E) (hspin : ∀ x, M.spin x = ThinTube.cross Ω x)
    (hno : ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity (biotSavartVelocity ω₀)) p univ univ) :
    ∃ η : SolenoidalVariation,
      (∫ x, ⟪biotSavartVelocity ω₀ x - M.drift - ThinTube.cross Ω x,
        ThinTube.cross (η.eta x) (ω₀ x)⟫_ℝ) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hno
  refine (eulerPressure_iff_variational_stationarity hω hc hdiv M Ω hspin).mpr fun η => ?_
  have h := constrainedEnergyImpulse_hasDerivAt_zero_relative_pairing hω hc hdiv η M.drift Ω
  rwa [hall η] at h

/-- **P1 baseline control (`m = 0` native circular-core Ruban `T(2,3)`):**
Any nonzero antipodal normal strain on the P1 baseline rules out every `EulerRigidMotion`
in `SE(3)` and guarantees a compactly supported solenoidal variation `η` with strictly
nonzero energy–impulse first variation. -/
theorem p1Control_exists_nonzero_variation_of_antipodal_strain
    {t θ : ℝ}
    (hstrain : ⟪radialUnit t θ,
      carrier.velocity (boundaryPoint t θ) - carrier.velocity (boundaryPoint t (θ + Real.pi))⟫_ℝ ≠ 0)
    (M : EulerRigidMotion) :
    ∃ η : SolenoidalVariation,
      (∫ x, ⟪carrier.velocity x - M.drift - ThinTube.cross (spinVec M) x,
        ThinTube.cross (η.eta x) (carrier.omega x)⟫_ℝ) ≠ 0 := by
  have hno := no_rigidMotion_pressure_of_antipodal_strain t θ hstrain M
  exact exists_nonzero_firstVariation_of_no_eulerPressure
    carrier.omega_contDiff carrier.omega_hasCompactSupport carrier.omega_div_x_eq_zero
    M (spinVec M) (spin_eq_cross M) hno

/-- **Concrete Candidate 1 (`m = 3` angularly twisted Ruban `T(2,3)`, P3 energy-lowering sector):**
Same certified geometry (`R₀ = 1, b = 77/500, aStar = 28077/800000, Γ = 1`) with winding
`m = 3` (`χ(t) = 3t`) instead of the P1 native `m = 0` control. -/
def twistedCandidate : RubanFiniteCoreFieldCertificate :=
  rubanFiniteCoreFieldCertificate_angular geometry 1 3

theorem twistedCandidate_vorticity_ne_zero : twistedCandidate.omega ≠ 0 :=
  fun h => (by norm_num : (1 : ℝ) ≠ 0)
    (twistedCandidate.omega_eq_zero_iff_circulation_eq_zero.mp h)

theorem twistedCandidate_helicity_eq_neg_three (t : ℝ) :
    Helicity.total (rubanFiniteCoreTimeIndependentLift twistedCandidate.velocity) univ t = -3 := by
  have h := rubanFiniteCore_total_helicity_angular geometry 1 t 3
  norm_num at h
  exact h

/-- T064 variational–pressure equivalence instantiated on the concrete `m = 3` twisted Ruban
`T(2,3)` candidate for every `EulerRigidMotion` in `SE(3)`. -/
theorem twistedCandidate_eulerPressure_iff_variational_stationarity (M : EulerRigidMotion) :
    (∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity twistedCandidate.velocity) p univ univ) ↔
    (∀ η : SolenoidalVariation,
      HasDerivAt (fun s : ℝ => constrainedEnergyImpulse
        (twistedCandidate.omega + s • isovorticalVariation twistedCandidate.omega η.eta)
        M.drift (spinVec M)) 0 0) :=
  eulerPressure_iff_variational_stationarity
    twistedCandidate.omega_contDiff twistedCandidate.omega_hasCompactSupport
    twistedCandidate.omega_div_x_eq_zero M (spinVec M) (spin_eq_cross M)

/-- **Concrete Candidate 2 (P4A quadrupole-deformed Ruban `T(2,3)` at `ε = 3/250`, `φ₀ = 0`):**
Proves the exact containment bound `exp |3/250| * geometry.aStar < geometry.a`, certifying
global tubular injectivity and strictly positive Jacobian everywhere on the deformed tube. -/
theorem quadrupoleCandidate_exp_bound :
    Real.exp |(3 / 250 : ℝ)| * geometry.aStar < geometry.a := by
  obtain ⟨_, _, ha, haStar⟩ := geometry_parameters
  rw [ha, haStar, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 250)]
  have hexp_inv : (247 / 250 : ℝ) ≤ Real.exp (-(3 / 250 : ℝ)) := by
    have h := Real.add_one_le_exp (-(3 / 250 : ℝ))
    linarith
  have hexp_le : Real.exp (3 / 250 : ℝ) ≤ 250 / 247 := by
    rw [Real.exp_neg] at hexp_inv
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 247 / 250) hexp_inv
    rw [one_div, inv_inv] at h1
    linarith
  have hlt : Real.exp (3 / 250 : ℝ) < 2 := lt_of_le_of_lt hexp_le (by norm_num)
  nlinarith

theorem quadrupoleCandidate_tube_injective :
    Set.InjOn (fun p : AddCircle (2 * Real.pi) × ℝ × ℝ =>
        let q' := quadrupoleMap (3 / 250) 0 p.2
        rubanTubularMapCircle geometry.R0 geometry.b p.1 q'.1 q'.2)
      { p | p.2 ∈ closedDisk geometry.aStar } :=
  perturbedTube_injective geometry (fun _ => 3 / 250) (fun _ => 0)
    (fun _ => quadrupoleCandidate_exp_bound)

theorem quadrupoleCandidate_jacobian_ne_zero (t : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ closedDisk geometry.aStar) :
    rubanFiniteCoreJ geometry.R0 geometry.b (t, quadrupoleMap (3 / 250) 0 q) ≠ 0 :=
  perturbedTube_jacobian_ne_zero geometry (3 / 250) 0 quadrupoleCandidate_exp_bound t hq

end

end SST.Verification.MaterialEnergyPressure
