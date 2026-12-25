import Verification.IsovorticalCurrent
import Mathlib.MeasureTheory.Function.L2Space

/-! Whole-space Biot–Savart pairing for the compact isovortical tests of P4–P6. -/

namespace SST.Verification.VariationalEulerBridge

open FiniteCore MeasureTheory ImpulseActionSpin WindingEnergyBridge EmIndependenceAudit
open scoped ContDiff Convolution InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3
local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem axis_inner (i : Fin 3) (z : E) : ⟪axis i, z⟫_ℝ = z i := by
  rw [EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.inner_single_left]

/-- Scalar Newtonian convolution used to extract the gradient part of a compact test. -/
def newtonPairPotential (q : E → E) : E → ℝ :=
  newtonKernel ⋆[innerSL ℝ, volume] q

private theorem potential_smooth {q : E → E} {n : ℕ∞}
    (hq : ContDiff ℝ n q) (hc : HasCompactSupport q) :
    ContDiff ℝ n (newtonPairPotential q) :=
  hc.contDiff_convolution_right (innerSL ℝ) locallyIntegrable_newtonKernel hq

private theorem derivativeSource_continuous {q : E → E} (hq : ContDiff ℝ 1 q) (w : E) :
    Continuous (fun x => fderiv ℝ q x w) :=
  (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem derivativeSource_compact {q : E → E} (hc : HasCompactSupport q) (w : E) :
    HasCompactSupport (fun x => fderiv ℝ q x w) :=
  (hc.fderiv ℝ).comp_left (g := fun D : E →L[ℝ] E => D w) (by simp)

private theorem potential_fderiv {q : E → E} (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q)
    (x w : E) :
    fderiv ℝ (newtonPairPotential q) x w = newtonPairPotential (fun z => fderiv ℝ q z w) x := by
  unfold newtonPairPotential
  rw [(hc.hasFDerivAt_convolution_right (innerSL ℝ) locallyIntegrable_newtonKernel hq x).fderiv,
    convolution_def, convolution_def]
  have hi : Integrable (fun t => ((innerSL ℝ).precompR E) (newtonKernel t)
      (fderiv ℝ q (x - t))) :=
    (hc.fderiv ℝ).convolutionExists_right _ locallyIntegrable_newtonKernel
      (hq.continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply hi]
  simp [ContinuousLinearMap.precompR_apply]

private theorem potentialCoord_integrable {q : E → E} (hq : Continuous q)
    (hc : HasCompactSupport q) (x : E) (i : Fin 3) :
    Integrable (fun t => newtonKernel t i * q (x - t) i) := by
  have h := integrable_inner_newtonKernel_mul (axis i) (φ := reflectCoord q x i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (hq.comp (continuous_const.sub continuous_id))) (reflectCoord_hasCompactSupport hc x i)
  simpa only [axis_inner, reflectCoord] using h

private theorem potential_coords {q : E → E} (hq : Continuous q)
    (hc : HasCompactSupport q) (x : E) :
    newtonPairPotential q x = ∑ i : Fin 3, ∫ t, newtonKernel t i * q (x - t) i := by
  unfold newtonPairPotential
  rw [convolution_def, ← integral_finsetSum _ (fun i _ => potentialCoord_integrable hq hc x i)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change ⟪newtonKernel t, q (x - t)⟫_ℝ = _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]

private theorem bs_convolution_coord {q : E → E} (hq : Continuous q)
    (hc : HasCompactSupport q) (x : E) (i : Fin 3) :
    biotSavartVelocity q x i = ∫ t, ThinTube.cross (q (x - t)) (newtonKernel t) i := by
  rw [biotSavartVelocity_eq_convolution, convolution_def]
  have h := hc.convolutionExists_right crossCLM.flip locallyIntegrable_newtonKernel hq x
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h).symm

private theorem spatialCurl_coord (q : E → E) (x : E) :
    spatialCurl q x 0 = fderiv ℝ q x (axis 1) 2 - fderiv ℝ q x (axis 2) 1 ∧
    spatialCurl q x 1 = fderiv ℝ q x (axis 2) 0 - fderiv ℝ q x (axis 0) 2 ∧
    spatialCurl q x 2 = fderiv ℝ q x (axis 0) 1 - fderiv ℝ q x (axis 1) 0 := by
  simp only [EuclideanSpace.basisFun_apply]
  exact ⟨rfl, rfl, rfl⟩

private theorem curlKernel_cross (q : E → E) (y k : E) (i : Fin 3) :
    ThinTube.cross (spatialCurl q y) k i =
      (∑ j : Fin 3, k j * fderiv ℝ q y (axis j) i) -
        ∑ j : Fin 3, k j * fderiv ℝ q y (axis i) j := by
  obtain ⟨h0, h1, h2⟩ := spatialCurl_coord q y
  rcases finThree i with rfl | rfl | rfl <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, h0, h1, h2, Fin.sum_univ_three] <;> ring

/-- Whole-space Biot–Savart inverts the curl of a compact test up to a
gradient. The singular contribution is the already certified Newtonian trace. -/
theorem biotSavart_curl_eq_sub_potential {q δ : E → E}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q)
    (hδ : Continuous δ) (hcδ : HasCompactSupport δ) (hcurl : δ = spatialCurl q)
    (x : E) (i : Fin 3) :
    biotSavartVelocity δ x i = q x i - fderiv ℝ (newtonPairPotential q) x (axis i) := by
  have hint (a j k : Fin 3) :
      Integrable (fun t => newtonKernel t k * fderiv ℝ q (x - t) (axis j) a) := by
    have h := integrable_biotSavartCoeff hq hc x a j k
    simpa only [axis_inner] using h
  rw [bs_convolution_coord hδ hcδ x i, hcurl, potential_fderiv hq hc x (axis i),
    potential_coords (derivativeSource_continuous hq _) (derivativeSource_compact hc _) x]
  simp_rw [curlKernel_cross]
  rw [integral_sub (integrable_finsetSum _ (fun j _ => hint i j j))
    (integrable_finsetSum _ (fun j _ => hint j i j)),
    integral_finsetSum _ (fun j _ => hint i j j), integral_finsetSum _ (fun j _ => hint j i j)]
  change (∑ j : Fin 3, ∫ t, newtonKernel t j * fderiv ℝ q (x - t) (axis j) i) -
      (∑ j : Fin 3, ∫ t, newtonKernel t j * fderiv ℝ q (x - t) (axis i) j) =
    q x i - (∑ j : Fin 3, ∫ t, newtonKernel t j * fderiv ℝ q (x - t) (axis i) j)
  congr 1
  simpa only [Fin.sum_univ_three, biotSavartCoeff, axis_inner] using biotSavartCoeff_trace hq hc x i

private theorem bs_memLp {q : E → E} (hq : Continuous q) (hc : HasCompactSupport q) :
    MemLp (biotSavartVelocity q) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (biotSavartVelocity_continuous hq hc).aestronglyMeasurable).2
      (integrable_norm_sq_biotSavartVelocity hq hc)

private theorem bs_fderiv_memLp {q : E → E} (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q)
    (w : E) : MemLp (fun x => fderiv ℝ (biotSavartVelocity q) x w) 2 volume := by
  have heq : (fun x => fderiv ℝ (biotSavartVelocity q) x w) =
      biotSavartVelocity (fun z => fderiv ℝ q z w) := by
    funext x
    rw [fderiv_biotSavartVelocity_apply hq hc x w, biotSavartVelocity_eq_convolution,
      convolution_def]
    rfl
  rw [heq]
  exact bs_memLp (derivativeSource_continuous hq w) (derivativeSource_compact hc w)

/-- Each scalar coordinate convolution is a component of a Biot–Savart
velocity of a compact coordinate source, so it reuses the whole-space L² bound. -/
private theorem potential_memLp {q : E → E} (hq : Continuous q) (hc : HasCompactSupport q) :
    MemLp (newtonPairPotential q) 2 volume := by
  have hpart (i j k : Fin 3)
      (hcross : ∀ a z : E, ThinTube.cross (a i • axis j) z k = z i * a i) :
      MemLp (fun x => ∫ t, newtonKernel t i * q (x - t) i) 2 volume := by
    let s (x : E) := q x i • axis j
    have hs : Continuous s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hq).smul continuous_const
    have hsc : HasCompactSupport s :=
      (hc.comp_left (g := fun z : E => z i) (by simp)).smul_right (f' := fun _ : E => axis j)
    have hrep : (fun x => ∫ t, newtonKernel t i * q (x - t) i) =
        fun x => biotSavartVelocity s x k := by
      funext x
      rw [bs_convolution_coord hs hsc x k]
      simp only [s, hcross]
    rw [hrep]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (bs_memLp hs hsc)
  have h0 := hpart 0 2 1 (by
    intro a z
    simp [cross_apply_one, EuclideanSpace.basisFun_apply, mul_comm])
  have h1 := hpart 1 0 2 (by
    intro a z
    simp [cross_apply_two, EuclideanSpace.basisFun_apply, mul_comm])
  have h2 := hpart 2 1 0 (by
    intro a z
    simp [cross_apply_zero, EuclideanSpace.basisFun_apply, mul_comm])
  have hrep : newtonPairPotential q = (fun x => ∫ t, newtonKernel t 0 * q (x - t) 0) +
      (fun x => ∫ t, newtonKernel t 1 * q (x - t) 1) +
      (fun x => ∫ t, newtonKernel t 2 * q (x - t) 2) := by
    funext x
    simp only [potential_coords hq hc, Fin.sum_univ_three, Pi.add_apply]
  rw [hrep]
  exact (h0.add h1).add h2

private theorem potential_fderiv_memLp {q : E → E} (hq : ContDiff ℝ 1 q)
    (hc : HasCompactSupport q) (w : E) :
    MemLp (fun x => fderiv ℝ (newtonPairPotential q) x w) 2 volume := by
  simp_rw [potential_fderiv hq hc]
  exact potential_memLp (derivativeSource_continuous hq w) (derivativeSource_compact hc w)

private theorem fderiv_coord {u : E → E} (hu : ContDiff ℝ 1 u) (x w : E) (i : Fin 3) :
    fderiv ℝ (fun y => u y i) x w = fderiv ℝ u x w i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    (hu.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u) x w = _
  rw [h.fderiv]
  rfl

private theorem gradient_pairing_zero {omega q : E → E}
    (hw : ContDiff ℝ 1 omega) (hcw : HasCompactSupport omega)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    (∫ x, ∑ i : Fin 3,
      biotSavartVelocity omega x i * fderiv ℝ (newtonPairPotential q) x (axis i)) = 0 := by
  let u := biotSavartVelocity omega
  let φ := newtonPairPotential q
  let a (i : Fin 3) (x : E) := u x i * fderiv ℝ φ x (axis i)
  let b (i : Fin 3) (x : E) := fderiv ℝ u x (axis i) i * φ x
  have hu : ContDiff ℝ 1 u := biotSavartVelocity_contDiff hw hcw
  have hφ : ContDiff ℝ 1 φ := potential_smooth hq hcq
  have hLpφ : MemLp φ 2 volume := potential_memLp hq.continuous hcq
  have hLpu (i : Fin 3) : MemLp (fun x => u x i) 2 volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (bs_memLp hw.continuous hcw)
  have hr (i : Fin 3) : MemLp (fun x => fderiv ℝ u x (axis i) i) 2 volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (bs_fderiv_memLp hw hcw (axis i))
  have ha (i : Fin 3) : Integrable (a i) :=
    (hLpu i).integrable_mul (potential_fderiv_memLp hq hcq (axis i))
  have hb (i : Fin 3) : Integrable (b i) := (hr i).integrable_mul hLpφ
  have hibp (i : Fin 3) : (∫ x, a i x) = -(∫ x, b i x) := by
    simpa only [a, b, fderiv_coord hu] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun x => u x i) (g := φ) (v := axis i)
        (by simpa only [fderiv_coord hu] using hb i) (ha i) ((hLpu i).integrable_mul hLpφ)
        (fun x _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu).differentiable
          one_ne_zero x) (fun x _ => hφ.differentiable one_ne_zero x)
  have hdiv (x : E) : (∑ i, b i x) = 0 := by
    simp only [b, ← Finset.sum_mul, Fin.sum_univ_three]
    rw [biotSavartVelocity_div_coords hw hcw x, zero_mul]
  change (∫ x, ∑ i : Fin 3, a i x) = 0
  rw [integral_finsetSum _ (fun i _ => ha i)]
  simp_rw [hibp, Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hb i), hdiv, integral_zero,
    neg_zero]

private theorem integrable_inner_of_compact_right {f g : E → E}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  intro x hx
  apply subset_tsupport g
  intro hz
  exact hx (by simp [hz])

/-- The whole-space cross-energy equals the velocity paired with a compact
vector test whose curl supplies the second Biot–Savart source. -/
theorem biotSavartCrossEnergy_eq_integral_of_curl {omega q δ : E → E}
    (hw : ContDiff ℝ 1 omega) (hcw : HasCompactSupport omega)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hδ : Continuous δ) (hcδ : HasCompactSupport δ) (hcurl : δ = spatialCurl q) :
    biotSavartCrossEnergy omega δ = ∫ x, ⟪biotSavartVelocity omega x, q x⟫_ℝ := by
  have hi := integrable_inner_of_compact_right
    (biotSavartVelocity_continuous hw.continuous hcw) hq.continuous hcq
  have hg (i : Fin 3) : Integrable (fun x =>
      biotSavartVelocity omega x i * fderiv ℝ (newtonPairPotential q) x (axis i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (bs_memLp hw.continuous hcw)).integrable_mul
      (potential_fderiv_memLp hq hcq (axis i))
  have hpt (x : E) :
      ⟪biotSavartVelocity omega x, biotSavartVelocity δ x⟫_ℝ =
        ⟪biotSavartVelocity omega x, q x⟫_ℝ -
          ∑ i : Fin 3, biotSavartVelocity omega x i * fderiv ℝ (newtonPairPotential q) x (axis i) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      biotSavart_curl_eq_sub_potential hq hcq hδ hcδ hcurl x, sub_mul, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold biotSavartCrossEnergy
  simp_rw [hpt]
  rw [integral_sub hi (integrable_finsetSum _ (fun i _ => hg i)),
    gradient_pairing_zero hw hcw hq hcq, sub_zero]

private theorem isovortical_test_smooth_compact {omega : E → E} (hw : ContDiff ℝ ∞ omega)
    (η : SolenoidalVariation) :
    ContDiff ℝ ∞ (fun x => ThinTube.cross (η.eta x) (omega x)) ∧
      HasCompactSupport (fun x => ThinTube.cross (η.eta x) (omega x)) := by
  refine ⟨(crossCLM.contDiff.comp η.smooth).clm_apply hw, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact η.compactSupport
    (fun x hx => subset_tsupport η.eta ?_)
  intro hz
  exact hx (show crossCLM (η.eta x) (omega x) = 0 by rw [hz, map_zero, zero_apply])

/-- The P4 cross-energy has the compact-test form when P5 identifies the
infinitesimal transported vorticity with the curl of that test. -/
theorem biotSavartCrossEnergy_isovortical_eq {omega : E → E}
    (hw : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (η : SolenoidalVariation) :
    biotSavartCrossEnergy omega (isovorticalVariation omega η.eta) =
      ∫ x, ⟪biotSavartVelocity omega x, ThinTube.cross (η.eta x) (omega x)⟫_ℝ := by
  obtain ⟨hq, hqc⟩ := isovortical_test_smooth_compact hw η
  exact biotSavartCrossEnergy_eq_integral_of_curl (hw.of_le (by simp)) hc (hq.of_le (by simp)) hqc
    (isovorticalVariation_contDiff hw η).continuous
    (isovorticalVariation_hasCompactSupport hc η) (isovorticalVariation_eq_curl_cross hw hdiv η)

private theorem cross_pairing_cycle (a b c : E) :
    ⟪a, ThinTube.cross b c⟫_ℝ = ⟪ThinTube.cross a b, c⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The constrained P4 affine derivative is the relative velocity paired with
the compact P5 test, with translation and rotation both included. -/
theorem constrainedEnergyImpulse_hasDerivAt_zero_relative_pairing {omega : E → E}
    (hw : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (η : SolenoidalVariation) (d Ω : E) :
    let δ := isovorticalVariation omega η.eta
    HasDerivAt (fun s : ℝ => constrainedEnergyImpulse (omega + s • δ) d Ω)
      (∫ x, ⟪biotSavartVelocity omega x - d - ThinTube.cross Ω x,
        ThinTube.cross (η.eta x) (omega x)⟫_ℝ) 0 := by
  let q (x : E) := ThinTube.cross (η.eta x) (omega x)
  let δ := isovorticalVariation omega η.eta
  obtain ⟨hq, hqc⟩ := isovortical_test_smooth_compact hw η
  obtain ⟨hp, hj⟩ := isovorticalImpulse_pairings hw hc hdiv η
  have hq1 : Integrable q := hq.continuous.integrable_of_hasCompactSupport hqc
  have hj1 := integrable_hydrodynamicImpulseDensity hq.continuous hqc
  have hkin := integrable_inner_of_compact_right
    (biotSavartVelocity_continuous hw.continuous hc) hq.continuous hqc
  have hd : Integrable (fun x => ⟪d, q x⟫_ℝ) := (innerSL ℝ d).integrable_comp hq1
  have hΩ : Integrable (fun x => ⟪Ω, ThinTube.cross x (q x)⟫_ℝ) :=
    (innerSL ℝ Ω).integrable_comp hj1
  have hsub : Integrable (fun x => ⟪biotSavartVelocity omega x, q x⟫_ℝ - ⟪d, q x⟫_ℝ) :=
    hkin.sub hd
  have hcoeff : biotSavartCrossEnergy omega δ - ⟪d, hydrodynamicImpulse δ⟫_ℝ -
      ⟪Ω, hydrodynamicAngularImpulse δ⟫_ℝ =
      ∫ x, ⟪biotSavartVelocity omega x - d - ThinTube.cross Ω x, q x⟫_ℝ := by
    have hp' : hydrodynamicImpulse δ = ∫ x, q x := hp
    have hj' : hydrodynamicAngularImpulse δ = ∫ x, ThinTube.cross x (q x) := hj
    rw [show biotSavartCrossEnergy omega δ = (∫ x, ⟪biotSavartVelocity omega x, q x⟫_ℝ) from
      biotSavartCrossEnergy_isovortical_eq hw hc hdiv η, hp', hj']
    change (∫ x, ⟪biotSavartVelocity omega x, q x⟫_ℝ) - (innerSL ℝ d) (∫ x, q x) -
      (innerSL ℝ Ω) (∫ x, ThinTube.cross x (q x)) = _
    rw [← (innerSL ℝ d).integral_comp_comm hq1, ← (innerSL ℝ Ω).integral_comp_comm hj1]
    change (∫ x, ⟪biotSavartVelocity omega x, q x⟫_ℝ) - (∫ x, ⟪d, q x⟫_ℝ) -
      (∫ x, ⟪Ω, ThinTube.cross x (q x)⟫_ℝ) = _
    rw [← integral_sub hkin hd, ← integral_sub hsub hΩ]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [cross_pairing_cycle Ω x (q x), inner_sub_left, inner_sub_left])
  rw [← hcoeff]
  exact constrainedEnergyImpulse_isovortical_hasDerivAt_zero hw hc η d Ω

private theorem biotSavart_spatialCurl {omega : E → E} (hw : ContDiff ℝ 1 omega)
    (hc : HasCompactSupport omega) (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (x : E) :
    spatialCurl (biotSavartVelocity omega) x = omega x := by
  obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords hw hc
    (fun y => fderiv_trace_coords_of_div_x (hw.differentiable one_ne_zero y) (hdiv y)) x
  obtain ⟨hc0, hc1, hc2⟩ := spatialCurl_coord (biotSavartVelocity omega) x
  ext i
  rcases finThree i with rfl | rfl | rfl
  · exact hc0.trans h0
  · exact hc1.trans h1
  · exact hc2.trans h2

/-- If the prescribed rigid motion admits a smooth T064 body pressure, the
actual energy–impulse derivative vanishes on every compact P4 affine test. -/
theorem constrainedEnergyImpulse_hasDerivAt_zero_of_bodyPressure {omega : E → E}
    (hw : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (η : SolenoidalVariation)
    (M : EulerRigidMotion) (Ω : E) (hspin : ∀ x, M.spin x = ThinTube.cross Ω x)
    (hp : ∃ P : E → ℝ, ContDiff ℝ ∞ P ∧
      ∀ x, HasFDerivAt P (M.pressureForm (biotSavartVelocity omega) x) x) :
    let δ := isovorticalVariation omega η.eta
    HasDerivAt (fun s : ℝ => constrainedEnergyImpulse (omega + s • δ) M.drift Ω) 0 0 := by
  have hp0 := integral_relativeLambVector_eq_zero_of_bodyPressure M
    (biotSavartVelocity_contDiff hw hc) (biotSavart_spatialCurl (hw.of_le (by simp)) hc hdiv) hp η
  have h := constrainedEnergyImpulse_hasDerivAt_zero_relative_pairing hw hc hdiv η M.drift Ω
  have hpair :
      (∫ x, ⟪biotSavartVelocity omega x - M.drift - ThinTube.cross Ω x,
        ThinTube.cross (η.eta x) (omega x)⟫_ℝ) =
      ∫ x, ⟪relativeLambVector M (biotSavartVelocity omega) omega x, η.eta x⟫_ℝ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ⟪biotSavartVelocity omega x - M.drift - ThinTube.cross Ω x,
      ThinTube.cross (η.eta x) (omega x)⟫_ℝ =
      ⟪ThinTube.cross (omega x) (biotSavartVelocity omega x - M.drift - M.spin x), η.eta x⟫_ℝ
    rw [hspin x]
    exact (real_inner_comm _ _).trans
      ((cross_pairing_cycle (η.eta x) (omega x) _).symm.trans (real_inner_comm _ _))
  rwa [hpair, hp0] at h

/-- For the P6 correction current, a T064 pressure fixes its magnetic-moment
projection along the drift in terms of the cross-energy and angular impulse. -/
theorem isovorticalCurrentCorrection_drift_pairing_of_bodyPressure {omega : E → E}
    (hw : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (η : SolenoidalVariation)
    (M : EulerRigidMotion) (Ω : E) (hspin : ∀ x, M.spin x = ThinTube.cross Ω x)
    (hp : ∃ P : E → ℝ, ContDiff ℝ ∞ P ∧
      ∀ x, HasFDerivAt P (M.pressureForm (biotSavartVelocity omega) x) x) (κ : ℝ) :
    ⟪M.drift, magneticCurrentMoment volume (isovorticalCurrentCorrection omega η κ)⟫_ℝ =
      κ * (biotSavartCrossEnergy omega (isovorticalVariation omega η.eta) -
        ⟪Ω, hydrodynamicAngularImpulse (isovorticalVariation omega η.eta)⟫_ℝ) := by
  have h := (constrainedEnergyImpulse_isovortical_hasDerivAt_zero hw hc η M.drift Ω).unique
    (constrainedEnergyImpulse_hasDerivAt_zero_of_bodyPressure hw hc hdiv η M Ω hspin hp)
  rw [isovorticalCurrentCorrection_magneticMoment, real_inner_smul_right]
  change _ - _ - _ = 0 at h
  linear_combination -κ * h

end

end SST.Verification.VariationalEulerBridge
