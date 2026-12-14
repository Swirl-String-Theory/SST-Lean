import SST.FiniteCore.RubanAnalytic
import SST.Vorticity.HopfIntegral

namespace SST.FiniteCore

open ThinTube MeasureTheory Set
open scoped ContDiff Interval Matrix

noncomputable section

private def coveredCore (C : Core) (hPeriod : Function.Periodic C.position 1)
    (hDeriv : ∀ s, HasDerivAt C.position (C.tangent s) s) (n : ℕ) : Core where
  position s := C.position (n * s)
  tangent s := (n : ℝ) • C.tangent (n * s)
  continuous_position := C.continuous_position.comp (continuous_const.mul continuous_id)
  continuous_tangent := (C.continuous_tangent.comp
    (continuous_const.mul continuous_id : Continuous (fun s : ℝ => (n : ℝ) * s))).const_smul (n : ℝ)
  hasDerivAt s _ := (hDeriv _).scomp s (by simpa using (hasDerivAt_id' s).const_mul (n : ℝ))
  closed := by simpa using (hPeriod.nsmul_eq n).symm

private theorem hopfC_periodic : Function.Periodic Hopf.hopfC 1 := by
  intro s
  simp [Hopf.hopfC, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem hopfD_periodic : Function.Periodic Hopf.hopfD 1 := by
  intro t
  simp [Hopf.hopfD, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The unit meridian reference pair for two inner and three outer traversals. -/
def rubanHopfDoubleCore : Core := coveredCore Hopf.hopfCoreC hopfC_periodic Hopf.hopfC_hasDerivAt 2

def rubanHopfTripleCore : Core := coveredCore Hopf.hopfCoreD hopfD_periodic Hopf.hopfD_hasDerivAt 3

private theorem gaussKernel_smul_tangents (x v y w : Space) (m n : ℝ) :
    gaussKernel x (m • v) y (n • w) = m * n * gaussKernel x v y w := by
  simp only [gaussKernel_eq_triple, WithLp.ofLp_smul, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem gaussLinking_iterated {C D : Core} (h : Continuous (coreKernel C D)) :
    gaussLinking C D = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, coreKernel C D (s,t) := by
  change (∫ p, coreKernel C D p ∂parameterArea) = _
  rw [Hopf.parameterArea_eq_restrict_volume]
  exact Hopf.rectangle_integral_iterated zero_le_one zero_le_one h.continuousOn

private theorem gaussLinking_inner_first {C D : Core} (h : Continuous (coreKernel C D)) :
    gaussLinking C D = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, coreKernel C D (s,t) := by
  unfold gaussLinking
  rw [← integral_prod_swap (coreKernel C D)]
  change (∫ p, (fun q => coreKernel C D q.swap) p ∂parameterArea) = _
  rw [Hopf.parameterArea_eq_restrict_volume]
  exact Hopf.rectangle_integral_iterated zero_le_one zero_le_one (h.comp continuous_swap).continuousOn

private theorem integral_period_repeated (f : ℝ → ℝ) (hf : Continuous f)
    (hPeriod : Function.Periodic f 1) (n : ℕ) :
    (∫ s in (0 : ℝ)..1, (n : ℝ) * f (n * s)) = (n : ℝ) * ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_const_mul]
  change ((n : ℝ) • ∫ s in (0 : ℝ)..1, f ((n : ℝ) * s)) = (n : ℝ) * ∫ s in (0 : ℝ)..1, f s
  rw [intervalIntegral.smul_integral_comp_mul_left]
  simpa [zsmul_eq_mul] using hPeriod.intervalIntegral_add_zsmul_eq (n : ℤ) 0
    (fun s t => hf.intervalIntegrable s t)

/-- The certified Hopf Gauss integral with the actual twice- and thrice-covered tangents. -/
theorem rubanHopfCovered_linking_eq_neg_six : gaussLinking rubanHopfDoubleCore rubanHopfTripleCore = -6 := by
  let K := coreKernel Hopf.hopfCoreC Hopf.hopfCoreD
  have hK : Continuous K := continuous_iff_continuousAt.mpr fun p =>
    continuousAt_coreKernel (fun h => Hopf.hopfDiff_ne_zero p.1 p.2 (sub_eq_zero.mpr h.symm))
  have hFirst (s t : ℝ) : K (s + 1,t) = K (s,t) := by
    simp [K, coreKernel, Hopf.hopfCoreC, Hopf.hopfC, Hopf.hopfCTangent,
      mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hSecond (s t : ℝ) : K (s,t + 1) = K (s,t) := by
    simp [K, coreKernel, Hopf.hopfCoreD, Hopf.hopfD, Hopf.hopfDTangent,
      mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hCover (p : ℝ × ℝ) : coreKernel rubanHopfDoubleCore rubanHopfTripleCore p =
      2 * 3 * K (2 * p.1, 3 * p.2) := by
    simpa [rubanHopfDoubleCore, rubanHopfTripleCore, coveredCore, coreKernel, K,
      Hopf.hopfCoreC, Hopf.hopfCoreD] using
      gaussKernel_smul_tangents (Hopf.hopfC (2 * p.1)) (Hopf.hopfCTangent (2 * p.1))
        (Hopf.hopfD (3 * p.2)) (Hopf.hopfDTangent (3 * p.2)) 2 3
  let row (s : ℝ) := ∫ t in (0 : ℝ)..1, K (s,t)
  have hRow : Continuous row :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => K (s,t)) hK 0 1
  have hRowPeriod : Function.Periodic row 1 := fun s => by simp only [row, hFirst]
  have hRowCover (s : ℝ) : (∫ t in (0 : ℝ)..1, 2 * 3 * K (2 * s,3 * t)) = 2 * (3 * row (2 * s)) := by
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_period_repeated (fun t => K (2 * s,t))
      (hK.comp (continuous_const.prodMk continuous_id)) (hSecond (2 * s)) 3
  have hCoveredCont : Continuous (coreKernel rubanHopfDoubleCore rubanHopfTripleCore) := by
    rw [show coreKernel rubanHopfDoubleCore rubanHopfTripleCore =
      (fun p => 2 * 3 * K (2 * p.1, 3 * p.2)) from funext hCover]
    exact continuous_const.mul (hK.comp (by fun_prop))
  have hMul : gaussLinking rubanHopfDoubleCore rubanHopfTripleCore =
      6 * gaussLinking Hopf.hopfCoreC Hopf.hopfCoreD := by
    rw [gaussLinking_iterated hCoveredCont, gaussLinking_iterated hK]
    simp_rw [hCover, hRowCover]
    change (∫ s in (0 : ℝ)..1, 2 * (3 * row (2 * s))) = 6 * ∫ s in (0 : ℝ)..1, row s
    simp_rw [show ∀ z : ℝ, 2 * (3 * z) = 3 * (2 * z) from fun z => by ring]
    rw [intervalIntegral.integral_const_mul]
    rw [show (∫ s in (0 : ℝ)..1, 2 * row (2 * s)) = 2 * ∫ s in (0 : ℝ)..1, row s from
      integral_period_repeated row hRow hRowPeriod 2]
    ring
  rw [hMul, Hopf.hopf_linking_eq_neg_one]
  norm_num

private theorem rubanCircle_ne_outer {R0 B s t : ℝ} (hR0 : 0 < R0) (hB : B ∈ Ioo (0 : ℝ) 2) :
    rubanCenterline R0 0 s ≠ rubanCenterline R0 B t := by
  intro hEq
  have hx := congrArg (fun x : EulerSpace3 => x 0) hEq
  have hy := congrArg (fun x : EulerSpace3 => x 1) hEq
  have hz := congrArg (fun x : EulerSpace3 => x 2) hEq
  rw [rubanCenterline_x, rubanCenterline_x, zero_mul, add_zero, one_mul] at hx
  rw [rubanCenterline_y, rubanCenterline_y, zero_mul, add_zero, one_mul] at hy
  rw [rubanCenterline_z, rubanCenterline_z, zero_mul, mul_zero] at hz
  have hsine : Real.sin (3 * t) = 0 := by
    by_contra hn
    exact (mul_ne_zero hR0.ne' (mul_ne_zero hB.1.ne' hn)) hz.symm
  have hcosSq : Real.cos (3 * t) ^ 2 = 1 := by
    simpa [hsine] using Real.sin_sq_add_cos_sq (3 * t)
  have hCircle (r u : ℝ) : (r * Real.cos u) ^ 2 + (r * Real.sin u) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq u
  have hx' := mul_left_cancel₀ hR0.ne' hx
  have hy' := mul_left_cancel₀ hR0.ne' hy
  have hRadius : (1 + B * Real.cos (3 * t)) ^ 2 = 1 := by
    rw [← hCircle (1 + B * Real.cos (3 * t)) (2 * t), ← hx', ← hy']
    linarith [Real.sin_sq_add_cos_sq (2 * s)]
  have hCos : Real.cos (3 * t) - 1 = 0 ∨ Real.cos (3 * t) + 1 = 0 :=
    mul_eq_zero.mp (by nlinarith [hcosSq])
  rcases hCos with h | h
  · rw [show Real.cos (3 * t) = 1 by linarith] at hRadius
    nlinarith [hB.1, sq_nonneg B]
  · rw [show Real.cos (3 * t) = -1 by linarith] at hRadius
    nlinarith [mul_pos hB.1 (sub_pos.mpr hB.2)]

private theorem coreMotion_ruban_smooth {scale amplitude : ℝ → ℝ}
    (hScale : ContDiff ℝ 2 scale) (hAmplitude : ContDiff ℝ 2 amplitude) :
    ContDiff ℝ 2 (coreMotion (fun u => rubanAngularCore (scale u) (amplitude u))) := by
  change ContDiff ℝ 2 (fun p : ℝ × ℝ =>
    rubanCenterline (scale p.1) (amplitude p.1) ((2 * Real.pi) * p.2))
  unfold rubanCenterline
  fun_prop

private theorem rubanCollapsed_disjoint {scale amplitude : ℝ → ℝ} {times : Set ℝ}
    (hScale : ∀ u ∈ times, 0 < scale u) (hAmp : ∀ u ∈ times, amplitude u ∈ Ioo (0 : ℝ) 2) :
    DisjointCoreMotion (fun u => rubanAngularCore (scale u) 0)
      (fun u => rubanAngularCore (scale u) (amplitude u)) times := by
  intro u hu
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
  exact rubanCircle_ne_outer (hScale u hu) (hAmp u hu) heq.symm

/-- After collapsing the inside circle, normalize the torus scale and outside amplitude
to one through separated smooth families. Separation for the second family uses `(0,2)`. -/
theorem rubanCollapsed_linking_eq_unit {R0 B : ℝ} (hR0 : 0 < R0) (hB : B ∈ Ioo (0 : ℝ) 2) :
    gaussLinking (rubanAngularCore R0 0) (rubanAngularCore R0 B) =
      gaussLinking (rubanAngularCore 1 0) (rubanAngularCore 1 1) := by
  have hScale := gaussLinking_eq_of_smooth_deformation
    (C := fun u => rubanAngularCore u 0) (D := fun u => rubanAngularCore u B)
    (times := Ioi 0) isOpen_Ioi (convex_Ioi _).isPreconnected isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _)
    (coreMotion_ruban_smooth contDiff_id contDiff_const).contDiffOn
    (coreMotion_ruban_smooth contDiff_id contDiff_const).contDiffOn
    (rubanCollapsed_disjoint (fun u hu => hu) (fun _ _ => hB))
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show R0 ∈ Ioi 0 from hR0)
  have hAmplitude := gaussLinking_eq_of_smooth_deformation
    (C := fun _ => rubanAngularCore 1 0) (D := fun u => rubanAngularCore 1 u)
    (times := Ioo 0 2) isOpen_Ioo (convex_Ioo _ _).isPreconnected isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _)
    (coreMotion_ruban_smooth contDiff_const contDiff_const).contDiffOn
    (coreMotion_ruban_smooth contDiff_const contDiff_id).contDiffOn
    (rubanCollapsed_disjoint (fun _ _ => zero_lt_one) (fun _ hu => hu))
    (show (1 : ℝ) ∈ Ioo 0 2 by norm_num) hB
  exact hScale.trans hAmplitude

private def polarPosition (r z a : ℝ) : Space :=
  (r * Real.cos a) • Hopf.e0 + (r * Real.sin a) • Hopf.e1 + z • Hopf.e2

private def polarTangent (r dr dz azimuthRate a : ℝ) : Space :=
  (dr * Real.cos a - r * azimuthRate * Real.sin a) • Hopf.e0 +
    (dr * Real.sin a + r * azimuthRate * Real.cos a) • Hopf.e1 + dz • Hopf.e2

private def rowDenominator (r u : ℝ) : ℝ :=
  4 * Real.pi * (Real.sqrt (1 + 2 * r * (1 - Real.cos u))) ^ 3

private def meridianKernel (r z dr dz u : ℝ) : ℝ :=
  ((1 - r * Real.cos u) * dz + z * dr * Real.cos u) / rowDenominator r u

private def longitudeKernel (r z azimuthRate u : ℝ) : ℝ :=
  z * (r * azimuthRate * Real.sin u) / rowDenominator r u

/-- Separate the meridional derivative from the azimuthal derivative in the
oriented kernel, with the angular difference as the integration variable. -/
private theorem gaussKernel_polar (r z dr dz azimuthRate a v : ℝ) (hMinor : (1 - r) ^ 2 + z ^ 2 = 1) :
    gaussKernel (polarPosition 1 0 a) (polarTangent 1 0 0 1 a)
      (polarPosition r z v) (polarTangent r dr dz azimuthRate v) =
      meridianKernel r z dr dz (a - v) + longitudeKernel r z azimuthRate (a - v) := by
  have hNorm : ‖polarPosition 1 0 a - polarPosition r z v‖ ^ 2 =
      1 + 2 * r * (1 - Real.cos (a - v)) := by
    rw [Hopf.norm_sq_eq3, Real.cos_sub]
    simp [polarPosition, Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    linear_combination Real.sin_sq_add_cos_sq a + r ^ 2 * Real.sin_sq_add_cos_sq v + hMinor
  have hRoot : ‖polarPosition 1 0 a - polarPosition r z v‖ =
      Real.sqrt (1 + 2 * r * (1 - Real.cos (a - v))) := by
    rw [← hNorm, Real.sqrt_sq (norm_nonneg _)]
  rw [gaussKernel_eq_triple, hRoot, meridianKernel, longitudeKernel, rowDenominator, ← add_div]
  congr 1
  rw [Real.cos_sub, Real.sin_sub]
  simp only [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp [polarPosition, polarTangent, Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply]
  linear_combination dz * Real.sin_sq_add_cos_sq a

private theorem rowDenominator_ne_zero {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    rowDenominator r u ≠ 0 := by
  have hTerm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
    (sub_nonneg.mpr (Real.cos_le_one u))
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (pow_ne_zero _ (Real.sqrt_pos.mpr (by linarith)).ne')

private theorem angular_integral_repeated (f : ℝ → ℝ) (hf : Continuous f)
    (hPeriod : Function.Periodic f (2 * Real.pi)) (n : ℕ) (v : ℝ) :
    (∫ s in (0 : ℝ)..1, ((n : ℝ) * (2 * Real.pi)) * f ((n : ℝ) * (2 * Real.pi) * s - v)) =
      (n : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
  rw [intervalIntegral.integral_const_mul]
  change (((n : ℝ) * (2 * Real.pi)) • ∫ s in (0 : ℝ)..1,
      f ((n : ℝ) * (2 * Real.pi) * s - v)) = _
  rw [intervalIntegral.smul_integral_comp_mul_sub, mul_zero, mul_one, zero_sub]
  have hInt := hPeriod.intervalIntegral_add_zsmul_eq (n : ℤ) (-v)
    (fun s t => hf.intervalIntegrable s t)
  rw [hPeriod.intervalIntegral_add_eq (-v) 0] at hInt
  simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hInt

private theorem longitudeKernel_integral_zero (r z azimuthRate : ℝ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), longitudeKernel r z azimuthRate u) = 0 := by
  let g := longitudeKernel r z azimuthRate
  have hReflect : ∀ u, g (2 * Real.pi - u) = -g u := by
    intro u
    simp [g, longitudeKernel, rowDenominator, Real.sin_sub, Real.cos_sub,
      Real.cos_two_pi, Real.sin_two_pi, neg_div]
  have h := intervalIntegral.integral_comp_sub_left (f := g) (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  simp only [sub_self, sub_zero, hReflect, intervalIntegral.integral_neg] at h
  change (∫ u in (0 : ℝ)..(2 * Real.pi), g u) = 0
  linarith

private theorem gaussRow_rotate (r z dr dz azimuthRate v : ℝ) (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..1, (2 * (2 * Real.pi)) *
      (meridianKernel r z dr dz (2 * (2 * Real.pi) * s - v) +
        longitudeKernel r z azimuthRate (2 * (2 * Real.pi) * s - v))) =
    ∫ s in (0 : ℝ)..1, (2 * (2 * Real.pi)) * meridianKernel r z dr dz (2 * (2 * Real.pi) * s) := by
  let f := meridianKernel r z dr dz
  let g := longitudeKernel r z azimuthRate
  have hDen : Continuous (rowDenominator r) := by unfold rowDenominator; fun_prop
  have hf : Continuous f := by
    unfold f meridianKernel
    exact Continuous.div (by fun_prop) hDen (rowDenominator_ne_zero hr)
  have hg : Continuous g := by
    unfold g longitudeKernel
    exact Continuous.div (by fun_prop) hDen (rowDenominator_ne_zero hr)
  have hfp : Function.Periodic f (2 * Real.pi) := fun u => by
    simp [f, meridianKernel, rowDenominator, Real.cos_add_two_pi]
  have hgp : Function.Periodic g (2 * Real.pi) := fun u => by
    simp [g, longitudeKernel, rowDenominator, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsum : Function.Periodic (fun u => f u + g u) (2 * Real.pi) :=
    fun u => by simp only [hfp u, hgp u]
  have hBoth := angular_integral_repeated (fun u => f u + g u) (hf.add hg) hsum 2 v
  have hOnly := angular_integral_repeated f hf hfp 2 0
  norm_num only [Nat.cast_ofNat, sub_zero] at hBoth hOnly
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    longitudeKernel_integral_zero, add_zero] at hBoth
  exact hBoth.trans hOnly.symm

private theorem polarTangent_smul (c r dr dz k a : ℝ) :
    c • polarTangent r dr dz k a = polarTangent r (c * dr) (c * dz) (c * k) a := by
  simp only [polarTangent, smul_add, smul_smul]
  congr 3 <;> ring

private theorem unitRuban_position (B s : ℝ) :
    (rubanAngularCore 1 B).position s =
      polarPosition (1 + B * Real.cos (3 * ((2 * Real.pi) * s)))
        (B * Real.sin (3 * ((2 * Real.pi) * s))) (2 * ((2 * Real.pi) * s)) := by
  change rubanCenterline 1 B ((2 * Real.pi) * s) = _
  ext i
  fin_cases i <;> simp [rubanCenterline_x, rubanCenterline_y, rubanCenterline_z, polarPosition,
    Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.smul_apply]

private theorem unitRuban_tangent (B s : ℝ) :
    (rubanAngularCore 1 B).tangent s =
      polarTangent (1 + B * Real.cos (3 * ((2 * Real.pi) * s)))
        (-(3 * (2 * Real.pi)) * B * Real.sin (3 * ((2 * Real.pi) * s)))
        ((3 * (2 * Real.pi)) * B * Real.cos (3 * ((2 * Real.pi) * s)))
        (2 * (2 * Real.pi)) (2 * ((2 * Real.pi) * s)) := by
  let u := (2 * Real.pi) * s
  change (2 * Real.pi) • deriv (rubanCenterline 1 B) u = _
  rw [(hasDerivAt_rubanCenterline 1 B u).deriv]
  have hVelocity : rubanVelocity 1 B u =
      polarTangent (1 + B * Real.cos (3 * u)) (-3 * B * Real.sin (3 * u))
        (3 * B * Real.cos (3 * u)) 2 (2 * u) := by
    let r := 1 + B * Real.cos (3 * u)
    let dr := B * (-Real.sin (3 * u) * 3)
    change (1 * (dr * Real.cos (2 * u) + r * (-Real.sin (2 * u) * 2))) • Hopf.e0 +
        (1 * (dr * Real.sin (2 * u) + r * (Real.cos (2 * u) * 2))) • Hopf.e1 +
        (1 * (B * (Real.cos (3 * u) * 3))) • Hopf.e2 = _
    ext i
    fin_cases i <;> simp [r, dr, polarTangent, Hopf.e0, Hopf.e1, Hopf.e2,
      PiLp.add_apply, PiLp.smul_apply] <;> ring
  rw [hVelocity, polarTangent_smul]
  dsimp only [u]
  congr 1 <;> ring

private theorem hopfDouble_position (s : ℝ) : rubanHopfDoubleCore.position s =
    polarPosition 1 0 (2 * (2 * Real.pi) * s) := by
  change Hopf.hopfC ((2 : ℝ) * s) = _
  simp [Hopf.hopfC, polarPosition, zero_smul, mul_comm, mul_left_comm]

private theorem hopfDouble_tangent (s : ℝ) : rubanHopfDoubleCore.tangent s =
    (2 * (2 * Real.pi)) • polarTangent 1 0 0 1 (2 * (2 * Real.pi) * s) := by
  change (2 : ℝ) • Hopf.hopfCTangent (2 * s) = _
  unfold Hopf.hopfCTangent polarTangent
  rw [show 2 * Real.pi * (2 * s) = 2 * (2 * Real.pi) * s by ring]
  ext i
  fin_cases i <;> simp [Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.smul_apply] <;> ring

private theorem hopfTriple_position (t : ℝ) : rubanHopfTripleCore.position t =
    polarPosition (1 + Real.cos (3 * (2 * Real.pi) * t)) (Real.sin (3 * (2 * Real.pi) * t)) 0 := by
  change Hopf.hopfD ((3 : ℝ) * t) = _
  unfold Hopf.hopfD
  rw [show 2 * Real.pi * (3 * t) = 3 * (2 * Real.pi) * t by ring]
  simp [polarPosition]

private theorem hopfTriple_tangent (t : ℝ) : rubanHopfTripleCore.tangent t =
    polarTangent (1 + Real.cos (3 * (2 * Real.pi) * t))
      (-(3 * (2 * Real.pi)) * Real.sin (3 * (2 * Real.pi) * t))
      ((3 * (2 * Real.pi)) * Real.cos (3 * (2 * Real.pi) * t)) 0 0 := by
  change (3 : ℝ) • Hopf.hopfDTangent (3 * t) = _
  unfold Hopf.hopfDTangent polarTangent
  rw [show 2 * Real.pi * (3 * t) = 3 * (2 * Real.pi) * t by ring]
  ext i
  fin_cases i <;> simp [Hopf.e0, Hopf.e1, Hopf.e2, PiLp.add_apply, PiLp.smul_apply] <;> ring

private theorem gaussKernel_smul_inner (x v y w : Space) (d : ℝ) :
    gaussKernel x (d • v) y w = d * gaussKernel x v y w := by
  simpa only [one_smul, mul_one] using gaussKernel_smul_tangents x v y w d 1

private theorem collapsedUnit_position (s : ℝ) : (rubanAngularCore 1 0).position s =
    polarPosition 1 0 (2 * (2 * Real.pi) * s) := by
  simpa only [zero_mul, add_zero, ← mul_assoc] using unitRuban_position 0 s

private theorem collapsedUnit_tangent (s : ℝ) : (rubanAngularCore 1 0).tangent s =
    (2 * (2 * Real.pi)) • polarTangent 1 0 0 1 (2 * (2 * Real.pi) * s) := by
  rw [polarTangent_smul]
  simpa only [zero_mul, mul_zero, add_zero, mul_one, ← mul_assoc] using unitRuban_tangent 0 s

/-- Averaging each inner-circle row removes the longitudinal derivative and the
outer azimuthal phase. The remaining pair consists of the Hopf meridian traversed
three times and the major circle traversed twice, with their actual tangents. -/
theorem rubanCollapsedUnit_linking_eq_hopfCovered :
    gaussLinking (rubanAngularCore 1 0) (rubanAngularCore 1 1) =
      gaussLinking rubanHopfDoubleCore rubanHopfTripleCore := by
  have hRuban : Continuous (coreKernel (rubanAngularCore 1 0) (rubanAngularCore 1 1)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuousAt_coreKernel (rubanCircle_ne_outer (by norm_num) (by norm_num))
  have hHopf : Continuous (coreKernel rubanHopfDoubleCore rubanHopfTripleCore) :=
    continuous_iff_continuousAt.mpr fun p => continuousAt_coreKernel fun heq =>
      Hopf.hopfDiff_ne_zero (2 * p.1) (3 * p.2) (sub_eq_zero.mpr heq.symm)
  rw [gaussLinking_inner_first hRuban, gaussLinking_inner_first hHopf]
  apply intervalIntegral.integral_congr
  intro t _
  let w := 3 * (2 * Real.pi) * t
  let v := 2 * (2 * Real.pi) * t
  let d := 2 * (2 * Real.pi)
  let r := 1 + Real.cos w
  let z := Real.sin w
  let dr := -(3 * (2 * Real.pi)) * Real.sin w
  let dz := (3 * (2 * Real.pi)) * Real.cos w
  have hMinor : (1 - r) ^ 2 + z ^ 2 = 1 := by
    dsimp [r, z]
    linear_combination Real.sin_sq_add_cos_sq w
  have hRadius : 0 ≤ r := by dsimp [r]; linarith [Real.neg_one_le_cos w]
  have hOutPos : (rubanAngularCore 1 1).position t = polarPosition r z v := by
    simpa only [r, z, v, w, one_mul, ← mul_assoc] using unitRuban_position 1 t
  have hOutTan : (rubanAngularCore 1 1).tangent t = polarTangent r dr dz d v := by
    simpa only [r, dr, dz, d, v, w, mul_one, one_mul, ← mul_assoc] using unitRuban_tangent 1 t
  have hRow (s : ℝ) : coreKernel (rubanAngularCore 1 0) (rubanAngularCore 1 1) (s,t) =
      d * (meridianKernel r z dr dz (d * s - v) + longitudeKernel r z d (d * s - v)) := by
    change gaussKernel ((rubanAngularCore 1 0).position s) ((rubanAngularCore 1 0).tangent s)
      ((rubanAngularCore 1 1).position t) ((rubanAngularCore 1 1).tangent t) = _
    rw [collapsedUnit_position, collapsedUnit_tangent, hOutPos, hOutTan, gaussKernel_smul_inner,
      gaussKernel_polar _ _ _ _ _ _ _ hMinor]
  have hRowHopf (s : ℝ) : coreKernel rubanHopfDoubleCore rubanHopfTripleCore (s,t) =
      d * meridianKernel r z dr dz (d * s) := by
    change gaussKernel (rubanHopfDoubleCore.position s) (rubanHopfDoubleCore.tangent s)
      (rubanHopfTripleCore.position t) (rubanHopfTripleCore.tangent t) = _
    rw [hopfDouble_position, hopfDouble_tangent, hopfTriple_position, hopfTriple_tangent,
      gaussKernel_smul_inner, gaussKernel_polar _ _ _ _ _ _ _ hMinor]
    simp [longitudeKernel, d, dr, dz, w, neg_mul]
  simp_rw [hRow, hRowHopf]
  exact gaussRow_rotate r z dr dz d v hRadius

/-- The exact Gauss self-linking integral of the native A008 reference ribbon. -/
theorem rubanReferenceRibbon_selfLinking_eq_neg_six {R0 b ε : ℝ} (hR0 : 0 < R0)
    (hb : 0 < b) (hb1 : b < 1) (hε : 0 < ε) (hWidth : ε < R0 * (1 - b)) :
    let R := rubanReferenceRibbon hR0 hb.ne' (abs_lt.mpr ⟨by linarith, hb1⟩)
    R.selfLinking ε = -6 := by
  have hB : b + ε / R0 ∈ Ioo (0 : ℝ) 2 := by
    refine ⟨add_pos hb (div_pos hε hR0), ?_⟩
    have h := (div_lt_iff₀ hR0).mpr (show ε < (1 - b) * R0 by rwa [mul_comm])
    linarith
  exact (rubanReferenceRibbon_collapsed_eq_angular hR0 hb hb1 hε hWidth).trans
    ((rubanCollapsed_linking_eq_unit hR0 hB).trans
      (rubanCollapsedUnit_linking_eq_hopfCovered.trans rubanHopfCovered_linking_eq_neg_six))

end
end SST.FiniteCore
