import SST.Vorticity.HopfCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Direct-integral lemmas for the Hopf Gauss map

The scalar chart uses the counterclockwise orientation in `(s,t)`. Its differential
identity uses the actual first and mixed derivatives. The rectangle below uses
Lebesgue measure and the same normalization as `parameterArea`.
-/

namespace SST.ThinTube.Hopf

open Filter MeasureTheory Set
open scoped Interval Topology Matrix

noncomputable section

/-- Coefficient of the sphere's positive area primitive in a parameter direction. -/
def areaPrimitive (x y z dy dz : ℝ) : ℝ := (y * dz - z * dy) / (1 + x)

/-- The area primitive is also the angular form multiplied by `1-x`. -/
theorem areaPrimitive_eq_angular {x y z dy dz : ℝ} (hsphere : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hx : x ≠ -1) (hangle : y ^ 2 + z ^ 2 ≠ 0) :
    areaPrimitive x y z dy dz = (1 - x) * ((y * dz - z * dy) / (y ^ 2 + z ^ 2)) := by
  unfold areaPrimitive
  have hden : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp
  linear_combination (y * dz - z * dy) * hsphere

/-- A fixed line derivative of the area primitive, obtained by the quotient rule. -/
theorem areaPrimitive_hasDerivAt {x y z dy dz : ℝ → ℝ} {a x' y' z' dy' dz' : ℝ}
    (hx : HasDerivAt x x' a) (hy : HasDerivAt y y' a) (hz : HasDerivAt z z' a)
    (hdy : HasDerivAt dy dy' a) (hdz : HasDerivAt dz dz' a) (hpole : x a ≠ -1) :
    HasDerivAt (fun u => areaPrimitive (x u) (y u) (z u) (dy u) (dz u))
      (((y' * dz a + y a * dz' - (z' * dy a + z a * dy')) * (1 + x a) -
        (y a * dz a - z a * dy a) * x') / (1 + x a) ^ 2) a := by
  have hden : 1 + x a ≠ 0 := by intro h; apply hpole; linarith
  exact ((hy.mul hdz).sub (hz.mul hdy)).div (hx.const_add 1) hden

/-- The curl in a sphere chart equals the scalar triple product of the radial
vector and the two coordinate tangents. Mixed derivatives are supplied in
both orders with a common value, as for a smooth chart. -/
theorem areaPrimitive_curl {x y z xs ys zs xt yt zt : ℝ → ℝ → ℝ} {s t yst zst : ℝ}
    (hSx : HasDerivAt (fun u => x u t) (xs s t) s)
    (hSy : HasDerivAt (fun u => y u t) (ys s t) s)
    (hSz : HasDerivAt (fun u => z u t) (zs s t) s)
    (hTx : HasDerivAt (x s) (xt s t) t) (hTy : HasDerivAt (y s) (yt s t) t)
    (hTz : HasDerivAt (z s) (zt s t) t)
    (hSyt : HasDerivAt (fun u => yt u t) yst s) (hSzt : HasDerivAt (fun u => zt u t) zst s)
    (hTys : HasDerivAt (ys s) yst t) (hTzs : HasDerivAt (zs s) zst t)
    (hUnitS : (fun u => x u t ^ 2 + y u t ^ 2 + z u t ^ 2) =ᶠ[nhds s] (fun _ => 1))
    (hUnitT : (fun u => x s u ^ 2 + y s u ^ 2 + z s u ^ 2) =ᶠ[nhds t] (fun _ => 1))
    (hpole : x s t ≠ -1) :
    deriv (fun u => areaPrimitive (x u t) (y u t) (z u t) (yt u t) (zt u t)) s -
      deriv (fun v => areaPrimitive (x s v) (y s v) (z s v) (ys s v) (zs s v)) t =
      x s t * (ys s t * zt s t - zs s t * yt s t) -
      y s t * (xs s t * zt s t - zs s t * xt s t) +
      z s t * (xs s t * yt s t - ys s t * xt s t) := by
  have htS := (((hSx.pow 2).add (hSy.pow 2)).add (hSz.pow 2)).congr_of_eventuallyEq hUnitS.symm
  have htT := (((hTx.pow 2).add (hTy.pow 2)).add (hTz.pow 2)).congr_of_eventuallyEq hUnitT.symm
  have hs0 : x s t * xs s t + y s t * ys s t + z s t * zs s t = 0 := by
    have h := htS.unique (hasDerivAt_const s (1 : ℝ))
    norm_num at h
    linarith
  have ht0 : x s t * xt s t + y s t * yt s t + z s t * zt s t = 0 := by
    have h := htT.unique (hasDerivAt_const t (1 : ℝ))
    norm_num at h
    linarith
  have hnorm := hUnitS.eq_of_nhds
  have hden : 1 + x s t ≠ 0 := by intro h; apply hpole; linarith
  rw [(areaPrimitive_hasDerivAt hSx hSy hSz hSyt hSzt hpole).deriv,
    (areaPrimitive_hasDerivAt hTx hTy hTz hTys hTzs hpole).deriv]
  field_simp
  linear_combination
    -(x s t + 2) * ((ys s t * zt s t - zs s t * yt s t) * hnorm +
      (z s t * yt s t - y s t * zt s t) * hs0 +
      (y s t * zs s t - z s t * ys s t) * ht0)

/-- Counterclockwise boundary integral with bottom and right edges forward. -/
def rectangularBoundary (A B : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  (∫ s in a..b, A (s,c)) + (∫ t in c..d, B (b,t)) -
    (∫ s in a..b, A (s,d)) - (∫ t in c..d, B (a,t))

private theorem integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Icc a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- Rectangle integral in either order. The closed edges have zero Lebesgue mass. -/
theorem rectangle_integral_iterated {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    (∫ p in Icc a b ×ˢ Icc c d, f p) = ∫ s in a..b, ∫ t in c..d, f (s,t) := by
  have h : IntegrableOn f (Icc a b ×ˢ Icc c d) := hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h ⊢
  rw [integral_prod f h, integral_Icc_eq_interval hab]
  simp_rw [integral_Icc_eq_interval hcd]

/-- The parameter measure of T012 is precisely Lebesgue measure on the unit square. -/
theorem parameterArea_eq_restrict_volume : parameterArea = volume.restrict parameterSquare := by
  exact Measure.prod_restrict _ _

/-- The planar divergence theorem applied to `(B,-A)` gives rectangular Green
with the counterclockwise orientation fixed by `rectangularBoundary`. -/
theorem rectangular_green {A B : ℝ × ℝ → ℝ} {a b c d : ℝ}
    {A' B' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hA : ContinuousOn A (Icc a b ×ˢ Icc c d)) (hB : ContinuousOn B (Icc a b ×ˢ Icc c d))
    (hDA : ∀ p ∈ Ioo a b ×ˢ Ioo c d, HasFDerivAt A (A' p) p)
    (hDB : ∀ p ∈ Ioo a b ×ˢ Ioo c d, HasFDerivAt B (B' p) p)
    (hI : IntegrableOn (fun p => B' p (1,0) - A' p (0,1)) (Icc a b ×ˢ Icc c d)) :
    (∫ p in Icc a b ×ˢ Icc c d, B' p (1,0) - A' p (0,1)) = rectangularBoundary A B a b c d := by
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (-A) B' (fun p => -(A' p))
    (a,c) (b,d) (show (a,c) ≤ (b,d) from ⟨hab,hcd⟩)
    (by simpa only [Icc_prod_eq] using hB) (by simpa only [Icc_prod_eq] using hA.neg)
    hDB (fun p hp => (hDA p hp).neg)
    (by simpa only [Icc_prod_eq, neg_apply, sub_eq_add_neg] using hI)
  simp only [Icc_prod_eq, neg_apply, Pi.neg_apply, intervalIntegral.integral_neg,
    ← sub_eq_add_neg] at h
  unfold rectangularBoundary
  linarith

private theorem hopfJacobian_continuous : Continuous (gaussJacobian hopfCoreC hopfCoreD) := by
  simp_rw [show gaussJacobian hopfCoreC hopfCoreD = fun p =>
      4 * Real.pi ^ 2 * hopfT (2 * Real.pi * p.1) (2 * Real.pi * p.2) / ‖hopfDiff p.1 p.2‖ ^ 3 from
    funext fun p => hopf_jacobian_eq p.1 p.2]
  apply Continuous.div
  · unfold hopfT; fun_prop
  · exact ((hopfCoreD.continuous_position.comp continuous_snd).sub
      (hopfCoreC.continuous_position.comp continuous_fst)).norm.pow 3
  · intro p
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hopfDiff_ne_zero p.1 p.2))

private theorem hopfJacobian_periodic_fst (t : ℝ) :
    Function.Periodic (fun s => gaussJacobian hopfCoreC hopfCoreD (s,t)) 1 := by
  intro s
  dsimp only
  rw [hopf_jacobian_eq, hopf_jacobian_eq]
  simp only [hopfDiff, hopfC_add_one, hopfT,
    show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.cos_add_two_pi]

private theorem hopfJacobian_periodic_snd (s : ℝ) :
    Function.Periodic (fun t => gaussJacobian hopfCoreC hopfCoreD (s,t)) 1 := by
  intro t
  dsimp only
  rw [hopf_jacobian_eq, hopf_jacobian_eq]
  simp only [hopfDiff, hopfD_add_one, hopfT,
    show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

private theorem integral_shift_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) (q : ℝ) :
    (∫ t in (0 : ℝ)..1, f (t + q)) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hf.intervalIntegral_add_eq q 0

/-- The quarter-period shifts of both Hopf cores preserve the actual Gauss integral. -/
theorem hopfShift_linking_eq : gaussLinking hopfShiftC hopfShiftD = gaussLinking hopfCoreC hopfCoreD := by
  rw [gaussLinking_eq_integral_jacobian, gaussLinking_eq_integral_jacobian, parameterArea_eq_restrict_volume]
  simp only [parameterSquare, parameterInterval]
  have hshift : Continuous (fun p : Parameters => (p.1 + (1 / 4 : ℝ), p.2 + (1 / 4 : ℝ))) := by
    fun_prop
  have hc : Continuous (gaussJacobian hopfShiftC hopfShiftD) := by
    rw [show gaussJacobian hopfShiftC hopfShiftD = (gaussJacobian hopfCoreC hopfCoreD) ∘
      (fun p : Parameters => (p.1 + (1 / 4 : ℝ), p.2 + (1 / 4 : ℝ))) from
      funext fun p => hopfShift_jacobian p.1 p.2]
    exact hopfJacobian_continuous.comp hshift
  rw [rectangle_integral_iterated zero_le_one zero_le_one hc.continuousOn,
    rectangle_integral_iterated zero_le_one zero_le_one hopfJacobian_continuous.continuousOn]
  congr 1
  simp_rw [hopfShift_jacobian, integral_shift_periodic (hopfJacobian_periodic_snd _) (1 / 4)]
  apply integral_shift_periodic
    (f := fun s => ∫ t in (0 : ℝ)..1, gaussJacobian hopfCoreC hopfCoreD (s,t)) _ (1 / 4)
  intro s
  exact congrArg (fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t)
    (funext fun t => hopfJacobian_periodic_fst t s)

/-- Uniform integrand bound, from `P ≥ 0` and `‖D-C‖² = 1+2P`. -/
theorem hopfShift_abs_jacobian_le (s t : ℝ) :
    |gaussJacobian hopfShiftC hopfShiftD (s,t)| ≤ 4 * Real.pi ^ 2 := by
  rw [hopfShift_jacobian]
  set u := s + 1 / 4
  set v := t + 1 / 4
  rw [hopf_jacobian_eq, hopfT_eq_P_sub_one, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2)]
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖hopfDiff u v‖ ^ 3)]
  have hN := hopfDiff_norm_ge_one u v
  have hP := hopfP_nonneg (2 * Real.pi * u) (2 * Real.pi * v)
  have hsq := hopfDiff_normSq_eq_P u v
  have habs : |hopfP (2 * Real.pi * u) (2 * Real.pi * v) - 1| ≤ ‖hopfDiff u v‖ ^ 2 := by
    rw [abs_le, hsq]; constructor <;> linarith
  refine (div_le_iff₀ (pow_pos (lt_of_lt_of_le one_pos hN) _)).2 ?_
  gcongr
  exact habs.trans (pow_le_pow_right₀ hN (by norm_num))

/-- After taking the positive boundary orientation, the angular integrand
has this same scalar form on each side in local coordinates. -/
def squareAngularIntegrand (ε u : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * ε) * (Real.cos (2 * Real.pi * u) * (2 * Real.pi)) /
    (Real.sin (2 * Real.pi * ε) ^ 2 + Real.sin (2 * Real.pi * u) ^ 2)

private theorem sin_square_half_pos {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    0 < Real.sin (2 * Real.pi * ε) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- The arctangent primitive for a forward-oriented side. -/
theorem squareAngular_hasDerivAt {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) (u : ℝ) :
    HasDerivAt (fun x => Real.arctan (Real.sin (2 * Real.pi * x) / Real.sin (2 * Real.pi * ε)))
      (squareAngularIntegrand ε u) u := by
  have hp := sin_square_half_pos hε hsmall
  have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id' u).const_mul (2 * Real.pi)
  convert (hlin.sin.div_const (Real.sin (2 * Real.pi * ε))).arctan using 1
  unfold squareAngularIntegrand
  have hd : 0 < Real.sin (2 * Real.pi * ε) ^ 2 + Real.sin (2 * Real.pi * u) ^ 2 := by positivity
  field_simp [hp.ne', hd.ne']

/-- A side gives exactly one quarter of the total angular change. -/
theorem squareAngular_side_integral {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    (∫ u in -ε..ε, squareAngularIntegrand ε u) = Real.pi / 2 := by
  have hp := sin_square_half_pos hε hsmall
  have hc : Continuous (squareAngularIntegrand ε) := by
    unfold squareAngularIntegrand
    exact (by fun_prop : Continuous fun u => Real.sin (2 * Real.pi * ε) *
      (Real.cos (2 * Real.pi * u) * (2 * Real.pi))).div (by fun_prop) (by
        intro u; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => squareAngular_hasDerivAt hε hsmall u) (hc.intervalIntegrable _ _)]
  rw [show 2 * Real.pi * -ε = -(2 * Real.pi * ε) by ring, Real.sin_neg, neg_div,
    div_self hp.ne', Real.arctan_neg, Real.arctan_one]
  ring

/-- The excluded square in the shifted parameter domain. -/
def hopfInnerSquare (ε : ℝ) : Set Parameters :=
  Icc (3 / 4 - ε) (3 / 4 + ε) ×ˢ Icc (1 / 4 - ε) (1 / 4 + ε)

/-- The excluded square lies strictly inside the parameter square. -/
theorem hopfInnerSquare_subset (ε : ℝ) (hε : ε < 1 / 4) :
    hopfInnerSquare ε ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro p hp
  rcases hp with ⟨⟨hs₁, hs₂⟩, ⟨ht₁, ht₂⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Its contribution to the signed Jacobian integral vanishes quadratically. -/
theorem hopfInnerSquare_integral_bound (ε : ℝ) (hε : 0 ≤ ε) :
    |∫ p in hopfInnerSquare ε, gaussJacobian hopfShiftC hopfShiftD p| ≤
      16 * Real.pi ^ 2 * ε ^ 2 := by
  have hvol : volume (hopfInnerSquare ε) = ENNReal.ofReal (4 * ε ^ 2) := by
    rw [hopfInnerSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 3 / 4 + ε - (3 / 4 - ε))]
    congr 1
    ring
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := hopfInnerSquare ε)
    (f := gaussJacobian hopfShiftC hopfShiftD) (C := 4 * Real.pi ^ 2)
    (by rw [hvol]; exact ENNReal.ofReal_lt_top) (fun (p : Parameters) _ =>
      by simpa only [Real.norm_eq_abs] using hopfShift_abs_jacobian_le p.1 p.2)
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs] at h
  nlinarith only [h]

private def shiftedCoord (i : Fin 3) (p : Parameters) : ℝ :=
  gaussMap hopfShiftC hopfShiftD p i

private theorem shiftedDiff_ne (p : Parameters) : gaussDifference hopfShiftC hopfShiftD p ≠ 0 :=
  hopfDiff_ne_zero (p.1 + 1 / 4) (p.2 + 1 / 4)

private theorem shiftedMap_contDiff : ContDiff ℝ 2 (gaussMap hopfShiftC hopfShiftD) := by
  have hd : ContDiff ℝ 2 (gaussDifference hopfShiftC hopfShiftD) := by
    change ContDiff ℝ 2 (fun p : Parameters => hopfD (p.2 + 1 / 4) - hopfC (p.1 + 1 / 4))
    unfold hopfD hopfC
    fun_prop
  rw [contDiff_iff_contDiffAt]
  intro p
  exact ((hd.contDiffAt.norm ℝ (shiftedDiff_ne p)).inv (norm_ne_zero_iff.mpr (shiftedDiff_ne p))).smul
    hd.contDiffAt

private theorem shiftedCoord_contDiff (i : Fin 3) : ContDiff ℝ 2 (shiftedCoord i) := by
  let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  change ContDiff ℝ 2 (proj ∘ gaussMap hopfShiftC hopfShiftD)
  exact proj.contDiff.comp shiftedMap_contDiff

/-- The actual translated Gauss map lies on the sphere for all parameters. -/
theorem hopfShift_coords_unit (p : Parameters) :
    (gaussMap hopfShiftC hopfShiftD p 0) ^ 2 + (gaussMap hopfShiftC hopfShiftD p 1) ^ 2 +
      (gaussMap hopfShiftC hopfShiftD p 2) ^ 2 = 1 := by
  have hNorm : ‖gaussMap hopfShiftC hopfShiftD p‖ = 1 := by
    simp [gaussMap, norm_smul, norm_ne_zero_iff.mpr (shiftedDiff_ne p)]
  have hNormSq := EuclideanSpace.norm_sq_eq (gaussMap hopfShiftC hopfShiftD p)
  rw [hNorm, one_pow, Fin.sum_univ_three] at hNormSq
  simpa only [Real.norm_eq_abs, sq_abs] using hNormSq.symm

private def sDirection : Parameters := (1,0)
private def tDirection : Parameters := (0,1)

private def partialCoord (i : Fin 3) (dir : Parameters) (p : Parameters) : ℝ :=
  fderiv ℝ (shiftedCoord i) p dir

private theorem partialCoord_contDiff (i : Fin 3) (dir : Parameters) (p : Parameters) :
    ContDiffAt ℝ 1 (partialCoord i dir) p :=
  (ContinuousLinearMap.apply ℝ ℝ dir).contDiff.contDiffAt.comp p
    ((shiftedCoord_contDiff i).contDiffAt.fderiv_right (by norm_num))

private theorem fstSlice_deriv (s t : ℝ) : HasDerivAt (fun u : ℝ => (u,t)) sDirection s := by
  exact (hasDerivAt_id s).prodMk (hasDerivAt_const s t)

private theorem sndSlice_deriv (s t : ℝ) : HasDerivAt (fun u : ℝ => (s,u)) tDirection t := by
  exact (hasDerivAt_const t s).prodMk (hasDerivAt_id t)

private theorem fstCoord_deriv (i : Fin 3) (s t : ℝ) :
    HasDerivAt (fun u => shiftedCoord i (u,t)) (partialCoord i sDirection (s,t)) s := by
  have h : HasFDerivAt (shiftedCoord i) (fderiv ℝ (shiftedCoord i) (s,t)) (s,t) :=
    ((shiftedCoord_contDiff i).differentiable (by norm_num) (s,t)).hasFDerivAt
  simpa only [Function.comp_def, partialCoord] using h.comp_hasDerivAt s (fstSlice_deriv s t)

private theorem sndCoord_deriv (i : Fin 3) (s t : ℝ) :
    HasDerivAt (fun u => shiftedCoord i (s,u)) (partialCoord i tDirection (s,t)) t := by
  have h : HasFDerivAt (shiftedCoord i) (fderiv ℝ (shiftedCoord i) (s,t)) (s,t) :=
    ((shiftedCoord_contDiff i).differentiable (by norm_num) (s,t)).hasFDerivAt
  simpa only [Function.comp_def, partialCoord] using h.comp_hasDerivAt t (sndSlice_deriv s t)

private theorem secondCoord_deriv (i : Fin 3) (q p : Parameters) :
    HasFDerivAt (partialCoord i q)
      ((ContinuousLinearMap.apply ℝ ℝ q).comp (fderiv ℝ (fderiv ℝ (shiftedCoord i)) p)) p :=
  (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp p
    (((shiftedCoord_contDiff i).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt

private theorem mixedCoord_deriv (i : Fin 3) (s t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun u => partialCoord i tDirection (u,t)) d s ∧
      HasDerivAt (fun u => partialCoord i sDirection (s,u)) d t := by
  let p : Parameters := (s,t)
  let d := fderiv ℝ (fderiv ℝ (shiftedCoord i)) p sDirection tDirection
  refine ⟨d, ?_, ?_⟩
  · have h := (secondCoord_deriv i tDirection p).comp_hasDerivAt s (fstSlice_deriv s t)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, d] using h
  · have h := (secondCoord_deriv i sDirection p).comp_hasDerivAt t (sndSlice_deriv s t)
    have heq := (shiftedCoord_contDiff i).contDiffAt.isSymmSndFDerivAt
      (x := p) (by norm_num) tDirection sDirection
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, d, heq] using h

/-- Coefficient of the Hopf sphere primitive in the `s` direction. -/
def hopfPrimitiveS (p : Parameters) : ℝ :=
  areaPrimitive (shiftedCoord 0 p) (shiftedCoord 1 p) (shiftedCoord 2 p)
    (partialCoord 1 sDirection p) (partialCoord 2 sDirection p)

/-- Coefficient of the Hopf sphere primitive in the `t` direction. -/
def hopfPrimitiveT (p : Parameters) : ℝ :=
  areaPrimitive (shiftedCoord 0 p) (shiftedCoord 1 p) (shiftedCoord 2 p)
    (partialCoord 1 tDirection p) (partialCoord 2 tDirection p)

private theorem primitive_contDiff (q p : Parameters) (hpole : shiftedCoord 0 p ≠ -1) :
    ContDiffAt ℝ 1 (fun p => areaPrimitive (shiftedCoord 0 p) (shiftedCoord 1 p) (shiftedCoord 2 p)
      (partialCoord 1 q p) (partialCoord 2 q p)) p := by
  have h (i : Fin 3) := ((shiftedCoord_contDiff i).of_le (m := 1) (by norm_num)).contDiffAt (x := p)
  exact (((h 1).mul (partialCoord_contDiff 2 q p)).sub
    ((h 2).mul (partialCoord_contDiff 1 q p))).div (contDiffAt_const.add (h 0))
      (by intro hp; apply hpole; linarith)

/-- The scalar curl of the actual sphere primitive equals the Hopf Gauss
Jacobian, wherever the chart is regular. -/
theorem hopfPrimitive_curl {s t : ℝ} (hs : s ∈ parameterInterval) (ht : t ∈ parameterInterval)
    (hpole : gaussMap hopfShiftC hopfShiftD (s,t) 0 ≠ -1) :
    deriv (fun u => hopfPrimitiveT (u,t)) s - deriv (fun u => hopfPrimitiveS (s,u)) t =
      gaussJacobian hopfShiftC hopfShiftD (s,t) := by
  obtain ⟨dy, hdyS, hdyT⟩ := mixedCoord_deriv 1 s t
  obtain ⟨dz, hdzS, hdzT⟩ := mixedCoord_deriv 2 s t
  have hCurl := areaPrimitive_curl
    (x := fun u v => shiftedCoord 0 (u,v)) (y := fun u v => shiftedCoord 1 (u,v))
    (z := fun u v => shiftedCoord 2 (u,v))
    (xs := fun u v => partialCoord 0 sDirection (u,v))
    (ys := fun u v => partialCoord 1 sDirection (u,v))
    (zs := fun u v => partialCoord 2 sDirection (u,v))
    (xt := fun u v => partialCoord 0 tDirection (u,v))
    (yt := fun u v => partialCoord 1 tDirection (u,v))
    (zt := fun u v => partialCoord 2 tDirection (u,v))
    (fstCoord_deriv 0 s t) (fstCoord_deriv 1 s t) (fstCoord_deriv 2 s t)
    (sndCoord_deriv 0 s t) (sndCoord_deriv 1 s t) (sndCoord_deriv 2 s t)
    hdyS hdzS hdyT hdzT
    (Filter.Eventually.of_forall fun u => hopfShift_coords_unit (u,t))
    (Filter.Eventually.of_forall fun v => hopfShift_coords_unit (s,v)) hpole
  rw [gaussJacobian_eq_derivatives hopfShift_separated hs ht]
  simp only [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  have hS (i : Fin 3) : (deriv (fun u => gaussMap hopfShiftC hopfShiftD (u,t)) s) i =
      partialCoord i sDirection (s,t) := by
    have hb := gaussMap_hasDerivAt_fst hopfShift_separated hs ht
    rw [hb.deriv]
    let pr : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := pr.hasFDerivAt.comp_hasDerivAt s hb
    exact h.unique (fstCoord_deriv i s t)
  have hT (i : Fin 3) : (deriv (fun u => gaussMap hopfShiftC hopfShiftD (s,u)) t) i =
      partialCoord i tDirection (s,t) := by
    have hb := gaussMap_hasDerivAt_snd hopfShift_separated hs ht
    rw [hb.deriv]
    let pr : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := pr.hasFDerivAt.comp_hasDerivAt t hb
    exact h.unique (sndCoord_deriv i s t)
  simp only [hS, hT]
  unfold hopfPrimitiveS hopfPrimitiveT
  rw [hCurl]
  unfold shiftedCoord
  ring

/-- On the parameter square the missing chart point has exactly one preimage. -/
theorem hopfPrimitive_regular {p : Parameters} (hp : p ∈ parameterSquare)
    (hne : p ≠ (3 / 4, 1 / 4)) : gaussMap hopfShiftC hopfShiftD p 0 ≠ -1 := by
  intro hx
  have h := hopfShift_coords_unit p
  rw [hx] at h
  have hy : gaussMap hopfShiftC hopfShiftD p 1 = 0 := by
    nlinarith [sq_nonneg (gaussMap hopfShiftC hopfShiftD p 2)]
  have hz : gaussMap hopfShiftC hopfShiftD p 2 = 0 := by
    nlinarith [sq_nonneg (gaussMap hopfShiftC hopfShiftD p 1)]
  apply hne
  apply (hopfShift_fiber_yMinus hp).1
  ext i
  fin_cases i <;> simp [yMinus, e0, hx, hy, hz]

private theorem jacobian_eq_fderiv_curl {p : Parameters} (hp : p ∈ parameterSquare)
    (hne : p ≠ (3 / 4, 1 / 4)) :
    fderiv ℝ hopfPrimitiveT p (1,0) - fderiv ℝ hopfPrimitiveS p (0,1) =
      gaussJacobian hopfShiftC hopfShiftD p := by
  have hreg := hopfPrimitive_regular hp hne
  have hS : ContDiffAt ℝ 1 hopfPrimitiveS p := primitive_contDiff sDirection p hreg
  have hT : ContDiffAt ℝ 1 hopfPrimitiveT p := primitive_contDiff tDirection p hreg
  have h₁ := (hT.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1
    (fstSlice_deriv p.1 p.2)
  have h₂ := (hS.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
    (sndSlice_deriv p.1 p.2)
  exact h₁.deriv ▸ h₂.deriv ▸ hopfPrimitive_curl hp.1 hp.2 hreg

/-- On a closed rectangle away from the pole, the Hopf Jacobian integrates to the
counterclockwise circulation of the actual spherical area primitive. -/
theorem hopfGreen {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsubset : Icc a b ×ˢ Icc c d ⊆ parameterSquare)
    (havoid : (3 / 4, 1 / 4) ∉ Icc a b ×ˢ Icc c d) :
    (∫ p in Icc a b ×ˢ Icc c d, gaussJacobian hopfShiftC hopfShiftD p) =
      rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b c d := by
  have hreg (p : Parameters) (hp : p ∈ Icc a b ×ˢ Icc c d) : shiftedCoord 0 p ≠ -1 :=
    hopfPrimitive_regular (hsubset hp) (fun h => havoid (h ▸ hp))
  have hS (p : Parameters) (hp : p ∈ Icc a b ×ˢ Icc c d) : ContDiffAt ℝ 1 hopfPrimitiveS p :=
    primitive_contDiff sDirection p (hreg p hp)
  have hT (p : Parameters) (hp : p ∈ Icc a b ×ˢ Icc c d) : ContDiffAt ℝ 1 hopfPrimitiveT p :=
    primitive_contDiff tDirection p (hreg p hp)
  have eqOn : EqOn (fun p => fderiv ℝ hopfPrimitiveT p (1,0) - fderiv ℝ hopfPrimitiveS p (0,1))
      (gaussJacobian hopfShiftC hopfShiftD) (Icc a b ×ˢ Icc c d) := fun p hp =>
    jacobian_eq_fderiv_curl (hsubset hp) (fun h => havoid (h ▸ hp))
  have hc : Continuous (gaussJacobian hopfShiftC hopfShiftD) := by
    rw [show gaussJacobian hopfShiftC hopfShiftD = (gaussJacobian hopfCoreC hopfCoreD) ∘
      (fun p : Parameters => (p.1 + (1 / 4 : ℝ), p.2 + (1 / 4 : ℝ))) from
      funext fun p => hopfShift_jacobian p.1 p.2]
    exact hopfJacobian_continuous.comp (by fun_prop)
  have hm : MeasurableSet (Icc a b ×ˢ Icc c d) := measurableSet_Icc.prod measurableSet_Icc
  have hi : IntegrableOn (gaussJacobian hopfShiftC hopfShiftD) (Icc a b ×ˢ Icc c d) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← setIntegral_congr_fun hm eqOn]
  exact rectangular_green hab hcd
    (fun p hp => (hS p hp).continuousAt.continuousWithinAt)
    (fun p hp => (hT p hp).continuousAt.continuousWithinAt)
    (fun p hp => ((hS p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun p hp => ((hT p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).differentiableAt
      (by norm_num)).hasFDerivAt)
    ((integrableOn_congr_fun eqOn hm).mpr hi)

/-- The outer edge integrals cancel because the two parameter endpoints of each
closed core have the same Gauss map and the same tangential derivatives. -/
theorem hopf_outer_boundary : rectangularBoundary hopfPrimitiveS hopfPrimitiveT 0 1 0 1 = 0 := by
  have hC (i : Fin 3) : (fun t => shiftedCoord i (0,t)) = fun t => shiftedCoord i (1,t) := by
    funext t
    unfold shiftedCoord gaussMap gaussDifference
    rw [hopfShiftC.closed]
  have hD (i : Fin 3) : (fun s => shiftedCoord i (s,0)) = fun s => shiftedCoord i (s,1) := by
    funext s
    unfold shiftedCoord gaussMap gaussDifference
    rw [hopfShiftD.closed]
  have hT (i : Fin 3) (t : ℝ) : partialCoord i tDirection (0,t) = partialCoord i tDirection (1,t) := by
    rw [← (sndCoord_deriv i 0 t).deriv, ← (sndCoord_deriv i 1 t).deriv, hC]
  have hS (i : Fin 3) (s : ℝ) : partialCoord i sDirection (s,0) = partialCoord i sDirection (s,1) := by
    rw [← (fstCoord_deriv i s 0).deriv, ← (fstCoord_deriv i s 1).deriv, hD]
  have eA : (fun s => hopfPrimitiveS (s,0)) = fun s => hopfPrimitiveS (s,1) := by
    funext s
    unfold hopfPrimitiveS
    rw [congrFun (hD 0) s, congrFun (hD 1) s, congrFun (hD 2) s, hS, hS]
  have eB : (fun t => hopfPrimitiveT (0,t)) = fun t => hopfPrimitiveT (1,t) := by
    funext t
    unfold hopfPrimitiveT
    rw [congrFun (hC 0) t, congrFun (hC 1) t, congrFun (hC 2) t, hT, hT]
  unfold rectangularBoundary
  rw [eA, eB]
  ring

private def centered (u v : ℝ) : Parameters := (3 / 4 + u, 1 / 4 + v)

/-- The three exact unnormalized coordinates in the pole-centered chart. -/
theorem hopfShift_local_difference (u v : ℝ) :
    let p : Parameters := (3 / 4 + u, 1 / 4 + v)
    gaussDifference hopfShiftC hopfShiftD p 0 =
      1 - Real.cos (2 * Real.pi * v) - Real.cos (2 * Real.pi * u) ∧
    gaussDifference hopfShiftC hopfShiftD p 1 = -Real.sin (2 * Real.pi * u) ∧
    gaussDifference hopfShiftC hopfShiftD p 2 = -Real.sin (2 * Real.pi * v) := by
  change hopfDiff (3 / 4 + u + 1 / 4) (1 / 4 + v + 1 / 4) 0 = _ ∧ _
  change hopfDiff (3 / 4 + u + 1 / 4) (1 / 4 + v + 1 / 4) 0 = _ ∧
    hopfDiff (3 / 4 + u + 1 / 4) (1 / 4 + v + 1 / 4) 1 = _ ∧
    hopfDiff (3 / 4 + u + 1 / 4) (1 / 4 + v + 1 / 4) 2 = _
  simp only [hopfDiff_apply_zero, hopfDiff_apply_one, hopfDiff_apply_two,
    show 2 * Real.pi * (3 / 4 + u + 1 / 4) = 2 * Real.pi * u + 2 * Real.pi by ring,
    show 2 * Real.pi * (1 / 4 + v + 1 / 4) = 2 * Real.pi * v + Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_pi, Real.sin_add_pi, sub_eq_add_neg,
    and_self]

private def scale (p : Parameters) : ℝ := ‖gaussDifference hopfShiftC hopfShiftD p‖⁻¹

private theorem scale_pos (p : Parameters) : 0 < scale p :=
  inv_pos.mpr (norm_pos_iff.mpr (shiftedDiff_ne p))

private theorem scale_contDiff : ContDiff ℝ 1 scale := by
  have hd : ContDiff ℝ 1 (gaussDifference hopfShiftC hopfShiftD) := by
    change ContDiff ℝ 1 (fun p : Parameters => hopfD (p.2 + 1 / 4) - hopfC (p.1 + 1 / 4))
    unfold hopfD hopfC
    fun_prop
  rw [contDiff_iff_contDiffAt]
  intro p
  exact (hd.contDiffAt.norm ℝ (shiftedDiff_ne p)).inv (norm_ne_zero_iff.mpr (shiftedDiff_ne p))

private def angular (y z dy dz : ℝ) : ℝ := (y * dz - z * dy) / (y ^ 2 + z ^ 2)

private theorem angular_scale {r dr y z dy dz : ℝ} (hr : r ≠ 0)
    (ha : y ^ 2 + z ^ 2 ≠ 0) :
    angular (r * y) (r * z) (dr * y + r * dy) (dr * z + r * dz) = angular y z dy dz := by
  unfold angular
  rw [show (r * y)^2 + (r * z)^2 = r^2 * (y^2 + z^2) by ring]
  field_simp
  ring

private theorem local_y (u v : ℝ) : shiftedCoord 1 (centered u v) =
    scale (centered u v) * (-Real.sin (2 * Real.pi * u)) := by
  simp only [shiftedCoord, scale, gaussMap, PiLp.smul_apply, smul_eq_mul]
  rw [centered, (hopfShift_local_difference u v).2.1]

private theorem local_z (u v : ℝ) : shiftedCoord 2 (centered u v) =
    scale (centered u v) * (-Real.sin (2 * Real.pi * v)) := by
  simp only [shiftedCoord, scale, gaussMap, PiLp.smul_apply, smul_eq_mul]
  rw [centered, (hopfShift_local_difference u v).2.2]

private theorem sin_hasDerivAt (u : ℝ) : HasDerivAt (fun x : ℝ => -Real.sin (2 * Real.pi * x))
    (-(Real.cos (2 * Real.pi * u) * (2 * Real.pi))) u := by
  have h : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id' u).const_mul (2 * Real.pi)
  exact h.sin.neg

private theorem localS_angular (u v : ℝ)
    (ha : Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2 ≠ 0) :
    angular (shiftedCoord 1 (centered u v)) (shiftedCoord 2 (centered u v))
      (partialCoord 1 sDirection (centered u v)) (partialCoord 2 sDirection (centered u v)) =
    -Real.sin (2 * Real.pi * v) * (Real.cos (2 * Real.pi * u) * (2 * Real.pi)) /
      (Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2) := by
  have hR : DifferentiableAt ℝ (fun x => scale (centered x v)) u := by
    exact (scale_contDiff.differentiable (by norm_num) _).comp u (by unfold centered; fun_prop)
  have hy := hR.hasDerivAt.mul (sin_hasDerivAt u)
  have hz := hR.hasDerivAt.mul (hasDerivAt_const u (-Real.sin (2 * Real.pi * v)))
  have hY := (fstCoord_deriv 1 (3 / 4 + u) (1 / 4 + v)).comp_const_add (3 / 4) u
  have hZ := (fstCoord_deriv 2 (3 / 4 + u) (1 / 4 + v)).comp_const_add (3 / 4) u
  have hY' : HasDerivAt (fun x => shiftedCoord 1 (centered x v))
      (partialCoord 1 sDirection (centered u v)) u := hY
  have hZ' : HasDerivAt (fun x => shiftedCoord 2 (centered x v))
      (partialCoord 2 sDirection (centered u v)) u := hZ
  rw [show (fun x => shiftedCoord 1 (centered x v)) = _ from funext (fun x => local_y x v)] at hY'
  rw [show (fun x => shiftedCoord 2 (centered x v)) = _ from funext (fun x => local_z x v)] at hZ'
  rw [local_y, local_z, hY'.unique hy, hZ'.unique hz]
  have e := angular_scale (r := scale (centered u v)) (dr := deriv (fun x => scale (centered x v)) u)
    (y := -Real.sin (2 * Real.pi * u)) (z := -Real.sin (2 * Real.pi * v))
    (dy := -(Real.cos (2 * Real.pi * u) * (2 * Real.pi))) (dz := 0)
    (scale_pos _).ne' (by simpa only [neg_sq] using ha)
  simpa only [angular, neg_sq, mul_zero, add_zero, zero_sub, neg_mul_neg, neg_mul, mul_neg, neg_neg] using e

private theorem localT_angular (u v : ℝ)
    (ha : Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2 ≠ 0) :
    angular (shiftedCoord 1 (centered u v)) (shiftedCoord 2 (centered u v))
      (partialCoord 1 tDirection (centered u v)) (partialCoord 2 tDirection (centered u v)) =
    Real.sin (2 * Real.pi * u) * (Real.cos (2 * Real.pi * v) * (2 * Real.pi)) /
      (Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2) := by
  have hR : DifferentiableAt ℝ (fun x => scale (centered u x)) v := by
    exact (scale_contDiff.differentiable (by norm_num) _).comp v (by unfold centered; fun_prop)
  have hy := hR.hasDerivAt.mul (hasDerivAt_const v (-Real.sin (2 * Real.pi * u)))
  have hz := hR.hasDerivAt.mul (sin_hasDerivAt v)
  have hY := (sndCoord_deriv 1 (3 / 4 + u) (1 / 4 + v)).comp_const_add (1 / 4) v
  have hZ := (sndCoord_deriv 2 (3 / 4 + u) (1 / 4 + v)).comp_const_add (1 / 4) v
  have hY' : HasDerivAt (fun x => shiftedCoord 1 (centered u x))
      (partialCoord 1 tDirection (centered u v)) v := hY
  have hZ' : HasDerivAt (fun x => shiftedCoord 2 (centered u x))
      (partialCoord 2 tDirection (centered u v)) v := hZ
  rw [show (fun x => shiftedCoord 1 (centered u x)) = _ from funext (fun x => local_y u x)] at hY'
  rw [show (fun x => shiftedCoord 2 (centered u x)) = _ from funext (fun x => local_z u x)] at hZ'
  rw [local_y, local_z, hY'.unique hy, hZ'.unique hz]
  have e := angular_scale (r := scale (centered u v)) (dr := deriv (fun x => scale (centered u x)) v)
    (y := -Real.sin (2 * Real.pi * u)) (z := -Real.sin (2 * Real.pi * v)) (dy := 0)
    (dz := -(Real.cos (2 * Real.pi * v) * (2 * Real.pi)))
    (scale_pos _).ne' (by simpa only [neg_sq] using ha)
  simpa only [angular, neg_sq, mul_zero, add_zero, sub_zero, neg_mul_neg] using e

private theorem local_angular_ne (u v : ℝ)
    (ha : Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2 ≠ 0) :
    shiftedCoord 1 (centered u v)^2 + shiftedCoord 2 (centered u v)^2 ≠ 0 := by
  rw [local_y, local_z, mul_pow, mul_pow, ← mul_add, neg_sq, neg_sq]
  exact mul_ne_zero (pow_ne_zero _ (scale_pos _).ne') ha

private theorem local_pole_ne (u v : ℝ)
    (ha : Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2 ≠ 0) :
    shiftedCoord 0 (centered u v) ≠ -1 := by
  intro hx
  have h := hopfShift_coords_unit (centered u v)
  change shiftedCoord 0 (centered u v)^2 + shiftedCoord 1 (centered u v)^2 +
    shiftedCoord 2 (centered u v)^2 = 1 at h
  rw [hx] at h
  exact local_angular_ne u v ha (by linarith)

private theorem local_primitiveS (u v : ℝ)
    (ha : Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2 ≠ 0) :
    hopfPrimitiveS (centered u v) = (1 - shiftedCoord 0 (centered u v)) *
      (-Real.sin (2 * Real.pi * v) * (Real.cos (2 * Real.pi * u) * (2 * Real.pi)) /
        (Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2)) := by
  unfold hopfPrimitiveS
  have hu : shiftedCoord 0 (centered u v)^2 + shiftedCoord 1 (centered u v)^2 +
      shiftedCoord 2 (centered u v)^2 = 1 := hopfShift_coords_unit (centered u v)
  rw [areaPrimitive_eq_angular hu (local_pole_ne u v ha) (local_angular_ne u v ha)]
  exact congrArg ((1 - shiftedCoord 0 (centered u v)) * ·) (localS_angular u v ha)

private theorem local_primitiveT (u v : ℝ)
    (ha : Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2 ≠ 0) :
    hopfPrimitiveT (centered u v) = (1 - shiftedCoord 0 (centered u v)) *
      (Real.sin (2 * Real.pi * u) * (Real.cos (2 * Real.pi * v) * (2 * Real.pi)) /
        (Real.sin (2 * Real.pi * u)^2 + Real.sin (2 * Real.pi * v)^2)) := by
  unfold hopfPrimitiveT
  have hu : shiftedCoord 0 (centered u v)^2 + shiftedCoord 1 (centered u v)^2 +
      shiftedCoord 2 (centered u v)^2 = 1 := hopfShift_coords_unit (centered u v)
  rw [areaPrimitive_eq_angular hu (local_pole_ne u v ha) (local_angular_ne u v ha)]
  exact congrArg ((1 - shiftedCoord 0 (centered u v)) * ·) (localT_angular u v ha)

private theorem hopfJacobian_shift_continuous : Continuous (gaussJacobian hopfShiftC hopfShiftD) := by
  rw [show gaussJacobian hopfShiftC hopfShiftD = (gaussJacobian hopfCoreC hopfCoreD) ∘
    (fun p : Parameters => (p.1 + (1 / 4 : ℝ), p.2 + (1 / 4 : ℝ))) from
    funext fun p => hopfShift_jacobian p.1 p.2]
  exact hopfJacobian_continuous.comp (by fun_prop)

private def rectangleJ (a b c d : ℝ) : ℝ :=
  ∫ p in Icc a b ×ˢ Icc c d, gaussJacobian hopfShiftC hopfShiftD p

private theorem rectangleJ_split_s {a m b c d : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d) :
    rectangleJ a m c d + rectangleJ m b c d = rectangleJ a b c d := by
  unfold rectangleJ
  rw [rectangle_integral_iterated ham hcd hopfJacobian_shift_continuous.continuousOn,
    rectangle_integral_iterated hmb hcd hopfJacobian_shift_continuous.continuousOn,
    rectangle_integral_iterated (ham.trans hmb) hcd hopfJacobian_shift_continuous.continuousOn]
  have hc : Continuous (fun s => ∫ t in c..d, gaussJacobian hopfShiftC hopfShiftD (s,t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun s t : ℝ => gaussJacobian hopfShiftC hopfShiftD (s,t)) (μ := volume)
      hopfJacobian_shift_continuous continuous_const
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

private theorem rectangleJ_split_t {a b c m d : ℝ} (hab : a ≤ b) (hcm : c ≤ m) (hmd : m ≤ d) :
    rectangleJ a b c m + rectangleJ a b m d = rectangleJ a b c d := by
  unfold rectangleJ
  rw [rectangle_integral_iterated hab hcm hopfJacobian_shift_continuous.continuousOn,
    rectangle_integral_iterated hab hmd hopfJacobian_shift_continuous.continuousOn,
    rectangle_integral_iterated hab (hcm.trans hmd) hopfJacobian_shift_continuous.continuousOn]
  have hc (p q : ℝ) : Continuous (fun s => ∫ t in p..q, gaussJacobian hopfShiftC hopfShiftD (s,t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun s t : ℝ => gaussJacobian hopfShiftC hopfShiftD (s,t)) (μ := volume)
      hopfJacobian_shift_continuous continuous_const
  rw [← intervalIntegral.integral_add ((hc c m).intervalIntegrable _ _) ((hc m d).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  have h : Continuous (fun t => gaussJacobian hopfShiftC hopfShiftD (s,t)) :=
    hopfJacobian_shift_continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

private theorem traceS_continuous {a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ parameterInterval)
    (htp : t ≠ 1 / 4) : ContinuousOn (fun s => hopfPrimitiveS (s,t)) (Icc a b) := by
  intro s hs
  have p := hopfPrimitive_regular (p := (s,t)) ⟨⟨ha.trans hs.1, hs.2.trans hb⟩, ht⟩
    (fun h => htp (congrArg Prod.snd h))
  exact ((primitive_contDiff sDirection (s,t) p).continuousAt.comp (f := fun u : ℝ => (u,t))
    (show ContinuousAt (fun s : ℝ => (s,t)) s by fun_prop)).continuousWithinAt

private theorem traceT_continuous {c d s : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1) (hs : s ∈ parameterInterval)
    (hsp : s ≠ 3 / 4) : ContinuousOn (fun t => hopfPrimitiveT (s,t)) (Icc c d) := by
  intro t ht
  have p := hopfPrimitive_regular (p := (s,t)) ⟨hs, ⟨hc.trans ht.1, ht.2.trans hd⟩⟩
    (fun h => hsp (congrArg Prod.fst h))
  exact ((primitive_contDiff tDirection (s,t) p).continuousAt.comp (f := fun u : ℝ => (s,u))
    (show ContinuousAt (fun t : ℝ => (s,t)) t by fun_prop)).continuousWithinAt

private theorem boundary_split_s {a m b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (ham : a ≤ m) (hmb : m ≤ b) (hc : c ∈ parameterInterval) (hd : d ∈ parameterInterval)
    (hcp : c ≠ 1 / 4) (hdp : d ≠ 1 / 4) :
    rectangularBoundary hopfPrimitiveS hopfPrimitiveT a m c d +
      rectangularBoundary hopfPrimitiveS hopfPrimitiveT m b c d =
      rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b c d := by
  have ht (t : ℝ) (ht : t ∈ parameterInterval) (htp : t ≠ 1 / 4) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((traceS_continuous ha (hmb.trans hb) ht htp).intervalIntegrable_of_Icc (μ := volume) ham)
      ((traceS_continuous (ha.trans ham) hb ht htp).intervalIntegrable_of_Icc (μ := volume) hmb)
  unfold rectangularBoundary
  linarith only [ht c hc hcp, ht d hd hdp]

private theorem boundary_split_t {a b c m d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    (hcm : c ≤ m) (hmd : m ≤ d) (ha : a ∈ parameterInterval) (hb : b ∈ parameterInterval)
    (hap : a ≠ 3 / 4) (hbp : b ≠ 3 / 4) :
    rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b c m +
      rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b m d =
      rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b c d := by
  have hs (s : ℝ) (hs : s ∈ parameterInterval) (hsp : s ≠ 3 / 4) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((traceT_continuous hc (hmd.trans hd) hs hsp).intervalIntegrable_of_Icc (μ := volume) hcm)
      ((traceT_continuous (hc.trans hcm) hd hs hsp).intervalIntegrable_of_Icc (μ := volume) hmd)
  unfold rectangularBoundary
  linarith only [hs a ha hap, hs b hb hbp]

/-- The circulation along the four edges of the shrinking square. -/
def hopfInnerBoundary (ε : ℝ) : ℝ :=
  rectangularBoundary hopfPrimitiveS hopfPrimitiveT (3 / 4 - ε) (3 / 4 + ε) (1 / 4 - ε) (1 / 4 + ε)

/-- Excising the pole gives the negative inner circulation. Four closed
rectangles cover the region outside the open hole. Adjacent interval addition
accounts for their shared edges with zero Lebesgue mass. -/
theorem hopf_excision (ε : ℝ) (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    (∫ p, gaussJacobian hopfShiftC hopfShiftD p ∂parameterArea) -
      (∫ p in hopfInnerSquare ε, gaussJacobian hopfShiftC hopfShiftD p) = -hopfInnerBoundary ε := by
  let a := (3 : ℝ) / 4 - ε
  let b := (3 : ℝ) / 4 + ε
  let c := (1 : ℝ) / 4 - ε
  let d := (1 : ℝ) / 4 + ε
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hcd : c ≤ d := by dsimp [c,d]; linarith
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hp0 : (0 : ℝ) ∈ parameterInterval := ⟨le_rfl, zero_le_one⟩
  have hp1 : (1 : ℝ) ∈ parameterInterval := ⟨zero_le_one, le_rfl⟩
  have ha : a ∈ parameterInterval := ⟨ha0, hab.trans hb1⟩
  have hb : b ∈ parameterInterval := ⟨ha0.trans hab, hb1⟩
  have hsubset {x y z w : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hz : 0 ≤ z) (hw : w ≤ 1) :
      Icc x y ×ˢ Icc z w ⊆ parameterSquare := fun _ h =>
    ⟨⟨hx.trans h.1.1, h.1.2.trans hy⟩, ⟨hz.trans h.2.1, h.2.2.trans hw⟩⟩
  have hL : rectangleJ 0 a 0 1 = rectangularBoundary hopfPrimitiveS hopfPrimitiveT 0 a 0 1 :=
    hopfGreen ha0 zero_le_one (hsubset le_rfl ha.2 le_rfl le_rfl)
      (fun h => by have hm := h.1.2; dsimp [a] at hm; linarith)
  have hR : rectangleJ b 1 0 1 = rectangularBoundary hopfPrimitiveS hopfPrimitiveT b 1 0 1 :=
    hopfGreen hb1 zero_le_one (hsubset hb.1 le_rfl le_rfl le_rfl)
      (fun h => by have hm := h.1.1; dsimp [b] at hm; linarith)
  have hB : rectangleJ a b 0 c = rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b 0 c :=
    hopfGreen hab hc0 (hsubset ha0 hb1 le_rfl (hcd.trans hd1))
      (fun h => by have hm := h.2.2; dsimp [c] at hm; linarith)
  have hT : rectangleJ a b d 1 = rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b d 1 :=
    hopfGreen hab hd1 (hsubset ha0 hb1 (hc0.trans hcd) le_rfl)
      (fun h => by have hm := h.2.1; dsimp [d] at hm; linarith)
  have hJ₁ := rectangleJ_split_s (c := 0) (d := 1) ha0 (hab.trans hb1) zero_le_one
  have hJ₂ := rectangleJ_split_s (c := 0) (d := 1) hab hb1 zero_le_one
  have hJ₃ := rectangleJ_split_t hab hc0 (hcd.trans hd1)
  have hJ₄ := rectangleJ_split_t hab hcd hd1
  have hE₁ := boundary_split_s le_rfl le_rfl ha0 (hab.trans hb1) hp0 hp1 (by norm_num) (by norm_num)
  have hE₂ := boundary_split_s ha0 le_rfl hab hb1 hp0 hp1 (by norm_num) (by norm_num)
  have hap : a ≠ 3 / 4 := by dsimp [a]; linarith
  have hbp : b ≠ 3 / 4 := by dsimp [b]; linarith
  have hE₃ := boundary_split_t le_rfl le_rfl hc0 (hcd.trans hd1) ha hb hap hbp
  have hE₄ := boundary_split_t hc0 le_rfl hcd hd1 ha hb hap hbp
  rw [parameterArea_eq_restrict_volume]
  change rectangleJ 0 1 0 1 - rectangleJ a b c d =
    -rectangularBoundary hopfPrimitiveS hopfPrimitiveT a b c d
  linarith only [hL, hR, hB, hT, hJ₁, hJ₂, hJ₃, hJ₄, hE₁, hE₂, hE₃, hE₄, hopf_outer_boundary]

/-- The oriented angular integrand is nonnegative along each side. -/
theorem squareAngular_nonneg {ε u : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4)
    (hu : u ∈ Icc (-ε) ε) : 0 ≤ squareAngularIntegrand ε u := by
  have hcos : 0 ≤ Real.cos (2 * Real.pi * u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
  unfold squareAngularIntegrand
  have hp := sin_square_half_pos hε hsmall
  positivity

private theorem squareAngular_continuous {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    Continuous (squareAngularIntegrand ε) := by
  have hp := sin_square_half_pos hε hsmall
  unfold squareAngularIntegrand
  exact (by fun_prop : Continuous fun u => Real.sin (2 * Real.pi * ε) *
    (Real.cos (2 * Real.pi * u) * (2 * Real.pi))).div (by fun_prop) (by intro u; positivity)

private def weightedSide (ε : ℝ) (p : ℝ → Parameters) : ℝ :=
  ∫ u in -ε..ε, (1 - shiftedCoord 0 (p u)) * squareAngularIntegrand ε u

private theorem shift_interval (f : ℝ → ℝ) (a e : ℝ) :
    (∫ u in (a-e)..(a+e), f u) = ∫ u in -e..e, f (a+u) := by
  simpa only [add_comm a, sub_eq_add_neg] using (intervalIntegral.integral_comp_add_right
    (a := -e) (b := e) f a).symm

private theorem innerBoundary_weighted {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    hopfInnerBoundary ε = weightedSide ε (fun u => centered u (-ε)) +
      weightedSide ε (fun u => centered ε u) + weightedSide ε (fun u => centered u ε) +
      weightedSide ε (fun u => centered (-ε) u) := by
  have hp := sin_square_half_pos hε hsmall
  have sinNeg : Real.sin (2 * Real.pi * -ε) = -Real.sin (2 * Real.pi * ε) := by
    rw [show 2 * Real.pi * -ε = -(2 * Real.pi * ε) by ring, Real.sin_neg]
  have bot (u : ℝ) : hopfPrimitiveS (centered u (-ε)) =
      (1 - shiftedCoord 0 (centered u (-ε))) * squareAngularIntegrand ε u := by
    rw [local_primitiveS u (-ε) (by
      rw [sinNeg, neg_sq]
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp)).ne'), sinNeg]
    unfold squareAngularIntegrand
    rw [neg_neg, neg_sq, add_comm]
  have rgt (u : ℝ) : hopfPrimitiveT (centered ε u) =
      (1 - shiftedCoord 0 (centered ε u)) * squareAngularIntegrand ε u := by
    rw [local_primitiveT ε u (by positivity)]
    rfl
  have top (u : ℝ) : hopfPrimitiveS (centered u ε) =
      -((1 - shiftedCoord 0 (centered u ε)) * squareAngularIntegrand ε u) := by
    rw [local_primitiveS u ε (by positivity)]
    unfold squareAngularIntegrand
    rw [neg_mul, neg_div, mul_neg, add_comm (Real.sin (2 * Real.pi * u)^2)]
  have lft (u : ℝ) : hopfPrimitiveT (centered (-ε) u) =
      -((1 - shiftedCoord 0 (centered (-ε) u)) * squareAngularIntegrand ε u) := by
    rw [local_primitiveT (-ε) u (by
      rw [sinNeg, neg_sq]
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)).ne'), sinNeg]
    unfold squareAngularIntegrand
    rw [neg_mul, neg_div, mul_neg, neg_sq]
  unfold hopfInnerBoundary rectangularBoundary weightedSide
  rw [shift_interval (fun s => hopfPrimitiveS (s,1/4-ε)) (3/4) ε,
    shift_interval (fun t => hopfPrimitiveT (3/4+ε,t)) (1/4) ε,
    shift_interval (fun s => hopfPrimitiveS (s,1/4+ε)) (3/4) ε,
    shift_interval (fun t => hopfPrimitiveT (3/4-ε,t)) (1/4) ε]
  change (∫ u in -ε..ε, hopfPrimitiveS (centered u (-ε))) +
      (∫ u in -ε..ε, hopfPrimitiveT (centered ε u)) -
      (∫ u in -ε..ε, hopfPrimitiveS (centered u ε)) -
      (∫ u in -ε..ε, hopfPrimitiveT (centered (-ε) u)) = _
  simp_rw [bot, rgt, top, lft, intervalIntegral.integral_neg]
  ring

private theorem weightedSide_error {ε K : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4)
    {p : ℝ → Parameters} (hp : Continuous p)
    (hK : ∀ u ∈ Icc (-ε) ε, |1 + shiftedCoord 0 (p u)| ≤ K) :
    |weightedSide ε p - Real.pi| ≤ K * (Real.pi / 2) := by
  let w := fun u => 1 - shiftedCoord 0 (p u)
  let g := squareAngularIntegrand ε
  have hw : Continuous w := continuous_const.sub ((shiftedCoord_contDiff 0).continuous.comp hp)
  have hg : Continuous g := squareAngular_continuous hε hsmall
  have he : weightedSide ε p - Real.pi = ∫ u in -ε..ε, (w u - 2) * g u := by
    have hπ : Real.pi = 2 * (∫ u in -ε..ε, g u) := by
      rw [show g = squareAngularIntegrand ε from rfl, squareAngular_side_integral hε hsmall]
      ring
    unfold weightedSide
    change (∫ u in -ε..ε, w u * g u) - Real.pi = _
    have hwg : IntervalIntegrable (fun u => w u * g u) volume (-ε) ε :=
      (hw.mul hg).intervalIntegrable _ _
    have h2g : IntervalIntegrable (fun u => (2 : ℝ) * g u) volume (-ε) ε :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [hπ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hwg h2g]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [he]
  refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
  have hi := intervalIntegral.integral_mono_on (f := fun u => |(w u - 2) * g u|)
    (g := fun u => K * g u) (μ := volume) (by linarith : -ε ≤ ε)
    (((hw.sub continuous_const).mul hg).abs.intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _) (fun (u : ℝ) hu => by
      rw [abs_mul, abs_of_nonneg (squareAngular_nonneg hε hsmall hu)]
      apply mul_le_mul_of_nonneg_right _ (squareAngular_nonneg hε hsmall hu)
      change |1 - shiftedCoord 0 (p u) - 2| ≤ K
      rw [show 1 - shiftedCoord 0 (p u) - 2 = -(1 + shiftedCoord 0 (p u)) by ring, abs_neg]
      exact hK u hu)
  rw [intervalIntegral.integral_const_mul, show g = squareAngularIntegrand ε from rfl,
    squareAngular_side_integral hε hsmall] at hi
  exact hi

/-- Any common bound on `|1+x|` on the four edges gives this residue error
estimate. In particular one may take its supremum on those compact edges. -/
theorem hopfInnerBoundary_error {ε K : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4)
    (hK : ∀ u ∈ Icc (-ε) ε,
      |1 + gaussMap hopfShiftC hopfShiftD (3 / 4 + u, 1 / 4 - ε) 0| ≤ K ∧
      |1 + gaussMap hopfShiftC hopfShiftD (3 / 4 + ε, 1 / 4 + u) 0| ≤ K ∧
      |1 + gaussMap hopfShiftC hopfShiftD (3 / 4 + u, 1 / 4 + ε) 0| ≤ K ∧
      |1 + gaussMap hopfShiftC hopfShiftD (3 / 4 - ε, 1 / 4 + u) 0| ≤ K) :
    |hopfInnerBoundary ε - 4 * Real.pi| ≤ 2 * Real.pi * K := by
  let A := fun u => centered u (-ε)
  let B := fun u => centered ε u
  let C := fun u => centered u ε
  let D := fun u => centered (-ε) u
  have ha := weightedSide_error (K := K) (p := A) hε hsmall (by unfold A centered; fun_prop)
    (fun u hu => by simpa only [A, centered, sub_eq_add_neg, shiftedCoord] using (hK u hu).1)
  have hb := weightedSide_error (K := K) (p := B) hε hsmall (by unfold B centered; fun_prop)
    (fun u hu => (hK u hu).2.1)
  have hc := weightedSide_error (K := K) (p := C) hε hsmall (by unfold C centered; fun_prop)
    (fun u hu => (hK u hu).2.2.1)
  have hd := weightedSide_error (K := K) (p := D) hε hsmall (by unfold D centered; fun_prop)
    (fun u hu => by simpa only [D, centered, sub_eq_add_neg, shiftedCoord] using (hK u hu).2.2.2)
  rw [innerBoundary_weighted hε hsmall]
  change |weightedSide ε A + weightedSide ε B + weightedSide ε C + weightedSide ε D - 4 * Real.pi| ≤ _
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

/-- The excluded integral is the integral over the complement of the closed hole. -/
theorem hopf_integral_complement (ε : ℝ) (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    (∫ p in parameterSquare \ hopfInnerSquare ε, gaussJacobian hopfShiftC hopfShiftD p) =
      -hopfInnerBoundary ε := by
  have hsub : hopfInnerSquare ε ⊆ parameterSquare := fun p hp =>
    let h := hopfInnerSquare_subset ε hsmall hp
    ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have hi : IntegrableOn (gaussJacobian hopfShiftC hopfShiftD) parameterSquare :=
    hopfJacobian_shift_continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hm : MeasurableSet (hopfInnerSquare ε) := measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_sdiff hm hi hsub]
  rw [← parameterArea_eq_restrict_volume]
  exact hopf_excision ε hε hsmall

private theorem hopf_x_center : shiftedCoord 0 (centered 0 0) = -1 := by
  have hp : (3 / 4, 1 / 4) ∈ parameterSquare := by
    change (3 / 4, 1 / 4) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    norm_num
  have h := (hopfShift_fiber_yMinus hp).2 rfl
  unfold centered shiftedCoord
  rw [add_zero, add_zero, h]
  simp [yMinus, e0]

private theorem distance_centered (u v : ℝ) :
    dist (centered u v) (centered 0 0) = max |u| |v| := by
  rw [Prod.dist_eq]
  simp [centered]

/-- Continuity at the excluded pole gives a common uniform error bound on
all the shrinking edges. -/
theorem hopfInnerBoundary_tendsto : Tendsto hopfInnerBoundary (𝓝[>] (0 : ℝ)) (𝓝 (4 * Real.pi)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hK : 0 < η / (4 * Real.pi) := by positivity
  have hc : ContinuousAt (fun p => 1 + shiftedCoord 0 p) (centered 0 0) :=
    (continuous_const.add (shiftedCoord_contDiff 0).continuous).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc _ hK
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), ?_⟩
  intro ε hε hdist
  have hεpos : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hεpos, lt_min_iff] at hdist
  have hbound {u v : ℝ} (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
      |1 + shiftedCoord 0 (centered u v)| ≤ η / (4 * Real.pi) := by
    have hr := hclose (x := centered u v)
      (by rw [distance_centered]; exact (max_le hu hv).trans_lt hdist.1)
    simpa only [Real.dist_eq, hopf_x_center, add_neg_cancel, sub_zero] using hr.le
  rw [Real.dist_eq]
  refine (hopfInnerBoundary_error (K := η / (4 * Real.pi)) hεpos hdist.2 (fun u hu => ?_)).trans_lt ?_
  · have hU := abs_le.mpr hu
    have hn : |(-ε)| ≤ ε := by rw [abs_neg, abs_of_pos hεpos]
    have hp : |ε| ≤ ε := by rw [abs_of_pos hεpos]
    exact ⟨by simpa only [centered, shiftedCoord, sub_eq_add_neg] using hbound hU hn,
      hbound hp hU, hbound hU hp,
      by simpa only [centered, shiftedCoord, sub_eq_add_neg] using hbound hn hU⟩
  · have he : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [he]
    linarith

/-- The contribution of the excluded square tends to zero from the right. -/
theorem hopfInnerSquare_integral_tendsto :
    Tendsto (fun ε => ∫ p in hopfInnerSquare ε, gaussJacobian hopfShiftC hopfShiftD p)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hc : ContinuousAt (fun ε : ℝ => 16 * Real.pi^2 * ε^2) 0 := by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hd
  have hεpos : 0 < ε := hε
  have h := hclose hd
  rw [Real.dist_eq, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
    abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq, sub_zero]
  exact (hopfInnerSquare_integral_bound ε hεpos.le).trans_lt h

/-- Integrating the concrete Hopf Jacobian over the unit parameter square gives `-4π`. -/
theorem hopfShift_jacobian_integral :
    (∫ p, gaussJacobian hopfShiftC hopfShiftD p ∂parameterArea) = -4 * Real.pi := by
  have hLim := hopfInnerSquare_integral_tendsto.sub hopfInnerBoundary_tendsto
  have hEq : (fun ε => (∫ p in hopfInnerSquare ε, gaussJacobian hopfShiftC hopfShiftD p) -
      hopfInnerBoundary ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => ∫ p, gaussJacobian hopfShiftC hopfShiftD p ∂parameterArea := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with ε hε hsmall
    linarith only [hopf_excision ε hε hsmall]
  have h₀ := tendsto_nhds_unique tendsto_const_nhds (hLim.congr' hEq)
  linarith only [h₀]

/-- The unconditional Gauss linking integral for the shifted Hopf circles. -/
theorem hopfShift_linking_eq_neg_one : gaussLinking hopfShiftC hopfShiftD = -1 := by
  rw [gaussLinking_eq_integral_jacobian, hopfShift_jacobian_integral]
  field_simp [Real.pi_ne_zero]

/-- Any degree data for the shifted Hopf cores has the same degree as their exact Gauss integral. -/
theorem hopfShift_degree_eq_neg_one (data : GaussDegreeData hopfShiftC hopfShiftD) :
    data.degree = -1 := by
  have h := (gaussLinking_eq_degree hopfShift_separated data).symm.trans
    hopfShift_linking_eq_neg_one
  exact_mod_cast h

/-- The same unconditional Gauss integral for the unshifted Hopf circles. -/
theorem hopf_linking_eq_neg_one : gaussLinking hopfCoreC hopfCoreD = -1 :=
  hopfShift_linking_eq ▸ hopfShift_linking_eq_neg_one

/-- The first Hopf circle with the opposite orientation. -/
def hopfReversedC : Core where
  position s := hopfC (1 - s)
  tangent s := -hopfCTangent (1 - s)
  continuous_position := hopfCoreC.continuous_position.comp (by fun_prop)
  continuous_tangent := (hopfCoreC.continuous_tangent.comp (by fun_prop)).neg
  hasDerivAt s _ := by
    have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub 1
    simpa only [Function.comp_def, neg_one_smul] using (hopfC_hasDerivAt (1 - s)).scomp s hs
  closed := by simpa only [sub_zero, sub_self, zero_add] using hopfC_add_one 0

private theorem hopfReversed_jacobian (s t : ℝ) :
    gaussJacobian hopfReversedC hopfCoreD (s,t) = -gaussJacobian hopfCoreC hopfCoreD (1 - s,t) := by
  rw [gaussJacobian_eq_kernel, gaussJacobian_eq_kernel, gaussKernel_eq_triple, gaussKernel_eq_triple]
  change 4 * Real.pi *
    (((hopfC (1 - s) - hopfD t).ofLp ⬝ᵥ
      ((-hopfCTangent (1 - s)).ofLp ⨯₃ (hopfDTangent t).ofLp)) /
      (4 * Real.pi * ‖hopfC (1 - s) - hopfD t‖ ^ 3)) =
    -(4 * Real.pi * (((hopfC (1 - s) - hopfD t).ofLp ⬝ᵥ
      ((hopfCTangent (1 - s)).ofLp ⨯₃ (hopfDTangent t).ofLp)) /
      (4 * Real.pi * ‖hopfC (1 - s) - hopfD t‖ ^ 3)))
  simp only [WithLp.ofLp_neg, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  simp only [Pi.neg_apply]
  ring

/-- Reversing the orientation of exactly one Hopf circle changes the integral to `+1`. -/
theorem hopfReversed_linking_eq_one : gaussLinking hopfReversedC hopfCoreD = 1 := by
  have h : gaussLinking hopfReversedC hopfCoreD = -gaussLinking hopfCoreC hopfCoreD := by
    rw [gaussLinking_eq_integral_jacobian, gaussLinking_eq_integral_jacobian, parameterArea_eq_restrict_volume]
    simp only [parameterSquare, parameterInterval]
    have hc : Continuous (gaussJacobian hopfReversedC hopfCoreD) := by
      rw [show gaussJacobian hopfReversedC hopfCoreD = fun p =>
        -gaussJacobian hopfCoreC hopfCoreD (1 - p.1,p.2) from funext fun p => hopfReversed_jacobian p.1 p.2]
      exact (hopfJacobian_continuous.comp (by fun_prop)).neg
    rw [rectangle_integral_iterated zero_le_one zero_le_one hc.continuousOn,
      rectangle_integral_iterated zero_le_one zero_le_one hopfJacobian_continuous.continuousOn]
    simp_rw [hopfReversed_jacobian, intervalIntegral.integral_neg]
    rw [neg_div]
    have hr := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := 1) (fun s : ℝ => ∫ t in (0 : ℝ)..1, gaussJacobian hopfCoreC hopfCoreD (s,t)) 1
    simp only [sub_self, sub_zero] at hr
    exact congrArg (fun z : ℝ => -(z / (4 * Real.pi))) hr
  rw [h, hopf_linking_eq_neg_one]
  norm_num

/-- The four positively oriented angular integrals sum to `2π`. -/
theorem squareAngular_total {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    4 * (∫ u in -ε..ε, squareAngularIntegrand ε u) = 2 * Real.pi := by
  rw [squareAngular_side_integral hε hsmall]
  ring

end
end SST.ThinTube.Hopf
