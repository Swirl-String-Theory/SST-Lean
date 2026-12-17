import SST.Vorticity.Kelvin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

namespace SST

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-- Cartesian three-space with its standard orientation. -/
abbrev EulerSpace3 := EuclideanSpace ℝ (Fin 3)

namespace Helicity

abbrev SpaceTime := ℝ × EulerSpace3
abbrev ScalarField := SpaceTime → ℝ
abbrev VectorField := Fin 3 → ScalarField

noncomputable section

def directional (d : SpaceTime) (f : ScalarField) : ScalarField :=
  fun q => fderiv ℝ f q d

abbrev timeDirection : SpaceTime := (1, 0)
abbrev spaceDirection (i : Fin 3) : SpaceTime := (0, EuclideanSpace.basisFun (Fin 3) ℝ i)

abbrev timePartial := directional timeDirection
abbrev spacePartial (i : Fin 3) := directional (spaceDirection i)

def components (u : SpaceTime → EulerSpace3) : VectorField := fun i q => u q i

def dot (u v : VectorField) : ScalarField := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross (u v : VectorField) : VectorField :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def grad (f : ScalarField) : VectorField := fun i => spacePartial i f

def curl (u : VectorField) : VectorField :=
  ![spacePartial 1 (u 2) - spacePartial 2 (u 1),
    spacePartial 2 (u 0) - spacePartial 0 (u 2),
    spacePartial 0 (u 1) - spacePartial 1 (u 0)]

def div (u : VectorField) : ScalarField :=
  spacePartial 0 (u 0) + spacePartial 1 (u 1) + spacePartial 2 (u 2)

/-- The pointwise helicity density, in right-handed Cartesian coordinates. -/
def density (u : SpaceTime → EulerSpace3) : ScalarField :=
  dot (components u) (curl (components u))

/-- The spatial flux in the local helicity conservation law. Pressure is per unit mass. -/
def flux (u : SpaceTime → EulerSpace3) (p : ScalarField) : VectorField :=
  let U := components u
  let vort := curl U
  fun i => density u * U i + (p - dot U U / 2) * vort i

private theorem three_zero {A : Type*} (a b c : A) : (![a, b, c] : Fin 3 → A) 0 = a := rfl
private theorem three_one {A : Type*} (a b c : A) : (![a, b, c] : Fin 3 → A) 1 = b := rfl
private theorem three_two {A : Type*} (a b c : A) : (![a, b, c] : Fin 3 → A) 2 = c := rfl

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem partial_add (d : SpaceTime) {f g : ScalarField} {q : SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    directional d (f + g) q = directional d f q + directional d g q := by
  simp [directional, fderiv_add hf hg]

private theorem partial_sub (d : SpaceTime) {f g : ScalarField} {q : SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    directional d (f - g) q = directional d f q - directional d g q := by
  simp [directional, fderiv_sub hf hg]

private theorem partial_mul (d : SpaceTime) {f g : ScalarField} {q : SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    directional d (f * g) q = directional d f q * g q + f q * directional d g q := by
  simp [directional, fderiv_mul hf hg, mul_comm, add_comm]

private theorem partial_half (d : SpaceTime) {f : ScalarField} {q : SpaceTime}
    (hf : DifferentiableAt ℝ f q) :
    directional d (f / 2) q = directional d f q / 2 := by
  change fderiv ℝ (fun x => f x / 2) q d = _
  simpa [directional, div_eq_mul_inv, mul_comm] using
    congrArg (fun L : SpaceTime →L[ℝ] ℝ => L d) (fderiv_mul_const hf ((2 : ℝ)⁻¹))

private theorem partial_smooth {f : ScalarField} {q : SpaceTime}
    (hf : ContDiffAt ℝ 2 f q) (d : SpaceTime) : ContDiffAt ℝ 1 (directional d f) q :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem partial_commute {f : ScalarField} {q : SpaceTime}
    (hf : ContDiffAt ℝ 2 f q) (d e : SpaceTime) :
    directional d (directional e f) q = directional e (directional d f) q := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (v : SpaceTime) :
      HasFDerivAt (directional v f) ((fderiv ℝ (fderiv ℝ f) q).flip v) q := by
    change HasFDerivAt (fun y => (fderiv ℝ f y) v) _ q
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  change fderiv ℝ (directional e f) q d = fderiv ℝ (directional d f) q e
  rw [(hp e).fderiv, (hp d).fderiv]
  exact hf.isSymmSndFDerivAt (by simp) d e

private theorem curl_smooth {u : VectorField} {q : SpaceTime}
    (hu : ∀ i, ContDiffAt ℝ 2 (u i) q) (i : Fin 3) : ContDiffAt ℝ 1 (curl u i) q := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    exact (partial_smooth (hu _) _).sub (partial_smooth (hu _) _)

private theorem component_smooth {u : SpaceTime → EulerSpace3} {q : SpaceTime} {n : ℕ∞ω}
    (hu : ContDiffAt ℝ n u q) (i : Fin 3) : ContDiffAt ℝ n (components u i) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q hu

private theorem dot_smooth {u v : VectorField} {q : SpaceTime} {n : ℕ∞ω}
    (hu : ∀ i, ContDiffAt ℝ n (u i) q) (hv : ∀ i, ContDiffAt ℝ n (v i) q) :
    ContDiffAt ℝ n (dot u v) q :=
  (((hu _).mul (hv _)).add ((hu _).mul (hv _))).add ((hu _).mul (hv _))

private theorem cross_smooth {u v : VectorField} {q : SpaceTime} {n : ℕ∞ω}
    (hu : ∀ i, ContDiffAt ℝ n (u i) q) (hv : ∀ i, ContDiffAt ℝ n (v i) q) (i : Fin 3) :
    ContDiffAt ℝ n (cross u v i) q := by
  rcases fin3_cases i with rfl | rfl | rfl <;> exact ((hu _).mul (hv _)).sub ((hu _).mul (hv _))

theorem spaceDirection_decomposition (v : EulerSpace3) :
    ((0, v) : SpaceTime) =
      v 0 • spaceDirection 0 + v 1 • spaceDirection 1 + v 2 • spaceDirection 2 := by
  have hv := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  rw [Fin.sum_univ_three] at hv
  exact Prod.ext (by simp) (by simpa [spaceDirection] using hv.symm)

private theorem spatial_decomposition (v : EulerSpace3) :
    (1, v) = timeDirection + v 0 • spaceDirection 0 +
      v 1 • spaceDirection 1 + v 2 • spaceDirection 2 := by
  calc
    _ = timeDirection + (0, v) := by simp
    _ = _ := by rw [spaceDirection_decomposition]; abel

private theorem momentum_components {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} (hTimes : IsOpen times)
    (hEuler : IncompressibleEulerOn u p times domain) {q : SpaceTime}
    (hq : q ∈ times ×ˢ domain) (i : Fin 3) :
    timePartial (components u i) q +
      (u q 0 * spacePartial 0 (components u i) q +
        u q 1 * spacePartial 1 (components u i) q +
        u q 2 * spacePartial 2 (components u i) q) = -spacePartial i p q := by
  have hu := (hEuler.velocity_smooth.contDiffAt ((hTimes.prod hEuler.domain_open).mem_nhds hq)
    ).differentiableAt one_ne_zero
  have hi : fderiv ℝ (components u i) q =
      EuclideanSpace.proj i ∘L fderiv ℝ u q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hu.hasFDerivAt).fderiv
  have h := hEuler.momentum q.1 hq.1 q.2 hq.2 (EuclideanSpace.basisFun (Fin 3) ℝ i)
  rw [EuclideanSpace.inner_basisFun_real, spatial_decomposition (u q)] at h
  simpa only [directional, hi, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_assoc] using h

local macro "field_diff" : tactic =>
  `(tactic| solve_by_elim (maxDepth := 12) [DifferentiableAt.add, DifferentiableAt.sub,
      DifferentiableAt.mul])

private theorem dot_partial {u v : VectorField} {q : SpaceTime} (d : SpaceTime)
    (hu : ∀ i, DifferentiableAt ℝ (u i) q) (hv : ∀ i, DifferentiableAt ℝ (v i) q) :
    directional d (dot u v) q =
      dot (fun i => directional d (u i)) v q + dot u (fun i => directional d (v i)) q := by
  simp (disch := field_diff) only [dot, partial_add, partial_mul, Pi.add_apply, Pi.mul_apply]
  ring

theorem div_mul {v : VectorField} {f : ScalarField} {q : SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hv : ∀ i, DifferentiableAt ℝ (v i) q) :
    div (fun i => f * v i) q = dot (grad f) v q + f q * div v q := by
  simp (disch := field_diff) only [div, dot, grad, partial_mul, Pi.add_apply, Pi.mul_apply]
  ring

private theorem div_add {u v : VectorField} {q : SpaceTime}
    (hu : ∀ i, DifferentiableAt ℝ (u i) q) (hv : ∀ i, DifferentiableAt ℝ (v i) q) :
    div (fun i => u i + v i) q = div u q + div v q := by
  simp (disch := field_diff) only [div, partial_add, Pi.add_apply]
  ring

private theorem div_cross {u v : VectorField} {q : SpaceTime}
    (hu : ∀ i, DifferentiableAt ℝ (u i) q) (hv : ∀ i, DifferentiableAt ℝ (v i) q) :
    div (cross u v) q = dot v (curl u) q - dot u (curl v) q := by
  simp (disch := field_diff) only [div, cross, dot, curl, three_zero, three_one, three_two,
    partial_sub, partial_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

theorem div_curl {u : VectorField} {q : SpaceTime}
    (hu : ∀ i, ContDiffAt ℝ 2 (u i) q) : div (curl u) q = 0 := by
  have hd (i j : Fin 3) : DifferentiableAt ℝ (spacePartial i (u j)) q :=
    (partial_smooth (hu j) _).differentiableAt one_ne_zero
  simp (disch := field_diff) only [div, curl, three_zero, three_one, three_two, partial_sub, Pi.add_apply]
  rw [partial_commute (hu 2) (spaceDirection 0) (spaceDirection 1),
    partial_commute (hu 1) (spaceDirection 0) (spaceDirection 2),
    partial_commute (hu 0) (spaceDirection 1) (spaceDirection 2)]
  ring

private theorem time_curl {u : VectorField} {q : SpaceTime}
    (hu : ∀ i, ContDiffAt ℝ 2 (u i) q) (i : Fin 3) :
    timePartial (curl u i) q = curl (fun j => timePartial (u j)) i q := by
  have hd (j k : Fin 3) : DifferentiableAt ℝ (spacePartial j (u k)) q :=
    (partial_smooth (hu k) _).differentiableAt one_ne_zero
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp (disch := field_diff) only [curl, three_zero, three_one, three_two, partial_sub, Pi.sub_apply,
      partial_commute (hu _) timeDirection]

private theorem curl_sub_grad {u : VectorField} {f : ScalarField} {q : SpaceTime}
    (hu : ∀ i, DifferentiableAt ℝ (u i) q) (hf : ContDiffAt ℝ 2 f q) (i : Fin 3) :
    curl (fun j => u j - grad f j) i q = curl u i q := by
  have hd (j : Fin 3) : DifferentiableAt ℝ (spacePartial j f) q :=
    (partial_smooth hf _).differentiableAt one_ne_zero
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp (disch := field_diff) only [curl, grad, three_zero, three_one, three_two, partial_sub, Pi.sub_apply] <;>
    first
    | rw [partial_commute hf (spaceDirection 1) (spaceDirection 2)]
      ring
    | rw [partial_commute hf (spaceDirection 0) (spaceDirection 2)]
      ring
    | rw [partial_commute hf (spaceDirection 0) (spaceDirection 1)]
      ring

private theorem rotational_momentum {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} (hTimes : IsOpen times)
    (hEuler : IncompressibleEulerOn u p times domain) {q : SpaceTime}
    (hq : q ∈ times ×ˢ domain) (i : Fin 3) :
    timePartial (components u i) q =
      cross (components u) (curl (components u)) i q -
        spacePartial i (p + dot (components u) (components u) / 2) q := by
  have hNhd := (hTimes.prod hEuler.domain_open).mem_nhds hq
  have hu (j : Fin 3) : DifferentiableAt ℝ (components u j) q :=
    (component_smooth (hEuler.velocity_smooth.contDiffAt hNhd) j).differentiableAt one_ne_zero
  have hp := (hEuler.pressure_smooth.contDiffAt hNhd).differentiableAt one_ne_zero
  have hm := momentum_components hTimes hEuler hq i
  have hDot : DifferentiableAt ℝ (dot (components u) (components u)) q :=
    (((hu 0).mul (hu 0)).add ((hu 1).mul (hu 1))).add ((hu 2).mul (hu 2))
  have hHalf : DifferentiableAt ℝ (dot (components u) (components u) / 2) q := by
    change DifferentiableAt ℝ (fun x => dot (components u) (components u) x / 2) q
    simpa only [div_eq_mul_inv] using hDot.mul_const ((2 : ℝ)⁻¹)
  change timePartial (components u i) q =
    cross (components u) (curl (components u)) i q -
      directional (spaceDirection i) (p + dot (components u) (components u) / 2) q
  rw [partial_add (spaceDirection i) hp hHalf,
    partial_half (spaceDirection i) hDot, dot_partial (spaceDirection i) hu hu]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [cross, curl, three_zero, three_one, three_two, dot,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, components] at hm ⊢ <;>
    linear_combination hm

private theorem curl_timeMomentum {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} (hTimes : IsOpen times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hu : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hp : ContDiffOn ℝ 2 p (times ×ˢ domain))
    {q : SpaceTime} (hq : q ∈ times ×ˢ domain) (i : Fin 3) :
    timePartial (curl (components u) i) q =
      curl (cross (components u) (curl (components u))) i q := by
  let U := components u
  let B := p + dot U U / 2
  let N := cross U (curl U)
  have hNhd := (hTimes.prod hEuler.domain_open).mem_nhds hq
  have hU (j : Fin 3) := component_smooth (hu.contDiffAt hNhd) j
  have hB : ContDiffAt ℝ 2 B q :=
    (hp.contDiffAt hNhd).add ((dot_smooth hU hU).div_const 2)
  have hN (j : Fin 3) : DifferentiableAt ℝ (N j) q :=
    (cross_smooth (fun k => (hU k).of_le (by norm_num)) (curl_smooth hU) j
      ).differentiableAt one_ne_zero
  have hReplace (j k : Fin 3) :
      spacePartial j (timePartial (U k)) q = spacePartial j (N k - grad B k) q := by
    exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (spaceDirection j))
      ((show timePartial (U k) =ᶠ[𝓝 q] N k - grad B k from
        Filter.Eventually.mono hNhd fun _ hx => rotational_momentum hTimes hEuler hx k).fderiv_eq)
  rw [time_curl hU]
  calc
    curl (fun j => timePartial (U j)) i q = curl (fun j => N j - grad B j) i q := by
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [curl, three_zero, three_one, three_two, Pi.sub_apply, hReplace]
    _ = curl N i q := curl_sub_grad hN hB i

/-- A steady Euler velocity must have curl-free `u × curl u`. This gives
a spatial obstruction to a smooth pressure for a time-independent lift. -/
theorem stationary_curl_cross_vorticity_eq_zero {v : EulerSpace3 → EulerSpace3}
    {p : ScalarField} {times : Set ℝ} {domain : Set EulerSpace3}
    (hv : ContDiff ℝ 2 v) (hTimes : IsOpen times)
    (hEuler : IncompressibleEulerOn (fun q => v q.2) p times domain)
    (hp : ContDiffOn ℝ 2 p (times ×ˢ domain)) {q : SpaceTime}
    (hq : q ∈ times ×ˢ domain) (i : Fin 3) :
    curl (cross (components (fun z => v z.2)) (curl (components (fun z => v z.2)))) i q = 0 := by
  let u : SpaceTime → EulerSpace3 := fun z => v z.2
  have hu : ContDiff ℝ 2 u := hv.comp contDiff_snd
  have hzero : (fun j => timePartial (components u j)) = 0 := by
    funext j z
    have hd : DifferentiableAt ℝ (fun x : EulerSpace3 => v x j) z.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp z.2
        ((hv.differentiable (by norm_num)) z.2)
    have hcomp := hd.hasFDerivAt.comp z hasFDerivAt_snd
    change fderiv ℝ ((fun x : EulerSpace3 => v x j) ∘ Prod.snd) z timeDirection = 0
    rw [hcomp.fderiv]
    simp
  change curl (cross (components u) (curl (components u))) i q = 0
  rw [← curl_timeMomentum hTimes hEuler hu.contDiffOn hp hq,
    time_curl (fun j => component_smooth hu.contDiffAt j), hzero]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [curl, directional]

private theorem flux_eq_rotational (u : SpaceTime → EulerSpace3) (p : ScalarField) (i : Fin 3) :
    flux u p i =
      (p + dot (components u) (components u) / 2) * curl (components u) i +
        cross (components u) (cross (components u) (curl (components u))) i := by
  funext q
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [flux, density, dot, cross, three_zero, three_one, three_two, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.ofNat_apply] <;> ring

/-- Local helicity conservation derived from the same Euler hypothesis as Kelvin's theorem. -/
theorem local_balance {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} (hTimes : IsOpen times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hu : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hp : ContDiffOn ℝ 2 p (times ×ˢ domain))
    {q : SpaceTime} (hq : q ∈ times ×ˢ domain) :
    timePartial (density u) q + div (flux u p) q = 0 := by
  let U := components u
  let vort := curl U
  let B := p + dot U U / 2
  let N := cross U vort
  have hNhd := (hTimes.prod hEuler.domain_open).mem_nhds hq
  have hU (i : Fin 3) := component_smooth (hu.contDiffAt hNhd) i
  have hU₁ (i : Fin 3) : ContDiffAt ℝ 1 (U i) q := (hU i).of_le (by norm_num)
  have hVort (i : Fin 3) : ContDiffAt ℝ 1 (vort i) q := curl_smooth hU i
  have hB : ContDiffAt ℝ 2 B q := (hp.contDiffAt hNhd).add ((dot_smooth hU hU).div_const 2)
  have hN := cross_smooth hU₁ hVort
  have hdU (i : Fin 3) := (hU₁ i).differentiableAt one_ne_zero
  have hdVort (i : Fin 3) := (hVort i).differentiableAt one_ne_zero
  have hdB := hB.differentiableAt (by norm_num)
  have hdN (i : Fin 3) := (hN i).differentiableAt one_ne_zero
  have hdCross (i : Fin 3) : DifferentiableAt ℝ (cross U N i) q :=
    (cross_smooth hU₁ hN i).differentiableAt one_ne_zero
  have hFlux : flux u p = fun i => B * vort i + cross U N i :=
    funext (flux_eq_rotational u p)
  have hDiv : div vort q = 0 := div_curl hU
  change directional timeDirection (dot U vort) q + div (flux u p) q = 0
  rw [dot_partial timeDirection hdU hdVort, hFlux, div_add (fun i => hdB.mul (hdVort i)) hdCross,
    div_mul hdB hdVort, div_cross hdU hdN, hDiv]
  have hTime (i : Fin 3) : timePartial (U i) q = (N i - grad B i) q :=
    rotational_momentum hTimes hEuler hq i
  have hTimeCurl (i : Fin 3) : timePartial (vort i) q = curl N i q :=
    curl_timeMomentum hTimes hEuler hu hp hq i
  change dot (fun i => timePartial (U i)) vort q + dot U (fun i => timePartial (vort i)) q +
    (dot (grad B) vort q + B q * 0 + (dot N vort q - dot U (curl N) q)) = 0
  simp only [dot, hTime, hTimeCurl, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, mul_zero, add_zero]
  dsimp only [N, cross, three_zero, three_one, three_two, Pi.sub_apply, Pi.mul_apply]
  ring

abbrev Coordinates := Fin 3 → ℝ

/-- Convert Cartesian coordinate tuples to Euclidean space. -/
def fromCoordinates : Coordinates ≃L[ℝ] EulerSpace3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

/-- The spatial integral of the helicity density in Cartesian volume measure. -/
def total (u : SpaceTime → EulerSpace3) (region : Set Coordinates) (t : ℝ) : ℝ :=
  ∫ x in region, density u (t, fromCoordinates x)

private theorem density_smooth {u : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hu : ContDiffAt ℝ 2 u q) : ContDiffAt ℝ 1 (density u) q :=
  dot_smooth (fun i => (component_smooth hu i).of_le (by norm_num))
    (curl_smooth (component_smooth hu))

private theorem flux_smooth {u : SpaceTime → EulerSpace3} {p : ScalarField} {q : SpaceTime}
    (hu : ContDiffAt ℝ 2 u q) (hp : ContDiffAt ℝ 1 p q) (i : Fin 3) :
    ContDiffAt ℝ 1 (flux u p i) q := by
  have hU (j : Fin 3) : ContDiffAt ℝ 1 (components u j) q :=
    (component_smooth hu j).of_le (by norm_num)
  exact ((density_smooth hu).mul (hU i)).add
    ((hp.sub ((dot_smooth hU hU).div_const 2)).mul (curl_smooth (component_smooth hu) i))

private theorem directional_continuous {f : ScalarField} {q : SpaceTime}
    (hf : ContDiffAt ℝ 1 f q) (d : SpaceTime) : ContinuousAt (directional d f) q :=
  ((hf.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const)

theorem integral_time_derivative {f : ScalarField} {times : Set ℝ}
    {domain : Set EulerSpace3} {region : Set Coordinates} {t : ℝ}
    (hTimes : IsOpen times) (hDomain : IsOpen domain) (ht : t ∈ times)
    (hRegion : IsCompact region)
    (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (hf : ContDiffOn ℝ 1 f (times ×ˢ domain)) :
    HasDerivAt (fun z => ∫ x in region, f (z, fromCoordinates x))
      (∫ x in region, timePartial f (t, fromCoordinates x)) t := by
  let F (z : ℝ) (x : Coordinates) := f (z, fromCoordinates x)
  let dF (z : ℝ) (x : Coordinates) := timePartial f (z, fromCoordinates x)
  let mu := volume.restrict region
  have : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hRegion.measure_lt_top.ne
  have hAt (z : ℝ) (x : Coordinates) (hz : z ∈ times) (hx : x ∈ region) :
      ContDiffAt ℝ 1 f (z, fromCoordinates x) :=
    hf.contDiffAt ((hTimes.prod hDomain).mem_nhds ⟨hz, hInside x hx⟩)
  have hCont : ContinuousOn (fun q : ℝ × Coordinates => dF q.1 q.2) (times ×ˢ region) := by
    intro q hq
    let lift (y : ℝ × Coordinates) : SpaceTime := (y.1, fromCoordinates y.2)
    have hLift : ContinuousAt lift q :=
      (continuous_fst.prodMk (fromCoordinates.continuous.comp continuous_snd)).continuousAt
    have hDeriv : ContinuousAt (timePartial f) (lift q) :=
      directional_continuous (hAt q.1 q.2 hq.1 hq.2) timeDirection
    exact (hDeriv.comp hLift).continuousWithinAt
  have hSlice (z : ℝ) (hz : z ∈ times) : ContinuousOn (F z) region := by
    exact hf.continuousOn.comp (continuous_const.prodMk fromCoordinates.continuous).continuousOn
      (fun x hx => ⟨hz, hInside x hx⟩)
  have hdSlice : ContinuousOn (dF t) region :=
    hCont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx⟩)
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hTimes t ht
  have hClosed : Metric.closedBall t (r / 2) ⊆ times :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
  have hNear : Metric.ball t (r / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos hr)
  have hSubset : Metric.closedBall t (r / 2) ×ˢ region ⊆ times ×ˢ region :=
    fun _ hx => ⟨hClosed hx.1, hx.2⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (r / 2)).prod hRegion).bddAbove_image
    (hCont.norm.mono hSubset)
  have hAE : ∀ᵐ x ∂mu, x ∈ region := ae_restrict_mem hRegion.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := mu)
    (F := F) (F' := dF) (bound := fun _ => M) hNear ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hTimes.eventually_mem ht] with z hz
    exact (hSlice z hz).aestronglyMeasurable hRegion.measurableSet
  · exact (hSlice t ht).integrableOn_compact hRegion
  · exact hdSlice.aestronglyMeasurable hRegion.measurableSet
  · filter_upwards [hAE] with x hx z hz
    exact hM (mem_image_of_mem (fun q : ℝ × Coordinates => ‖dF q.1 q.2‖)
      (show (z, x) ∈ Metric.closedBall t (r / 2) ×ˢ region from
        ⟨Metric.ball_subset_closedBall hz, hx⟩))
  · exact integrable_const M
  · filter_upwards [hAE] with x hx z hz
    exact ((hAt z x (hClosed (Metric.ball_subset_closedBall hz)) hx
      ).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_id' z).prodMk (hasDerivAt_const z (fromCoordinates x)))

/-- On a compact integration region, the derivative of total helicity is minus the
volume integral of the divergence of its flux. -/
theorem hasDerivAt_total {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates} {t : ℝ}
    (hTimes : IsOpen times) (hEuler : IncompressibleEulerOn u p times domain)
    (hu : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hp : ContDiffOn ℝ 2 p (times ×ˢ domain))
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (ht : t ∈ times) :
    HasDerivAt (total u region) (-(∫ x in region, div (flux u p) (t, fromCoordinates x))) t := by
  have hSmooth : ContDiffOn ℝ 1 (density u) (times ×ˢ domain) := by
    intro q hq
    exact (density_smooth (hu.contDiffAt ((hTimes.prod hEuler.domain_open).mem_nhds hq))
      ).contDiffWithinAt
  have h := integral_time_derivative hTimes hEuler.domain_open ht hRegion hInside hSmooth
  have hIntegral : (∫ x in region, timePartial (density u) (t, fromCoordinates x)) =
      -(∫ x in region, div (flux u p) (t, fromCoordinates x)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun hRegion.measurableSet
    intro x hx
    have hpnt : (t, fromCoordinates x) ∈ times ×ˢ domain := ⟨ht, hInside x hx⟩
    exact eq_neg_of_add_eq_zero_left (local_balance hTimes hEuler hu hp hpnt)
  rwa [hIntegral] at h

/-- Conservation on any fixed compact region for which the integrated flux divergence vanishes. -/
theorem conserved_of_zero_integrated_divergence {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hu : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hp : ContDiffOn ℝ 2 p (times ×ˢ domain))
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (hBoundary : ∀ t ∈ times, (∫ x in region, div (flux u p) (t, fromCoordinates x)) = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    total u region t₁ = total u region t₀ := by
  have hDeriv (t : ℝ) (ht : t ∈ times) : HasDerivAt (total u region) 0 t := by
    simpa only [hBoundary t ht, neg_zero] using
      hasDerivAt_total hTimes hEuler hu hp hRegion hInside ht
  exact hTimes.is_const_of_deriv_eq_zero hConnected
    (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDeriv t ht).deriv) ht₁ ht₀

/-- The signed outward flux over the six faces of a Cartesian box. -/
def boxBoundaryFlux (F : VectorField) (a b : Coordinates) (t : ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (t, fromCoordinates (i.insertNth (b i) y))) -
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (t, fromCoordinates (i.insertNth (a i) y)))

private def spatialSlice (t : ℝ) : Coordinates → SpaceTime := fun x => (t, fromCoordinates x)

private def spatialLinear : Coordinates →L[ℝ] SpaceTime :=
  (0 : Coordinates →L[ℝ] ℝ).prod fromCoordinates.toContinuousLinearMap

private theorem spatialSlice_hasFDerivAt (t : ℝ) (x : Coordinates) :
    HasFDerivAt (spatialSlice t) spatialLinear x :=
  (hasFDerivAt_const t x).prodMk fromCoordinates.hasFDerivAt

theorem integral_div_eq_boxBoundaryFlux {F : VectorField} {a b : Coordinates} {t : ℝ}
    (hab : a ≤ b) (hF : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (F i) (t, fromCoordinates x)) :
    (∫ x in Icc a b, div F (t, fromCoordinates x)) = boxBoundaryFlux F a b t := by
  change ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (F i) (spatialSlice t x) at hF
  let D (i : Fin 3) (x : Coordinates) := fderiv ℝ (F i) (spatialSlice t x) ∘L spatialLinear
  have hDiag (x : Coordinates) (i : Fin 3) :
      D i x (Pi.single i 1) = spacePartial i (F i) (spatialSlice t x) := by
    simp only [D, spatialLinear, directional, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearEquiv.coe_coe, spaceDirection, EuclideanSpace.basisFun_apply]
    rfl
  have hCont (i : Fin 3) : ContinuousOn (fun x => F i (spatialSlice t x)) (Icc a b) := by
    intro x hx
    exact (((hF x hx i).continuousAt).comp (spatialSlice_hasFDerivAt t x).continuousAt
      ).continuousWithinAt
  have hDiv : ContinuousOn (fun x => div F (spatialSlice t x)) (Icc a b) := by
    have hPart (i : Fin 3) : ContinuousOn (fun x => spacePartial i (F i) (spatialSlice t x))
        (Icc a b) := fun x hx =>
      ((directional_continuous (hF x hx i) _).comp (spatialSlice_hasFDerivAt t x).continuousAt
        ).continuousWithinAt
    exact ((hPart 0).add (hPart 1)).add (hPart 2)
  have hSum (x : Coordinates) : (∑ i : Fin 3, D i x (Pi.single i 1)) = div F (spatialSlice t x) := by
    simp only [hDiag, Fin.sum_univ_three, div, Pi.add_apply, add_assoc]
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => F i (spatialSlice t x)) D ∅ countable_empty hCont
    (fun x hx i => ((hF x
      ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩ i
        ).differentiableAt one_ne_zero).hasFDerivAt.comp x (spatialSlice_hasFDerivAt t x))
    (by simpa only [hSum] using hDiv.integrableOn_compact isCompact_Icc)
  simpa only [hSum, boxBoundaryFlux, spatialSlice] using h

/-- The rate of change of total helicity in a box is minus its outward helicity flux. -/
theorem hasDerivAt_total_box {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Coordinates} {t : ℝ}
    (hTimes : IsOpen times) (hEuler : IncompressibleEulerOn u p times domain)
    (hu : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hp : ContDiffOn ℝ 2 p (times ×ˢ domain))
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain) (ht : t ∈ times) :
    HasDerivAt (total u (Icc a b)) (-boxBoundaryFlux (flux u p) a b t) t := by
  have h := hasDerivAt_total hTimes hEuler hu hp isCompact_Icc hInside ht
  have hF (x : Coordinates) (hx : x ∈ Icc a b) (i : Fin 3) :
      ContDiffAt ℝ 1 (flux u p i) (spatialSlice t x) := by
    have hMem := (hTimes.prod hEuler.domain_open).mem_nhds
      (show spatialSlice t x ∈ times ×ˢ domain from ⟨ht, hInside x hx⟩)
    exact flux_smooth (hu.contDiffAt hMem) (hEuler.pressure_smooth.contDiffAt hMem) i
  rw [← integral_div_eq_boxBoundaryFlux hab hF]
  exact h

/-- T010. On a fixed box with zero net outward helicity flux, total helicity is constant. -/
theorem conserved_on_box {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hu : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hp : ContDiffOn ℝ 2 p (times ×ˢ domain))
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain)
    (hBoundary : ∀ t ∈ times, boxBoundaryFlux (flux u p) a b t = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    total u (Icc a b) t₁ = total u (Icc a b) t₀ := by
  have hDeriv (t : ℝ) (ht : t ∈ times) : HasDerivAt (total u (Icc a b)) 0 t := by
    simpa only [hBoundary t ht, neg_zero] using
      hasDerivAt_total_box hTimes hEuler hu hp hab hInside ht
  exact hTimes.is_const_of_deriv_eq_zero hConnected
    (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDeriv t ht).deriv) ht₁ ht₀

/-- Matching Cartesian flux components on opposite faces gives zero net flux. -/
theorem boxBoundaryFlux_eq_zero_of_matching_faces {F : VectorField} {a b : Coordinates} {t : ℝ}
    (hFaces : ∀ i : Fin 3, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F i (t, fromCoordinates (i.insertNth (b i) y)) =
        F i (t, fromCoordinates (i.insertNth (a i) y))) :
    boxBoundaryFlux F a b t = 0 := by
  unfold boxBoundaryFlux
  apply Finset.sum_eq_zero
  intro i _
  rw [setIntegral_congr_fun measurableSet_Icc (hFaces i), sub_self]

/-- If both velocity and vorticity are tangent to a wall, its normal helicity flux vanishes. -/
theorem flux_eq_zero_of_tangent {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {i : Fin 3} {q : SpaceTime} (hu : components u i q = 0)
    (hVort : curl (components u) i q = 0) : flux u p i q = 0 := by
  simp [flux, hu, hVort]

/-- Wall condition for a whole box. On each face both fields have zero normal component. -/
theorem boxBoundaryFlux_eq_zero_of_tangent {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {a b : Coordinates} {t : ℝ}
    (hWall : ∀ i : Fin 3, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ∀ s ∈ ({a i, b i} : Set ℝ), let q := (t, fromCoordinates (i.insertNth s y))
        components u i q = 0 ∧ curl (components u) i q = 0) :
    boxBoundaryFlux (flux u p) a b t = 0 := by
  apply boxBoundaryFlux_eq_zero_of_matching_faces
  intro i y hy
  have ha := hWall i y hy (a i) (by simp)
  have hb := hWall i y hy (b i) (by simp)
  rw [flux_eq_zero_of_tangent ha.1 ha.2, flux_eq_zero_of_tangent hb.1 hb.2]

private theorem directional_periodic {f : ScalarField} {shift : SpaceTime}
    (hf : ∀ q, f (q + shift) = f q) (d q : SpaceTime) :
    directional d f (q + shift) = directional d f q := by
  unfold directional
  rw [← fderiv_comp_add_right shift]
  exact congrArg (fun g : ScalarField => fderiv ℝ g q d) (funext hf)

private theorem flux_periodic {u : SpaceTime → EulerSpace3} {p : ScalarField} {shift : SpaceTime}
    (hu : ∀ q, u (q + shift) = u q) (hp : ∀ q, p (q + shift) = p q) (i : Fin 3) (q : SpaceTime) :
    flux u p i (q + shift) = flux u p i q := by
  have huComp (j : Fin 3) (z : SpaceTime) :
      components u j (z + shift) = components u j z := by simp only [components, hu]
  have hVort (j : Fin 3) :
      curl (components u) j (q + shift) = curl (components u) j q := by
    rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [curl, three_zero, three_one, three_two, Pi.sub_apply,
        directional_periodic (huComp _) _ q]
  simp only [flux, density, dot, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
    Pi.ofNat_apply, huComp, hVort, hp]

/-- Translation by a cell period takes the lower face to the upper face. -/
theorem boxFace_translate (a b : Coordinates) (t : ℝ) (i : Fin 3) (y : Fin 2 → ℝ) :
    ((t, fromCoordinates (i.insertNth (a i) y)) : SpaceTime) +
      (0, fromCoordinates (Pi.single i (b i - a i))) =
        (t, fromCoordinates (i.insertNth (b i) y)) := by
  have hFaces : (i.insertNth (a i) y : Coordinates) + Pi.single i (b i - a i) =
      i.insertNth (b i) y := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [Fin.insertNth_apply_same]
    · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  apply Prod.ext (add_zero t)
  change fromCoordinates (i.insertNth (a i) y) + fromCoordinates (Pi.single i (b i - a i)) =
    fromCoordinates (i.insertNth (b i) y)
  rw [← map_add, hFaces]

/-- In a periodic cell the two face integrals in each coordinate direction cancel. -/
theorem boxBoundaryFlux_eq_zero_of_periodic {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {a b : Coordinates} {t : ℝ}
    (hVelocity : ∀ i : Fin 3, ∀ q : SpaceTime,
      u (q + (0, fromCoordinates (Pi.single i (b i - a i)))) = u q)
    (hPressure : ∀ i : Fin 3, ∀ q : SpaceTime,
      p (q + (0, fromCoordinates (Pi.single i (b i - a i)))) = p q) :
    boxBoundaryFlux (flux u p) a b t = 0 := by
  apply boxBoundaryFlux_eq_zero_of_matching_faces
  intro i y _
  rw [← boxFace_translate a b t i y]
  exact flux_periodic (hVelocity i) (hPressure i) i _

end
end Helicity
end SST
