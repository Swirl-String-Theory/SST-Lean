import SST.Vorticity.EulerEnergy
import SST.Dimensions.Mechanical
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace SST.FiniteCore

open Filter MeasureTheory Set
open Helicity (SpaceTime ScalarField VectorField Coordinates directional spaceDirection
  spacePartial components grad curl div dot fromCoordinates boxBoundaryFlux)
open scoped BigOperators ContDiff InnerProductSpace Interval Topology

noncomputable section

/-- Spatial Laplacian of a scalar field on spacetime. -/
def laplacian (φ : ScalarField) : ScalarField := div (grad φ)

/-- A spatial velocity field is harmonic on `domain` at time `t` when its components
are `C¹` and both divergence-free and curl-free there. -/
def HarmonicVelocityOn (u : SpaceTime → EulerSpace3) (t : ℝ) (domain : Set Coordinates) : Prop :=
  ∀ x ∈ domain,
    (∀ i, ContDiffAt ℝ 1 (components u i) (t, fromCoordinates x)) ∧
    div (components u) (t, fromCoordinates x) = 0 ∧
    ∀ i, curl (components u) i (t, fromCoordinates x) = 0

/-- `φ` is an exact scalar potential for `u` on `domain` at time `t`. -/
def IsExactPotentialOn (u : SpaceTime → EulerSpace3) (φ : ScalarField) (t : ℝ)
    (domain : Set Coordinates) : Prop :=
  ∀ x ∈ domain, ∀ i, components u i (t, fromCoordinates x) = grad φ i (t, fromCoordinates x)

/-- Line circulation of the spatial slice `u(t, ·)` along a curve `γ` on `[a, b]`. -/
def spatialCirculation (u : SpaceTime → EulerSpace3) (t : ℝ)
    (γ : ℝ → EulerSpace3) (a b : ℝ) : ℝ :=
  ∫ s in a..b, ⟪u (t, γ s), deriv γ s⟫_ℝ

private theorem spacePartial_commute {φ : ScalarField} {q : SpaceTime}
    (hφ : ContDiffAt ℝ 2 φ q) (i j : Fin 3) :
    spacePartial i (spacePartial j φ) q = spacePartial j (spacePartial i φ) q := by
  have hd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (v : SpaceTime) :
      HasFDerivAt (directional v φ) ((fderiv ℝ (fderiv ℝ φ) q).flip v) q := by
    change HasFDerivAt (fun y => (fderiv ℝ φ y) v) _ q
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  change fderiv ℝ (directional (spaceDirection j) φ) q (spaceDirection i) =
    fderiv ℝ (directional (spaceDirection i) φ) q (spaceDirection j)
  rw [(hp (spaceDirection j)).fderiv, (hp (spaceDirection i)).fderiv]
  exact hφ.isSymmSndFDerivAt (by simp) (spaceDirection i) (spaceDirection j)

private theorem dot_components_self (u : SpaceTime → EulerSpace3) (q : SpaceTime) :
    dot (components u) (components u) q = ‖u q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dot, components, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Pi.add_apply,
    Pi.mul_apply]
  ring

private theorem grad_contDiffAt {φ : ScalarField} {q : SpaceTime}
    (hφ : ContDiffAt ℝ 2 φ q) (i : Fin 3) : ContDiffAt ℝ 1 (grad φ i) q := by
  have hF := hφ.fderiv_right (m := 1) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (spaceDirection i)).contDiff.contDiffAt.comp q hF

/-- Every `C²` gradient field is curl-free. -/
theorem curl_grad_eq_zero {φ : ScalarField} {q : SpaceTime} (hφ : ContDiffAt ℝ 2 φ q) :
    ∀ i, curl (grad φ) i q = 0 := by
  intro i
  fin_cases i
  · change spacePartial 1 (spacePartial 2 φ) q - spacePartial 2 (spacePartial 1 φ) q = 0
    rw [spacePartial_commute hφ 1 2, sub_self]
  · change spacePartial 2 (spacePartial 0 φ) q - spacePartial 0 (spacePartial 2 φ) q = 0
    rw [spacePartial_commute hφ 2 0, sub_self]
  · change spacePartial 0 (spacePartial 1 φ) q - spacePartial 1 (spacePartial 0 φ) q = 0
    rw [spacePartial_commute hφ 0 1, sub_self]

/-- Pointwise first Green identity for a scalar field `φ` and vector field `v`. -/
theorem green_first_local {φ : ScalarField} {v : VectorField} {q : SpaceTime}
    (hφ : DifferentiableAt ℝ φ q) (hv : ∀ i, DifferentiableAt ℝ (v i) q) :
    div (fun i => φ * v i) q = dot (grad φ) v q + φ q * div v q :=
  Helicity.div_mul hφ hv

/-- Pointwise second Green identity for `C²` scalar fields `φ` and `ψ`. -/
theorem green_second_local {φ ψ : ScalarField} {q : SpaceTime}
    (hφ : ContDiffAt ℝ 2 φ q) (hψ : ContDiffAt ℝ 2 ψ q) :
    div (fun i => φ * grad ψ i - ψ * grad φ i) q =
      φ q * laplacian ψ q - ψ q * laplacian φ q := by
  have hφ1 : DifferentiableAt ℝ φ q := hφ.differentiableAt (by norm_num)
  have hψ1 : DifferentiableAt ℝ ψ q := hψ.differentiableAt (by norm_num)
  have hGradDiff {f : ScalarField} (hf : ContDiffAt ℝ 2 f q) (i : Fin 3) :
      DifferentiableAt ℝ (grad f i) q :=
    (grad_contDiffAt hf i).differentiableAt one_ne_zero
  have hPart (i : Fin 3) :
      spacePartial i (φ * grad ψ i - ψ * grad φ i) q =
        spacePartial i (φ * grad ψ i) q - spacePartial i (ψ * grad φ i) q := by
    have hA : DifferentiableAt ℝ (φ * grad ψ i) q := hφ1.mul (hGradDiff hψ i)
    have hB : DifferentiableAt ℝ (ψ * grad φ i) q := hψ1.mul (hGradDiff hφ i)
    change fderiv ℝ ((φ * grad ψ i) - (ψ * grad φ i)) q (spaceDirection i) = _
    rw [fderiv_sub hA hB]
    rfl
  have hSub : div (fun i => φ * grad ψ i - ψ * grad φ i) q =
      div (fun i => φ * grad ψ i) q - div (fun i => ψ * grad φ i) q := by
    unfold div
    simp only [Pi.add_apply, hPart]
    ring
  rw [hSub, green_first_local hφ1 (hGradDiff hψ), green_first_local hψ1 (hGradDiff hφ)]
  unfold laplacian dot
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- A `C²` harmonic scalar potential whose gradient locally equals `u` generates a
harmonic velocity field (divergence-free and curl-free). -/
theorem harmonic_of_harmonic_potential {u : SpaceTime → EulerSpace3} {φ : ScalarField}
    {t : ℝ} {domain : Set Coordinates}
    (hφ : ∀ x ∈ domain, ContDiffAt ℝ 2 φ (t, fromCoordinates x))
    (hEq : ∀ x ∈ domain, ∀ i, components u i =ᶠ[𝓝 (t, fromCoordinates x)] grad φ i)
    (hHarm : ∀ x ∈ domain, laplacian φ (t, fromCoordinates x) = 0) :
    HarmonicVelocityOn u t domain := by
  intro x hx
  have hGrad (i : Fin 3) : ContDiffAt ℝ 1 (grad φ i) (t, fromCoordinates x) :=
    grad_contDiffAt (hφ x hx) i
  have hSpaceEq (i j : Fin 3) :
      spacePartial i (components u j) (t, fromCoordinates x) =
        spacePartial i (grad φ j) (t, fromCoordinates x) := by
    unfold spacePartial directional
    rw [(hEq x hx j).fderiv_eq]
  refine ⟨fun i => (hGrad i).congr_of_eventuallyEq (hEq x hx i), ?_, fun i => ?_⟩
  · change spacePartial 0 (components u 0) (t, fromCoordinates x) +
      spacePartial 1 (components u 1) (t, fromCoordinates x) +
      spacePartial 2 (components u 2) (t, fromCoordinates x) = 0
    rw [hSpaceEq 0 0, hSpaceEq 1 1, hSpaceEq 2 2]
    exact hHarm x hx
  · fin_cases i
    · change spacePartial 1 (components u 2) (t, fromCoordinates x) -
        spacePartial 2 (components u 1) (t, fromCoordinates x) = 0
      rw [hSpaceEq 1 2, hSpaceEq 2 1]
      exact curl_grad_eq_zero (hφ x hx) 0
    · change spacePartial 2 (components u 0) (t, fromCoordinates x) -
        spacePartial 0 (components u 2) (t, fromCoordinates x) = 0
      rw [hSpaceEq 2 0, hSpaceEq 0 2]
      exact curl_grad_eq_zero (hφ x hx) 1
    · change spacePartial 0 (components u 1) (t, fromCoordinates x) -
        spacePartial 1 (components u 0) (t, fromCoordinates x) = 0
      rw [hSpaceEq 0 1, hSpaceEq 1 0]
      exact curl_grad_eq_zero (hφ x hx) 2

/-- Pointwise kinetic energy density of a divergence-free gradient flow equals half
the divergence of `φ u`. -/
theorem density_eq_half_div_of_potential {u : SpaceTime → EulerSpace3} {φ : ScalarField}
    {q : SpaceTime} (hφ : DifferentiableAt ℝ φ q)
    (hu : ∀ i, DifferentiableAt ℝ (components u i) q)
    (hGrad : ∀ i, components u i q = grad φ i q)
    (hDiv : div (components u) q = 0) :
    EulerEnergy.density u q = (1 / 2) * div (fun i => φ * components u i) q := by
  rw [green_first_local hφ hu, hDiv, mul_zero, add_zero]
  have hDot : dot (grad φ) (components u) q = dot (components u) (components u) q := by
    unfold dot
    simp only [Pi.add_apply, Pi.mul_apply, hGrad]
  rw [hDot, dot_components_self, EulerEnergy.density]
  ring

/-- First Green identity on a Cartesian box `Icc a b`. -/
theorem green_first_box {φ : ScalarField} {v : VectorField} {a b : Coordinates} {t : ℝ}
    (hab : a ≤ b)
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 φ (t, fromCoordinates x))
    (hv : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (v i) (t, fromCoordinates x)) :
    (∫ x in Icc a b, (dot (grad φ) v (t, fromCoordinates x) +
        φ (t, fromCoordinates x) * div v (t, fromCoordinates x))) =
      boxBoundaryFlux (fun i => φ * v i) a b t := by
  have hProd : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (φ * v i) (t, fromCoordinates x) :=
    fun x hx i => (hφ x hx).mul (hv x hx i)
  rw [← Helicity.integral_div_eq_boxBoundaryFlux hab hProd]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  exact (green_first_local ((hφ x hx).differentiableAt one_ne_zero)
    (fun i => (hv x hx i).differentiableAt one_ne_zero)).symm

/-- Neumann compatibility on a box: a divergence-free `C¹` velocity field has zero net
outward flux through the boundary. -/
theorem neumann_compatibility_box {v : VectorField} {a b : Coordinates} {t : ℝ}
    (hab : a ≤ b)
    (hv : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (v i) (t, fromCoordinates x))
    (hDiv : ∀ x ∈ Icc a b, div v (t, fromCoordinates x) = 0) :
    boxBoundaryFlux v a b t = 0 := by
  rw [← Helicity.integral_div_eq_boxBoundaryFlux hab hv]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hDiv x hx

/-- Kinetic energy of a divergence-free gradient flow on a box equals half the
boundary flux of `φ u`. -/
theorem energy_eq_half_boxBoundaryFlux_of_potential {u : SpaceTime → EulerSpace3}
    {φ : ScalarField} {a b : Coordinates} {t : ℝ} (hab : a ≤ b)
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 φ (t, fromCoordinates x))
    (hu : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (components u i) (t, fromCoordinates x))
    (hPot : IsExactPotentialOn u φ t (Icc a b))
    (hDiv : ∀ x ∈ Icc a b, div (components u) (t, fromCoordinates x) = 0) :
    EulerEnergy.total u (Icc a b) t =
      (1 / 2) * boxBoundaryFlux (fun i => φ * components u i) a b t := by
  have hProd : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (φ * components u i) (t, fromCoordinates x) :=
    fun x hx i => (hφ x hx).mul (hu x hx i)
  rw [← Helicity.integral_div_eq_boxBoundaryFlux hab hProd, ← integral_const_mul]
  unfold EulerEnergy.total
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  exact density_eq_half_div_of_potential ((hφ x hx).differentiableAt one_ne_zero)
    (fun i => (hu x hx i).differentiableAt one_ne_zero) (hPot x hx) (hDiv x hx)

/-- If a divergence-free gradient flow has zero boundary flux of `φ u` on a box
(for instance homogeneous Neumann `u · n = 0` or homogeneous Dirichlet `φ = 0`),
its kinetic energy vanishes. -/
theorem energy_eq_zero_of_zero_boxBoundaryFlux {u : SpaceTime → EulerSpace3}
    {φ : ScalarField} {a b : Coordinates} {t : ℝ} (hab : a ≤ b)
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 φ (t, fromCoordinates x))
    (hu : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (components u i) (t, fromCoordinates x))
    (hPot : IsExactPotentialOn u φ t (Icc a b))
    (hDiv : ∀ x ∈ Icc a b, div (components u) (t, fromCoordinates x) = 0)
    (hFlux : boxBoundaryFlux (fun i => φ * components u i) a b t = 0) :
    EulerEnergy.total u (Icc a b) t = 0 := by
  rw [energy_eq_half_boxBoundaryFlux_of_potential hab hφ hu hPot hDiv, hFlux, mul_zero]

/-- General exterior Green energy identity: on any measurable domain `Ω` where `u = ∇φ`
and `div u = 0`, if the divergence integral splits into inner tube, cut-surface and
far-field boundary contributions `B_tube + B_cut + B_inf`, the specific kinetic energy
equals half their sum. -/
theorem green_energy_general_region {u : SpaceTime → EulerSpace3} {φ : ScalarField}
    {Ω : Set Coordinates} {t B_tube B_cut B_inf : ℝ}
    (hΩ : MeasurableSet Ω)
    (hφ : ∀ x ∈ Ω, DifferentiableAt ℝ φ (t, fromCoordinates x))
    (hu : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (components u i) (t, fromCoordinates x))
    (hPot : IsExactPotentialOn u φ t Ω)
    (hDiv : ∀ x ∈ Ω, div (components u) (t, fromCoordinates x) = 0)
    (hGreen : (∫ x in Ω, div (fun i => φ * components u i) (t, fromCoordinates x)) =
      B_tube + B_cut + B_inf) :
    EulerEnergy.total u Ω t = (1 / 2) * (B_tube + B_cut + B_inf) := by
  rw [← hGreen, ← integral_const_mul]
  unfold EulerEnergy.total
  refine setIntegral_congr_fun hΩ fun x hx => ?_
  exact density_eq_half_div_of_potential (hφ x hx) (hu x hx) (hPot x hx) (hDiv x hx)

/-- Cut-domain exterior energy specialization: for an impermeable tube (`B_tube = 0`),
vanishing far-field flux (`B_inf = 0`) and a cut-surface jump `B_cut = Γ * Φ_cut`,
the constant-density kinetic energy equals `(1/2) ρ Γ Φ_cut`. -/
theorem cut_domain_energy_of_period_and_flux {u : SpaceTime → EulerSpace3} {φ : ScalarField}
    {Ω : Set Coordinates} {t ρ Γ Φ_cut : ℝ}
    (hΩ : MeasurableSet Ω)
    (hφ : ∀ x ∈ Ω, DifferentiableAt ℝ φ (t, fromCoordinates x))
    (hu : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (components u i) (t, fromCoordinates x))
    (hPot : IsExactPotentialOn u φ t Ω)
    (hDiv : ∀ x ∈ Ω, div (components u) (t, fromCoordinates x) = 0)
    (hGreen : (∫ x in Ω, div (fun i => φ * components u i) (t, fromCoordinates x)) =
      0 + Γ * Φ_cut + 0) :
    (∫ x in Ω, ρ * EulerEnergy.density u (t, fromCoordinates x)) =
      (1 / 2) * ρ * Γ * Φ_cut := by
  rw [EulerEnergy.integral_constDensity_mul,
    green_energy_general_region hΩ hφ hu hPot hDiv hGreen]
  ring

/-- Decay criterion for the infinity boundary contribution: if the far-field flux on
a shell of radius `R` decays like `C / R^δ` with `δ > 0`, it vanishes as `R → ∞`. -/
theorem far_field_flux_vanishes_of_decay {B_inf : ℝ → ℝ} {C δ R₀ : ℝ}
    (hδ : 0 < δ) (hBound : ∀ R, R₀ ≤ R → |B_inf R| ≤ C / R ^ δ) :
    Tendsto B_inf atTop (𝓝 0) := by
  have hPow : Tendsto (fun R : ℝ => C * R ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop hδ).const_mul C
  have hNeg : Tendsto (fun R : ℝ => -(C * R ^ (-δ))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hPow.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hNeg hPow ?_ ?_
  · filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
    have hR0 : R₀ ≤ R := (le_max_left R₀ 1).trans hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hR)
    have hEq : C / R ^ δ = C * R ^ (-δ) := by
      rw [Real.rpow_neg hRpos.le, div_eq_mul_inv]
    have hle := (abs_le.mp (hBound R hR0)).1
    linarith
  · filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
    have hR0 : R₀ ≤ R := (le_max_left R₀ 1).trans hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hR)
    have hEq : C / R ^ δ = C * R ^ (-δ) := by
      rw [Real.rpow_neg hRpos.le, div_eq_mul_inv]
    have hle := (abs_le.mp (hBound R hR0)).2
    linarith

/-- Gauge invariance of a scalar potential: adding a constant `c` leaves the gradient
and every two-point potential jump unchanged. -/
theorem potential_gauge_shift_preserves_grad (φ : ScalarField) (c : ℝ) (q q₁ q₂ : SpaceTime) :
    (∀ i, grad (fun x => φ x + c) i q = grad φ i q) ∧
      ((φ q₁ + c) - (φ q₂ + c) = φ q₁ - φ q₂) := by
  refine ⟨fun i => ?_, by ring⟩
  unfold grad spacePartial directional
  rw [fderiv_add_const]

private theorem inner_eq_dot_grad {u : SpaceTime → EulerSpace3} {φ : ScalarField}
    {q : SpaceTime} {w : EulerSpace3}
    (hGrad : ∀ i, components u i q = grad φ i q) :
    ⟪u q, w⟫_ℝ = fderiv ℝ φ q (0, w) := by
  have hDecomp : fderiv ℝ φ q (0, w) =
      w 0 * grad φ 0 q + w 1 * grad φ 1 q + w 2 * grad φ 2 q := by
    have h := congrArg (fun z => fderiv ℝ φ q z) (Helicity.spaceDirection_decomposition w)
    simp only [map_add, map_smul, smul_eq_mul] at h
    exact h
  rw [hDecomp, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three]
  have h0 : u q 0 = grad φ 0 q := hGrad 0
  have h1 : u q 1 = grad φ 1 q := hGrad 1
  have h2 : u q 2 = grad φ 2 q := hGrad 2
  rw [h0, h1, h2]

/-- Fundamental theorem of line integrals for exact potentials: if `u = ∇φ` along a `C¹`
curve `γ` on `[a, b]`, the circulation equals `φ(t, γ(b)) - φ(t, γ(a))`. -/
theorem spatialCirculation_exact_eq_sub {u : SpaceTime → EulerSpace3} {φ : ScalarField}
    {t a b : ℝ} {γ : ℝ → EulerSpace3}
    (hγ : ∀ s ∈ [[a, b]], DifferentiableAt ℝ γ s)
    (hφ : ∀ s ∈ [[a, b]], DifferentiableAt ℝ φ (t, γ s))
    (hGrad : ∀ s ∈ [[a, b]], ∀ i, components u i (t, γ s) = grad φ i (t, γ s))
    (hInt : IntervalIntegrable (fun s => ⟪u (t, γ s), deriv γ s⟫_ℝ) volume a b) :
    spatialCirculation u t γ a b = φ (t, γ b) - φ (t, γ a) := by
  unfold spatialCirculation
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => φ (t, γ r)) ?_ hInt
  intro s hs
  have hCurve : HasDerivAt (fun r => (t, γ r)) (0, deriv γ s) s :=
    (hasDerivAt_const s t).prodMk (hγ s hs).hasDerivAt
  have hComp : HasDerivAt (fun r => φ (t, γ r)) (fderiv ℝ φ (t, γ s) (0, deriv γ s)) s :=
    (hφ s hs).hasFDerivAt.comp_hasDerivAt s hCurve
  rwa [← inner_eq_dot_grad (hGrad s hs)] at hComp

/-- Every exact global scalar potential has zero circulation around every closed `C¹` loop. -/
theorem spatialCirculation_exact_closed_eq_zero {u : SpaceTime → EulerSpace3} {φ : ScalarField}
    {t a b : ℝ} {γ : ℝ → EulerSpace3} (hClosed : γ a = γ b)
    (hγ : ∀ s ∈ [[a, b]], DifferentiableAt ℝ γ s)
    (hφ : ∀ s ∈ [[a, b]], DifferentiableAt ℝ φ (t, γ s))
    (hGrad : ∀ s ∈ [[a, b]], ∀ i, components u i (t, γ s) = grad φ i (t, γ s))
    (hInt : IntervalIntegrable (fun s => ⟪u (t, γ s), deriv γ s⟫_ℝ) volume a b) :
    spatialCirculation u t γ a b = 0 := by
  rw [spatialCirculation_exact_eq_sub hγ hφ hGrad hInt, hClosed, sub_self]

/-- Cohomological obstruction: a velocity field with a nonzero circulation period around a
closed `C¹` loop cannot admit a global `C¹` scalar potential along that loop. -/
theorem no_global_potential_of_nonzero_period {u : SpaceTime → EulerSpace3}
    {t a b : ℝ} {γ : ℝ → EulerSpace3} (hClosed : γ a = γ b)
    (hγ : ∀ s ∈ [[a, b]], DifferentiableAt ℝ γ s)
    (hInt : IntervalIntegrable (fun s => ⟪u (t, γ s), deriv γ s⟫_ℝ) volume a b)
    (hPer : spatialCirculation u t γ a b ≠ 0) :
    ¬ ∃ φ : ScalarField,
      (∀ s ∈ [[a, b]], DifferentiableAt ℝ φ (t, γ s)) ∧
      (∀ s ∈ [[a, b]], ∀ i, components u i (t, γ s) = grad φ i (t, γ s)) := by
  rintro ⟨φ, hφ, hGrad⟩
  exact hPer (spatialCirculation_exact_closed_eq_zero hClosed hγ hφ hGrad hInt)

/-- Prescribing periods in a cohomology basis: a finite linear combination of harmonic
basis fields with dual periods `δ_{kj}` on generators `γ_j` achieves the prescribed
period `Γ_j` on each generator. -/
theorem cohomology_period_linearity {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (Γ : ι → ℝ) (basis : ι → SpaceTime → EulerSpace3) (t a b : ℝ)
    (γ : ι → ℝ → EulerSpace3) (j : ι) (hj : j ∈ s)
    (hInt : ∀ k ∈ s, IntervalIntegrable (fun r => ⟪basis k (t, γ j r), deriv (γ j) r⟫_ℝ) volume a b)
    (hDual : ∀ k ∈ s, spatialCirculation (basis k) t (γ j) a b = if k = j then 1 else 0) :
    spatialCirculation (fun q => ∑ k ∈ s, Γ k • basis k q) t (γ j) a b = Γ j := by
  unfold spatialCirculation at hDual ⊢
  have hIntegrand : (fun r => ⟪∑ k ∈ s, Γ k • basis k (t, γ j r), deriv (γ j) r⟫_ℝ) =
      fun r => ∑ k ∈ s, Γ k * ⟪basis k (t, γ j r), deriv (γ j) r⟫_ℝ := by
    funext r
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left]
  rw [hIntegrand, intervalIntegral.integral_finsetSum]
  · calc
      (∑ k ∈ s, ∫ r in a..b, Γ k * ⟪basis k (t, γ j r), deriv (γ j) r⟫_ℝ)
          = ∑ k ∈ s, Γ k * (∫ r in a..b, ⟪basis k (t, γ j r), deriv (γ j) r⟫_ℝ) := by
            refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
      _ = ∑ k ∈ s, Γ k * (if k = j then 1 else 0) := by
            refine Finset.sum_congr rfl fun k hk => by rw [hDual k hk]
      _ = ∑ k ∈ s, if k = j then Γ k else 0 := by
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      _ = Γ j := by simp [hj]
  · intro k hk
    exact (hInt k hk).const_mul (Γ k)

open MechanicalDimension in
/-- Link to T001: scalar potential and circulation share SI dimensions `m² s⁻¹`,
volumetric cut-surface flux has dimension `m³ s⁻¹`, and `ρ Γ Φ_cut` has SI energy
dimension `kg m² s⁻²`. -/
theorem exteriorHarmonic_dimensions :
    let ell := lengthDimension
    let circulation := ell * speed
    let volFlux := ell ^ (2 : ℕ) * speed
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    circulation / ell = speed ∧
      massDensity * circulation * volFlux = energy := by decide

end
end SST.FiniteCore
