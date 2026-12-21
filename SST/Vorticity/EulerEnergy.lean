import SST.Vorticity.Helicity
import SST.Constants.CanonV0836

namespace SST.EulerEnergy

open Filter MeasureTheory Set
open Helicity (SpaceTime ScalarField VectorField Coordinates directional timePartial
  timeDirection spaceDirection spacePartial components grad dot div fromCoordinates boxBoundaryFlux)
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

/-- Kinetic energy per unit mass. The Euler pressure is also per unit mass. -/
def density (u : SpaceTime → EulerSpace3) : ScalarField := fun q => ‖u q‖ ^ 2 / 2

/-- The specific kinetic energy flux includes advective energy and pressure work. -/
def flux (u : SpaceTime → EulerSpace3) (p : ScalarField) : VectorField :=
  fun i => (density u + p) * components u i

/-- Integrate the specific density over the fixed spatial region. -/
def total (u : SpaceTime → EulerSpace3) (region : Set Coordinates) (t : ℝ) : ℝ :=
  ∫ x in region, density u (t, fromCoordinates x)

theorem density_nonneg (u : SpaceTime → EulerSpace3) (q : SpaceTime) :
    0 ≤ density u q := by unfold density; positivity

theorem total_nonneg (u : SpaceTime → EulerSpace3) (region : Set Coordinates) (t : ℝ) :
    0 ≤ total u region t :=
  integral_nonneg fun x => density_nonneg u (t, fromCoordinates x)

private theorem directional_density {u : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hu : DifferentiableAt ℝ u q) (d : SpaceTime) :
    directional d (density u) q = ⟪u q, fderiv ℝ u q d⟫_ℝ := by
  have hsq := hu.hasFDerivAt.norm_sq
  change fderiv ℝ (fun x => ‖u x‖ ^ 2 / 2) q d = _
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const hsq.differentiableAt, hsq.fderiv]
  simp only [two_smul, smul_apply, smul_eq_mul, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  ring

private theorem spatial_directional (f : ScalarField) (q : SpaceTime) (v : EulerSpace3) :
    directional (0, v) f q = dot (grad f) (fun i _ => v i) q := by
  unfold directional dot grad
  rw [Helicity.spaceDirection_decomposition v]
  simp only [directional, map_add, map_smul, smul_eq_mul, Pi.mul_apply, Pi.add_apply]
  ring

theorem div_components_eq_trace {u : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hu : DifferentiableAt ℝ u q) :
    div (components u) q = LinearMap.trace ℝ EulerSpace3
      (fderiv ℝ (fun y => u (q.1, y)) q.2).toLinearMap := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hSpace (i : Fin 3) : (fderiv ℝ (fun y => u (q.1, y)) q.2 (e i)) i =
      spacePartial i (components u i) q := by
    let L : EulerSpace3 →L[ℝ] SpaceTime :=
      (0 : EulerSpace3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ EulerSpace3)
    have hLine : HasFDerivAt (fun y : EulerSpace3 => (q.1, y)) L q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hAt : HasFDerivAt u (fderiv ℝ u q) (q.1, q.2) := hu.hasFDerivAt
    have hSlice : fderiv ℝ (fun y => u (q.1, y)) q.2 = fderiv ℝ u q ∘L L :=
      (hAt.comp q.2 hLine).fderiv
    have hComp : fderiv ℝ (components u i) q = EuclideanSpace.proj i ∘L fderiv ℝ u q :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hu.hasFDerivAt).fderiv
    change (fderiv ℝ (fun y => u (q.1, y)) q.2 (e i)) i =
      fderiv ℝ (components u i) q (spaceDirection i)
    rw [hSlice, hComp]
    rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change div (components u) q =
    (fderiv ℝ (fun y => u (q.1, y)) q.2 (e 0)) 0 +
      (fderiv ℝ (fun y => u (q.1, y)) q.2 (e 1)) 1 +
      (fderiv ℝ (fun y => u (q.1, y)) q.2 (e 2)) 2
  rw [hSpace, hSpace, hSpace]
  rfl

private theorem density_smooth {u : SpaceTime → EulerSpace3} {q : SpaceTime}
    (hu : ContDiffAt ℝ 1 u q) : ContDiffAt ℝ 1 (density u) q :=
  (hu.norm_sq ℝ).div_const 2

private theorem flux_smooth {u : SpaceTime → EulerSpace3} {p : ScalarField} {q : SpaceTime}
    (hu : ContDiffAt ℝ 1 u q) (hp : ContDiffAt ℝ 1 p q) (i : Fin 3) :
    ContDiffAt ℝ 1 (flux u p i) q :=
  ((density_smooth hu).add hp).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q hu)

/-- T017 local balance under the C¹ unforced incompressible Euler hypotheses. -/
theorem local_balance {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {q : SpaceTime}
    (hTimes : IsOpen times) (hEuler : IncompressibleEulerOn u p times domain)
    (hq : q ∈ times ×ˢ domain) :
    timePartial (density u) q + div (flux u p) q = 0 := by
  have hNear := (hTimes.prod hEuler.domain_open).mem_nhds hq
  have hUS := hEuler.velocity_smooth.contDiffAt hNear
  have hu := hUS.differentiableAt one_ne_zero
  have hp := (hEuler.pressure_smooth.contDiffAt hNear).differentiableAt one_ne_zero
  have hd := (density_smooth hUS).differentiableAt one_ne_zero
  have hComp (i : Fin 3) : DifferentiableAt ℝ (components u i) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp q hu
  have hDiv : div (components u) q = 0 :=
    (div_components_eq_trace hu).trans (hEuler.divergence_free q.1 hq.1 q.2 hq.2)
  have hGrad : directional (0, u q) (density u + p) q =
      directional (0, u q) (density u) q + directional (0, u q) p q := by
    simp only [directional, fderiv_add hd hp, add_apply]
  have hAdv : directional (1, u q) (density u) q =
      timePartial (density u) q + directional (0, u q) (density u) q := by
    conv_lhs => rw [show (1, u q) = timeDirection + (0, u q) from by simp]
    exact map_add (fderiv ℝ (density u) q) _ _
  have hMom := hEuler.momentum q.1 hq.1 q.2 hq.2 (u q)
  rw [real_inner_comm] at hMom
  unfold flux
  rw [Helicity.div_mul (hd.add hp) hComp, hDiv, mul_zero, add_zero]
  change timePartial (density u) q + dot (grad (density u + p)) (fun i _ => u q i) q = 0
  rw [← spatial_directional, hGrad, ← add_assoc, ← hAdv, directional_density hu, hMom]
  exact neg_add_cancel _

/-- Flux of the relative kinetic energy of a perturbed velocity `u` against
the reference velocity `v`, with pressure difference `p-r`. -/
def relativeFlux (u v : SpaceTime → EulerSpace3) (p r : ScalarField) : VectorField :=
  fun i => density (u - v) * components u i + (p - r) * components (u - v) i

/-- The reference strain contribution to the relative energy balance. -/
def relativeProduction (u v : SpaceTime → EulerSpace3) (q : SpaceTime) : ℝ :=
  ⟪(u - v) q, fderiv ℝ v q (0, (u - v) q)⟫_ℝ

/-- Subtracting the two Euler momentum equations gives the balance of the
actual squared velocity error. The pressure term is entirely a divergence. -/
theorem relative_local_balance {u v : SpaceTime → EulerSpace3} {p r : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {q : SpaceTime}
    (hTimes : IsOpen times) (huEuler : IncompressibleEulerOn u p times domain)
    (hvEuler : IncompressibleEulerOn v r times domain) (hq : q ∈ times ×ˢ domain) :
    timePartial (density (u - v)) q + div (relativeFlux u v p r) q =
      -relativeProduction u v q := by
  have hNear := (hTimes.prod huEuler.domain_open).mem_nhds hq
  have huS := huEuler.velocity_smooth.contDiffAt hNear
  have hvS := hvEuler.velocity_smooth.contDiffAt hNear
  have hu := huS.differentiableAt one_ne_zero
  have hv := hvS.differentiableAt one_ne_zero
  have hw := hu.sub hv
  have he := (density_smooth (huS.sub hvS)).differentiableAt one_ne_zero
  have hP := ((huEuler.pressure_smooth.contDiffAt hNear).sub
    (hvEuler.pressure_smooth.contDiffAt hNear)).differentiableAt one_ne_zero
  have hField {a : SpaceTime → EulerSpace3} (ha : DifferentiableAt ℝ a q) (i : Fin 3) :
      DifferentiableAt ℝ (components a i) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp q ha
  have hDivU : div (components u) q = 0 :=
    (div_components_eq_trace hu).trans (huEuler.divergence_free q.1 hq.1 q.2 hq.2)
  have hDivV : div (components v) q = 0 :=
    (div_components_eq_trace hv).trans (hvEuler.divergence_free q.1 hq.1 q.2 hq.2)
  have hDivW : div (components (u - v)) q = 0 := by
    have hPart (i : Fin 3) :
        spacePartial i (components (u - v) i) q =
          spacePartial i (components u i) q - spacePartial i (components v i) q := by
      change fderiv ℝ (components u i - components v i) q (spaceDirection i) = _
      rw [fderiv_sub (hField hu i) (hField hv i)]
      rfl
    simp only [div, Pi.add_apply] at hDivU hDivV ⊢
    rw [hPart 0, hPart 1, hPart 2]
    linarith
  have hFlux : div (relativeFlux u v p r) q =
      directional (0, u q) (density (u - v)) q + directional (0, (u - v) q) (p - r) q := by
    have hParts (i : Fin 3) :
        spacePartial i ((density (u - v) * components u i) +
          ((p - r) * components (u - v) i)) q =
        spacePartial i (density (u - v) * components u i) q +
          spacePartial i ((p - r) * components (u - v) i) q := by
      let f : ScalarField := density (u - v) * components u i
      let g : ScalarField := (p - r) * components (u - v) i
      have hf : DifferentiableAt ℝ f q := he.mul (hField hu i)
      have hg : DifferentiableAt ℝ g q := hP.mul (hField hw i)
      exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (spaceDirection i)) (fderiv_add hf hg)
    have hSplit : div (relativeFlux u v p r) q =
        div (fun i => density (u - v) * components u i) q +
          div (fun i => (p - r) * components (u - v) i) q := by
      simp only [relativeFlux, div, Pi.add_apply, hParts]
      ring
    rw [hSplit, Helicity.div_mul (f := density (u - v)) (v := components u) he (hField hu),
      Helicity.div_mul (f := p - r) (v := components (u - v)) hP (hField hw),
      hDivU, hDivW, mul_zero, mul_zero, add_zero, add_zero, spatial_directional, spatial_directional]
    rfl
  have hAdv : directional (1, u q) (density (u - v)) q =
      timePartial (density (u - v)) q + directional (0, u q) (density (u - v)) q := by
    conv_lhs => rw [show (1, u q) = timeDirection + (0, u q) from by simp]
    exact map_add (fderiv ℝ (density (u - v)) q) _ _
  have hDv : fderiv ℝ v q (1, u q) =
      fderiv ℝ v q (1, v q) + fderiv ℝ v q (0, (u - v) q) := by
    rw [← map_add]
    congr 1
    apply Prod.ext
    · simp
    · change u q = v q + (u q - v q)
      abel
  have hMomU := huEuler.momentum q.1 hq.1 q.2 hq.2 ((u - v) q)
  have hMomV := hvEuler.momentum q.1 hq.1 q.2 hq.2 ((u - v) q)
  rw [real_inner_comm] at hMomU hMomV
  rw [hFlux, ← add_assoc, ← hAdv, directional_density hw]
  unfold directional relativeProduction
  rw [fderiv_sub hu hv, fderiv_sub
    (huEuler.pressure_smooth.contDiffAt hNear).differentiableAt_one
    (hvEuler.pressure_smooth.contDiffAt hNear).differentiableAt_one]
  simp only [sub_apply, hDv, inner_sub_right, inner_add_right]
  rw [hMomU, hMomV]
  ring

/-- On any fixed compact region, the energy derivative equals the negative
volume integral of the energy flux divergence. -/
theorem hasDerivAt_total {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates} {t : ℝ}
    (hTimes : IsOpen times) (hEuler : IncompressibleEulerOn u p times domain)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (ht : t ∈ times) :
    HasDerivAt (total u region) (-(∫ x in region, div (flux u p) (t, fromCoordinates x))) t := by
  have hSmooth : ContDiffOn ℝ 1 (density u) (times ×ˢ domain) := by
    intro q hq
    exact (density_smooth
      (hEuler.velocity_smooth.contDiffAt ((hTimes.prod hEuler.domain_open).mem_nhds hq))
      ).contDiffWithinAt
  have hDeriv := Helicity.integral_time_derivative hTimes hEuler.domain_open ht hRegion hInside hSmooth
  have hIntegral : (∫ x in region, timePartial (density u) (t, fromCoordinates x)) =
      -(∫ x in region, div (flux u p) (t, fromCoordinates x)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun hRegion.measurableSet
    intro x hx
    exact eq_neg_of_add_eq_zero_left
      (local_balance hTimes hEuler (q := (t, fromCoordinates x)) ⟨ht, hInside x hx⟩)
  rwa [hIntegral] at hDeriv

theorem conserved_of_zero_integrated_divergence {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {region : Set Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, fromCoordinates x ∈ domain)
    (hBoundary : ∀ t ∈ times, (∫ x in region, div (flux u p) (t, fromCoordinates x)) = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    total u region t₁ = total u region t₀ := by
  have hDeriv (t : ℝ) (ht : t ∈ times) : HasDerivAt (total u region) 0 t := by
    simpa only [hBoundary t ht, neg_zero] using
      hasDerivAt_total hTimes hEuler hRegion hInside ht
  exact hTimes.is_const_of_deriv_eq_zero hConnected
    (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDeriv t ht).deriv) ht₁ ht₀

/-- On a closed Cartesian box, the derivative equals minus the outward energy flux. -/
theorem hasDerivAt_total_box {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Coordinates} {t : ℝ}
    (hTimes : IsOpen times) (hEuler : IncompressibleEulerOn u p times domain)
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain) (ht : t ∈ times) :
    HasDerivAt (total u (Icc a b)) (-boxBoundaryFlux (flux u p) a b t) t := by
  have h := hasDerivAt_total hTimes hEuler isCompact_Icc hInside ht
  have hF (x : Coordinates) (hx : x ∈ Icc a b) (i : Fin 3) :
      ContDiffAt ℝ 1 (flux u p i) (t, fromCoordinates x) := by
    have hMem := (hTimes.prod hEuler.domain_open).mem_nhds
      (show (t, fromCoordinates x) ∈ times ×ˢ domain from ⟨ht, hInside x hx⟩)
    exact flux_smooth (hEuler.velocity_smooth.contDiffAt hMem)
      (hEuler.pressure_smooth.contDiffAt hMem) i
  rwa [← Helicity.integral_div_eq_boxBoundaryFlux hab hF]

/-- T017 conservation on a Cartesian box with zero net outward energy flux. -/
theorem conserved_on_box {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain)
    (hBoundary : ∀ t ∈ times, boxBoundaryFlux (flux u p) a b t = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    total u (Icc a b) t₁ = total u (Icc a b) t₀ := by
  apply conserved_of_zero_integrated_divergence hTimes hConnected hEuler isCompact_Icc hInside
    _ ht₀ ht₁
  intro t ht
  have h₁ := hasDerivAt_total hTimes hEuler isCompact_Icc hInside ht
  have h₂ := hasDerivAt_total_box hTimes hEuler hab hInside ht
  exact neg_injective ((h₁.unique h₂).trans (congrArg Neg.neg (hBoundary t ht)))

/-- On an impermeable wall the advective and pressure-work fluxes both vanish. -/
theorem flux_eq_zero_of_tangent {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {i : Fin 3} {q : SpaceTime} (hu : components u i q = 0) : flux u p i q = 0 := by
  simp [flux, hu]

theorem boxBoundaryFlux_eq_zero_of_impermeable {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {a b : Coordinates} {t : ℝ}
    (hWall : ∀ i : Fin 3, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ∀ s ∈ ({a i, b i} : Set ℝ), components u i (t, fromCoordinates (i.insertNth s y)) = 0) :
    boxBoundaryFlux (flux u p) a b t = 0 := by
  apply Helicity.boxBoundaryFlux_eq_zero_of_matching_faces
  intro i y hy
  rw [flux_eq_zero_of_tangent (hWall i y hy (b i) (by simp)),
    flux_eq_zero_of_tangent (hWall i y hy (a i) (by simp))]

/-- Equal periodic flux values cancel on opposing faces. -/
theorem boxBoundaryFlux_eq_zero_of_periodic {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {a b : Coordinates} {t : ℝ}
    (hVelocity : ∀ i : Fin 3, ∀ q : SpaceTime,
      u (q + (0, fromCoordinates (Pi.single i (b i - a i)))) = u q)
    (hPressure : ∀ i : Fin 3, ∀ q : SpaceTime,
      p (q + (0, fromCoordinates (Pi.single i (b i - a i)))) = p q) :
    boxBoundaryFlux (flux u p) a b t = 0 := by
  apply Helicity.boxBoundaryFlux_eq_zero_of_matching_faces
  intro i y _
  rw [← Helicity.boxFace_translate a b t i y]
  simp only [flux, density, components, Pi.mul_apply, Pi.add_apply, hVelocity, hPressure]

theorem conserved_on_impermeable_box {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain)
    (hWall : ∀ t ∈ times, ∀ i : Fin 3, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ∀ s ∈ ({a i, b i} : Set ℝ), components u i (t, fromCoordinates (i.insertNth s y)) = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    total u (Icc a b) t₁ = total u (Icc a b) t₀ :=
  conserved_on_box hTimes hConnected hEuler hab hInside
    (fun t ht => boxBoundaryFlux_eq_zero_of_impermeable (hWall t ht)) ht₀ ht₁

theorem conserved_on_periodic_box {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain)
    (hVelocity : ∀ i : Fin 3, ∀ q : SpaceTime,
      u (q + (0, fromCoordinates (Pi.single i (b i - a i)))) = u q)
    (hPressure : ∀ i : Fin 3, ∀ q : SpaceTime,
      p (q + (0, fromCoordinates (Pi.single i (b i - a i)))) = p q)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    total u (Icc a b) t₁ = total u (Icc a b) t₀ :=
  conserved_on_box hTimes hConnected hEuler hab hInside
    (fun _ _ => boxBoundaryFlux_eq_zero_of_periodic hVelocity hPressure) ht₀ ht₁

/-- Constant substrate mass density converts normalized total energy to physical energy. -/
theorem integral_constDensity_mul (ρ : ℝ) (u : SpaceTime → EulerSpace3)
    (region : Set Coordinates) (t : ℝ) :
    (∫ x in region, ρ * density u (t, fromCoordinates x)) = ρ * total u region t := by
  rw [integral_const_mul, total]

/-- T001 units for the specific density, specific flux, normalized box integral,
and physical energy after multiplication by constant substrate density. -/
theorem dimensions :
    let v := CanonV0836.dimensionOf .swirlSpeed
    let r := CanonV0836.dimensionOf .hornRadius
    let ρ := CanonV0836.dimensionOf .substrateDensity
    (v ^ (2 : ℕ)).exponents = [0, 2, -2, 0, 0, 0, 0] ∧
      (v ^ (2 : ℕ) * v).exponents = [0, 3, -3, 0, 0, 0, 0] ∧
      (v ^ (2 : ℕ) * r ^ (3 : ℕ)).exponents = [0, 5, -2, 0, 0, 0, 0] ∧
      (ρ * (v ^ (2 : ℕ) * r ^ (3 : ℕ))).exponents = [1, 2, -2, 0, 0, 0, 0] := by decide

/-- T009, T010 and T017 hold for the same Euler field on the box under their
respective material-loop and zero-flux conditions. -/
theorem conserved_with_helicity_and_circulation {u : SpaceTime → EulerSpace3} {p : ScalarField}
    {γ : ℝ × ℝ → EulerSpace3} {times labels : Set ℝ} {domain : Set EulerSpace3}
    {a b : Coordinates} {l₀ l₁ t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hu : ContDiffOn ℝ 2 u (times ×ˢ domain)) (hp : ContDiffOn ℝ 2 p (times ×ˢ domain))
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, fromCoordinates x ∈ domain)
    (hEnergy : ∀ t ∈ times, boxBoundaryFlux (flux u p) a b t = 0)
    (hHelicity : ∀ t ∈ times, boxBoundaryFlux (Helicity.flux u p) a b t = 0)
    (hLoop : SmoothMaterialLoop u γ times domain labels l₀ l₁)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    total u (Icc a b) t₁ = total u (Icc a b) t₀ ∧
      Helicity.total u (Icc a b) t₁ = Helicity.total u (Icc a b) t₀ ∧
      circulationAlong (fun x => u (t₁, x)) (fun s => γ (t₁, s)) l₀ l₁ =
        circulationAlong (fun x => u (t₀, x)) (fun s => γ (t₀, s)) l₀ l₁ :=
  ⟨conserved_on_box hTimes hConnected hEuler hab hInside hEnergy ht₀ ht₁,
    Helicity.conserved_on_box hTimes hConnected hEuler hu hp hab hInside hHelicity ht₀ ht₁,
    kelvin_circulation hTimes hConnected hEuler hLoop ht₀ ht₁⟩

end
end SST.EulerEnergy
