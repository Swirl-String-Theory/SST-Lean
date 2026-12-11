import SST.Vorticity.FilamentLinking

namespace SST.ThinTube

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

noncomputable section

abbrev Velocity := Helicity.SpaceTime → Space

def vorticity (u : Velocity) (q : Helicity.SpaceTime) : Space :=
  Helicity.fromCoordinates (fun i => Helicity.curl (Helicity.components u) i q)

def mixedHelicity (u v : Velocity) (region : Set Helicity.Coordinates) (t : ℝ) : ℝ :=
  ∫ x in region, ⟪u (t, Helicity.fromCoordinates x), vorticity v (t, Helicity.fromCoordinates x)⟫_ℝ

private theorem density_eq (u : Velocity) (q : Helicity.SpaceTime) :
    Helicity.density u q = ⟪u q, vorticity u q⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [Helicity.density, Helicity.dot, Helicity.components, vorticity, Helicity.fromCoordinates,
    mul_comm]

private theorem total_eq_mixed (u : Velocity) (region : Set Helicity.Coordinates) (t : ℝ) :
    Helicity.total u region t = mixedHelicity u u region t := by
  simp only [Helicity.total, mixedHelicity, density_eq]

private theorem vorticity_add {u v : Velocity} {q : Helicity.SpaceTime}
    (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q) :
    vorticity (u + v) q = vorticity u q + vorticity v q := by
  have hPart (i j : Fin 3) : Helicity.spacePartial i (Helicity.components (u + v) j) q =
      Helicity.spacePartial i (Helicity.components u j) q +
        Helicity.spacePartial i (Helicity.components v j) q := by
    change Helicity.directional (Helicity.spaceDirection i)
      ((Helicity.components u j) + (Helicity.components v j)) q = _
    have hU : DifferentiableAt ℝ (Helicity.components u j) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp q hu
    have hV : DifferentiableAt ℝ (Helicity.components v j) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp q hv
    simp only [Helicity.directional, fderiv_add hU hV, add_apply]
  have hAdd (i j k l : Fin 3) :
      Helicity.spacePartial i (Helicity.components (u + v) j) q -
        Helicity.spacePartial k (Helicity.components (u + v) l) q =
      (Helicity.spacePartial i (Helicity.components u j) q -
        Helicity.spacePartial k (Helicity.components u l) q) +
      (Helicity.spacePartial i (Helicity.components v j) q -
        Helicity.spacePartial k (Helicity.components v l) q) := by
    rw [hPart, hPart]
    ring
  rw [vorticity, vorticity, vorticity, ← map_add]
  congr 1
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact hAdd 1 2 2 1
  · exact hAdd 2 0 0 2
  · exact hAdd 0 1 1 0

private theorem continuousAt_vorticity {v : Velocity} {q : Helicity.SpaceTime}
    (h : ContDiffAt ℝ 1 v q) : ContinuousAt (vorticity v) q := by
  refine Helicity.fromCoordinates.continuous.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  have hPart (i j : Fin 3) : ContinuousAt (Helicity.spacePartial i (Helicity.components v j)) q := by
    have hComp : ContDiffAt ℝ 1 (Helicity.components v j) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp q h
    exact (hComp.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact (hPart 1 2).sub (hPart 2 1)
  · exact (hPart 2 0).sub (hPart 0 2)
  · exact (hPart 0 1).sub (hPart 1 0)

private theorem integrable_pairing {u v : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    (hRegion : IsCompact region)
    (hu : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, Helicity.fromCoordinates x))
    (hv : ∀ x ∈ region, ContDiffAt ℝ 1 v (t, Helicity.fromCoordinates x)) :
    IntegrableOn (fun x =>
      ⟪u (t, Helicity.fromCoordinates x), vorticity v (t, Helicity.fromCoordinates x)⟫_ℝ) region := by
  refine ContinuousOn.integrableOn_compact hRegion ?_
  intro x hx
  let lift (y : Helicity.Coordinates) : Helicity.SpaceTime := (t, Helicity.fromCoordinates y)
  have hLift : ContinuousAt lift x :=
    (continuous_const.prodMk Helicity.fromCoordinates.continuous).continuousAt
  have hPair : ContinuousAt (fun q => ⟪u q, vorticity v q⟫_ℝ) (lift x) :=
    (hu x hx).continuousAt.inner (continuousAt_vorticity (hv x hx))
  exact (hPair.comp hLift).continuousWithinAt

/-- Polarization of the kinetic helicity from T010 into two self and two mixed terms. -/
theorem total_add {u v : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    (hRegion : IsCompact region)
    (hu : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, Helicity.fromCoordinates x))
    (hv : ∀ x ∈ region, ContDiffAt ℝ 1 v (t, Helicity.fromCoordinates x)) :
    Helicity.total (u + v) region t = Helicity.total u region t + Helicity.total v region t +
      (mixedHelicity u v region t + mixedHelicity v u region t) := by
  rw [total_eq_mixed, total_eq_mixed u, total_eq_mixed v]
  unfold mixedHelicity
  let pair (f g : Velocity) (x : Helicity.Coordinates) :=
    ⟪f (t, Helicity.fromCoordinates x), vorticity g (t, Helicity.fromCoordinates x)⟫_ℝ
  have hPair (x : Helicity.Coordinates) (hx : x ∈ region) : pair (u + v) (u + v) x =
      (pair u u + pair v v + (pair u v + pair v u)) x := by
    simp only [pair, Pi.add_apply, vorticity_add ((hu x hx).differentiableAt one_ne_zero)
      ((hv x hx).differentiableAt one_ne_zero), inner_add_left, inner_add_right]
    abel
  change (∫ x in region, pair (u + v) (u + v) x) = _
  have hUU : IntegrableOn (pair u u) region := integrable_pairing hRegion hu hu
  have hVV : IntegrableOn (pair v v) region := integrable_pairing hRegion hv hv
  have hUV : IntegrableOn (pair u v) region := integrable_pairing hRegion hu hv
  have hVU : IntegrableOn (pair v u) region := integrable_pairing hRegion hv hu
  rw [setIntegral_congr_fun hRegion.measurableSet hPair]
  let μ : Measure Helicity.Coordinates := volume.restrict region
  have hSum := integral_add' (μ := μ) (f := pair u u + pair v v) (g := pair u v + pair v u)
    (hUU.add hVV) (hUV.add hVU)
  exact hSum.trans (congrArg₂ (· + ·)
    (integral_add' (μ := μ) hUU hVV) (integral_add' (μ := μ) hUV hVU))

/-- Representation of the Eulerian vorticity as the vector measure of a strand ensemble,
with circulation `Γ` as its signed strength. This is a hypothesis on a realization. -/
def RepresentsCurrent (v : Velocity) (region : Set Helicity.Coordinates) (t : ℝ)
    (T : Tube) (P : Profile) (Γ ε : ℝ) : Prop :=
  ∀ F : Space → Space, Measurable F →
    (∫ x in region, ⟪F (Helicity.fromCoordinates x), vorticity v (t, Helicity.fromCoordinates x)⟫_ℝ) =
      Γ * ∫ z, ⟪F (T.position ε z), T.tangent ε z⟫_ℝ ∂P.samples

/-- The two current representations and the off-support free-space Biot–Savart laws used to
identify the mixed Eulerian helicities. Regularization and boundary compatibility enter here. -/
structure PairRealization (u v : Velocity) (region : Set Helicity.Coordinates) (t : ℝ)
    (T U : Tube) (P Q : Profile) (Γ₁ Γ₂ ε : ℝ) : Prop where
  smooth_left : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, Helicity.fromCoordinates x)
  smooth_right : ∀ x ∈ region, ContDiffAt ℝ 1 v (t, Helicity.fromCoordinates x)
  measurable_left : Measurable (fun x => u (t, x))
  measurable_right : Measurable (fun x => v (t, x))
  current_left : RepresentsCurrent u region t T P Γ₁ ε
  current_right : RepresentsCurrent v region t U Q Γ₂ ε
  induced_left : ∀ b ∈ sampleSet,
    u (t, U.position ε b) = inducedVelocity T P Γ₁ ε (U.position ε b)
  induced_right : ∀ a ∈ sampleSet,
    v (t, T.position ε a) = inducedVelocity U Q Γ₂ ε (T.position ε a)

private theorem mixed_eq_interaction {u v : Velocity} {t : ℝ} {region : Set Helicity.Coordinates}
    {T U : Tube} {P Q : Profile} {Γ₁ Γ₂ δ ε : ℝ}
    (h : Separated T.core U.core δ) (hε : |ε| ≤ δ / 4)
    (hMeas : Measurable (fun x => u (t, x))) (hCurrent : RepresentsCurrent v region t U Q Γ₂ ε)
    (hInduced : ∀ b ∈ sampleSet, u (t, U.position ε b) = inducedVelocity T P Γ₁ ε (U.position ε b)) :
    mixedHelicity u v region t = Γ₁ * Γ₂ * interaction T U P Q ε := by
  rw [mixedHelicity, hCurrent _ hMeas]
  have hEq : (∫ b, ⟪u (t, U.position ε b), U.tangent ε b⟫_ℝ ∂Q.samples) =
      ∫ b, ⟪inducedVelocity T P Γ₁ ε (U.position ε b), U.tangent ε b⟫_ℝ ∂Q.samples := by
    apply integral_congr_ae
    filter_upwards [Q.ae_mem_sampleSet] with b hb
    rw [hInduced b hb]
  rw [hEq, inducedVelocity_pairing P Q Γ₁ h hε]
  ring

/-- Twice the ordered contribution is the mutual part of the full two-tube helicity. -/
def linkageTerm (Γ₁ Γ₂ L : ℝ) : ℝ := 2 * Γ₁ * Γ₂ * L

theorem mutualHelicity_eq {u v : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    {T U : Tube} {P Q : Profile} {Γ₁ Γ₂ δ ε : ℝ}
    (h : Separated T.core U.core δ) (hε : |ε| ≤ δ / 4)
    (hPair : PairRealization u v region t T U P Q Γ₁ Γ₂ ε) :
    mixedHelicity u v region t + mixedHelicity v u region t =
      linkageTerm Γ₁ Γ₂ (interaction T U P Q ε) := by
  rw [mixed_eq_interaction h hε hPair.measurable_left hPair.current_right hPair.induced_left,
    mixed_eq_interaction h.symm hε hPair.measurable_right hPair.current_left hPair.induced_right,
    ← interaction_swap T U P Q ε]
  unfold linkageTerm
  ring

theorem total_eq_self_add_mutual {u v : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    {T U : Tube} {P Q : Profile} {Γ₁ Γ₂ δ ε : ℝ}
    (hRegion : IsCompact region) (h : Separated T.core U.core δ) (hε : |ε| ≤ δ / 4)
    (hPair : PairRealization u v region t T U P Q Γ₁ Γ₂ ε) :
    Helicity.total (u + v) region t = Helicity.total u region t + Helicity.total v region t +
      linkageTerm Γ₁ Γ₂ (interaction T U P Q ε) := by
  rw [total_add hRegion hPair.smooth_left hPair.smooth_right, mutualHelicity_eq h hε hPair]

private theorem eventually_small_thickness {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |ε| ≤ δ / 4 := by
  have hNear : ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Metric.closedBall (0 : ℝ) (δ / 4) :=
    Metric.closedBall_mem_nhds _ (by positivity)
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with ε he
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using he

/-- T011. For the mutual helicity the thin-core limit is `2 Γ₁ Γ₂` times the
Gauss linking integral, regardless of the limits of the two self terms. -/
theorem tendsto_mutualHelicity {u v : ℝ → Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    {T U : Tube} {P Q : Profile} {Γ₁ Γ₂ δ : ℝ} (h : Separated T.core U.core δ)
    (hPair : ∀ᶠ ε in 𝓝[>] 0, PairRealization (u ε) (v ε) region t T U P Q Γ₁ Γ₂ ε) :
    Tendsto (fun ε => mixedHelicity (u ε) (v ε) region t + mixedHelicity (v ε) (u ε) region t)
      (𝓝[>] 0) (𝓝 (linkageTerm Γ₁ Γ₂ (gaussLinking T.core U.core))) := by
  have hLimit : Tendsto (interaction T U P Q) (𝓝[>] 0) (𝓝 (gaussLinking T.core U.core)) :=
    (tendsto_interaction P Q h).mono_left nhdsWithin_le_nhds
  refine (tendsto_const_nhds.mul hLimit : Tendsto (fun ε => linkageTerm Γ₁ Γ₂ (interaction T U P Q ε))
    _ _).congr' ?_
  filter_upwards [hPair, eventually_small_thickness h.1] with ε hε hSmall
  exact (mutualHelicity_eq h hSmall hε).symm

/-- A separately identified signed integer linking number can be used in the limit formula. -/
theorem tendsto_mutualHelicity_of_linkingNumber {u v : ℝ → Velocity}
    {region : Set Helicity.Coordinates} {t : ℝ} {T U : Tube} {P Q : Profile}
    {Γ₁ Γ₂ δ : ℝ} {L : ℤ} (h : Separated T.core U.core δ)
    (hPair : ∀ᶠ ε in 𝓝[>] 0, PairRealization (u ε) (v ε) region t T U P Q Γ₁ Γ₂ ε)
    (hLink : gaussLinking T.core U.core = (L : ℝ)) :
    Tendsto (fun ε => mixedHelicity (u ε) (v ε) region t + mixedHelicity (v ε) (u ε) region t)
      (𝓝[>] 0) (𝓝 (linkageTerm Γ₁ Γ₂ L)) := by
  simpa only [hLink] using tendsto_mutualHelicity h hPair

/-- Self-helicity contributes additively. Setting both self limits to zero gives the usual
two-tube formula for total helicity. -/
theorem tendsto_totalHelicity {u v : ℝ → Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
    {T U : Tube} {P Q : Profile} {Γ₁ Γ₂ δ S₁ S₂ : ℝ}
    (hRegion : IsCompact region) (h : Separated T.core U.core δ)
    (hPair : ∀ᶠ ε in 𝓝[>] 0, PairRealization (u ε) (v ε) region t T U P Q Γ₁ Γ₂ ε)
    (hSelf₁ : Tendsto (fun ε => Helicity.total (u ε) region t) (𝓝[>] 0) (𝓝 S₁))
    (hSelf₂ : Tendsto (fun ε => Helicity.total (v ε) region t) (𝓝[>] 0) (𝓝 S₂)) :
    Tendsto (fun ε => Helicity.total (u ε + v ε) region t) (𝓝[>] 0)
      (𝓝 (S₁ + S₂ + linkageTerm Γ₁ Γ₂ (gaussLinking T.core U.core))) := by
  refine ((hSelf₁.add hSelf₂).add (tendsto_mutualHelicity h hPair)).congr' ?_
  filter_upwards [hPair] with ε hε
  exact (total_add hRegion hε.smooth_left hε.smooth_right).symm

/-- The full two-tube helicity tends to `2 Γ₁ Γ₂ L` when both self contributions vanish. -/
theorem tendsto_totalHelicity_of_zero_self {u v : ℝ → Velocity}
    {region : Set Helicity.Coordinates} {t : ℝ} {T U : Tube} {P Q : Profile}
    {Γ₁ Γ₂ δ : ℝ} {L : ℤ} (hRegion : IsCompact region)
    (h : Separated T.core U.core δ)
    (hPair : ∀ᶠ ε in 𝓝[>] 0, PairRealization (u ε) (v ε) region t T U P Q Γ₁ Γ₂ ε)
    (hSelf₁ : Tendsto (fun ε => Helicity.total (u ε) region t) (𝓝[>] 0) (𝓝 0))
    (hSelf₂ : Tendsto (fun ε => Helicity.total (v ε) region t) (𝓝[>] 0) (𝓝 0))
    (hLink : gaussLinking T.core U.core = (L : ℝ)) :
    Tendsto (fun ε => Helicity.total (u ε + v ε) region t) (𝓝[>] 0)
      (𝓝 (linkageTerm Γ₁ Γ₂ L)) := by
  simpa only [hLink, zero_add] using tendsto_totalHelicity hRegion h hPair hSelf₁ hSelf₂

/-- T002 supplies the signed strength if each chosen circulation contour is a circle with
constant tangential velocity. The contours may be different from the tube axes. -/
theorem linkageTerm_of_circles (u v : ℂ → ℂ) (c₁ c₂ : ℂ) {r₁ r₂ v₁ v₂ L : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      u (circleMap c₁ r₁ s) = v₁ • circleUnitTangent c₁ r₁ s)
    (h₂ : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      v (circleMap c₂ r₂ s) = v₂ • circleUnitTangent c₂ r₂ s) :
    linkageTerm (circulationAlong u (circleMap c₁ r₁) 0 (2 * Real.pi))
      (circulationAlong v (circleMap c₂ r₂) 0 (2 * Real.pi)) L =
      8 * Real.pi ^ 2 * r₁ * r₂ * v₁ * v₂ * L := by
  rw [circulation_circle_of_constant_tangent u c₁ hr₁ h₁,
    circulation_circle_of_constant_tangent v c₂ hr₂ h₂]
  unfold linkageTerm
  ring

/-- T009 preserves the two strengths measured on material contours. With the same linking
number, their mutual linkage contribution is preserved. -/
theorem linkageTerm_of_material_loops {u : Velocity} {p : Helicity.ScalarField}
    {γ₁ γ₂ : ℝ × ℝ → Space} {times labels₁ labels₂ : Set ℝ} {domain : Set Space}
    {a₁ b₁ a₂ b₂ t₀ t₁ L₀ L₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hEuler : IncompressibleEulerOn u p times domain)
    (hLoop₁ : SmoothMaterialLoop u γ₁ times domain labels₁ a₁ b₁)
    (hLoop₂ : SmoothMaterialLoop u γ₂ times domain labels₂ a₂ b₂)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) (hLink : L₁ = L₀) :
    linkageTerm (circulationAlong (fun x => u (t₁, x)) (fun s => γ₁ (t₁, s)) a₁ b₁)
        (circulationAlong (fun x => u (t₁, x)) (fun s => γ₂ (t₁, s)) a₂ b₂) L₁ =
      linkageTerm (circulationAlong (fun x => u (t₀, x)) (fun s => γ₁ (t₀, s)) a₁ b₁)
        (circulationAlong (fun x => u (t₀, x)) (fun s => γ₂ (t₀, s)) a₂ b₂) L₀ := by
  rw [kelvin_circulation hTimes hConnected hEuler hLoop₁ ht₀ ht₁,
    kelvin_circulation hTimes hConnected hEuler hLoop₂ ht₀ ht₁, hLink]

/-- T010 preserves smooth helicity before taking the thin-core limit. If this holds for
all sufficiently small regularizations then their two time-slice helicity limits coincide. -/
theorem totalHelicity_limits_eq_of_euler {u : ℝ → Velocity} {p : ℝ → Helicity.ScalarField}
    {times : Set ℝ} {domain : Set Space} {region : Set Helicity.Coordinates}
    {t₀ t₁ H₀ H₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times)
    (hRegion : IsCompact region) (hInside : ∀ x ∈ region, Helicity.fromCoordinates x ∈ domain)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times)
    (hEuler : ∀ᶠ ε in 𝓝[>] 0, IncompressibleEulerOn (u ε) (p ε) times domain ∧
      ContDiffOn ℝ 2 (u ε) (times ×ˢ domain) ∧ ContDiffOn ℝ 2 (p ε) (times ×ˢ domain) ∧
      ∀ t ∈ times, (∫ x in region, Helicity.div (Helicity.flux (u ε) (p ε))
        (t, Helicity.fromCoordinates x)) = 0)
    (hLimit₀ : Tendsto (fun ε => Helicity.total (u ε) region t₀) (𝓝[>] 0) (𝓝 H₀))
    (hLimit₁ : Tendsto (fun ε => Helicity.total (u ε) region t₁) (𝓝[>] 0) (𝓝 H₁)) :
    H₁ = H₀ := by
  have hEq : (fun ε => Helicity.total (u ε) region t₀) =ᶠ[𝓝[>] 0]
      (fun ε => Helicity.total (u ε) region t₁) := by
    filter_upwards [hEuler] with ε hε
    exact (Helicity.conserved_of_zero_integrated_divergence hTimes hConnected hε.1 hε.2.1
      hε.2.2.1 hRegion hInside hε.2.2.2 ht₀ ht₁).symm
  exact tendsto_nhds_unique hLimit₁ (hLimit₀.congr' hEq)

end
end SST.ThinTube
