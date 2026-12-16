import SST.FiniteCore.BiotSavartVelocity

/-!
# RC8 Story 8 A6: Stokes circulation on the finite-core cross-sections

`circulation_polar_eq_curl_flux` is a polar Stokes identity on a flat disk
`c + r (cos θ N + sin θ B)`, `0 ≤ r ≤ a`, for any `C¹` field: the circulation around the boundary
circle equals the flux of the curl through `N × B`. The proof integrates the radial derivative
of the circulation integrand (FTC in `r`), splits it into an angular derivative (which integrates
to zero by periodicity after differentiating under the `r`-integral) and the curl density.

For the Ruban frame `B = T × N` one has `N × B = T`. Combined with A4 (`curl u = ω`) and the
RC7 V5 flux identity, the Biot–Savart velocity has circulation `Γ` around every normal
cross-section boundary (`velocity_boundary_circulation_eq_Gamma`).
-/

namespace SST.FiniteCore

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace Topology ContDiff Interval

noncomputable section

local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Direction `cos θ N + sin θ B` in the plane spanned by `N`, `B`. -/
def polarDir (N B : EulerSpace3) (θ : ℝ) : EulerSpace3 := Real.cos θ • N + Real.sin θ • B

/-- Angular derivative `-sin θ N + cos θ B` of `polarDir`. -/
def polarTan (N B : EulerSpace3) (θ : ℝ) : EulerSpace3 := (-Real.sin θ) • N + Real.cos θ • B

theorem hasDerivAt_polarDir (N B : EulerSpace3) (θ : ℝ) :
    HasDerivAt (polarDir N B) (polarTan N B θ) θ := by
  unfold polarDir polarTan
  exact (((Real.hasDerivAt_cos θ).smul_const N).add
    ((Real.hasDerivAt_sin θ).smul_const B)).congr_deriv (by rw [neg_smul])

theorem continuous_polarDir (N B : EulerSpace3) : Continuous (polarDir N B) := by
  unfold polarDir
  fun_prop

theorem continuous_polarTan (N B : EulerSpace3) : Continuous (polarTan N B) := by
  unfold polarTan
  fun_prop

theorem polarDir_two_pi (N B : EulerSpace3) : polarDir N B (2 * Real.pi) = polarDir N B 0 := by
  simp [polarDir]

theorem inner_coords (x y : EulerSpace3) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem cross_polarDir_polarTan (N B : EulerSpace3) (θ : ℝ) :
    ThinTube.cross (polarDir N B θ) (polarTan N B θ) = ThinTube.cross N B := by
  have h := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [cross_apply_zero, cross_apply_zero]
    simp only [polarDir, polarTan, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (N 1 * B 2 - N 2 * B 1) * h
  · simp only [Fin.mk_one, Fin.isValue]
    rw [cross_apply_one, cross_apply_one]
    simp only [polarDir, polarTan, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (N 2 * B 0 - N 0 * B 2) * h
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [cross_apply_two, cross_apply_two]
    simp only [polarDir, polarTan, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (N 0 * B 1 - N 1 * B 0) * h

/-- The alternating part of `Du` is the curl: `⟪Du a, b⟫ - ⟪Du b, a⟫ = ⟪curl u, a × b⟫`. -/
theorem inner_fderiv_sub_inner_fderiv {u : EulerSpace3 → EulerSpace3} {x : EulerSpace3}
    (hu : DifferentiableAt ℝ u x) (s : ℝ) (a b : EulerSpace3) :
    ⟪fderiv ℝ u x a, b⟫_ℝ - ⟪fderiv ℝ u x b, a⟫_ℝ =
      ⟪ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift u) (s, x),
        ThinTube.cross a b⟫_ℝ := by
  have hexp (v : EulerSpace3) : fderiv ℝ u x v =
      v 0 • fderiv ℝ u x (e3 0) + v 1 • fderiv ℝ u x (e3 1) + v 2 • fderiv ℝ u x (e3 2) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [Fin.sum_univ_three, map_add, map_smul]
  have hv0 : ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift u) (s, x) 0 =
      fderiv ℝ u x (e3 1) 2 - fderiv ℝ u x (e3 2) 1 := by
    simp only [ThinTube.vorticity, Helicity.fromCoordinates]
    simp [Helicity.curl, spacePartial_timeIndependentLift s hu]
  have hv1 : ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift u) (s, x) 1 =
      fderiv ℝ u x (e3 2) 0 - fderiv ℝ u x (e3 0) 2 := by
    simp only [ThinTube.vorticity, Helicity.fromCoordinates]
    simp [Helicity.curl, spacePartial_timeIndependentLift s hu]
  have hv2 : ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift u) (s, x) 2 =
      fderiv ℝ u x (e3 0) 1 - fderiv ℝ u x (e3 1) 0 := by
    simp only [ThinTube.vorticity, Helicity.fromCoordinates]
    simp [Helicity.curl, spacePartial_timeIndependentLift s hu]
  rw [inner_coords, inner_coords, inner_coords, hv0, hv1, hv2, cross_apply_zero, cross_apply_one,
    cross_apply_two, hexp a, hexp b]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring


/-- Point `c + r (cos θ N + sin θ B)` of the flat polar disk. -/
def polarPoint (c N B : EulerSpace3) (r θ : ℝ) : EulerSpace3 := c + r • polarDir N B θ

/-- Radial derivative of the circulation integrand `⟪u(P), r T⟫`. -/
def polarRadialDeriv (u : EulerSpace3 → EulerSpace3) (c N B : EulerSpace3) (θ r : ℝ) : ℝ :=
  ⟪fderiv ℝ u (polarPoint c N B r θ) (polarDir N B θ), r • polarTan N B θ⟫_ℝ +
    ⟪u (polarPoint c N B r θ), polarTan N B θ⟫_ℝ

/-- Radial component `⟪u(P), e(θ)⟫`, a `2π`-periodic function of `θ`. -/
def polarRadialComp (u : EulerSpace3 → EulerSpace3) (c N B : EulerSpace3) (θ r : ℝ) : ℝ :=
  ⟪u (polarPoint c N B r θ), polarDir N B θ⟫_ℝ

/-- Angular derivative of `polarRadialComp`. -/
def polarAngularDeriv (u : EulerSpace3 → EulerSpace3) (c N B : EulerSpace3) (θ r : ℝ) : ℝ :=
  ⟪u (polarPoint c N B r θ), polarTan N B θ⟫_ℝ +
    ⟪fderiv ℝ u (polarPoint c N B r θ) (r • polarTan N B θ), polarDir N B θ⟫_ℝ

/-- Curl density `r (⟪Du e, e'⟫ - ⟪Du e', e⟫)` in derivative form. -/
def polarCurlDensity (u : EulerSpace3 → EulerSpace3) (c N B : EulerSpace3) (θ r : ℝ) : ℝ :=
  r * (⟪fderiv ℝ u (polarPoint c N B r θ) (polarDir N B θ), polarTan N B θ⟫_ℝ -
    ⟪fderiv ℝ u (polarPoint c N B r θ) (polarTan N B θ), polarDir N B θ⟫_ℝ)

theorem continuous_polarPoint (c N B : EulerSpace3) :
    Continuous (fun q : ℝ × ℝ => polarPoint c N B q.1 q.2) :=
  continuous_const.add (continuous_fst.smul ((continuous_polarDir N B).comp continuous_snd))

theorem hasDerivAt_polarCirculand {u : EulerSpace3 → EulerSpace3} (hu : Differentiable ℝ u)
    (c N B : EulerSpace3) (θ r : ℝ) :
    HasDerivAt (fun r => ⟪u (polarPoint c N B r θ), r • polarTan N B θ⟫_ℝ)
      (polarRadialDeriv u c N B θ r) r := by
  have hPr : HasDerivAt (fun r => polarPoint c N B r θ) (polarDir N B θ) r :=
    (((hasDerivAt_id' r).smul_const (polarDir N B θ)).const_add c).congr_deriv (one_smul ℝ _)
  have hu' := (hu (polarPoint c N B r θ)).hasFDerivAt.comp_hasDerivAt r hPr
  have hT : HasDerivAt (fun r : ℝ => r • polarTan N B θ) (polarTan N B θ) r :=
    ((hasDerivAt_id' r).smul_const (polarTan N B θ)).congr_deriv (one_smul ℝ _)
  refine (hu'.inner ℝ hT).congr_deriv ?_
  simp only [polarRadialDeriv, Function.comp_apply]
  ring

theorem hasDerivAt_polarRadialComp {u : EulerSpace3 → EulerSpace3} (hu : Differentiable ℝ u)
    (c N B : EulerSpace3) (r θ : ℝ) :
    HasDerivAt (fun θ => polarRadialComp u c N B θ r) (polarAngularDeriv u c N B θ r) θ := by
  have hPθ : HasDerivAt (fun θ => polarPoint c N B r θ) (r • polarTan N B θ) θ :=
    ((hasDerivAt_polarDir N B θ).const_smul r).const_add c
  have hu' := (hu (polarPoint c N B r θ)).hasFDerivAt.comp_hasDerivAt θ hPθ
  refine (hu'.inner ℝ (hasDerivAt_polarDir N B θ)).congr_deriv ?_
  simp only [polarAngularDeriv, Function.comp_apply]

theorem polarRadialDeriv_eq (u : EulerSpace3 → EulerSpace3) (c N B : EulerSpace3) (θ r : ℝ) :
    polarRadialDeriv u c N B θ r =
      polarAngularDeriv u c N B θ r + polarCurlDensity u c N B θ r := by
  simp only [polarRadialDeriv, polarAngularDeriv, polarCurlDensity, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  ring

theorem polarCurlDensity_eq {u : EulerSpace3 → EulerSpace3} (hu : Differentiable ℝ u) (s : ℝ)
    (c N B : EulerSpace3) (θ r : ℝ) :
    polarCurlDensity u c N B θ r =
      ⟪ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift u) (s, polarPoint c N B r θ),
        ThinTube.cross N B⟫_ℝ * r := by
  have hK := inner_fderiv_sub_inner_fderiv (hu (polarPoint c N B r θ)) s
    (polarDir N B θ) (polarTan N B θ)
  rw [cross_polarDir_polarTan] at hK
  rw [polarCurlDensity, hK]
  ring

theorem continuous_polarRadialDeriv {u : EulerSpace3 → EulerSpace3} (hu : ContDiff ℝ 1 u)
    (c N B : EulerSpace3) : Continuous (Function.uncurry (polarRadialDeriv u c N B)) := by
  have hP : Continuous (fun q : ℝ × ℝ => polarPoint c N B q.2 q.1) :=
    (continuous_polarPoint c N B).comp continuous_swap
  have h1 : Continuous (fun q : ℝ × ℝ => fderiv ℝ u (polarPoint c N B q.2 q.1)) :=
    (hu.continuous_fderiv one_ne_zero).comp hP
  exact ((h1.clm_apply ((continuous_polarDir N B).comp continuous_fst)).inner
    (continuous_snd.smul ((continuous_polarTan N B).comp continuous_fst))).add
    ((hu.continuous.comp hP).inner ((continuous_polarTan N B).comp continuous_fst))

theorem continuous_polarAngularDeriv {u : EulerSpace3 → EulerSpace3} (hu : ContDiff ℝ 1 u)
    (c N B : EulerSpace3) : Continuous (Function.uncurry (polarAngularDeriv u c N B)) := by
  have hP : Continuous (fun q : ℝ × ℝ => polarPoint c N B q.2 q.1) :=
    (continuous_polarPoint c N B).comp continuous_swap
  have h1 : Continuous (fun q : ℝ × ℝ => fderiv ℝ u (polarPoint c N B q.2 q.1)) :=
    (hu.continuous_fderiv one_ne_zero).comp hP
  exact ((hu.continuous.comp hP).inner ((continuous_polarTan N B).comp continuous_fst)).add
    ((h1.clm_apply (continuous_snd.smul ((continuous_polarTan N B).comp continuous_fst))).inner
      ((continuous_polarDir N B).comp continuous_fst))

theorem continuous_polarRadialComp {u : EulerSpace3 → EulerSpace3} (hu : Continuous u)
    (c N B : EulerSpace3) : Continuous (Function.uncurry (polarRadialComp u c N B)) :=
  (hu.comp ((continuous_polarPoint c N B).comp continuous_swap)).inner
    ((continuous_polarDir N B).comp continuous_fst)

theorem continuous_polarCurlDensity {u : EulerSpace3 → EulerSpace3} (hu : ContDiff ℝ 1 u)
    (c N B : EulerSpace3) : Continuous (Function.uncurry (polarCurlDensity u c N B)) := by
  have hP : Continuous (fun q : ℝ × ℝ => polarPoint c N B q.2 q.1) :=
    (continuous_polarPoint c N B).comp continuous_swap
  have h1 : Continuous (fun q : ℝ × ℝ => fderiv ℝ u (polarPoint c N B q.2 q.1)) :=
    (hu.continuous_fderiv one_ne_zero).comp hP
  exact continuous_snd.mul
    (((h1.clm_apply ((continuous_polarDir N B).comp continuous_fst)).inner
      ((continuous_polarTan N B).comp continuous_fst)).sub
    ((h1.clm_apply ((continuous_polarTan N B).comp continuous_fst)).inner
      ((continuous_polarDir N B).comp continuous_fst)))


theorem hasDerivAt_integral_polarRadialComp {u : EulerSpace3 → EulerSpace3} (hu : ContDiff ℝ 1 u)
    (c N B : EulerSpace3) (a θ₀ : ℝ) :
    HasDerivAt (fun θ => ∫ r in (0 : ℝ)..a, polarRadialComp u c N B θ r)
      (∫ r in (0 : ℝ)..a, polarAngularDeriv u c N B θ₀ r) θ₀ := by
  have cG := continuous_polarRadialComp hu.continuous c N B
  have cGt := continuous_polarAngularDeriv hu c N B
  obtain ⟨M, hM⟩ := ((isCompact_closedBall θ₀ 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := a))
    ).exists_bound_of_continuousOn cGt.continuousOn
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := polarRadialComp u c N B) (F' := polarAngularDeriv u c N B) (bound := fun _ => M)
    (Metric.ball_mem_nhds θ₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun θ => (cG.uncurry_left θ).aestronglyMeasurable
  · exact (cG.uncurry_left θ₀).intervalIntegrable _ _
  · exact (cGt.uncurry_left θ₀).aestronglyMeasurable
  · exact ae_of_all _ fun r hr θ hθ =>
      hM (θ, r) ⟨Metric.ball_subset_closedBall hθ, uIoc_subset_uIcc hr⟩
  · exact ae_of_all _ fun r _ θ _ => hasDerivAt_polarRadialComp hdiff c N B r θ

theorem integral_integral_polarAngularDeriv {u : EulerSpace3 → EulerSpace3} (hu : ContDiff ℝ 1 u)
    (c N B : EulerSpace3) (a : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..a, polarAngularDeriv u c N B θ r = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_integral_polarRadialComp hu c N B a θ)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (continuous_polarAngularDeriv hu c N B) 0 a).intervalIntegrable 0 (2 * Real.pi))]
  simp only [polarRadialComp, polarPoint, polarDir_two_pi, sub_self]

/-- Polar Stokes identity on the flat disk `c + r (cos θ N + sin θ B)`, `0 ≤ r ≤ a`: the
circulation of a `C¹` field around the boundary circle equals the flux of its curl through
`N × B`. Orthonormality of `N`, `B` is not needed. -/
theorem circulation_polar_eq_curl_flux {u : EulerSpace3 → EulerSpace3} (hu : ContDiff ℝ 1 u)
    (s : ℝ) (c N B : EulerSpace3) (a : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪u (c + a • polarDir N B θ), a • polarTan N B θ⟫_ℝ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..a,
        ⟪ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift u) (s, c + r • polarDir N B θ),
          ThinTube.cross N B⟫_ℝ * r := by
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have cFr := continuous_polarRadialDeriv hu c N B
  have cGt := continuous_polarAngularDeriv hu c N B
  have cW := continuous_polarCurlDensity hu c N B
  have step (θ : ℝ) : ⟪u (c + a • polarDir N B θ), a • polarTan N B θ⟫_ℝ =
      (∫ r in (0 : ℝ)..a, polarAngularDeriv u c N B θ r) +
        ∫ r in (0 : ℝ)..a, polarCurlDensity u c N B θ r := by
    have h1 := cGt.uncurry_left θ
    have h2 := cW.uncurry_left θ
    have h3 := cFr.uncurry_left θ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_polarCirculand hdiff c N B θ r) (h3.intervalIntegrable 0 a)
    rw [← intervalIntegral.integral_add (h1.intervalIntegrable 0 a) (h2.intervalIntegrable 0 a)]
    rw [intervalIntegral.integral_congr (fun r _ => polarRadialDeriv_eq u c N B θ r)] at hftc
    rw [hftc]
    simp [polarPoint]
  have cIG : Continuous (fun θ => ∫ r in (0 : ℝ)..a, polarAngularDeriv u c N B θ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cGt 0 a
  have cIW : Continuous (fun θ => ∫ r in (0 : ℝ)..a, polarCurlDensity u c N B θ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cW 0 a
  rw [intervalIntegral.integral_congr (fun θ _ => step θ),
    intervalIntegral.integral_add (cIG.intervalIntegrable 0 (2 * Real.pi))
      (cIW.intervalIntegrable 0 (2 * Real.pi)),
    integral_integral_polarAngularDeriv hu c N B a, zero_add]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact intervalIntegral.integral_congr fun r _ => polarCurlDensity_eq hdiff s c N B θ r


/-! ### Application to the Ruban cross-sections -/

/-- Orientation of the Ruban normal frame: `N × B = T` with `B = T × N`. -/
theorem rubanTorusNormal_cross_binormal (R0 b t : ℝ) :
    ThinTube.cross (rubanTorusNormal t) (rubanBinormal R0 b t) = rubanUnitTangent R0 b t := by
  have hNN : ⟪rubanTorusNormal t, rubanTorusNormal t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, rubanTorusNormal_norm]
    norm_num
  have hTN : ⟪rubanUnitTangent R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    rw [rubanUnitTangent, real_inner_smul_left, real_inner_comm,
      rubanTorusNormal_inner_velocity_eq_zero, mul_zero]
  have h := cross_cross_eq_smul_sub_smul' (rubanTorusNormal t).ofLp
    (rubanUnitTangent R0 b t).ofLp (rubanTorusNormal t).ofLp
  apply eq_of_ofLp_eq
  change (euclidCross (rubanTorusNormal t)
    (euclidCross (rubanUnitTangent R0 b t) (rubanTorusNormal t))).ofLp = _
  rw [euclidCross_ofLp, euclidCross_ofLp, h, ← inner_eq_dot_ofLp, ← inner_eq_dot_ofLp, hNN, hTN]
  simp

theorem rubanTubularMap_polar (R0 b t r θ : ℝ) :
    rubanTubularMap R0 b t (r * Real.cos θ) (r * Real.sin θ) =
      rubanCenterline R0 b t + r • polarDir (rubanTorusNormal t) (rubanBinormal R0 b t) θ := by
  rw [rubanTubularMap, polarDir, smul_add, smul_smul, smul_smul, add_assoc]

/-- The boundary loop `θ ↦ Φ(t, a cos θ, a sin θ)` of the normal cross-section has velocity
`a (-sin θ N + cos θ B)`. -/
theorem hasDerivAt_rubanCrossSectionLoop (R0 b t a θ : ℝ) :
    HasDerivAt (fun θ => rubanTubularMap R0 b t (a * Real.cos θ) (a * Real.sin θ))
      (a • polarTan (rubanTorusNormal t) (rubanBinormal R0 b t) θ) θ := by
  simp_rw [rubanTubularMap_polar]
  exact ((hasDerivAt_polarDir _ _ θ).const_smul a).const_add _

namespace RubanFiniteCoreFieldCertificate

variable (c : RubanFiniteCoreFieldCertificate)

/-- A6. The circulation of the Biot–Savart velocity around the boundary of the V5 normal
cross-section equals `Γ` (polar Stokes identity, `N × B = T`, A4 and V5). -/
theorem velocity_boundary_circulation_eq_Gamma (t : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪c.velocity (rubanTubularMap c.g.R0 c.g.b t (c.g.aStar * Real.cos θ)
          (c.g.aStar * Real.sin θ)),
        c.g.aStar • polarTan (rubanTorusNormal t) (rubanBinormal c.g.R0 c.g.b t) θ⟫_ℝ = c.Γ := by
  have hu : ContDiff ℝ 1 c.velocity := c.velocity_contDiff.of_le (by simp)
  simp_rw [rubanTubularMap_polar]
  rw [circulation_polar_eq_curl_flux hu 0, rubanTorusNormal_cross_binormal]
  simp_rw [← rubanTubularMap_polar]
  exact c.velocity_vorticity_flux_eq_Gamma 0 t

end RubanFiniteCoreFieldCertificate

end

end SST.FiniteCore
