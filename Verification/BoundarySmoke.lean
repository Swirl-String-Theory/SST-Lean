import SST

open SST

-- T012: the exact Hopf integral and its sign under reversal have no degree-data inputs.
open SST.ThinTube SST.ThinTube.Hopf in
example : gaussLinking hopfCoreC hopfCoreD = -1 ∧ gaussLinking hopfReversedC hopfCoreD = 1 :=
  ⟨hopf_linking_eq_neg_one, hopfReversed_linking_eq_one⟩

-- Rest and both signed endpoints of the clock domain.
example : swirlClock 0 5 = 1 ∧ swirlClock 5 5 = 0 ∧ swirlClock (-5) 5 = 0 :=
  ⟨swirlClock_rest 5, swirlClock_atC (by norm_num), swirlClock_atNegC (by norm_num)⟩

example : (1 - ((-5 : ℝ) / 5) ^ 2 / 2) - swirlClock (-5) 5 = 1 / 2 := by
  rw [swirlClock_atNegC (by norm_num : (0 : ℝ) < 5)]
  norm_num

-- The conversion loses reversibility when c vanishes.
example : ¬ ((0 : ℝ) = massEquivalentDensity 1 0 ↔ (0 : ℝ) * 0 ^ 2 = 1) := by
  norm_num [massEquivalentDensity]

example : massFromHorn 3 1 2 3 = massFromHorn 6 2 1 3 := by
  have h := massFromHorn_scale (density := 6) (v := 2) (r := 1) (c := 3)
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
  norm_num at h
  exact h

-- At c = 0, equal masses can correspond to different horn products.
example : massFromHorn 3 1 2 0 = massFromHorn 6 2 2 0 ∧
    (3 : ℝ) * 1 ^ 2 * 2 ^ 3 ≠ 6 * 2 ^ 2 * 2 ^ 3 := by
  norm_num [massFromHorn]

open SST.FiniteCore
open Set

example : stationaryRadius (-2) Real.pi 1 = 2 := by
  norm_num [stationaryRadius, div_self Real.pi_ne_zero]

example : deriv (contactEnergy (Real.pi / 16 + 2) 0 1 1 1 1) (1 / 4) = 0 := by
  rw [(hasDerivAt_contactEnergy (Real.pi / 16 + 2) 0 1 1
    (D := 1) (p := 1) (y := 1 / 4) (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2))).deriv]
  norm_num [contactSlope, contactRatio, Real.rpow_zero]
  ring

example : 0 ≤ shiftFree (contactBarrier 1 2) (1 / 4) (1 / 3) :=
  shiftFree_contact_nonneg (by norm_num) (by norm_num)
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2))
    (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioo 0 (1 / 2))

example : (0 : ℝ) + Real.pi ^ 2 ≠ 2 * Real.pi :=
  (hollowCore_cavitation_excludes_two_pi le_rfl rfl).2.2

-- T025: named cavity coefficient and packaged-assumption wrapper.
example : chiCavitation = Real.pi ^ 2 ∧
    chiTotal (0 : ℝ) ≠ 2 * Real.pi :=
  ⟨chiCavitation_eq_pi_sq,
    hollowCore_excludes_two_pi_of_assumptions
      ⟨True, True, True⟩ le_rfl rfl⟩

-- T024 sensitivity: with zero remainder the continuum shift bound collapses to the target-free root.
example {y : ℝ} (hy : 0 < y)
    (hStat : deriv (fun z => FiniteCore.normalizedEnergy FiniteCore.optionB_logCoefficient 0 1 z +
      (fun _ => (0 : ℝ)) z) y = 0) :
    |y - 1 / (2 * Real.pi)| ≤ 0 / Real.pi :=
  FiniteCore.targetFree_continuum_shift (ε := 0) (G := fun _ => 0) (G' := fun _ => 0)
    (fun z _ => hasDerivAt_const z 0) (fun z _ => by simp) hy hStat

-- T034: zero uniform remainder forces any global minimizer onto the target-free root.
example {y : ℝ} (hy : 0 < y)
    (hMin : IsMinOn (FiniteCore.normalizedEnergy FiniteCore.optionB_logCoefficient 0 1)
      (Ioi 0) y) :
    y = 1 / (2 * Real.pi) := by
  have h := FiniteCore.global_minimizer_shift_zero_remainder
    FiniteCore.optionB_logCoefficient_pos hy hMin
  rwa [FiniteCore.targetFree_dimensionless_stationary] at h

-- T034 a↔y: dimensionless pullback recovers the physical trial radius.
example : FiniteCore.dimensionlessRadius 2 4 (3 * |(2 : ℝ)| / 4) = (3 : ℝ) :=
  FiniteCore.physicalRadius_of_dimensionless (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)

-- T036: intrinsic L_cert is scale-invariant.
example : FiniteCore.diameterNormalizedCertifiedLength (6 : ℝ) 2 =
    FiniteCore.diameterNormalizedCertifiedLength (3 * 6) (3 * 2) :=
  (FiniteCore.intrinsicNormalizedLength_scale_invariant 6 2 3 (by norm_num) (by norm_num)).symm

-- T036 Gilbert unit-diameter convention recovers L_cert.
example : FiniteCore.diameterNormalizedCertifiedLength (16.371637 : ℝ) (1 / 2) = 16.371637 :=
  (FiniteCore.gilbert_diameter_convention_unit_D 16.371637).2

-- T036 / A008: native SL labels and analytic status remain unpromoted.
example :
    FiniteCore.slNative 0 = -6 ∧ FiniteCore.slNative 9 = 3 ∧
      FiniteCore.rubanAnalyticScientificStatus = "REFERENCE_NOT_PROMOTED" :=
  ⟨FiniteCore.slNative_zero, by decide, FiniteCore.ruban_analytic_status_not_promoted⟩

-- T025 linked to T006/T007: full positive cavitation exceeds the calibrated horn mass.
example : (1 : ℝ) < massEquivalentDensity
    ((0 + Real.pi ^ 2) * hornDensity 1 2 1 3 * 2 ^ 2 * 1 ^ 3) 3 :=
  hollowCore_mass_gt_calibrated_mass le_rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- T026: linear potential φ(t, x) = x₀ generates unit uniform harmonic flow on the unit box,
-- and a nonzero-period vortex loop admits no global scalar potential.
example : FiniteCore.spatialCirculation (fun _ => EuclideanSpace.single 0 1) 0
    (fun s => s • EuclideanSpace.single 0 1) 0 1 = 1 := by
  let φ : Helicity.ScalarField := fun q => q.2 0
  have hφ : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      DifferentiableAt ℝ φ (0, s • EuclideanSpace.single 0 1) := fun s _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ∘L
      ContinuousLinearMap.snd ℝ ℝ EulerSpace3).differentiableAt
  have hGrad : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ i,
      Helicity.components (fun _ => EuclideanSpace.single 0 1) i
        (0, s • EuclideanSpace.single 0 1) =
      Helicity.grad φ i (0, s • EuclideanSpace.single 0 1) := by
    intro s _ i
    have hf : fderiv ℝ φ (0, s • EuclideanSpace.single 0 1) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ∘L
        ContinuousLinearMap.snd ℝ ℝ EulerSpace3).hasFDerivAt).fderiv
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) i =
      fderiv ℝ φ (0, s • EuclideanSpace.single 0 1) (Helicity.spaceDirection i)
    rw [hf]
    fin_cases i <;> simp [Helicity.spaceDirection, EuclideanSpace.basisFun_apply]
  have hγ : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun r : ℝ => r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) s :=
    fun s _ => ((hasDerivAt_id' s).smul_const _).differentiableAt
  have hInt : IntervalIntegrable (fun s =>
      inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (deriv (fun r : ℝ => r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) s))
      MeasureTheory.volume 0 1 := by
    have hD : ∀ s, deriv (fun r : ℝ => r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) s =
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := fun s => by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).deriv
    simp only [hD]
    exact intervalIntegrable_const
  rw [FiniteCore.spatialCirculation_exact_eq_sub (φ := φ) hγ hφ hGrad hInt]
  simp [φ]

private noncomputable def gaussSmokeAxis (x : SST.ThinTube.Space) : SST.ThinTube.Core where
  position := fun _ => x
  tangent := fun _ => 0
  continuous_position := continuous_const
  continuous_tangent := continuous_const
  hasDerivAt := fun s _ => hasDerivAt_const s x
  closed := rfl

example : SST.ThinTube.gaussLinking (gaussSmokeAxis (EuclideanSpace.single 0 1)) (gaussSmokeAxis 0) = 0 := by
  apply SST.ThinTube.gaussLinking_eq_zero_of_coplanar (height := 0)
  · intro s hs
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 ∧
      (0 : SST.ThinTube.Space) 2 = 0
    simp
  · intro t ht
    exact ⟨rfl, rfl⟩

section MovingLinkSmoke

open SST.ThinTube Set
open scoped ContDiff

private noncomputable def translatedCirclePosition (height : ℝ) (q : ℝ × ℝ) : Space :=
  q.1 • EuclideanSpace.single 0 1 +
    (Real.cos (2 * Real.pi * q.2) • EuclideanSpace.single 0 1 +
      Real.sin (2 * Real.pi * q.2) • EuclideanSpace.single 1 1 +
      height • EuclideanSpace.single 2 1)

private theorem translatedCirclePosition_smooth (height : ℝ) :
    ContDiff ℝ 2 (translatedCirclePosition height) := by
  unfold translatedCirclePosition
  fun_prop

private theorem translatedCircleSlice_smooth (height t : ℝ) :
    ContDiff ℝ 2 (fun s => translatedCirclePosition height (t, s)) :=
  (translatedCirclePosition_smooth height).comp (contDiff_const.prodMk contDiff_id)

private noncomputable def translatedCircle (height t : ℝ) : Core where
  position := fun s => translatedCirclePosition height (t, s)
  tangent := deriv (fun s => translatedCirclePosition height (t, s))
  continuous_position := (translatedCircleSlice_smooth height t).continuous
  continuous_tangent :=
    (translatedCircleSlice_smooth height t).differentiable_deriv_two.continuous
  hasDerivAt := fun s _ =>
    ((translatedCircleSlice_smooth height t).differentiable (by norm_num) s).hasDerivAt
  closed := by simp [translatedCirclePosition, Real.cos_two_pi, Real.sin_two_pi]

private theorem translatedCircle_material (height : ℝ) :
    SmoothMaterialLoop (fun _ => EuclideanSpace.single 0 1)
      (coreMotion (translatedCircle height)) univ univ univ 0 1 where
  labels_open := isOpen_univ
  interval_subset := subset_univ _
  smooth := (translatedCirclePosition_smooth height).contDiffOn
  in_domain := fun _ _ _ _ => mem_univ _
  closed := fun t _ => (translatedCircle height t).closed
  moves_with := by
    intro t ht s hs
    change HasDerivAt (fun x => translatedCirclePosition height (x, s)) _ t
    unfold translatedCirclePosition
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (EuclideanSpace.single 0 1 : Space)).add_const
      (Real.cos (2 * Real.pi * s) • EuclideanSpace.single 0 1 +
        Real.sin (2 * Real.pi * s) • EuclideanSpace.single 1 1 + height • EuclideanSpace.single 2 1)

-- T013 applied to two closed circles carried by a nonzero constant velocity.
example : gaussLinking (translatedCircle 0 1) (translatedCircle 1 1) =
    gaussLinking (translatedCircle 0 0) (translatedCircle 1 0) := by
  apply gaussLinking_eq_of_material_loops isOpen_univ isPreconnected_univ
    (translatedCircle_material 0) (translatedCircle_material 1) _ (mem_univ _) (mem_univ _)
  intro t ht
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨s, hs, rfl⟩ ⟨r, hr, h⟩
  have hz := congrArg (fun z : Space => z 2) h
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [translatedCircle, translatedCirclePosition, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, h20, h21] at hz

end MovingLinkSmoke

open scoped Interval

-- T014 local profile at a 3–4–5 choice of width, cutoff and denominator.
example : (∫ x in (-4 : ℝ)..4, SST.ThinTube.ribbonLocalProfile 3 x) = 8 / 5 := by
  rw [SST.ThinTube.integral_ribbonLocalProfile (by norm_num : (0 : ℝ) < 3)]
  have h : Real.sqrt ((4 : ℝ) ^ 2 + 3 ^ 2) = 5 := by
    rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  norm_num

-- Nonzero signed curvature cancels on the symmetric band.
example : (∫ τ in (-2 : ℝ)..2, SST.ThinTube.ribbonSignedLocalProfile 3 2 0 7 τ) = 0 := by
  rw [SST.ThinTube.integral_ribbonSignedLocalProfile (by norm_num) (by norm_num)]
  simp

section SingleTubeSmoke

open SST.ThinTube

-- A negative reference link gives the single self term 3² · (−2).
example {u : Velocity} {region : Set Helicity.Coordinates} {t ε width : ℝ} {T : Tube}
    {P : Profile} {R : Ribbon} (h : SelfRealization u region t T P 3 ε)
    (hP : ∀ a : Space, P.measure {a} = 0) (hR : CoherentRibbon T P R ε width)
    (hLink : R.selfLinking width = -2) : Helicity.total u region t = -18 := by
  rw [total_eq_ribbonSelfHelicity h hP hR, hLink]
  norm_num

end SingleTubeSmoke

section FiniteLinkSmoke

open SST.ThinTube
open scoped BigOperators

-- Three distinct pairs contribute −12, 40 and −90 with signed links −1, 2 and −3.
example :
    (∑ ij ∈ tubePairs ({0, 1, 2} : Finset ℕ),
      linkageTerm (if ij.1 = 0 then 2 else 3) (if ij.2 = 1 then 3 else 5)
        (if ij.1 = 0 ∧ ij.2 = 1 then -1 else if ij.1 = 0 then 2 else -3)) = -62 := by
  have hPairs : tubePairs ({0, 1, 2} : Finset ℕ) = {(0, 1), (0, 2), (1, 2)} := by decide
  rw [hPairs]
  norm_num [Finset.sum_insert, linkageTerm]

end FiniteLinkSmoke

section EulerEnergySmoke

open Set MeasureTheory
open scoped InnerProductSpace

private noncomputable def accelerationAxis : EulerSpace3 := EuclideanSpace.basisFun (Fin 3) ℝ 0

private noncomputable def acceleratedVelocity (q : Helicity.SpaceTime) : EulerSpace3 :=
  q.1 • accelerationAxis

private noncomputable def linearPressure (q : Helicity.SpaceTime) : ℝ := -(q.2 0)

private theorem acceleratedVelocity_fderiv (q : Helicity.SpaceTime) :
    fderiv ℝ acceleratedVelocity q =
      (ContinuousLinearMap.fst ℝ ℝ EulerSpace3).smulRight accelerationAxis :=
  ((ContinuousLinearMap.fst ℝ ℝ EulerSpace3).hasFDerivAt.smul_const accelerationAxis).fderiv

private theorem linearPressure_fderiv (q : Helicity.SpaceTime) :
    fderiv ℝ linearPressure q =
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ∘L
    ContinuousLinearMap.snd ℝ ℝ EulerSpace3).hasFDerivAt).neg (x := q)).fderiv

private theorem acceleratedEuler :
    IncompressibleEulerOn acceleratedVelocity linearPressure univ univ where
  domain_open := isOpen_univ
  velocity_smooth := (contDiff_fst.smul contDiff_const).contDiffOn
  pressure_smooth := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
    contDiff_snd).neg.contDiffOn
  divergence_free := by
    intro t _ x _
    change LinearMap.trace ℝ EulerSpace3
      (fderiv ℝ (fun _ : EulerSpace3 => t • accelerationAxis) x).toLinearMap = 0
    simp
  momentum := by
    intro t _ x _ w
    rw [acceleratedVelocity_fderiv, linearPressure_fderiv]
    simp [accelerationAxis]
    rw [real_inner_comm, ← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]

-- A pressure gradient accelerates the entire unit box. The positive energy
-- derivative equals minus the negative outward pressure-work flux.
example : Helicity.boxBoundaryFlux (EulerEnergy.flux acceleratedVelocity linearPressure)
    (0 : Helicity.Coordinates) 1 2 = -2 := by
  let box : Set Helicity.Coordinates := Icc 0 1
  have hVol : (volume.restrict box).real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    simp [box, Real.volume_Icc_pi]
  have hEnergy : EulerEnergy.total acceleratedVelocity box = fun t => t ^ 2 / 2 := by
    funext t
    have hDensity (x : Helicity.Coordinates) :
        EulerEnergy.density acceleratedVelocity (t, Helicity.fromCoordinates x) = t ^ 2 / 2 := by
      have hNorm : ‖accelerationAxis‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
      simp [EulerEnergy.density, acceleratedVelocity, norm_smul, hNorm, Real.norm_eq_abs, sq_abs]
    simp only [EulerEnergy.total, hDensity, integral_const, hVol, one_smul]
  have hExact : HasDerivAt (EulerEnergy.total acceleratedVelocity box) 2 2 := by
    rw [hEnergy]
    simpa using ((hasDerivAt_id' (2 : ℝ)).pow 2).div_const 2
  have hBudget := EulerEnergy.hasDerivAt_total_box (a := 0) (b := 1) (t := 2)
    isOpen_univ acceleratedEuler (by intro i; exact zero_le_one) (fun _ _ => mem_univ _) (mem_univ _)
  linarith [hExact.unique hBudget]

end EulerEnergySmoke

-- A negative helical mode attains the energy bound through the magnitude of H.
example :
    |Helicity.total (EulerEnergy.helicalVelocity 0 1 (-2)) EulerEnergy.unitCell 0| /
        (2 * 2) = EulerEnergy.total (EulerEnergy.helicalVelocity 0 1 (-2)) EulerEnergy.unitCell 0 := by
  rw [EulerEnergy.helicalVelocity_helicity, EulerEnergy.helicalVelocity_energy]
  norm_num

-- A negative circulation contributes the square of its strength to the annular energy.
example :
    FiniteCore.shellKineticEnergy 1 2 (fun r => ((-1 : ℝ) / (2 * Real.pi * r)) ^ 2) 1 2 =
      Real.log 2 / (2 * Real.pi) := by
  have hΓ (r : ℝ) (hr : r ∈ Set.Icc (1 : ℝ) 2) :
      2 * Real.pi * r * (-1 / (2 * Real.pi * r)) = -1 := by
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
    field_simp
  rw [FiniteCore.shellKineticEnergy_annulus (by norm_num) (by norm_num) hΓ]
  norm_num
  field_simp [Real.pi_ne_zero]
  norm_num

-- The archived contact rule rejects equality at the clearance.
example : FiniteCore.legacyTrefoilEnergy 1 1 3 1 0 1 1 2 2 1 = ⊤ := by
  rw [FiniteCore.legacyTrefoilEnergy_eq_top_iff]
  norm_num

-- A stationary radius of 2 is clipped to the included endpoint at 1.
example : IsMinOn (FiniteCore.radiusEnergy 1 (-2) 4 Real.pi 7 1) (Set.Ioc 0 1) 1 := by
  have ⟨_, hMin, _⟩ := FiniteCore.radiusEnergy_existsUnique_min_Ioc
    (ρ := 1) (Γ := -2) (L := 4) (B := 7) (v := 1) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) Real.pi_pos (by norm_num) (by norm_num)
  norm_num [FiniteCore.stationaryRadius, div_self Real.pi_ne_zero] at hMin
  exact hMin

-- The open cutoff still excludes the minimizer when it equals the stationary radius.
example : ¬ ∃ a ∈ Set.Ioo 0 2,
    IsMinOn (FiniteCore.radiusEnergy 1 (-2) 4 Real.pi 7 1) (Set.Ioo 0 2) a := by
  rw [FiniteCore.radiusEnergy_min_Ioo_iff (by norm_num) (by norm_num) (by norm_num)
    Real.pi_pos (by norm_num)]
  norm_num [FiniteCore.stationaryRadius, div_self Real.pi_ne_zero]

-- At p = 1 the remaining curvature term is still strictly positive.
example : deriv (deriv (FiniteCore.contactBarrier 2 1)) (1 / 2) = 16 := by
  have h : (1 / 2 : ℝ) ∈ Set.Ioo 0 (2 / 2) := by norm_num [Set.mem_Ioo]
  rw [(FiniteCore.hasDerivAt_deriv_contactBarrier (p := 1) h).deriv]
  norm_num [FiniteCore.contactRatio]

-- The v9.3 postcheck subtracts the full tangent at the reference radius.
example : FiniteCore.shiftFree (FiniteCore.contactBarrier 4 2) 1 (1 / 2) = 10 / 9 := by
  rw [FiniteCore.v93_shiftFree_contact_eq (by norm_num)]
  norm_num [FiniteCore.contactBarrier, FiniteCore.contactRatio, Real.rpow_natCast]

-- v9.3 excludes pairs whose Euclidean chord equals the cutoff, in either orientation.
example {L : ℝ} {K : NNReal} (G : FiniteCore.BSFilament L K) (s e u : ℝ) :
    G.kernel (G.chord s e u) e s u = 0 := by simp [FiniteCore.BSFilament.kernel]

-- T024: target-free Option B stationary radius at Γ = -2, v = 1 gives a_* = 1/π and y_* = 1/(2π).
example :
    FiniteCore.stationaryRadius (-2) FiniteCore.optionB_logCoefficient 1 = 1 / Real.pi ∧
      FiniteCore.dimensionlessRadius (-2) 1
        (FiniteCore.stationaryRadius (-2) FiniteCore.optionB_logCoefficient 1) =
        1 / (2 * Real.pi) := by
  refine ⟨?_, FiniteCore.dimensionlessRadius_targetFree (by norm_num) (by norm_num)⟩
  rw [FiniteCore.targetFree_stationaryRadius]
  norm_num
  ring

-- T027: Route-B certified normalizer scales as lam²; horn-effective differs at χ_h = 2.
example :
    FiniteCore.routeB_normalizer 3 (2 * 5) = 2 ^ 2 * FiniteCore.routeB_normalizer 3 5 ∧
      FiniteCore.routeB_hornEffective 3 5 2 ≠ FiniteCore.routeB_normalizer 3 5 :=
  ⟨FiniteCore.routeB_normalizer_scale 3 5 2,
    FiniteCore.routeB_hornEffective_ne_certified (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

-- T028: DtN form recovers twice the kinetic energy from the Green flux identity.
example : (4 : ℝ) = 2 * 2 :=
  FiniteCore.DtN_form_eq_twice_energy (show (2 : ℝ) = (1 / 2) * 4 by norm_num)

-- T029: Madelung patch shift by 2π leaves the wave invariant.
example : FiniteCore.madelungWave 3 (Real.pi / 4) =
    FiniteCore.madelungWave 3 (Real.pi / 4 + 2 * Real.pi * (1 : ℤ)) :=
  (FiniteCore.phase_patch_compatible 3 (Real.pi / 4) 1).symm

-- T030/T031: healing length input and positive healing length.
example :
    FiniteCore.healingLengthSq 2 8 = (1 / 4 : ℝ) ∧
      0 < FiniteCore.healingLengthSq 2 8 := by
  constructor
  · norm_num [FiniteCore.healingLengthSq]
  · exact FiniteCore.healingLengthSq_pos (by norm_num) (by norm_num)

-- T032: matched energy without interface term is a plain sum.
example : FiniteCore.matchedEnergy 3 5 0 = (8 : ℝ) := by
  rw [FiniteCore.matched_energy_no_double_count]; norm_num

-- T033: independent mass interval from ordered energies is ordered.
example :
    (massInterval_of_energy 2 8 2).1 ≤ (massInterval_of_energy 2 8 2).2 :=
  mass_interval_nonempty_of_bounds (by norm_num : (2 : ℝ) ≤ 8)

-- T033: physical SI conversion requires strictly positive c.
example :
    ({ energyLo := (1 : ℝ), energyHi := 2, c := 3, correctionLo := 0, correctionHi := 0,
       hasCirculation := true, hasEnergy := true } : IndependentMassInputs).c ≠ 0 :=
  independent_requires_positive_c
    (I := { energyLo := 1, energyHi := 2, c := 3, correctionLo := 0, correctionHi := 0,
            hasCirculation := true, hasEnergy := true })
    (by norm_num : (0 : ℝ) < 3)

-- T033: zero-c and negative-c routes are rejected; IPV ≠ UNRESOLVED.
example :
    reject_missing_input
      { energyLo := 1, energyHi := 2, c := 0, correctionLo := 0, correctionHi := 0,
        hasCirculation := true, hasEnergy := true } ∧
      reject_nonpositive_c
        { energyLo := 1, energyHi := 2, c := -1, correctionLo := 0, correctionHi := 0,
          hasCirculation := true, hasEnergy := true } ∧
      MassProvenanceStatus.unresolved ≠
        MassProvenanceStatus.independentProvenanceVerified :=
  ⟨reject_missing_input_of_zero_c _ rfl,
    reject_nonpositive_c_of_neg (by norm_num),
    independent_provenance_not_verified_while_unresolved⟩

open FiniteCore.TwistClosure
open scoped RealInnerProductSpace

-- T046: even kinetic component is nonnegative.
example : (0 : ℝ) ≤ affineKineticEnergyEven (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (3 : ℝ) :=
  affineKineticEnergyEven_nonneg _ _

-- T046: even kinetic component for unit vector at q=2 is nonnegative and equals 2.
example :
    affineKineticEnergyEven (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (2 : ℝ) = (2 : ℝ) := by
  simp [affineKineticEnergyEven, PiLp.norm_single]
  norm_num

-- T047: frame rotation leaves the circular section set unchanged (α = 0).
example (c n b : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    circularTubeSection c (rotatedFrame n b 0).1 (rotatedFrame n b 0).2 a =
      circularTubeSection c n b a :=
  circularTubeSection_frame_invariant c n b a 0

-- T047: tubular Jacobian and A+k_tw are frame/phase invariant.
example :
    tubularJacobian (rotatedCurvature 1 0 (Real.pi / 2)).1
        (rotatedCurvature 1 0 (Real.pi / 2)).2
        (rotatedNormalCoords 1 0 (Real.pi / 2)).1
        (rotatedNormalCoords 1 0 (Real.pi / 2)).2 =
      tubularJacobian 1 0 1 0 ∧
      rotatedFrameConnection 2 3 + rotatedTwistRate 5 3 = (2 : ℝ) + 5 :=
  ⟨tubularJacobian_frame_invariant 1 0 1 0 (Real.pi / 2),
    frame_connection_plus_twist_invariant 2 5 3⟩

-- T053: general lattice nine on 3Z; winding label m=q+3; Triple Gear unresolved.
example :
    (∀ m : ℤ, m ≠ 3 →
      affineEnergy 0 (-18) 1 ((9 : ℤ) : ℝ) <
        affineEnergy 0 (-18) 1 ((0 : ℝ) + (m : ℝ) * 3)) ∧
      ((9 : ℤ) = (6 : ℤ) + 3 ↔ (9 : ℤ) - 6 = (6 : ℤ) - 3) ∧
      tripleGearLockingObligation =
        "UNRESOLVED_TRIPLE_GEAR_MECHANICAL_TO_EULER_LOCKING" := by
  refine ⟨?_, winding_label_correspondence 6 9, triple_gear_locking_obligation_recorded⟩
  have hstar : continuousMinimizer (-18 : ℝ) 1 = 9 := by
    unfold continuousMinimizer; norm_num
  exact threefold_lattice_unique_nine 0 (-18) 1 (by norm_num) 9 hstar.symm
    (by norm_num) (by norm_num)

-- T048: elementary 2×2 Schur identity.
example : (5 : ℝ) - (2 : ℝ) * (4 : ℝ)⁻¹ * (3 : ℝ) = 5 - (2 * 3) / 4 :=
  schurComplement_2x2 4 3 2 5 (by norm_num)

open FiniteCore.RouteB
open scoped BigOperators

-- T038: inverse single-layer is not interior DtN; planar SL inverse ≠ one-sided DtN at ξ=1.
example :
    BoundaryOperatorKind.singleLayerInverse ≠ BoundaryOperatorKind.interiorDtN ∧
      planarLaplaceSLInverse_multiplier 1 ≠ planarLaplaceDtN_multiplier 1 :=
  ⟨singleLayerInverse_ne_interiorDtN, planar_SLInverse_ne_DtN_at_unit⟩

-- T038: spherical interior/exterior DtN eigenvalues differ at ℓ=1 on the unit sphere.
example : sphericalInteriorDtN_eigenvalue 1 1 ≠ sphericalExteriorDtN_eigenvalue 1 1 :=
  spherical_interior_ne_exterior (by norm_num)

-- T038: SL inverse × SL multiplier = 1; Yukawa recovers Laplace at μ=0.
example :
    planarLaplaceSLInverse_multiplier 1 * planarLaplaceSL_multiplier 1 = 1 ∧
      planarYukawaSL_multiplier 0 1 = planarLaplaceSL_multiplier 1 :=
  ⟨planarLaplaceSLInverse_mul_SL 1 (by norm_num), planarYukawaSL_multiplier_at_zero 1⟩

-- T039: positive diagonal pencil has positive generalized eigenvalues; log-det telescopes.
example :
    (0 : ℝ) < genEigenvalue_diag 2 6 ∧
      (∑ _i : Fin 2, Real.log (genEigenvalue_diag ((2 : ℝ)) ((6 : ℝ)))) =
        (∑ _i : Fin 2, Real.log (6 : ℝ)) - (∑ _i : Fin 2, Real.log (2 : ℝ)) :=
  ⟨genEigenvalue_diag_pos (by norm_num) (by norm_num),
    logDet_relative_diag (fun _ : Fin 2 => (2 : ℝ)) (fun _ => (6 : ℝ))
      (fun _ => by norm_num) (fun _ => by norm_num)⟩

-- T039: truncated nonnegative spectral sum does not exceed the full sum.
example :
    truncatedSpectralSum (fun _ : Fin 3 => (1 : ℝ)) 1 ≤
      fullSpectralSum (fun _ : Fin 3 => (1 : ℝ)) :=
  truncatedSpectralSum_le_full (fun _ => by norm_num) 1

-- T041: planar order-minus-two remainder is nonnegative at μ=1, r=2.
example : (0 : ℝ) ≤ planarRelativeSymbol 1 2 + (1 : ℝ) ^ 2 / (2 * 2 ^ 2) :=
  (planarRelativeSymbol_remainder 1 2 (by norm_num)).1

-- T041: relative symbol equals log(Yukawa/Laplace) multiplier ratio.
example :
    planarRelativeSymbol 1 2 =
      Real.log (planarYukawaSL_multiplier 1 2 / planarLaplaceSL_multiplier 2) :=
  planarRelativeSymbol_eq_log_yukawa_over_laplace 1 2 (by norm_num)

-- T040: equal knot/reference densities give vanishing pair action.
example : pairSubtractedAction (fun _ : Fin 3 => (1 : ℝ)) (fun _ => 1) = 0 :=
  pairSubtractedAction_of_equal _

-- T042: exact telescoping F_M = 1/2 log(M+1) at M=3.
example : benchmarkAction 3 = (1 / 2) * Real.log (4 : ℝ) := by
  simpa using benchmarkAction_eq 3

-- T042: F_M is not linear in M; excludes every constant-coefficient linear law.
example :
    (¬ ∀ M : ℕ, benchmarkAction M = (M : ℝ) / 2) ∧
      (¬ ∀ M : ℕ, benchmarkAction M = (1 : ℝ) * (M : ℝ)) :=
  ⟨benchmarkAction_not_linear_in_M, benchmarkAction_not_const_linear 1⟩

-- T043: affine dimension 4; B001 k(1)=0, k≥2 positive; volume integral; equipartition.
example :
    affineHarmonicDimension = 4 ∧
      b001SurfaceVariationSpectrum 1 = 0 ∧
      0 < b001SurfaceVariationSpectrum 2 ∧
      fourSectorPressureWork = (16 : ℝ) / 3 * Real.pi :=
  ⟨affineHarmonicDimension_eq_four,
    (b001SurfaceVariation_zero_iff 1).mpr rfl,
    b001SurfaceVariation_pos_of_ge_two (by decide : (2 : ℕ) ≤ 2),
    fourSectorPressureWork_eq⟩

example :
    (4 : ℝ) * Real.pi * (∫ r in (0 : ℝ)..1, r ^ 2) = (4 : ℝ) / 3 * Real.pi :=
  unitBall_volume_integral

example (k A : ℝ) :
    k * A ^ 2 * ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t ^ 2) / (2 * Real.pi)) =
      (1 / 2) * (k * A ^ 2) :=
  (cycle_averaged_equipartition k A).1

-- T044: signed interval may cross zero; positive-denominator budget contains midpoint.
example :
    (⟨(-1 : ℝ), 2, by norm_num⟩ : SignedInterval).crossesZero ∧
      (budgetInterval 0 1 1 ⟨(-1 : ℝ), 2, by norm_num⟩ (by norm_num) (by norm_num)).contains
        (fineStructureBudget 0 1 0 1) :=
  ⟨SignedInterval.crossesZero_example,
    budgetInterval_contains (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩⟩

-- T045: unpromoted geometric contract; provenance tags distinct;
-- conditional observable uses rt.normalizer with positivity.
example :
    (unpromotedGeometric (1 : ℝ)).promoted = false ∧
      (("geometric_leading_term" : String) ≠ "B004_relative_RT_spectral") :=
  ⟨unpromotedGeometric_not_promoted 1, contract_provenance_tags_distinct.1⟩

example :
    let geom := unpromotedGeometric (3 : ℝ)
    let b001 := unpromotedB001 (5 : ℝ)
    let rt := unpromotedRelativeRT (14 : ℝ) (7 : ℝ)
    conditionalObservable geom b001 rt (by norm_num : (0 : ℝ) < 7) = 17 / 2 := by
  norm_num [conditionalObservable, geometricLeadingContribution, unpromotedGeometric,
    unpromotedB001, unpromotedRelativeRT]

-- T044 encloses a budget with all four slots uncertain and signed intervals
-- that cross zero in both the coefficient and the correction.
example :
    let B : RigorousBudgetInputs :=
      ⟨-2, 3, 1, 2, -4, 5, 2, 4, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num⟩
    (rigorousBudgetInterval B).contains (fineStructureBudget (-1) (3 / 2) (-3) 3) := by
  intro B
  exact rigorousBudgetInterval_contains B (by dsimp [B]; norm_num) (by dsimp [B]; norm_num)
    (by dsimp [B]; norm_num) (by dsimp [B]; norm_num)

-- Amendment F: unit-circle E_norm log coefficient matches T023 normalizer 1/(4π).
example :
    unitCircleENorm_through_a2 (1 : ℝ) =
      (1 / (4 * Real.pi)) * Real.log 4 +
        (1 / (4 * Real.pi)) * (-2 + 3 / 16) := by
  simpa using unitCircleENorm_log_coefficient 1

-- Unit-circle BSFilament witness: unit speed and chord identity.
example : ‖unitCircleTangent 0‖ = 1 :=
  unitCircleTangent_unit 0

example : ‖unitCirclePosition Real.pi - unitCirclePosition 0‖ = 2 := by
  simpa [Real.sin_pi_div_two] using unitCircle_chord 0 Real.pi

example : unitCircleFilament.normalizedEnergy 1 =
    (Real.log (2 + Real.sqrt 3) - Real.sqrt 3) / (4 * Real.pi) := by
  rw [unitCircle_normalizedEnergy_eq_exact (by norm_num) (by norm_num)]
  norm_num [unitCircleENorm_exact]

-- T052: GP phase-gradient energy is even in k.
example : gpPhaseGradientEnergy (2 : ℝ) (3 : ℝ) (-4) = gpPhaseGradientEnergy 2 3 4 :=
  gpPhaseGradientEnergy_even 2 3 4
