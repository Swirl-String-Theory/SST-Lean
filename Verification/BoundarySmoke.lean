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

-- T066: rank-2 recovery from (E, H) and (E, P), quantized T024 radius, and calibrated contrast.
example : (2 : ℝ) = Real.sqrt (12 / 3) ∧ (5 : ℝ) = 20 * 3 / (1 * 12) := by
  have h := SST.independentCirculation_of_energy_and_helicity
    (Γ := 2) (L := 5) (cE := 1) (S := 3) (E := 20) (H := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

example : (2 : ℝ) ^ 3 = 1 * 20 ^ 2 / (1 ^ 2 * 50) ∧ (5 : ℝ) ^ 3 = 1 * 50 ^ 2 / (1 ^ 2 * 20) := by
  have h := SST.independentCirculation_of_energy_and_impulse
    (Γ := 2) (L := 5) (cE := 1) (cP := 1) (E := 20) (P := 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

example : FiniteCore.stationaryRadius (2 * Real.pi * ((-1 : ℤ) : ℝ) * 3)
    FiniteCore.optionB_logCoefficient 6 = 1 / 2 := by
  rw [SST.quantizedCirculation_selects_t024_radius (κ := 3) (v := 6) (n := -1)
    (by norm_num) (by norm_num) rfl]
  norm_num

example : 2 * Real.pi * ((3 * 5) / (2 * 7 * 11)) * ((3 * 11) / 2) =
    Real.pi * 3 ^ 2 * 5 / (2 * 7) :=
  SST.calibratedCirculation_eq_alpha_sq_hbar_div_electronMass
    (α := 3) (hbar := 5) (m_e := 7) (c := 11) (by norm_num) (by norm_num)

-- T067: profile-shape freedom, (P, J) recovery, T008 non-identifiability, and T024 circularity.
example : SST.profileCoreFactor (fun _ => 1) = Real.pi / 2 ∧
    SST.profileCoreFactor (fun u => u) = Real.pi / 4 :=
  ⟨SST.profileCoreFactor_const_one, SST.profileCoreFactor_linear⟩

example : (5 : ℝ) = 1 * 250 / (1 * 50) ∧ (2 : ℝ) = 1 ^ 2 * 50 ^ 3 / (1 ^ 3 * 250 ^ 2) ∧
    (1 / 2 : ℝ) = (1 / 10) * 1 * 250 / (1 * 50) := by
  have h := SST.independentLengthAndCoreRadius_of_impulse_and_angularImpulse
    (Γ := 2) (L := 5) (cP := 1) (cJ := 1) (P := 50) (J := 250) (η := 1 / 10) (a_core := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [SST.slendernessRatio])
  exact ⟨h.1, h.2.1, h.2.2.1⟩

example : FiniteCore.stationaryRadius (2 * Real.pi * 7 * 3)
    FiniteCore.optionB_logCoefficient 3 = 7 :=
  SST.calibratedT024_recovers_input_radius (by norm_num) (by norm_num)

example : SST.massFromHorn (5 * (2 / 4) ^ 3) 3 4 10 = SST.massFromHorn 5 3 2 10 :=
  (SST.coreRadius_not_identifiable_from_mass_and_speed_alone
    (ρ := 5) (v := 3) (r := 2) (c := 10) (r' := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.1

-- T068: D3 causal group speed -> T004/T081, Swirl Clock inversion, (P, J) speed, and T008 witness.
example : SST.swirlClock (SST.causalGroupSpeed 5 3 4 / 5 * 5) 5 =
    |3| / SST.causalDispersionOmega 5 3 4 := by
  have h := (SST.causalGroupSpeed_swirlClock_and_lorentz (c_s := 5) (m₀ := 3) (k := 4)
    (by norm_num) (by norm_num)).2.1
  simpa using h

example : SST.swirlClock (5 * Real.sqrt (1 - (3 / 5 : ℝ) ^ 2)) 5 = 3 / 5 :=
  (SST.independentSwirlSpeed_of_swirlClock (c := 5) (S := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1

example : (2 : ℝ) / 5 = 1 ^ 3 * 50 ^ 4 / (1 ^ 4 * 250 ^ 3) :=
  (SST.independentSwirlSpeed_of_impulse_and_angularImpulse
    (Γ := 2) (L := 5) (cP := 1) (cJ := 1) (P := 50) (J := 250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : SST.massFromHorn (5 * (3 / 6) ^ 2) 6 2 10 = SST.massFromHorn 5 3 2 10 :=
  (SST.swirlSpeed_not_identifiable_from_mass_and_radius_alone
    (ρ := 5) (v := 3) (r := 2) (c := 10) (v' := 6)
    (by norm_num) (by norm_num) (by norm_num)).2.1

-- T069: density-rescaling K invariance, D3 rest Hessian = E₀/c², Schur softening, and Γ-invariance.
example : SST.dimensionlessInertiaRatio (10 * 2) 5 (10 * 50) =
    SST.dimensionlessInertiaRatio 2 5 50 :=
  (SST.densityRescaled_inertia_and_K_invariant 50 (1 / 2) 2 5 (lam := 10)
    (by norm_num) (by norm_num)).2

example : (5 ^ 2 * 12 ^ 2 / SST.relativisticBranchEnergy 5 12 0 ^ 3)⁻¹ =
    SST.massEquivalentDensity 12 5 :=
  (SST.relativisticBranch_rest_hessian_and_longitudinal_inertia
    (c := 5) (E₀ := 12) (by norm_num) (by norm_num) 0).2.2.2.1

example : (2 : ℝ)⁻¹ < (2 - 1 * 4⁻¹ * 1)⁻¹ :=
  (SST.constrained_inertia_internal_softening (a := 4) (b := 1) (d := 2)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2 (by norm_num)

example : ((3 : ℝ) * 5 * 7 * 2 ^ 2) / (11 * (7 / 2)) = (3 / 11) * 5 * 2 ^ 3 :=
  SST.collinear_effective_mass_circulation_invariant
    (ρ := 5) (Γ := 7) (L := 2) (cP := 3) (cd := 11)
    (by norm_num) (by norm_num) (by norm_num)

-- T070: Circularity C1 tautology, D3 strict rest-energy minimum, D5 gate blocking, and K-window falsifier.
example : SST.hornRestEnergy (SST.hornDensity 9 3 2 5) 3 2 = (9 : ℝ) * 5 ^ 2 :=
  (SST.hornRestEnergy_circular_tautology (m := 9) (v := 3) (r := 2) (c := 5)
    (by norm_num) (by norm_num) (by norm_num)).1

example : (0 : ℝ) < SST.relativisticBranchEnergy 5 12 4 - 12 :=
  (SST.restEnergy_global_minimum_on_relativisticBranch (c := 5) (E₀ := 12)
    (by norm_num) (by norm_num) 4).2.2.2 (by norm_num)

example : ¬ SST.d5GateOpen
    { energyLo := 10, energyHi := 12, correctionLo := 0, correctionHi := 1,
      inertiaLo := 1, inertiaHi := 2, c := 3,
      d1InertiaReady := false, d2ScalesReady := true,
      d3CausalConsistent := true, nonCircularProvenance := true } :=
  SST.d5Gate_blocked_if_any_prerequisite_missing _ (Or.inl rfl)

example : SST.dimensionlessInertiaRatio (2 : ℝ) 3 10 ≠ 1 := by
  let B : SST.RestEnergyBudgetInputs :=
    { energyLo := 10, energyHi := 12, correctionLo := 0, correctionHi := 0,
      inertiaLo := 2, inertiaHi := 3, c := 3,
      d1InertiaReady := true, d2ScalesReady := true,
      d3CausalConsistent := true, nonCircularProvenance := true }
  have hOpen : SST.d5GateOpen B := by
    refine ⟨rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  exact (SST.d5_inertia_energy_consistency_envelope hOpen (by norm_num [SST.totalRestEnergyInterval, B])
    ⟨by norm_num [SST.totalRestEnergyInterval, B], by norm_num [SST.totalRestEnergyInterval, B]⟩
    ⟨by norm_num [B], by norm_num [B]⟩).2.2 (Or.inr (by norm_num [SST.totalRestEnergyInterval, B]))

-- T071: C5 permittivity circularity, (Q, ε₀) rescaling invariance, D7 gate blocking, and Canon SI audit.
example : SST.siFineStructureFromCharge (3 : ℝ) (SST.canonVacuumPermittivity 3 7 5 11) 5 11 = 7 :=
  (SST.calibrated_permittivity_charge_circularity_C5 (e := 3) (α := 7) (hbar := 5) (c := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

example : SST.siFineStructureFromCharge ((4 : ℝ) * 3) (4 ^ 2 * 5) 7 11 =
    SST.siFineStructureFromCharge 3 5 7 11 :=
  (SST.calibrated_permittivity_not_identifiable_from_alpha (Q := 3) (eps0 := 5) (hbar := 7) (c := 11)
    (by norm_num) (by norm_num)).1 4 (by norm_num)

example : ¬ SST.d7ChargeGateOpen false true true true true true 1 1 1 :=
  SST.d7ChargeGate_blocked_if_any_prerequisite_missing false true true true true true 1 1 1
    (Or.inl rfl)

example : (SST.CanonV0836.entry .elementaryCharge).dimension.exponents = [0, 0, 1, 1, 0, 0, 0] :=
  SST.canon_em_inventory_provenance_audit.2.1

-- T072: spherical Gauss shell flux, Yukawa screening < Laplace, C5 Coulomb circularity, and D7 gate.
example : (4 * Real.pi * (5 : ℝ) ^ 2) * (3 / (4 * Real.pi * 7 * 5 ^ 2)) = 3 / 7 :=
  SST.coulombField_spherical_gauss_shell_flux (Q := 3) (eps0 := 7) (R := 5)
    (by norm_num) (by norm_num)

example : SST.FiniteCore.RouteB.yukawaKernel3D (1 : ℝ) 2 <
    SST.FiniteCore.RouteB.laplaceKernel3D 2 :=
  (SST.yukawa_screens_coulomb_and_massless_limit (μ := 1) (r := 2)
    (by norm_num) (by norm_num)).2.2.1

example : SST.coulombPairEnergy (3 : ℝ) 3 (SST.canonVacuumPermittivity 3 7 5 11) 2 =
    7 * 5 * 11 / 2 :=
  (SST.calibrated_coulombForce_circularity_C5 (e := 3) (Q₁ := 1) (Q₂ := 1) (eps0 := 1)
    (α := 7) (hbar := 5) (c := 11) (r := 2) (lam := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0).1

example : ¬ SST.d7CoulombGateOpen false true true true true 1 1 1 :=
  SST.d7CoulombGate_blocked_if_any_prerequisite_missing false true true true true 1 1 1
    (Or.inl rfl)

-- T073: vacuum impedance Z₀ = √(μ₀/ε₀), EM Lorentz boost inverse, calibrated Z₀ circularity, and D7 gate.
example : (1 / 25 : ℝ) * 5 = Real.sqrt ((1 / 25 : ℝ) / 1) :=
  (SST.vacuum_em_speed_impedance_identities (eps0 := 1) (mu0 := 1 / 25) (c := 5)
    (E_amp := 5) (B_amp := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1

example (E B : SST.EulerSpace3) :
    SST.emLorentzBoostE (-(3 / 5 : ℝ)) 5
      (SST.emLorentzBoostE (3 / 5) 5 E B) (SST.emLorentzBoostB (3 / 5) 5 E B) = E :=
  (SST.emLorentzBoost_inverse (β := 3 / 5) (c := 5) (by norm_num) (by norm_num) E B).1

example : (1 / (SST.canonVacuumPermittivity (3 : ℝ) 7 5 11 * 11 ^ 2)) * 11 =
    4 * Real.pi * 7 * 5 / 3 ^ 2 :=
  (SST.em_bridge_calibrated_impedance_and_c_circularity (e := 3) (α := 7) (hbar := 5) (c := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

example : ¬ SST.d7EmBridgeGateOpen true true false true true true 1 1 1 :=
  SST.d7EmBridgeGate_blocked_if_any_prerequisite_missing true true false true true true 1 1 1
    (Or.inr (Or.inr (Or.inl rfl)))

-- T074: L03 alpha-proxy circularity, L09 inverse error duality, T043/T045 ropelength bridge, and D7/D9 gate.
example : 2 * ((3 : ℝ) * 11 / 2) / 11 = 3 :=
  (SST.calibrated_alpha_proxies_tautological (α := 3) (m_e := 5) (hbar := 7) (c := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : (1 + SST.relativeError (5 : ℝ) 4) * (1 + SST.relativeError (5 : ℝ)⁻¹ (4 : ℝ)⁻¹) = 1 :=
  (SST.inverse_error_relation_exact (α := 5) (α_ref := 4) (by norm_num) (by norm_num)).1

example : SST.geometricLeadingAlphaInv ((3 : ℝ) * 7 / (3 * 2)) =
    SST.geometricLeadingAlphaInv (7 / 2) :=
  (SST.ropelength_leading_scale_and_routeB_link (Length := 7) (a := 2) (s := 3) (L := 5) (M := 1)
    (by norm_num) (by norm_num) (by norm_num)).1

example : ¬ SST.d7d9FineStructureGateOpen true true true true true false true 1 1 1 1 :=
  SST.d7d9FineStructureGate_blocked_if_any_prerequisite_missing
    true true true true true false true 1 1 1 1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

-- T075: SU(2)->SO(3) double cover, Dirac belt 4π null-homotopy, T(2,3) 2C₃ lift, and D6 gate.
example : SST.spinorToSO3 (-SST.spinorOne) = SST.spinorToSO3 SST.spinorOne :=
  (SST.spinorToSO3_double_cover_kernel SST.spinorOne).1

example (t : ℝ) : SST.diracBeltHomotopy 1 t = SST.spinorOne :=
  SST.diracBeltHomotopy_contracts_fourPi_loop.2.2.2.1 t

example : ((9 - 2 * 3 : ℤ) : ℝ) ≠ (2 : ℤ) + 1 / 2 :=
  (SST.topology_writhe_helicity_alone_not_spin_half 9 2 3 2 1 3 1).1

example : ¬ SST.d6SpinorConfigGateOpen false true true true true 1 :=
  SST.d6SpinorConfigGate_blocked_if_any_prerequisite_missing false true true true true 1
    (Or.inl rfl)

-- T076: spin-1/2 S_z vs Casimir S^2 separation, SO(3) integer-rep exclusion, calibrated Compton contrast, and D6 gate.
example : Matrix.mulVec (SST.spinOp (2 : ℝ) 2) SST.spinUp = ((2 / 2 : ℝ) : ℂ) • SST.spinUp :=
  (SST.spinZ_eigenvalues_pm_hbar_half 2 0).1

example : SST.spinCasimir (2 : ℝ) = (((3 / 4 * (2 : ℝ) ^ 2 : ℝ) : ℂ)) • 1 :=
  (SST.spinCasimir_eq_three_quarters_hbar_sq 2 SST.spinUp).1

example : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ≠ 3 / 4 :=
  (SST.classical_kks_and_SO3_integer_reps_not_spin_half 0 0 0 1 1 1 0).2.2.2.1

example : ¬ SST.d6SpinHalfGateOpen true true true true false true 1 :=
  SST.d6SpinHalfGate_blocked_if_any_prerequisite_missing true true true true false true 1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

-- T077: two-carrier swap involution, Pauli diagonal vanishing, singlet Casimir zero, and D6 gate.
example (Ψ : Fin 2 → Fin 2 → ℂ) : SST.twoCarrierSwap (SST.twoCarrierSwap Ψ) = Ψ :=
  (SST.twoCarrierSwap_involutive_and_spectrum Ψ 1).1

example : SST.twoSpinTotalCasimir (2 : ℝ) SST.spinSinglet = 0 :=
  (SST.twoSpin_singlet_triplet_decomposition_and_SU2_invariance 2 1 SST.spinSinglet
    (q := SST.spinorOne) (by simp [SST.spinorNormSq, SST.spinorOne])).2.1

example : SST.slaterTwoBody SST.spinUp SST.spinUp = 0 :=
  (SST.slaterTwoBody_antisymmetric_and_gl2_det SST.spinUp SST.spinDown 1 0 0 1).2.1

example : ¬ SST.d6FermionicExchangeGateOpen true true true true true false 1 :=
  SST.d6FermionicExchangeGate_blocked_if_any_prerequisite_missing true true true true true false 1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

-- T078: magnetic anomaly split, T(2,3) sign & T(p,2) QED exclusion, fitted-g circularity, and D8 gate.
example : SST.torusPQLeadingCoeff 2 3 = -(15 / 16) :=
  (SST.torus_pq_anomaly_coefficients_and_Tp2_exclusion 2 3 0 3 (by decide)).2.2.1.1

example : |(2.002 : ℝ) - 2| = 2 * |SST.magneticAnomaly 2.002 - SST.magneticAnomaly 2| :=
  (SST.magneticMoment_separate_g_and_anomaly_falsifiers 2.002 2 0 0 0 0 0).1

example : SST.gyromagneticRatio (2 * 5 * 13 / (3 * (7 / 2))) 3 5 * (7 / 2) = 13 :=
  (SST.magneticMoment_mass_inertia_and_calibrated_circularity
    (e := 3) (hbar := 7) (m_e := 5) (E₀ := 11) (c := 2) (K := 1) (α := 1) (μ_target := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1

example : ¬ SST.d8MagneticMomentGateOpen true true true true true false 1 1 :=
  SST.d8MagneticMomentGate_blocked_if_any_prerequisite_missing true true true true true false 1 1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

-- T079: single-parameter-freeze four-group hierarchy, transitive circularity, partial-PASS exclusion, and D9 gate.
example : SST.classicalElectronRadiusExpr 2 3 (5 * 7 ^ 2) =
    SST.siFineStructureFromCharge 2 3 11 7 * SST.reducedComptonLengthExpr 11 5 7 :=
  (SST.jointElectron_fourGroup_cross_consistency
    (e := 2) (M_I := 5) (E₀ := 5 * 7 ^ 2) (eps0 := 3) (mu0 := 1 / (3 * 7 ^ 2))
    (hbar := 11) (c := 7) (g_e := 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)).2.2.2.1

example : SST.bohrMagneton ((1 + 1 / 10 : ℝ) * 2) 11 ((1 + 1 / 5) * 5) /
    SST.bohrMagneton 2 11 5 = (1 + 1 / 10) / (1 + 1 / 5) :=
  (SST.single_parameter_freeze_couples_mass_and_moment_errors
    (e_ref := 2) (m_ref := 5) (eps0 := 3) (hbar := 11) (c := 7) (E₀ := 13)
    (δ_e := 1 / 10) (δ_M := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1

example : ¬ SST.d9JointElectronClosureGateOpen true true true true true true false true true true true :=
  SST.partial_sector_pass_not_joint_closure.1

example : ¬ SST.jointFourBoxContains 0 1 2 0 1 0 0 1 0 0 1 0 :=
  SST.joint_four_observable_box_containment_and_mismatch 0 1 2 0 1 0 0 1 0 0 1 0
    (Or.inl (Or.inl (by norm_num)))

-- T080: uncertainty trichotomy, Fan et al. (2023) 3-sigma rejection, K=2 rejection, and G9 gate.
example : SST.predictionRejected 2 (1 / 2) 0 1 0 0 :=
  (SST.physical_and_carrier_exclusion_criteria_T059_T069_T070_T078
    (e := 1) (hbar := 1) (E₀ := 1) (c := 1) (ε := 1 / 2) (a_lo := 2 / 1000) (a_hi := 3 / 1000)
    one_ne_zero one_ne_zero (by norm_num) le_rfl).1

example : SST.intervalDisjointRejected (2 / 1000 : ℝ) (3 / 1000)
    (115965218059 / 100000000000000 - 3 * (13 / 100000000000000))
    (115965218059 / 100000000000000 + 3 * (13 / 100000000000000)) :=
  (SST.physical_and_carrier_exclusion_criteria_T059_T069_T070_T078
    (e := 1) (hbar := 1) (E₀ := 1) (c := 1) (ε := 1 / 2) (a_lo := 2 / 1000) (a_hi := 3 / 1000)
    one_ne_zero one_ne_zero (by norm_num) le_rfl).2.2.1

example : ¬ (SST.intervalContainmentAccepted (0 : ℝ) 1 0 2 ∧
    SST.intervalDisjointRejected (0 : ℝ) 1 0 2) :=
  (SST.uncertainty_budget_trichotomy_and_monotonicity 0 0 0 0 0 0 0 1 0 1 0 2
    (by norm_num)).2.2.1

example : ¬ SST.g9EmpiricalValidationGateOpen true false true true true true true true :=
  SST.g9EmpiricalValidationGate_blocked_if_any_prerequisite_missing
    true false true true true true true true (Or.inr (Or.inl rfl))

-- T082: Sp(2n) J^2 = -I, Canon action-phase mass-shell clock dilation, and Kirchhoff central extension.
example : SST.Symplectic.symplecticJ 2 * SST.Symplectic.symplecticJ 2 = -1 ∧
    SST.Symplectic.IsSymplecticMatrix (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
  ⟨(SST.Symplectic.symplecticJ_skew_sq_and_group_closure 2 0 0 1 1 1).2.1,
    (SST.Symplectic.symplecticJ_skew_sq_and_group_closure 2 0 0 1 1 1).2.2.2.2.1⟩

example : SST.swirlClock (3 * 5 ^ 2 / SST.Symplectic.actionPhaseMassShell 5 3 20) 5 =
    20 / SST.Symplectic.actionPhaseMassShell 5 3 20 :=
  (SST.Symplectic.actionPhaseMassShell_hamilton_clock_and_fixedMomentum_guard
    (c := 5) (P := 3) (I := 0) (Ω₀ := 0) (E₀ := fun _ => 20)
    (by norm_num) (by norm_num) (hasDerivAt_const (0 : ℝ) (20 : ℝ))).2.2.2.1

example : SST.Symplectic.vortexPoissonBracket (fun _ : Fin 2 => (3 : ℝ))
    (SST.Symplectic.vortexLinearImpulseX (fun _ : Fin 2 => (3 : ℝ)))
    (SST.Symplectic.vortexLinearImpulseY (fun _ : Fin 2 => (3 : ℝ))) (fun _ => (0, 0)) = 6 := by
  have h := (SST.Symplectic.vortexPoissonBracket_central_extension_and_angular_algebra
    (fun _ : Fin 2 => (3 : ℝ)) (fun _ => by norm_num)
    (SST.Symplectic.vortexLinearImpulseX (fun _ : Fin 2 => (3 : ℝ)))
    (SST.Symplectic.vortexLinearImpulseY (fun _ : Fin 2 => (3 : ℝ))) (fun _ => (0, 0))).2.2.1
  simpa using h.trans (by norm_num)

-- T083: Solenoidal Lie bracket self-vanishing and KKS skew-symmetry.
example (η : SST.Symplectic.SolenoidalField) :
    SST.Symplectic.vortexLieBracket η η = 0 :=
  (SST.Symplectic.vortexLieBracket_skew_and_jacobi η η η).2.1

example (ω η₁ η₂ : SST.EulerSpace3 → SST.EulerSpace3) :
    SST.Symplectic.kksTwoForm ω η₁ η₂ = -SST.Symplectic.kksTwoForm ω η₂ η₁ :=
  (SST.Symplectic.kksTwoForm_skew_and_relabeling_degenerate ω η₁ η₂).1

-- T084: 3D boost inverse, Thomas-Wigner non-commutativity, and stationary proper time.
example : SST.Relativity.boost3DMatrix ![3 / 5, 0, 0] * SST.Relativity.boost3DMatrix ![0, 3 / 5, 0] ≠
    SST.Relativity.boost3DMatrix ![0, 3 / 5, 0] * SST.Relativity.boost3DMatrix ![3 / 5, 0, 0] :=
  (SST.Relativity.boost3D_lorentz_reduces_to_t081_and_thomas_wigner
    (0 : Fin 3 → ℝ) (by unfold SST.Relativity.betaSq3; norm_num) 0 (by norm_num) 0).2.2.2

example (x₀ : SST.EulerSpace3) :
    SST.Relativity.worldlineProperTime 5 (fun _ => x₀) 0 3 = 3 := by
  have h := (SST.Relativity.worldlineProperTime_bounds_and_strict_twin_inequality
    (c := 5) (t₀ := 0) (t₁ := 3) (x₀ := x₀) (x := fun _ => x₀)
    (by norm_num) (by norm_num) (by simp; exact continuousOn_const)
    (fun t _ => by simp)).2.2.1
  simpa using h

-- T085: Einstein-Aether luminal tensor speed, GR vs clock-only factor-of-2, and Cassini falsifier.
example : SST.Relativity.ppnLightDeflection 0 1 1 1 1 =
    (1 / 2 : ℝ) * SST.Relativity.ppnLightDeflection 1 1 1 1 1 :=
  (SST.Relativity.ppn_lightDeflection_exact_integral_and_clockOnly_factor_two 0 1 1 1
    (by norm_num)).2.2.2.2

example : SST.predictionRejected 0 (1 / 10) (1 / 10) SST.Relativity.cassiniGammaRef 3
    SST.Relativity.cassiniGammaSigma :=
  SST.Relativity.cassini_ppn_falsifies_clockOnly_gamma_zero.1

-- T086: Newton Shell Theorem (exterior 1/r, interior constant) and weak-field optical Lagrangian limit.
example : SST.Gravity.shellPotential 2 3 1 5 = SST.Gravity.newtonianGravPotential 2 3 5 ∧
    SST.Gravity.shellPotential 2 3 5 1 = -(2 * 3) / 5 :=
  ⟨(SST.Gravity.newton_shell_theorem 2 3 (by norm_num) (by norm_num) (by norm_num)).2.1 (by norm_num),
   (SST.Gravity.newton_shell_theorem 2 3 (by norm_num) (by norm_num) (by norm_num)).2.2 (by norm_num)⟩

example : SST.Gravity.opticalActionLagrangian 2 5 0 3 = -(2 * 5 ^ 2) * SST.swirlClock 3 5 :=
  (SST.Gravity.opticalLagrangian_newtonian_limit_and_pn_remainder
    (m := 2) (c := 5) (Φ := 0) (v := 3) (by norm_num) (by norm_num) (by norm_num)).1

-- T087: UFF/WEP K=1 equivalence, MICROSCOPE K=2 falsifier, and G_swirl anti-circularity.
example : SST.Gravity.eotvosParameter (9 / 1) (9 / 2) = 2 / 3 ∧
    SST.predictionRejected (2 / 3) (1 / 10) (1 / 10) 0 3 SST.Gravity.microscopeEtaSigma :=
  ⟨(SST.Gravity.microscope_falsifies_K_mismatch_and_euler_K_two (K_A := 1) (K_B := 2) (g := 9)
    (by norm_num) (by norm_num) (by norm_num)).1,
   (SST.Gravity.microscope_falsifies_K_mismatch_and_euler_K_two (K_A := 1) (K_B := 2) (g := 9)
    (by norm_num) (by norm_num) (by norm_num)).2.1⟩

example : SST.Gravity.comptonBalanceTanSq 5 3 7 (5 * 3 ^ 2 / 7) = 1 :=
  (SST.Gravity.canon_gswirl_circularity_balanceAngle_and_buoyancy_obstruction
    (G := 11) (M_e := 5) (hbar := 7) (c := 3) (v_star := 2) (ρ_f := 1) (ρ₁ := 2) (ρ₂ := 3) (g := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (7 * 11 / 3 ^ 5) rfl).2.1

-- T088: Canon radiation normalization no-go, plane-wave d'Alembert, and A044 subluminality.
example (dtA curlA : SST.EulerSpace3) :
    SST.Radiation.radiationWaveSpeedSq ((2 : ℝ) ^ (-2 : ℤ) * 3) ((2 : ℝ) ^ (-2 : ℤ) * 7) =
      SST.Radiation.radiationWaveSpeedSq 3 7 :=
  ((SST.Radiation.radiation_normalization_nogo_and_speed_ratio 3 7 2 dtA curlA).1 (by norm_num)).2

example : SST.Radiation.a044GroupSpeedRatio 0 2 = 1 ∧
    SST.Radiation.a044GroupSpeedRatio ((1 / 2 : ℝ) ^ 2) 2 < 1 :=
  ⟨(SST.Radiation.a044_dispersion_groupSpeed_and_threshold (E := 1) (E_star := 2) (m_e := 1)
    (by norm_num) (by norm_num) (by decide : 1 ≤ 2)).2.2.2.2.1,
   (SST.Radiation.a044_dispersion_groupSpeed_and_threshold (E := 1) (E_star := 2) (m_e := 1)
    (by norm_num) (by norm_num) (by decide : 1 ≤ 2)).2.2.1⟩

-- T089: Maxwell stress tensor trace = -u_EM and plane-wave radiation pressure.
example (E B : SST.Helicity.VectorField) (q : SST.Helicity.SpaceTime) :
    SST.Radiation.maxwellStressTensor E B 2 3 0 0 q +
      SST.Radiation.maxwellStressTensor E B 2 3 1 1 q +
      SST.Radiation.maxwellStressTensor E B 2 3 2 2 q =
      -SST.emEnergyDensity E B 2 3 q :=
  (SST.Radiation.maxwell_stressTensor_symmetry_trace_and_radiationPressure E B 2 3 1 1 q).2.1
