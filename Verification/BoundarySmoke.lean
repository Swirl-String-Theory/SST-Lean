import SST

open SST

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
