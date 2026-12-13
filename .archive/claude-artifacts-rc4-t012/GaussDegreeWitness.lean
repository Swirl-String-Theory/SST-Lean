import SST

/-!
# `GaussDegreeData` inhabitant: two coplanar unit circles, degree 0, `n = 0` sheets

STATUS: **NOT COMPILED.** Written without access to Lean/Mathlib. Lemma names marked
`-- CHECK` are the ones most likely to need adjusting against the pinned Mathlib.

What this shows: the 17 fields of `GaussDegreeData` are jointly satisfiable, and
`gaussLinking_eq_degree` can be applied end-to-end.
What this does NOT show: anything about the fields that carry content
(`bijective`, `change_area`, `source_coverage` with real sheets, `count_constant` with
overlapping images). With `n = 0` all of them are vacuous. A Hopf-link witness
(degree ±1) is a separate, much larger obligation.
-/

open MeasureTheory Set
open SST.ThinTube

namespace SST.ThinTube.Witness

noncomputable section

/-- Unit circle with centre `(x, 0, 0)` in the plane `z = 0`, parametrised on `[0, 1]`. -/
def circlePosition (x s : ℝ) : Space :=
  (x + Real.cos (2 * Real.pi * s)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    Real.sin (2 * Real.pi * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

theorem circlePosition_contDiff (x : ℝ) : ContDiff ℝ 2 (circlePosition x) := by
  unfold circlePosition
  fun_prop

def circleCore (x : ℝ) : Core where
  position := circlePosition x
  tangent := deriv (circlePosition x)
  continuous_position := (circlePosition_contDiff x).continuous
  continuous_tangent := (circlePosition_contDiff x).differentiable_deriv_two.continuous
  hasDerivAt := fun s _ =>
    ((circlePosition_contDiff x).differentiable (by norm_num) s).hasDerivAt
  closed := by simp [circlePosition, Real.cos_two_pi, Real.sin_two_pi]

theorem circlePosition_apply_two (x s : ℝ) : (circlePosition x s) 2 = 0 := by
  simp [circlePosition]

/-- The tangent has no vertical component: the position has constant third coordinate. -/
theorem circleTangent_apply_two (x s : ℝ) : (deriv (circlePosition x) s) 2 = 0 := by
  have hf := ((circlePosition_contDiff x).differentiable (by norm_num) s).hasDerivAt
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hf
  have hz : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ circlePosition x = fun _ => 0 := by
    funext u
    simpa using circlePosition_apply_two x u
  rw [hz] at h
  simpa using h.unique (hasDerivAt_const s (0 : ℝ))

theorem circleCore_coplanar (x : ℝ) :
    ∀ s ∈ parameterInterval,
      (circleCore x).position s 2 = 0 ∧ (circleCore x).tangent s 2 = 0 :=
  fun s _ => ⟨circlePosition_apply_two x s, circleTangent_apply_two x s⟩

/-- Pointwise form of the vanishing used inside `gaussLinking_eq_zero_of_coplanar`.
Suggest promoting this to `GaussDegree.lean` and reusing it there. -/
theorem gaussJacobian_eq_zero_of_coplanar {C D : Core}
    (hC : ∀ s ∈ parameterInterval, C.position s 2 = 0 ∧ C.tangent s 2 = 0)
    (hD : ∀ t ∈ parameterInterval, D.position t 2 = 0 ∧ D.tangent t 2 = 0)
    {z : Parameters} (hz : z ∈ parameterSquare) : gaussJacobian C D z = 0 := by
  have hc := hC z.1 hz.1
  have hd := hD z.2 hz.2
  have hDiff : ((C.position z.1 - D.position z.2).ofLp) 2 = 0 := by
    rw [PiLp.sub_apply, hc.1, hd.1, sub_self]
  have hv : (C.tangent z.1).ofLp 2 = 0 := hc.2
  have hw : (D.tangent z.2).ofLp 2 = 0 := hd.2
  rw [gaussJacobian_eq_kernel, gaussKernel_eq_triple]
  simp only [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  simp [hDiff, hv, hw]

def northPole : Space := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem northPole_mem_sphere : northPole ∈ Metric.sphere (0 : Space) 1 := by
  simp [northPole, EuclideanSpace.norm_single]

/-- Total mass `4π`, concentrated at the north pole (supported on the unit sphere). -/
def poleArea : Measure Space :=
  ENNReal.ofReal (4 * Real.pi) • Measure.dirac northPole

/-- Gauss-degree data with zero sheets for two coplanar circles. -/
def coplanarData : GaussDegreeData (circleCore 0) (circleCore 3) where
  area := poleArea
  area_total := by simp [poleArea]
  area_supported := by
    have hc : ENNReal.ofReal (4 * Real.pi) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [poleArea, Measure.ae_smul_measure_eq hc, ae_dirac_eq, Filter.eventually_pure]  -- CHECK
    exact northPole_mem_sphere
  n := 0
  source := fun i => i.elim0
  image := fun i => i.elim0
  sign := fun i => i.elim0
  source_measurable := fun i => i.elim0
  image_measurable := fun i => i.elim0
  source_disjoint := by intro i; exact i.elim0
  source_inside := fun i => i.elim0
  source_coverage := by
    filter_upwards [ae_parameterSquare] with z hz hJ
    exact absurd (gaussJacobian_eq_zero_of_coplanar (circleCore_coplanar 0)
      (circleCore_coplanar 3) hz) hJ
  bijective := fun i => i.elim0
  unit_sign := fun i => i.elim0
  signed_jacobian := fun i => i.elim0
  change_area := fun i => i.elim0
  regularValue := northPole
  regularValue_on_sphere := northPole_mem_sphere
  regular_fiber := by
    intro z hz h
    exfalso
    have h2 := congrArg (fun v : Space => v 2) h
    simp [gaussMap, gaussDifference, circleCore, circlePosition_apply_two, northPole] at h2  -- CHECK
  count_constant := ae_of_all _ fun y => by simp [sheetCount]

theorem coplanarData_degree : coplanarData.degree = 0 := by
  simp [GaussDegreeData.degree, sheetCount]

/-- Circles of radius 1 with centres at distance 3 are at distance at least 1. -/
theorem circles_separated : Separated (circleCore 0) (circleCore 3) 1 := by
  refine ⟨one_pos, fun s _ t _ => ?_⟩
  have h0 := PiLp.norm_apply_le
    ((circleCore 0).position s - (circleCore 3).position t) (0 : Fin 3)               -- CHECK
  have hcos := Real.neg_one_le_cos (2 * Real.pi * s)
  have hcos' := Real.cos_le_one (2 * Real.pi * s)
  have hcos2 := Real.cos_le_one (2 * Real.pi * t)
  have hcos3 := Real.neg_one_le_cos (2 * Real.pi * t)
  have hc : ((circleCore 0).position s - (circleCore 3).position t) 0 =
      Real.cos (2 * Real.pi * s) - (3 + Real.cos (2 * Real.pi * t)) := by
    simp [circleCore, circlePosition]                                                  -- CHECK
  rw [hc, Real.norm_eq_abs] at h0
  have : 1 ≤ |Real.cos (2 * Real.pi * s) - (3 + Real.cos (2 * Real.pi * t))| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  linarith

/-- End-to-end use of `gaussLinking_eq_degree` on the inhabitant. -/
theorem coplanar_gaussLinking_eq_zero :
    gaussLinking (circleCore 0) (circleCore 3) = 0 := by
  rw [gaussLinking_eq_degree circles_separated coplanarData, coplanarData_degree]
  simp

end

end SST.ThinTube.Witness
