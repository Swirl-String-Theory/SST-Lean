import SST.Vorticity.GaussDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# `GaussDegreeData` inhabitant: two coplanar unit circles, degree 0, `n = 0` sheets

Classification: **DEGREE_ZERO_ABSTRACT_INHABITANT**.

Two unit circles in the plane `z = 0` with centres `(0, 0, 0)` and `(3, 0, 0)`. The Gauss
Jacobian vanishes at every point of the parameter square
(`gaussJacobian_eq_zero_of_coplanar_pointwise`), so a degree certificate with zero sheets
exists.

The `area` field is `4π` times the Dirac measure at the north pole. It is supported on the
unit sphere and has total mass `4π`, as the interface requires, but it is **not** the canonical
surface-area measure on the sphere. This module therefore provides no nontrivial spherical-area
witness.

What this shows: the fields of `GaussDegreeData` are jointly satisfiable without weakening the
interface, and `gaussLinking_eq_degree` applies end to end, giving degree exactly `0`.
What this does NOT show: anything about the fields that carry content (`bijective`,
`change_area`, `source_coverage` with real sheets, `count_constant` with overlapping images).
With `n = 0` they hold vacuously. A Hopf-link witness (degree ±1) remains a separate obligation.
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
  have hArg : ContDiff ℝ 2 fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
  have hCos := Real.contDiff_cos.comp hArg
  have hSin := Real.contDiff_sin.comp hArg
  exact ((contDiff_const.add hCos).smul contDiff_const).add (hSin.smul contDiff_const)

def circleCore (x : ℝ) : Core where
  position := circlePosition x
  tangent := deriv (circlePosition x)
  continuous_position := (circlePosition_contDiff x).continuous
  continuous_tangent := (circlePosition_contDiff x).continuous_deriv (by norm_num)
  hasDerivAt := fun s _ =>
    ((circlePosition_contDiff x).differentiable (by norm_num) s).hasDerivAt
  closed := by simp [circlePosition, Real.cos_two_pi, Real.sin_two_pi]

@[simp] theorem circleCore_position (x : ℝ) : (circleCore x).position = circlePosition x := rfl

@[simp] theorem circleCore_tangent (x : ℝ) : (circleCore x).tangent = deriv (circlePosition x) :=
  rfl

theorem circlePosition_apply_zero (x s : ℝ) :
    (circlePosition x s) 0 = x + Real.cos (2 * Real.pi * s) := by
  simp [circlePosition]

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

/-- Circles of radius 1 with centres at distance 3 are at distance at least 1. -/
theorem circles_separated : Separated (circleCore 0) (circleCore 3) 1 := by
  refine ⟨one_pos, fun s _ t _ => ?_⟩
  set d := (circleCore 0).position s - (circleCore 3).position t
  have h0 : ‖d 0‖ ≤ ‖d‖ := PiLp.norm_apply_le d 0
  have hc : d 0 = Real.cos (2 * Real.pi * s) - (3 + Real.cos (2 * Real.pi * t)) := by
    simp only [d, PiLp.sub_apply, circleCore_position, circlePosition_apply_zero, zero_add]
  have hcos := Real.cos_le_one (2 * Real.pi * s)
  have hcos' := Real.neg_one_le_cos (2 * Real.pi * t)
  rw [hc, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h0
  linarith

/-- The Gauss Jacobian of the two circles vanishes at every point of the parameter square. -/
theorem circles_gaussJacobian_eq_zero {z : Parameters} (hz : z ∈ parameterSquare) :
    gaussJacobian (circleCore 0) (circleCore 3) z = 0 :=
  gaussJacobian_eq_zero_of_coplanar_pointwise (circleCore_coplanar 0) (circleCore_coplanar 3) hz

def northPole : Space := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem northPole_mem_sphere : northPole ∈ Metric.sphere (0 : Space) 1 := by
  simp [northPole]

/-- Total mass `4π`, concentrated at the north pole. Not the surface-area measure. -/
def poleArea : Measure Space :=
  ENNReal.ofReal (4 * Real.pi) • Measure.dirac northPole

/-- Gauss-degree data with zero sheets for two coplanar circles. -/
def coplanarData : GaussDegreeData (circleCore 0) (circleCore 3) where
  area := poleArea
  area_total := by simp [poleArea]
  area_supported := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr northPole_mem_sphere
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
    exact absurd (circles_gaussJacobian_eq_zero hz) hJ
  bijective := fun i => i.elim0
  unit_sign := fun i => i.elim0
  signed_jacobian := fun i => i.elim0
  change_area := fun i => i.elim0
  regularValue := northPole
  regularValue_on_sphere := northPole_mem_sphere
  regular_fiber := by
    intro z _ h
    exfalso
    have h2 := congrArg (fun v : Space => v 2) h
    simp [gaussMap, gaussDifference, circlePosition_apply_two, northPole] at h2
  count_constant := ae_of_all _ fun y => by simp [sheetCount]

/-- The inhabitant has degree exactly zero. -/
theorem coplanarData_degree : coplanarData.degree = 0 := by
  have : IsEmpty (Fin coplanarData.n) := Fin.isEmpty'
  unfold GaussDegreeData.degree sheetCount
  exact Fintype.sum_empty _

/-- End-to-end use of `gaussLinking_eq_degree` on the inhabitant. -/
theorem coplanar_gaussLinking_eq_degree :
    gaussLinking (circleCore 0) (circleCore 3) = (coplanarData.degree : ℝ) :=
  gaussLinking_eq_degree circles_separated coplanarData

theorem coplanar_gaussLinking_eq_zero :
    gaussLinking (circleCore 0) (circleCore 3) = 0 := by
  rw [coplanar_gaussLinking_eq_degree, coplanarData_degree, Int.cast_zero]

end

end SST.ThinTube.Witness
