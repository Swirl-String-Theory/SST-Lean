import SST.Vorticity.GaussDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hopf link: explicit cores, Gauss Jacobian in closed form, exact regular fibers

STATUS: compiled against Lean 4.34.0-rc2 / Mathlib 85e3a25e, no `sorry`.

Configuration (θ = 2π s, φ = 2π t):
  C(s) = (cos θ, sin θ, 0)            unit circle in the xy-plane about 0
  D(t) = (1 + cos φ, 0, sin φ)        unit circle in the xz-plane about (1,0,0)

Results:
* `hopfDiff_normSq`      |D − C|² = 1 + 2(1+cos φ)(1−cos θ) = 3 + 2T = 1 + 2P
* `hopf_separated`       Separated C D 1
* `hopf_jacobian_eq`     J(s,t) = 4π² T / |D − C|³ with T = cos φ − cos θ (1 + cos φ)
* `hopf_jacobian_eq_P`   J = 4π² (P − 1) / (1 + 2P)^{3/2} with P = (1 − cos θ)(1 + cos φ)
* `hopf_jacobian_zero_iff`, `hopf_jacobian_pos_iff`   zero set and positivity region of J
* reflection lemmas      s ↦ 1−s flips y, t ↦ 1−t flips z, J is invariant
* `hopf_gaussMap_quadrant`  (0,1/2)² maps into {y < 0, z > 0}
* `hopf_fiber_yMinus`, `hopf_fiber_yPlus`   exact fibers of ∓e₀ on the domain [0,1)²
* `hopfShiftC`, `hopfShiftD`   cores shifted by 1/4, whose ∓e₀ fibers are interior
* `hopfShift_degree_of_regularValue`   any `GaussDegreeData` for the shifted cores with
  regular value ∓e₀ has degree −1, and the Gauss linking integral is −1

Not proved here: existence of `GaussDegreeData` for these cores (sheet decomposition,
area formula, count constancy), or the type of the singularities on the critical set `J = 0`.
-/

open SST.ThinTube Set
open scoped Matrix

namespace SST.ThinTube.Hopf

noncomputable section

/-! ### Basis vectors and the two circles -/

def e0 : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
def e1 : Space := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
def e2 : Space := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

def hopfC (s : ℝ) : Space :=
  Real.cos (2 * Real.pi * s) • e0 + Real.sin (2 * Real.pi * s) • e1

def hopfD (t : ℝ) : Space :=
  (1 + Real.cos (2 * Real.pi * t)) • e0 + Real.sin (2 * Real.pi * t) • e2

def hopfCTangent (s : ℝ) : Space :=
  (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) • e0 +
    (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) • e1

def hopfDTangent (t : ℝ) : Space :=
  (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) • e0 +
    (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) • e2

theorem hopfC_hasDerivAt (s : ℝ) : HasDerivAt hopfC (hopfCTangent s) s := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
  have := (h1.cos.smul_const e0).add (h1.sin.smul_const e1)
  exact this

theorem hopfD_hasDerivAt (t : ℝ) : HasDerivAt hopfD (hopfDTangent t) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have := ((h1.cos.const_add 1).smul_const e0).add (h1.sin.smul_const e2)
  exact this

def hopfCoreC : Core where
  position := hopfC
  tangent := hopfCTangent
  continuous_position := continuous_iff_continuousAt.2 fun s => (hopfC_hasDerivAt s).continuousAt
  continuous_tangent := by unfold hopfCTangent; fun_prop
  hasDerivAt := fun s _ => hopfC_hasDerivAt s
  closed := by simp [hopfC, Real.cos_two_pi, Real.sin_two_pi]

def hopfCoreD : Core where
  position := hopfD
  tangent := hopfDTangent
  continuous_position := continuous_iff_continuousAt.2 fun t => (hopfD_hasDerivAt t).continuousAt
  continuous_tangent := by unfold hopfDTangent; fun_prop
  hasDerivAt := fun t _ => hopfD_hasDerivAt t
  closed := by simp [hopfD, Real.cos_two_pi, Real.sin_two_pi]

/-! ### Coordinates -/

@[simp] theorem hopfC_apply_zero (s : ℝ) : hopfC s 0 = Real.cos (2 * Real.pi * s) := by
  simp [hopfC, e0, e1]
@[simp] theorem hopfC_apply_one (s : ℝ) : hopfC s 1 = Real.sin (2 * Real.pi * s) := by
  simp [hopfC, e0, e1]
@[simp] theorem hopfC_apply_two (s : ℝ) : hopfC s 2 = 0 := by
  simp [hopfC, e0, e1]
@[simp] theorem hopfD_apply_zero (t : ℝ) : hopfD t 0 = 1 + Real.cos (2 * Real.pi * t) := by
  simp [hopfD, e0, e2]
@[simp] theorem hopfD_apply_one (t : ℝ) : hopfD t 1 = 0 := by
  simp [hopfD, e0, e2]
@[simp] theorem hopfD_apply_two (t : ℝ) : hopfD t 2 = Real.sin (2 * Real.pi * t) := by
  simp [hopfD, e0, e2]

@[simp] theorem hopfCTangent_apply_zero (s : ℝ) :
    hopfCTangent s 0 = -Real.sin (2 * Real.pi * s) * (2 * Real.pi) := by
  simp [hopfCTangent, e0, e1]
@[simp] theorem hopfCTangent_apply_one (s : ℝ) :
    hopfCTangent s 1 = Real.cos (2 * Real.pi * s) * (2 * Real.pi) := by
  simp [hopfCTangent, e0, e1]
@[simp] theorem hopfCTangent_apply_two (s : ℝ) : hopfCTangent s 2 = 0 := by
  simp [hopfCTangent, e0, e1]
@[simp] theorem hopfDTangent_apply_zero (t : ℝ) :
    hopfDTangent t 0 = -Real.sin (2 * Real.pi * t) * (2 * Real.pi) := by
  simp [hopfDTangent, e0, e2]
@[simp] theorem hopfDTangent_apply_one (t : ℝ) : hopfDTangent t 1 = 0 := by
  simp [hopfDTangent, e0, e2]
@[simp] theorem hopfDTangent_apply_two (t : ℝ) :
    hopfDTangent t 2 = Real.cos (2 * Real.pi * t) * (2 * Real.pi) := by
  simp [hopfDTangent, e0, e2]

/-- The Gauss difference `D(t) − C(s)`. -/
def hopfDiff (s t : ℝ) : Space := hopfD t - hopfC s

theorem gaussDifference_hopf (s t : ℝ) :
    gaussDifference hopfCoreC hopfCoreD (s, t) = hopfDiff s t := rfl

theorem hopfDiff_apply_zero (s t : ℝ) :
    hopfDiff s t 0 = 1 + Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * s) := by
  simp [hopfDiff]
theorem hopfDiff_apply_one (s t : ℝ) : hopfDiff s t 1 = -Real.sin (2 * Real.pi * s) := by
  simp [hopfDiff]
theorem hopfDiff_apply_two (s t : ℝ) : hopfDiff s t 2 = Real.sin (2 * Real.pi * t) := by
  simp [hopfDiff]

theorem norm_sq_eq3 (v : Space) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-! ### Distance, separation -/

theorem hopfDiff_normSq (s t : ℝ) :
    ‖hopfDiff s t‖ ^ 2 =
      1 + 2 * (1 + Real.cos (2 * Real.pi * t)) * (1 - Real.cos (2 * Real.pi * s)) := by
  rw [norm_sq_eq3, hopfDiff_apply_zero, hopfDiff_apply_one, hopfDiff_apply_two]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t) +
    Real.sin_sq_add_cos_sq (2 * Real.pi * s)

theorem hopfDiff_norm_ge_one (s t : ℝ) : 1 ≤ ‖hopfDiff s t‖ := by
  have h := hopfDiff_normSq s t
  have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
  have h2 := Real.cos_le_one (2 * Real.pi * s)
  have h3 : 0 ≤ (1 + Real.cos (2 * Real.pi * t)) * (1 - Real.cos (2 * Real.pi * s)) :=
    mul_nonneg (by linarith) (by linarith)
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (hopfDiff s t)]

theorem hopfDist_ge_one (s t : ℝ) : 1 ≤ ‖hopfC s - hopfD t‖ := by
  have : ‖hopfC s - hopfD t‖ = ‖hopfDiff s t‖ := norm_sub_rev _ _
  rw [this]
  exact hopfDiff_norm_ge_one s t

theorem hopf_separated : Separated hopfCoreC hopfCoreD 1 :=
  ⟨one_pos, fun s _ t _ => hopfDist_ge_one s t⟩

/-! ### The Jacobian in closed form -/

def hopfT (θ φ : ℝ) : ℝ := Real.cos φ - Real.cos θ * (1 + Real.cos φ)

/-- `|D − C|² = 3 + 2T`. -/
theorem hopfDiff_normSq_eq_T (s t : ℝ) :
    ‖hopfDiff s t‖ ^ 2 = 3 + 2 * hopfT (2 * Real.pi * s) (2 * Real.pi * t) := by
  rw [hopfDiff_normSq, hopfT]; ring

theorem hopf_triple (s t : ℝ) :
    (hopfC s - hopfD t).ofLp ⬝ᵥ ((hopfCTangent s).ofLp ⨯₃ (hopfDTangent t).ofLp) =
      4 * Real.pi ^ 2 * hopfT (2 * Real.pi * s) (2 * Real.pi * t) := by
  simp only [cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  simp [hopfT]
  linear_combination
    (4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * t)) * Real.sin_sq_add_cos_sq (2 * Real.pi * s) -
    (4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s)) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)

theorem hopf_jacobian_eq (s t : ℝ) :
    gaussJacobian hopfCoreC hopfCoreD (s, t) =
      4 * Real.pi ^ 2 * hopfT (2 * Real.pi * s) (2 * Real.pi * t) / ‖hopfDiff s t‖ ^ 3 := by
  have hN : ‖hopfDiff s t‖ ≠ 0 :=
    (lt_of_lt_of_le one_pos (hopfDiff_norm_ge_one s t)).ne'
  have hN' : ‖hopfC s - hopfD t‖ = ‖hopfDiff s t‖ := norm_sub_rev _ _
  have e : gaussJacobian hopfCoreC hopfCoreD (s, t) =
      4 * Real.pi * (((hopfC s - hopfD t).ofLp ⬝ᵥ
        ((hopfCTangent s).ofLp ⨯₃ (hopfDTangent t).ofLp)) /
        (4 * Real.pi * ‖hopfC s - hopfD t‖ ^ 3)) := by
    rw [gaussJacobian_eq_kernel, gaussKernel_eq_triple]; rfl
  rw [e, hopf_triple, hN']
  field_simp

/-- The Jacobian is positive exactly where `cos θ (1 + cos φ) < cos φ`, i.e. `P > 1`. -/
theorem hopf_jacobian_pos_iff (s t : ℝ) :
    0 < gaussJacobian hopfCoreC hopfCoreD (s, t) ↔
      Real.cos (2 * Real.pi * s) * (1 + Real.cos (2 * Real.pi * t)) <
        Real.cos (2 * Real.pi * t) := by
  have hN : 0 < ‖hopfDiff s t‖ ^ 3 :=
    pow_pos (lt_of_lt_of_le one_pos (hopfDiff_norm_ge_one s t)) 3
  rw [hopf_jacobian_eq, div_pos_iff_of_pos_right hN,
    mul_pos_iff_of_pos_left (by positivity), hopfT, sub_pos]

/-- `J = 0` exactly on `cos θ (1 + cos φ) = cos φ`. -/
theorem hopf_jacobian_zero_iff (s t : ℝ) :
    gaussJacobian hopfCoreC hopfCoreD (s, t) = 0 ↔
      Real.cos (2 * Real.pi * s) * (1 + Real.cos (2 * Real.pi * t)) =
        Real.cos (2 * Real.pi * t) := by
  have hN : ‖hopfDiff s t‖ ^ 3 ≠ 0 :=
    (pow_pos (lt_of_lt_of_le one_pos (hopfDiff_norm_ge_one s t)) 3).ne'
  rw [hopf_jacobian_eq, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have h' := (mul_eq_zero.mp h).resolve_left (by positivity)
      unfold hopfT at h'
      linarith
    · exact absurd h hN
  · intro h
    left
    unfold hopfT
    rw [show Real.cos (2 * Real.pi * t) -
        Real.cos (2 * Real.pi * s) * (1 + Real.cos (2 * Real.pi * t)) = 0 by linarith]
    ring

/-! ### Reflections -/

theorem cos_two_pi_one_sub (s : ℝ) :
    Real.cos (2 * Real.pi * (1 - s)) = Real.cos (2 * Real.pi * s) := by
  rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.cos_two_pi_sub]

theorem sin_two_pi_one_sub (s : ℝ) :
    Real.sin (2 * Real.pi * (1 - s)) = -Real.sin (2 * Real.pi * s) := by
  rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.sin_two_pi_sub]

theorem hopfDiff_reflect_s (s t : ℝ) :
    hopfDiff (1 - s) t 0 = hopfDiff s t 0 ∧ hopfDiff (1 - s) t 1 = -hopfDiff s t 1 ∧
      hopfDiff (1 - s) t 2 = hopfDiff s t 2 := by
  simp only [hopfDiff_apply_zero, hopfDiff_apply_one, hopfDiff_apply_two,
    cos_two_pi_one_sub, sin_two_pi_one_sub, neg_neg, and_self]

theorem hopfDiff_reflect_t (s t : ℝ) :
    hopfDiff s (1 - t) 0 = hopfDiff s t 0 ∧ hopfDiff s (1 - t) 1 = hopfDiff s t 1 ∧
      hopfDiff s (1 - t) 2 = -hopfDiff s t 2 := by
  simp only [hopfDiff_apply_zero, hopfDiff_apply_one, hopfDiff_apply_two,
    cos_two_pi_one_sub, sin_two_pi_one_sub, and_self]

theorem hopfDiff_norm_reflect_s (s t : ℝ) : ‖hopfDiff (1 - s) t‖ = ‖hopfDiff s t‖ := by
  have h := hopfDiff_normSq (1 - s) t
  have h' := hopfDiff_normSq s t
  rw [cos_two_pi_one_sub] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.trans h'.symm)

theorem hopfDiff_norm_reflect_t (s t : ℝ) : ‖hopfDiff s (1 - t)‖ = ‖hopfDiff s t‖ := by
  have h := hopfDiff_normSq s (1 - t)
  have h' := hopfDiff_normSq s t
  rw [cos_two_pi_one_sub] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.trans h'.symm)

/-- Coordinates of the Gauss map. -/
theorem hopf_gaussMap_apply (s t : ℝ) (k : Fin 3) :
    (gaussMap hopfCoreC hopfCoreD (s, t)) k = ‖hopfDiff s t‖⁻¹ * hopfDiff s t k := by
  change (‖hopfDiff s t‖⁻¹ • hopfDiff s t) k = _
  simp

theorem hopf_gaussMap_reflect_s (s t : ℝ) :
    (gaussMap hopfCoreC hopfCoreD (1 - s, t)) 0 = (gaussMap hopfCoreC hopfCoreD (s, t)) 0 ∧
    (gaussMap hopfCoreC hopfCoreD (1 - s, t)) 1 = -(gaussMap hopfCoreC hopfCoreD (s, t)) 1 ∧
    (gaussMap hopfCoreC hopfCoreD (1 - s, t)) 2 = (gaussMap hopfCoreC hopfCoreD (s, t)) 2 := by
  obtain ⟨h0, h1, h2⟩ := hopfDiff_reflect_s s t
  simp only [hopf_gaussMap_apply, hopfDiff_norm_reflect_s, h0, h1, h2, mul_neg, and_self]

theorem hopf_gaussMap_reflect_t (s t : ℝ) :
    (gaussMap hopfCoreC hopfCoreD (s, 1 - t)) 0 = (gaussMap hopfCoreC hopfCoreD (s, t)) 0 ∧
    (gaussMap hopfCoreC hopfCoreD (s, 1 - t)) 1 = (gaussMap hopfCoreC hopfCoreD (s, t)) 1 ∧
    (gaussMap hopfCoreC hopfCoreD (s, 1 - t)) 2 = -(gaussMap hopfCoreC hopfCoreD (s, t)) 2 := by
  obtain ⟨h0, h1, h2⟩ := hopfDiff_reflect_t s t
  simp only [hopf_gaussMap_apply, hopfDiff_norm_reflect_t, h0, h1, h2, mul_neg, and_self]

/-- The Jacobian is invariant under both reflections. -/
theorem hopf_jacobian_reflect_s (s t : ℝ) :
    gaussJacobian hopfCoreC hopfCoreD (1 - s, t) = gaussJacobian hopfCoreC hopfCoreD (s, t) := by
  rw [hopf_jacobian_eq, hopf_jacobian_eq, hopfDiff_norm_reflect_s]
  simp only [hopfT, cos_two_pi_one_sub]

theorem hopf_jacobian_reflect_t (s t : ℝ) :
    gaussJacobian hopfCoreC hopfCoreD (s, 1 - t) = gaussJacobian hopfCoreC hopfCoreD (s, t) := by
  rw [hopf_jacobian_eq, hopf_jacobian_eq, hopfDiff_norm_reflect_t]
  simp only [hopfT, cos_two_pi_one_sub]

/-! ### Quadrant lemma -/

/-- The open quadrant `(0, 1/2)²` maps into the lune `{y < 0, z > 0}`. -/
theorem hopf_gaussMap_quadrant {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (gaussMap hopfCoreC hopfCoreD (s, t)) 1 < 0 ∧ 0 < (gaussMap hopfCoreC hopfCoreD (s, t)) 2 := by
  have hsin_s : 0 < Real.sin (2 * Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
      (by nlinarith [Real.pi_pos, hs.2])
  have hsin_t : 0 < Real.sin (2 * Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
      (by nlinarith [Real.pi_pos, ht.2])
  have hN : 0 < ‖hopfDiff s t‖⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le one_pos (hopfDiff_norm_ge_one s t))
  rw [hopf_gaussMap_apply, hopf_gaussMap_apply, hopfDiff_apply_one, hopfDiff_apply_two]
  exact ⟨mul_neg_of_pos_of_neg hN (by linarith), mul_pos hN hsin_t⟩

/-! ### The `P` form of the Jacobian -/

def hopfP (θ φ : ℝ) : ℝ := (1 - Real.cos θ) * (1 + Real.cos φ)

theorem hopfT_eq_P_sub_one (θ φ : ℝ) : hopfT θ φ = hopfP θ φ - 1 := by
  unfold hopfT hopfP
  ring

theorem hopfP_nonneg (θ φ : ℝ) : 0 ≤ hopfP θ φ :=
  mul_nonneg (by linarith [Real.cos_le_one θ]) (by linarith [Real.neg_one_le_cos φ])

/-- `|D − C|² = 1 + 2P`. -/
theorem hopfDiff_normSq_eq_P (s t : ℝ) :
    ‖hopfDiff s t‖ ^ 2 = 1 + 2 * hopfP (2 * Real.pi * s) (2 * Real.pi * t) := by
  rw [hopfDiff_normSq, hopfP]
  ring

/-- `J = 4π² (P − 1) / (1 + 2P)^{3/2}`. -/
theorem hopf_jacobian_eq_P (s t : ℝ) :
    gaussJacobian hopfCoreC hopfCoreD (s, t) =
      4 * Real.pi ^ 2 * (hopfP (2 * Real.pi * s) (2 * Real.pi * t) - 1) /
        (1 + 2 * hopfP (2 * Real.pi * s) (2 * Real.pi * t)) ^ ((3 : ℝ) / 2) := by
  have h : (‖hopfDiff s t‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖hopfDiff s t‖ ^ 3 := by
    rw [← Real.rpow_natCast ‖hopfDiff s t‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hopf_jacobian_eq, hopfT_eq_P_sub_one, ← hopfDiff_normSq_eq_P, h]

/-! ### Exact Jacobian values -/

theorem hopfDiff_ne_zero (s t : ℝ) : hopfDiff s t ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le one_pos (hopfDiff_norm_ge_one s t))

theorem hopf_jacobian_of_cos {s t a b r : ℝ} (ha : Real.cos (2 * Real.pi * s) = a)
    (hb : Real.cos (2 * Real.pi * t) = b) (hr : 0 ≤ r)
    (hr2 : r ^ 2 = 1 + 2 * (1 + b) * (1 - a)) :
    gaussJacobian hopfCoreC hopfCoreD (s, t) = 4 * Real.pi ^ 2 * (b - a * (1 + b)) / r ^ 3 := by
  have hn : ‖hopfDiff s t‖ = r := by
    refine (sq_eq_sq₀ (norm_nonneg _) hr).1 ?_
    rw [hopfDiff_normSq, ha, hb, hr2]
  rw [hopf_jacobian_eq, hn, hopfT, ha, hb]

private theorem cos_at_zero : Real.cos (2 * Real.pi * 0) = 1 := by simp

private theorem cos_at_half : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]

private theorem cos_at_shift_quarter : Real.cos (2 * Real.pi * (1 / 4 + 1 / 4)) = -1 := by
  rw [show 2 * Real.pi * (1 / 4 + 1 / 4) = Real.pi by ring, Real.cos_pi]

private theorem cos_at_shift_three_quarter :
    Real.cos (2 * Real.pi * (3 / 4 + 1 / 4)) = 1 := by
  rw [show 2 * Real.pi * (3 / 4 + 1 / 4) = 2 * Real.pi by ring, Real.cos_two_pi]

theorem hopf_jacobian_zero_zero :
    gaussJacobian hopfCoreC hopfCoreD (0, 0) = -(4 * Real.pi ^ 2) := by
  rw [hopf_jacobian_of_cos cos_at_zero cos_at_zero zero_le_one (by norm_num)]
  ring

theorem hopf_jacobian_zero_half :
    gaussJacobian hopfCoreC hopfCoreD (0, 1 / 2) = -(4 * Real.pi ^ 2) := by
  rw [hopf_jacobian_of_cos cos_at_zero cos_at_half zero_le_one (by norm_num)]
  ring

theorem hopf_jacobian_half_zero :
    gaussJacobian hopfCoreC hopfCoreD (1 / 2, 0) = 4 * Real.pi ^ 2 / 9 := by
  rw [hopf_jacobian_of_cos (r := 3) cos_at_half cos_at_zero (by norm_num) (by norm_num)]
  ring

theorem hopf_jacobian_half_half :
    gaussJacobian hopfCoreC hopfCoreD (1 / 2, 1 / 2) = -(4 * Real.pi ^ 2) := by
  rw [hopf_jacobian_of_cos cos_at_half cos_at_half zero_le_one (by norm_num)]
  ring

/-! ### Directions on the sphere -/

def yPlus : Space := e0
def yMinus : Space := -e0

theorem yPlus_mem_sphere : yPlus ∈ Metric.sphere (0 : Space) 1 := by
  simp [yPlus, e0]

theorem yMinus_mem_sphere : yMinus ∈ Metric.sphere (0 : Space) 1 := by
  simp [yMinus, e0]

theorem unit_eq_yPlus_iff {d : Space} (hd : d ≠ 0) :
    ‖d‖⁻¹ • d = yPlus ↔ d 1 = 0 ∧ d 2 = 0 ∧ 0 < d 0 := by
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  constructor
  · intro h
    have h0 := congrArg (fun v : Space => v 0) h
    have h1 := congrArg (fun v : Space => v 1) h
    have h2 := congrArg (fun v : Space => v 2) h
    simp [yPlus, e0, hd] at h0 h1 h2
    refine ⟨h1, h2, ?_⟩
    have : d 0 = ‖d‖ := by field_simp at h0; linarith
    linarith
  · rintro ⟨h1, h2, h0⟩
    have hnorm : ‖d‖ = d 0 := by
      have h := norm_sq_eq3 d
      rw [h1, h2] at h
      exact (sq_eq_sq₀ (norm_nonneg _) h0.le).1 (by linarith)
    ext k
    fin_cases k <;> simp [yPlus, e0, hnorm, h1, h2, h0.ne']

theorem unit_eq_yMinus_iff {d : Space} (hd : d ≠ 0) :
    ‖d‖⁻¹ • d = yMinus ↔ d 1 = 0 ∧ d 2 = 0 ∧ d 0 < 0 := by
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  constructor
  · intro h
    have h0 := congrArg (fun v : Space => v 0) h
    have h1 := congrArg (fun v : Space => v 1) h
    have h2 := congrArg (fun v : Space => v 2) h
    simp [yMinus, e0, hd] at h0 h1 h2
    refine ⟨h1, h2, ?_⟩
    have : d 0 = -‖d‖ := by field_simp at h0; linarith
    linarith
  · rintro ⟨h1, h2, h0⟩
    have hnorm : ‖d‖ = -d 0 := by
      have h := norm_sq_eq3 d
      rw [h1, h2] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 (by linarith)
    ext k
    fin_cases k <;> simp [yMinus, e0, hnorm, h1, h2, h0.ne]

theorem hopf_gaussMap_eq (s t : ℝ) :
    gaussMap hopfCoreC hopfCoreD (s, t) = ‖hopfDiff s t‖⁻¹ • hopfDiff s t := rfl

theorem hopf_gaussMap_eq_yPlus_iff (s t : ℝ) :
    gaussMap hopfCoreC hopfCoreD (s, t) = yPlus ↔
      Real.sin (2 * Real.pi * s) = 0 ∧ Real.sin (2 * Real.pi * t) = 0 ∧
        Real.cos (2 * Real.pi * s) < 1 + Real.cos (2 * Real.pi * t) := by
  rw [hopf_gaussMap_eq, unit_eq_yPlus_iff (hopfDiff_ne_zero s t), hopfDiff_apply_zero,
    hopfDiff_apply_one, hopfDiff_apply_two, neg_eq_zero, sub_pos]

theorem hopf_gaussMap_eq_yMinus_iff (s t : ℝ) :
    gaussMap hopfCoreC hopfCoreD (s, t) = yMinus ↔
      Real.sin (2 * Real.pi * s) = 0 ∧ Real.sin (2 * Real.pi * t) = 0 ∧
        1 + Real.cos (2 * Real.pi * t) < Real.cos (2 * Real.pi * s) := by
  rw [hopf_gaussMap_eq, unit_eq_yMinus_iff (hopfDiff_ne_zero s t), hopfDiff_apply_zero,
    hopfDiff_apply_one, hopfDiff_apply_two, neg_eq_zero, sub_neg]

/-! ### Zeros of `sin (2π u)` -/

theorem sin_two_pi_mul_eq_zero_iff (u : ℝ) :
    Real.sin (2 * Real.pi * u) = 0 ↔ ∃ n : ℤ, u = n / 2 := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [eq_div_iff two_ne_zero]
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination -hn
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

theorem sin_two_pi_eq_zero_iff_of_Ico {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Real.sin (2 * Real.pi * s) = 0 ↔ s = 0 ∨ s = 1 / 2 := by
  rw [sin_two_pi_mul_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (-1 : ℝ) < n := by linarith [hs.1]
    have h2 : (n : ℝ) < 2 := by linarith [hs.2]
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 2 := by exact_mod_cast h2
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · left
      simpa using hn
    · right
      simpa using hn
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩

theorem sin_two_pi_shift_eq_zero_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.sin (2 * Real.pi * (s + 1 / 4)) = 0 ↔ s = 1 / 4 ∨ s = 3 / 4 := by
  rw [sin_two_pi_mul_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (0 : ℝ) < n := by linarith [hs.1]
    have h2 : (n : ℝ) < 3 := by linarith [hs.2]
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 3 := by exact_mod_cast h2
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · left
      push_cast at hn
      linarith
    · right
      push_cast at hn
      linarith
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩

/-! ### Exact fibers on the torus fundamental domain `[0,1)²`

`(s, t) = (0, 1/2)` is `(θ, φ) = (0, π)`; `(0,0)`, `(1/2,0)`, `(1/2,1/2)` are
`(θ, φ) = (0,0)`, `(π,0)`, `(π,π)`. -/

def torusDomain : Set Parameters := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

theorem hopf_fiber_yMinus {z : Parameters} (hz : z ∈ torusDomain) :
    gaussMap hopfCoreC hopfCoreD z = yMinus ↔ z = (0, 1 / 2) := by
  obtain ⟨s, t⟩ := z
  obtain ⟨hs, ht⟩ := hz
  rw [hopf_gaussMap_eq_yMinus_iff, sin_two_pi_eq_zero_iff_of_Ico hs,
    sin_two_pi_eq_zero_iff_of_Ico ht, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, h⟩ <;>
      (revert h; simp only [cos_at_zero, cos_at_half]; norm_num)
  · rintro ⟨rfl, rfl⟩
    simp only [cos_at_zero, cos_at_half]
    norm_num

theorem hopf_fiber_yPlus {z : Parameters} (hz : z ∈ torusDomain) :
    gaussMap hopfCoreC hopfCoreD z = yPlus ↔
      z = (0, 0) ∨ z = (1 / 2, 0) ∨ z = (1 / 2, 1 / 2) := by
  obtain ⟨s, t⟩ := z
  obtain ⟨hs, ht⟩ := hz
  rw [hopf_gaussMap_eq_yPlus_iff, sin_two_pi_eq_zero_iff_of_Ico hs,
    sin_two_pi_eq_zero_iff_of_Ico ht]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, h⟩ <;>
      (revert h; simp only [cos_at_zero, cos_at_half]; norm_num)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp only [cos_at_zero, cos_at_half] <;> norm_num

theorem hopf_yMinus_preimage_regular :
    gaussJacobian hopfCoreC hopfCoreD (0, 1 / 2) ≠ 0 := by
  rw [hopf_jacobian_zero_half]
  exact neg_ne_zero.mpr (by positivity)

theorem hopf_yPlus_preimages_regular :
    gaussJacobian hopfCoreC hopfCoreD (0, 0) ≠ 0 ∧
      gaussJacobian hopfCoreC hopfCoreD (1 / 2, 0) ≠ 0 ∧
        gaussJacobian hopfCoreC hopfCoreD (1 / 2, 1 / 2) ≠ 0 := by
  rw [hopf_jacobian_zero_zero, hopf_jacobian_half_zero, hopf_jacobian_half_half]
  exact ⟨neg_ne_zero.mpr (by positivity), by positivity, neg_ne_zero.mpr (by positivity)⟩

/-- Two distinct points of the fundamental domain with the same Gauss image. -/
theorem hopf_gaussMap_not_injOn : ¬ Set.InjOn (gaussMap hopfCoreC hopfCoreD) torusDomain := by
  intro hinj
  have hA : ((0 : ℝ), (0 : ℝ)) ∈ torusDomain := by norm_num [torusDomain]
  have hB : ((1 : ℝ) / 2, (0 : ℝ)) ∈ torusDomain := by norm_num [torusDomain]
  have h := hinj hA hB (((hopf_fiber_yPlus hA).2 (Or.inl rfl)).trans
    ((hopf_fiber_yPlus hB).2 (Or.inr (Or.inl rfl))).symm)
  norm_num [Prod.ext_iff] at h

/-! ### Signed and unsigned fiber counts -/

/-- Sum of the Jacobian signs over a finite set of parameters. -/
def signedFiberCount (C D : Core) (F : Finset Parameters) : ℤ :=
  ∑ q ∈ F, (SignType.sign (gaussJacobian C D q) : ℤ)

def hopfFiberMinus : Finset Parameters := {(0, 1 / 2)}
def hopfFiberPlus : Finset Parameters := {(0, 0), (1 / 2, 0), (1 / 2, 1 / 2)}

theorem hopf_signedCount_minus : signedFiberCount hopfCoreC hopfCoreD hopfFiberMinus = -1 := by
  rw [signedFiberCount, hopfFiberMinus, Finset.sum_singleton, hopf_jacobian_zero_half,
    sign_neg (neg_lt_zero.mpr (by positivity))]
  rfl

theorem hopf_signedCount_plus : signedFiberCount hopfCoreC hopfCoreD hopfFiberPlus = -1 := by
  rw [signedFiberCount, hopfFiberPlus, Finset.sum_insert (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_singleton, hopf_jacobian_zero_zero,
    hopf_jacobian_half_zero, hopf_jacobian_half_half,
    sign_neg (neg_lt_zero.mpr (by positivity)), sign_pos (by positivity)]
  rfl

theorem hopf_unsignedCount_minus : hopfFiberMinus.card = 1 := Finset.card_singleton _

theorem hopf_unsignedCount_plus : hopfFiberPlus.card = 3 := by
  rw [hopfFiberPlus, Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]

/-! ### Shifted cores with interior regular fibers -/

theorem hopfC_add_one (s : ℝ) : hopfC (s + 1) = hopfC s := by
  simp only [hopfC, show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hopfD_add_one (t : ℝ) : hopfD (t + 1) = hopfD t := by
  simp only [hopfD, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `C_shift(s) = C(s + 1/4)`. -/
def hopfShiftC : Core where
  position s := hopfC (s + 1 / 4)
  tangent s := hopfCTangent (s + 1 / 4)
  continuous_position := hopfCoreC.continuous_position.comp (continuous_add_const _)
  continuous_tangent := hopfCoreC.continuous_tangent.comp (continuous_add_const _)
  hasDerivAt s _ := HasDerivAt.comp_add_const s (1 / 4) (hopfC_hasDerivAt (s + 1 / 4))
  closed := by
    rw [show (1 : ℝ) + 1 / 4 = (0 + 1 / 4) + 1 by norm_num, hopfC_add_one]

/-- `D_shift(t) = D(t + 1/4)`. -/
def hopfShiftD : Core where
  position t := hopfD (t + 1 / 4)
  tangent t := hopfDTangent (t + 1 / 4)
  continuous_position := hopfCoreD.continuous_position.comp (continuous_add_const _)
  continuous_tangent := hopfCoreD.continuous_tangent.comp (continuous_add_const _)
  hasDerivAt t _ := HasDerivAt.comp_add_const t (1 / 4) (hopfD_hasDerivAt (t + 1 / 4))
  closed := by
    rw [show (1 : ℝ) + 1 / 4 = (0 + 1 / 4) + 1 by norm_num, hopfD_add_one]

theorem hopfShift_gaussMap (s t : ℝ) :
    gaussMap hopfShiftC hopfShiftD (s, t) =
      gaussMap hopfCoreC hopfCoreD (s + 1 / 4, t + 1 / 4) := rfl

theorem hopfShift_jacobian (s t : ℝ) :
    gaussJacobian hopfShiftC hopfShiftD (s, t) =
      gaussJacobian hopfCoreC hopfCoreD (s + 1 / 4, t + 1 / 4) := rfl

theorem hopfShift_separated : Separated hopfShiftC hopfShiftD 1 :=
  ⟨one_pos, fun s _ t _ => hopfDist_ge_one (s + 1 / 4) (t + 1 / 4)⟩

theorem hopfShift_jacobian_threeQ_quarter :
    gaussJacobian hopfShiftC hopfShiftD (3 / 4, 1 / 4) = -(4 * Real.pi ^ 2) := by
  rw [hopfShift_jacobian, hopf_jacobian_of_cos cos_at_shift_three_quarter cos_at_shift_quarter
    zero_le_one (by norm_num)]
  ring

theorem hopfShift_jacobian_threeQ_threeQ :
    gaussJacobian hopfShiftC hopfShiftD (3 / 4, 3 / 4) = -(4 * Real.pi ^ 2) := by
  rw [hopfShift_jacobian, hopf_jacobian_of_cos cos_at_shift_three_quarter
    cos_at_shift_three_quarter zero_le_one (by norm_num)]
  ring

theorem hopfShift_jacobian_quarter_threeQ :
    gaussJacobian hopfShiftC hopfShiftD (1 / 4, 3 / 4) = 4 * Real.pi ^ 2 / 9 := by
  rw [hopfShift_jacobian, hopf_jacobian_of_cos (r := 3) cos_at_shift_quarter
    cos_at_shift_three_quarter (by norm_num) (by norm_num)]
  ring

theorem hopfShift_jacobian_quarter_quarter :
    gaussJacobian hopfShiftC hopfShiftD (1 / 4, 1 / 4) = -(4 * Real.pi ^ 2) := by
  rw [hopfShift_jacobian, hopf_jacobian_of_cos cos_at_shift_quarter cos_at_shift_quarter
    zero_le_one (by norm_num)]
  ring

theorem hopfShift_fiber_yMinus {z : Parameters} (hz : z ∈ parameterSquare) :
    gaussMap hopfShiftC hopfShiftD z = yMinus ↔ z = (3 / 4, 1 / 4) := by
  obtain ⟨s, t⟩ := z
  obtain ⟨hs, ht⟩ := hz
  rw [hopfShift_gaussMap, hopf_gaussMap_eq_yMinus_iff, sin_two_pi_shift_eq_zero_iff hs,
    sin_two_pi_shift_eq_zero_iff ht, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, h⟩ <;>
      (revert h; simp only [cos_at_shift_quarter, cos_at_shift_three_quarter]; norm_num)
  · rintro ⟨rfl, rfl⟩
    simp only [cos_at_shift_quarter, cos_at_shift_three_quarter]
    norm_num

theorem hopfShift_fiber_yPlus {z : Parameters} (hz : z ∈ parameterSquare) :
    gaussMap hopfShiftC hopfShiftD z = yPlus ↔
      z = (3 / 4, 3 / 4) ∨ z = (1 / 4, 3 / 4) ∨ z = (1 / 4, 1 / 4) := by
  obtain ⟨s, t⟩ := z
  obtain ⟨hs, ht⟩ := hz
  rw [hopfShift_gaussMap, hopf_gaussMap_eq_yPlus_iff, sin_two_pi_shift_eq_zero_iff hs,
    sin_two_pi_shift_eq_zero_iff ht]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, h⟩ <;>
      (revert h; simp only [cos_at_shift_quarter, cos_at_shift_three_quarter]; norm_num)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp only [cos_at_shift_quarter, cos_at_shift_three_quarter] <;> norm_num

/-- Every shifted `yMinus` preimage in the closed square is interior with nonzero Jacobian. -/
theorem hopfShift_regular_yMinus : ∀ z ∈ parameterSquare,
    gaussMap hopfShiftC hopfShiftD z = yMinus →
      z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ gaussJacobian hopfShiftC hopfShiftD z ≠ 0 := by
  intro z hz h
  obtain rfl := (hopfShift_fiber_yMinus hz).1 h
  refine ⟨by norm_num, ?_⟩
  rw [hopfShift_jacobian_threeQ_quarter]
  exact neg_ne_zero.mpr (by positivity)

/-- Every shifted `yPlus` preimage in the closed square is interior with nonzero Jacobian. -/
theorem hopfShift_regular_yPlus : ∀ z ∈ parameterSquare,
    gaussMap hopfShiftC hopfShiftD z = yPlus →
      z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ gaussJacobian hopfShiftC hopfShiftD z ≠ 0 := by
  intro z hz h
  rcases (hopfShift_fiber_yPlus hz).1 h with rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rw [hopfShift_jacobian_threeQ_threeQ]
    exact neg_ne_zero.mpr (by positivity)
  · refine ⟨by norm_num, ?_⟩
    rw [hopfShift_jacobian_quarter_threeQ]
    positivity
  · refine ⟨by norm_num, ?_⟩
    rw [hopfShift_jacobian_quarter_quarter]
    exact neg_ne_zero.mpr (by positivity)

theorem hopfShift_gaussMap_not_injOn :
    ¬ Set.InjOn (gaussMap hopfShiftC hopfShiftD) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  intro hinj
  have hA : ((1 : ℝ) / 4, (3 : ℝ) / 4) ∈ parameterSquare := by
    norm_num [parameterSquare, parameterInterval]
  have hB : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ parameterSquare := by
    norm_num [parameterSquare, parameterInterval]
  have h := hinj (by norm_num) (by norm_num)
    (((hopfShift_fiber_yPlus hA).2 (Or.inr (Or.inl rfl))).trans
      ((hopfShift_fiber_yPlus hB).2 (Or.inr (Or.inr rfl))).symm)
  norm_num [Prod.ext_iff] at h

def hopfShiftFiberMinus : Finset Parameters := {(3 / 4, 1 / 4)}
def hopfShiftFiberPlus : Finset Parameters := {(3 / 4, 3 / 4), (1 / 4, 3 / 4), (1 / 4, 1 / 4)}

theorem mem_hopfShiftFiberMinus (q : Parameters) :
    q ∈ hopfShiftFiberMinus ↔ q ∈ parameterSquare ∧ gaussMap hopfShiftC hopfShiftD q = yMinus := by
  constructor
  · intro hq
    have hq' : q = (3 / 4, 1 / 4) := by simpa [hopfShiftFiberMinus] using hq
    have hsq : q ∈ parameterSquare := by
      subst hq'
      norm_num [parameterSquare, parameterInterval]
    exact ⟨hsq, (hopfShift_fiber_yMinus hsq).2 hq'⟩
  · rintro ⟨hsq, h⟩
    simpa [hopfShiftFiberMinus] using (hopfShift_fiber_yMinus hsq).1 h

theorem mem_hopfShiftFiberPlus (q : Parameters) :
    q ∈ hopfShiftFiberPlus ↔ q ∈ parameterSquare ∧ gaussMap hopfShiftC hopfShiftD q = yPlus := by
  constructor
  · intro hq
    have hq' : q = (3 / 4, 3 / 4) ∨ q = (1 / 4, 3 / 4) ∨ q = (1 / 4, 1 / 4) := by
      simpa [hopfShiftFiberPlus] using hq
    have hsq : q ∈ parameterSquare := by
      rcases hq' with rfl | rfl | rfl <;> norm_num [parameterSquare, parameterInterval]
    exact ⟨hsq, (hopfShift_fiber_yPlus hsq).2 hq'⟩
  · rintro ⟨hsq, h⟩
    simpa [hopfShiftFiberPlus] using (hopfShift_fiber_yPlus hsq).1 h

theorem hopfShift_signedCount_minus :
    signedFiberCount hopfShiftC hopfShiftD hopfShiftFiberMinus = -1 := by
  rw [signedFiberCount, hopfShiftFiberMinus, Finset.sum_singleton,
    hopfShift_jacobian_threeQ_quarter, sign_neg (neg_lt_zero.mpr (by positivity))]
  rfl

theorem hopfShift_signedCount_plus :
    signedFiberCount hopfShiftC hopfShiftD hopfShiftFiberPlus = -1 := by
  rw [signedFiberCount, hopfShiftFiberPlus, Finset.sum_insert (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_singleton, hopfShift_jacobian_threeQ_threeQ,
    hopfShift_jacobian_quarter_threeQ, hopfShift_jacobian_quarter_quarter,
    sign_neg (neg_lt_zero.mpr (by positivity)), sign_pos (by positivity)]
  rfl

theorem hopfShift_unsignedCount_minus : hopfShiftFiberMinus.card = 1 := Finset.card_singleton _

theorem hopfShift_unsignedCount_plus : hopfShiftFiberPlus.card = 3 := by
  rw [hopfShiftFiberPlus, Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]

/-! ### Degree from an explicit regular fiber -/

/-- If `F` is exactly the regular fiber of certified degree data, the degree is the signed
count of `F`. -/
theorem degree_eq_signedFiberCount {C D : Core} (data : GaussDegreeData C D)
    (F : Finset Parameters)
    (hF : ∀ q, q ∈ F ↔ q ∈ parameterSquare ∧ gaussMap C D q = data.regularValue) :
    data.degree = signedFiberCount C D F := by
  classical
  have hSign : ∀ i : {i : Fin data.n // data.regularValue ∈ data.image i},
      data.sign i.val = (SignType.sign (gaussJacobian C D (data.regularFiberEquiv i).val) : ℤ) := by
    intro i
    have hq : (data.regularFiberEquiv i).val ∈ data.source i.val :=
      ((data.regular_fiber_unique_on_sheet i.property).exists.choose_spec).1
    have hJ := (data.regular_fiber _ (data.regularFiberEquiv i).property.1
      (data.regularFiberEquiv i).property.2).2.1
    have hs := data.signed_jacobian i.val _ hq
    rcases data.unit_sign i.val with h | h
    · rw [h] at hs ⊢
      have hpos : 0 < gaussJacobian C D (data.regularFiberEquiv i).val :=
        lt_of_le_of_ne (by rw [hs]; simp) (Ne.symm hJ)
      rw [sign_pos hpos]
      rfl
    · rw [h] at hs ⊢
      have hneg : gaussJacobian C D (data.regularFiberEquiv i).val < 0 :=
        lt_of_le_of_ne (by rw [hs]; simp) hJ
      rw [sign_neg hneg]
      rfl
  have := data.finite_regular_fiber
  have := Fintype.ofFinite
    {q : Parameters // q ∈ parameterSquare ∧ gaussMap C D q = data.regularValue}
  calc data.degree
      = ∑ i ∈ Finset.univ.filter (fun i => data.regularValue ∈ data.image i), data.sign i := by
        rw [GaussDegreeData.degree, sheetCount, Finset.sum_filter]
        simp only [Set.indicator_apply]
    _ = ∑ i : {i : Fin data.n // data.regularValue ∈ data.image i}, data.sign i.val :=
        Finset.sum_subtype (p := fun i => data.regularValue ∈ data.image i) _ (fun i => by simp)
          (fun i => data.sign i)
    _ = ∑ q : {q : Parameters // q ∈ parameterSquare ∧ gaussMap C D q = data.regularValue},
          (SignType.sign (gaussJacobian C D q.val) : ℤ) :=
        Fintype.sum_equiv data.regularFiberEquiv _ _ hSign
    _ = signedFiberCount C D F := by
        unfold signedFiberCount
        exact (Finset.sum_subtype F hF
          (fun q => (SignType.sign (gaussJacobian C D q) : ℤ))).symm

/-- Conditional degree: any certified `GaussDegreeData` for the shifted Hopf cores whose
regular value is `yMinus` or `yPlus` has degree `-1`, and the Gauss linking integral is `-1`.
Existence of such data is not asserted here. -/
theorem hopfShift_degree_of_regularValue (data : GaussDegreeData hopfShiftC hopfShiftD)
    (hy : data.regularValue = yMinus ∨ data.regularValue = yPlus) :
    data.degree = -1 ∧ gaussLinking hopfShiftC hopfShiftD = -1 := by
  have hdeg : data.degree = -1 := by
    rcases hy with hy | hy
    · rw [degree_eq_signedFiberCount data hopfShiftFiberMinus
        (fun q => hy ▸ mem_hopfShiftFiberMinus q), hopfShift_signedCount_minus]
    · rw [degree_eq_signedFiberCount data hopfShiftFiberPlus
        (fun q => hy ▸ mem_hopfShiftFiberPlus q), hopfShift_signedCount_plus]
  refine ⟨hdeg, ?_⟩
  rw [gaussLinking_eq_degree hopfShift_separated data, hdeg]
  norm_num

end

end SST.ThinTube.Hopf
