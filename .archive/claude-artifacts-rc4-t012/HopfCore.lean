import SST

/-!
# Hopf link: explicit cores, Gauss Jacobian in closed form, fold criterion, symmetries

STATUS: **NOT COMPILED.** Written without access to Lean/Mathlib. Lemma names or
simp-normal forms marked `-- CHECK` are the likely friction points. Each theorem is
independent of the later ones except where its proof cites an earlier one, so the file
can be compiled and repaired top to bottom.

Configuration (θ = 2π s, φ = 2π t):
  C(s) = (cos θ, sin θ, 0)            unit circle in the xy-plane about 0
  D(t) = (1 + cos φ, 0, sin φ)        unit circle in the xz-plane about (1,0,0)

Results (all sorry-free by construction, none machine-checked yet):
* `hopfDiff_normSq`      |D − C|² = 1 + 2(1+cos φ)(1−cos θ) = 3 + 2T
* `hopf_separated`       Separated C D 1
* `hopf_jacobian_eq`     J(s,t) = 4π² T / |D − C|³ with T = cos φ − cos θ (1 + cos φ)
* `hopf_jacobian_zero_iff`, `hopf_jacobian_pos_iff`   explicit fold curve and region P
* reflection lemmas      s ↦ 1−s flips y, t ↦ 1−t flips z, J is invariant
* `hopf_gaussMap_quadrant`  (0,1/2)² maps into {y < 0, z > 0}

Not proved here: sheet decomposition, injectivity, area formula, count constancy.
-/

open SST.ThinTube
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
  simp [Real.norm_eq_abs, sq_abs]                                         -- CHECK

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
  push_neg at hlt
  nlinarith [norm_nonneg (hopfDiff s t)]

theorem hopfDist_ge_one (s t : ℝ) : 1 ≤ ‖hopfC s - hopfD t‖ := by
  have : ‖hopfC s - hopfD t‖ = ‖hopfDiff s t‖ := norm_sub_rev _ _
  rw [this]
  exact hopfDiff_norm_ge_one s t

theorem hopf_separated : Separated hopfCoreC hopfCoreD 1 :=
  ⟨one_pos, fun s _ t _ => hopfDist_ge_one s t⟩                         -- CHECK (defeq of projections)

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
  simp [hopfT]                                                            -- CHECK (shape)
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
    rw [gaussJacobian_eq_kernel, gaussKernel_eq_triple] <;> rfl           -- CHECK
  rw [e, hopf_triple, hN']
  field_simp

/-- Region `P`: the Jacobian is positive exactly where `cos θ (1 + cos φ) < cos φ`. -/
theorem hopf_jacobian_pos_iff (s t : ℝ) :
    0 < gaussJacobian hopfCoreC hopfCoreD (s, t) ↔
      Real.cos (2 * Real.pi * s) * (1 + Real.cos (2 * Real.pi * t)) <
        Real.cos (2 * Real.pi * t) := by
  have hN : 0 < ‖hopfDiff s t‖ ^ 3 :=
    pow_pos (lt_of_lt_of_le one_pos (hopfDiff_norm_ge_one s t)) 3
  rw [hopf_jacobian_eq, div_pos_iff_of_pos_right hN,
    mul_pos_iff_of_pos_left (by positivity), hopfT, sub_pos]
  constructor <;> intro h <;> linarith                                    -- CHECK

/-- The fold curve: `J = 0` exactly on `cos θ (1 + cos φ) = cos φ`. -/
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
    cos_two_pi_one_sub, sin_two_pi_one_sub, neg_neg]
  exact ⟨rfl, rfl, rfl⟩                                                   -- CHECK

theorem hopfDiff_reflect_t (s t : ℝ) :
    hopfDiff s (1 - t) 0 = hopfDiff s t 0 ∧ hopfDiff s (1 - t) 1 = hopfDiff s t 1 ∧
      hopfDiff s (1 - t) 2 = -hopfDiff s t 2 := by
  simp only [hopfDiff_apply_zero, hopfDiff_apply_one, hopfDiff_apply_two,
    cos_two_pi_one_sub, sin_two_pi_one_sub]
  exact ⟨rfl, rfl, rfl⟩                                                   -- CHECK

theorem hopfDiff_norm_reflect_s (s t : ℝ) : ‖hopfDiff (1 - s) t‖ = ‖hopfDiff s t‖ := by
  have h := hopfDiff_normSq (1 - s) t
  have h' := hopfDiff_normSq s t
  rw [cos_two_pi_one_sub] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.trans h'.symm)   -- CHECK name

theorem hopfDiff_norm_reflect_t (s t : ℝ) : ‖hopfDiff s (1 - t)‖ = ‖hopfDiff s t‖ := by
  have h := hopfDiff_normSq s (1 - t)
  have h' := hopfDiff_normSq s t
  rw [cos_two_pi_one_sub] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.trans h'.symm)   -- CHECK name

/-- Coordinates of the Gauss map. -/
theorem hopf_gaussMap_apply (s t : ℝ) (k : Fin 3) :
    (gaussMap hopfCoreC hopfCoreD (s, t)) k = ‖hopfDiff s t‖⁻¹ * hopfDiff s t k := by
  change (‖hopfDiff s t‖⁻¹ • hopfDiff s t) k = _
  simp                                                                    -- CHECK

theorem hopf_gaussMap_reflect_s (s t : ℝ) :
    (gaussMap hopfCoreC hopfCoreD (1 - s, t)) 0 = (gaussMap hopfCoreC hopfCoreD (s, t)) 0 ∧
    (gaussMap hopfCoreC hopfCoreD (1 - s, t)) 1 = -(gaussMap hopfCoreC hopfCoreD (s, t)) 1 ∧
    (gaussMap hopfCoreC hopfCoreD (1 - s, t)) 2 = (gaussMap hopfCoreC hopfCoreD (s, t)) 2 := by
  obtain ⟨h0, h1, h2⟩ := hopfDiff_reflect_s s t
  simp only [hopf_gaussMap_apply, hopfDiff_norm_reflect_s, h0, h1, h2, mul_neg]
  exact ⟨rfl, rfl, rfl⟩                                                   -- CHECK

theorem hopf_gaussMap_reflect_t (s t : ℝ) :
    (gaussMap hopfCoreC hopfCoreD (s, 1 - t)) 0 = (gaussMap hopfCoreC hopfCoreD (s, t)) 0 ∧
    (gaussMap hopfCoreC hopfCoreD (s, 1 - t)) 1 = (gaussMap hopfCoreC hopfCoreD (s, t)) 1 ∧
    (gaussMap hopfCoreC hopfCoreD (s, 1 - t)) 2 = -(gaussMap hopfCoreC hopfCoreD (s, t)) 2 := by
  obtain ⟨h0, h1, h2⟩ := hopfDiff_reflect_t s t
  simp only [hopf_gaussMap_apply, hopfDiff_norm_reflect_t, h0, h1, h2, mul_neg]
  exact ⟨rfl, rfl, rfl⟩                                                   -- CHECK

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

end

end SST.ThinTube.Hopf
