import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basic

/-!
# T047 — Circular tube frame invariance

Rotating the normal frame of a circular tube leaves the geometric boundary set
unchanged. Physical twist `q` is distinguished from this coordinate
reparameterization. Spectral/operator invariance is stated only under an explicit
conjugacy hypothesis.
-/

namespace SST.FiniteCore.TwistClosure

/-- Circular tube cross-section of radius `a` about an axis point `c` in a plane
spanned by normals `n`, `b`. -/
def circularTubeSection (c n b : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  { x | ∃ θ : ℝ, x = c + (a * Real.cos θ) • n + (a * Real.sin θ) • b }

/-- Rotate the normal frame by angle `α`. -/
noncomputable def rotatedFrame (n b : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  ((Real.cos α) • n + (Real.sin α) • b, -(Real.sin α) • n + (Real.cos α) • b)

private theorem cos_coeff (a θ α : ℝ) :
    a * Real.cos θ * Real.cos α + a * Real.sin θ * (-Real.sin α) = a * Real.cos (θ + α) := by
  simp [Real.cos_add]
  ring

private theorem sin_coeff (a θ α : ℝ) :
    a * Real.cos θ * Real.sin α + a * Real.sin θ * Real.cos α = a * Real.sin (θ + α) := by
  simp [Real.sin_add]
  ring

private theorem expand_rotated
    (c n b : EuclideanSpace ℝ (Fin 3)) (a θ α : ℝ) :
    c + (a * Real.cos θ) • ((Real.cos α) • n + (Real.sin α) • b) +
        (a * Real.sin θ) • (-(Real.sin α) • n + (Real.cos α) • b) =
      c + (a * Real.cos (θ + α)) • n + (a * Real.sin (θ + α)) • b := by
  -- Distribute scalar multiplications
  have hL :
      c + (a * Real.cos θ) • ((Real.cos α) • n + (Real.sin α) • b) +
          (a * Real.sin θ) • (-(Real.sin α) • n + (Real.cos α) • b) =
        c + (a * Real.cos θ * Real.cos α) • n + (a * Real.cos θ * Real.sin α) • b +
          (a * Real.sin θ * (-Real.sin α)) • n + (a * Real.sin θ * Real.cos α) • b := by
    simp [smul_add, smul_smul, smul_neg]
    abel
  -- Regroup coefficients of n and b
  have hM :
      c + (a * Real.cos θ * Real.cos α) • n + (a * Real.cos θ * Real.sin α) • b +
          (a * Real.sin θ * (-Real.sin α)) • n + (a * Real.sin θ * Real.cos α) • b =
        c + (a * Real.cos θ * Real.cos α + a * Real.sin θ * (-Real.sin α)) • n +
          (a * Real.cos θ * Real.sin α + a * Real.sin θ * Real.cos α) • b := by
    simp [add_smul]
    abel
  rw [hL, hM, cos_coeff, sin_coeff]

/-- Angular translation of the normal frame leaves the circular section set unchanged. -/
theorem circularTubeSection_frame_invariant
    (c n b : EuclideanSpace ℝ (Fin 3)) (a α : ℝ) :
    circularTubeSection c (rotatedFrame n b α).1 (rotatedFrame n b α).2 a =
      circularTubeSection c n b a := by
  ext x
  constructor
  · rintro ⟨θ, hx⟩
    refine ⟨θ + α, ?_⟩
    have hx' :
        x =
          c + (a * Real.cos θ) • ((Real.cos α) • n + (Real.sin α) • b) +
            (a * Real.sin θ) • (-(Real.sin α) • n + (Real.cos α) • b) := by
      simpa [rotatedFrame] using hx
    exact hx'.trans (expand_rotated c n b a θ α)
  · rintro ⟨θ, hx⟩
    refine ⟨θ - α, ?_⟩
    have hEq := expand_rotated c n b a (θ - α) α
    have hθ : θ - α + α = θ := by ring
    rw [hθ] at hEq
    have : x =
        c + (a * Real.cos (θ - α)) • ((Real.cos α) • n + (Real.sin α) • b) +
          (a * Real.sin (θ - α)) • (-(Real.sin α) • n + (Real.cos α) • b) := by
      rw [hEq]
      simpa using hx
    simpa [rotatedFrame] using this

/-- Physical twist parameter (marker type). -/
structure PhysicalTwist where
  value : ℝ

/-- Frame reparameterization angle (marker type, distinct from `PhysicalTwist`). -/
structure FrameAngle where
  value : ℝ

/-- Under an explicit matrix conjugacy `B = U A U⁻¹` with invertible `U`,
right-multiplication recovers `B U = U A`. Tube-set equality alone is not used. -/
theorem spectral_conjugacy_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B U : Matrix n n ℝ) (hU : IsUnit U)
    (hConj : B = U * A * U⁻¹) :
    B * U = U * A := by
  have hInv : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (by
    rwa [← Matrix.isUnit_iff_isUnit_det])
  calc
    B * U = U * A * U⁻¹ * U := by rw [hConj]
    _ = U * A * (U⁻¹ * U) := by rw [mul_assoc]
    _ = U * A * 1 := by rw [hInv]
    _ = U * A := by simp

/-! ## Frame rotation of curvature components (Closure v0.1.2 audit)

Passive frame rotation by angle `χ`:

`N_new = cos χ · N + sin χ · B`, `B_new = -sin χ · N + cos χ · B`

induces

`k1_new = cos χ · k1 + sin χ · k2`, `k2_new = -sin χ · k1 + cos χ · k2`.

The tubular Jacobian `h = 1 - k1 u - k2 v` is invariant. The normal-frame
connection transforms as `A_new = A_old + χ'`, and under the matching phase
coordinate change `k_tw_new = k_tw_old - χ'`, so `A + k_tw` is invariant.

A passive change of frame is distinct from an active change of physical
vorticity. Nonuniform frame rotations are not discharged by a global winding
label translation alone. The Closure v0.1.2 implementation issue is recorded as
external evidence / future Workbench correction — not patched here.
-/

/-- Curvature components after a passive frame rotation by `χ`. -/
noncomputable def rotatedCurvature (k1 k2 χ : ℝ) : ℝ × ℝ :=
  (Real.cos χ * k1 + Real.sin χ * k2, -Real.sin χ * k1 + Real.cos χ * k2)

/-- Normal-plane coordinates after the matching passive rotation. -/
noncomputable def rotatedNormalCoords (u v χ : ℝ) : ℝ × ℝ :=
  (Real.cos χ * u + Real.sin χ * v, -Real.sin χ * u + Real.cos χ * v)

/-- Tubular Jacobian in a normal frame. -/
noncomputable def tubularJacobian (k1 k2 u v : ℝ) : ℝ :=
  1 - k1 * u - k2 * v

/-- Dot product of curvature with normal-plane coordinates is rotation-invariant. -/
theorem curvature_dot_coords_frame_invariant (k1 k2 u v χ : ℝ) :
    (rotatedCurvature k1 k2 χ).1 * (rotatedNormalCoords u v χ).1 +
      (rotatedCurvature k1 k2 χ).2 * (rotatedNormalCoords u v χ).2 =
      k1 * u + k2 * v := by
  unfold rotatedCurvature rotatedNormalCoords
  have hc : Real.cos χ ^ 2 + Real.sin χ ^ 2 = 1 := Real.cos_sq_add_sin_sq χ
  calc
    (Real.cos χ * k1 + Real.sin χ * k2) * (Real.cos χ * u + Real.sin χ * v) +
        (-Real.sin χ * k1 + Real.cos χ * k2) * (-Real.sin χ * u + Real.cos χ * v)
        = (Real.cos χ ^ 2 + Real.sin χ ^ 2) * (k1 * u + k2 * v) := by ring
    _ = 1 * (k1 * u + k2 * v) := by rw [hc]
    _ = k1 * u + k2 * v := by ring

/-- Invariance of the tubular Jacobian under passive frame rotation. -/
theorem tubularJacobian_frame_invariant (k1 k2 u v χ : ℝ) :
    tubularJacobian (rotatedCurvature k1 k2 χ).1 (rotatedCurvature k1 k2 χ).2
        (rotatedNormalCoords u v χ).1 (rotatedNormalCoords u v χ).2 =
      tubularJacobian k1 k2 u v := by
  unfold tubularJacobian
  linarith [curvature_dot_coords_frame_invariant k1 k2 u v χ]

/-- Normal-frame connection after a (sufficiently smooth) frame rotation: additive `χ'`. -/
noncomputable def rotatedFrameConnection (A χ' : ℝ) : ℝ :=
  A + χ'

/-- Twist-rate under the matching phase-coordinate transformation. -/
noncomputable def rotatedTwistRate (k_tw χ' : ℝ) : ℝ :=
  k_tw - χ'

/-- Invariance of `A + k_tw` under matched frame/phase transformations. -/
theorem frame_connection_plus_twist_invariant (A k_tw χ' : ℝ) :
    rotatedFrameConnection A χ' + rotatedTwistRate k_tw χ' = A + k_tw := by
  unfold rotatedFrameConnection rotatedTwistRate
  ring

/-- The connection of differentiable orthonormal normal fields transforms by
the derivative of the actual rotation angle. -/
theorem frame_connection_of_rotated_fields
    (N B : ℝ → EuclideanSpace ℝ (Fin 3)) (χ : ℝ → ℝ)
    {t χ' : ℝ} {N' B' : EuclideanSpace ℝ (Fin 3)}
    (hN : HasDerivAt N N' t) (hB : HasDerivAt B B' t) (hχ : HasDerivAt χ χ' t)
    (hn : ∀ s, inner ℝ (N s) (N s) = 1) (hb : ∀ s, inner ℝ (B s) (B s) = 1)
    (hnb : ∀ s, inner ℝ (N s) (B s) = 0) :
    inner ℝ (deriv (fun s => (rotatedFrame (N s) (B s) (χ s)).1) t)
      ((rotatedFrame (N t) (B t) (χ t)).2) = inner ℝ N' (B t) + χ' := by
  have hnn := (hN.inner ℝ hN).deriv
  have hbb := (hB.inner ℝ hB).deriv
  have hcross := (hN.inner ℝ hB).deriv
  rw [show (fun s => inner ℝ (N s) (N s)) = fun _ => 1 from funext hn, deriv_const] at hnn
  rw [show (fun s => inner ℝ (B s) (B s)) = fun _ => 1 from funext hb, deriv_const] at hbb
  rw [show (fun s => inner ℝ (N s) (B s)) = fun _ => 0 from funext hnb, deriv_const] at hcross
  have hnn' : inner ℝ N' (N t) = 0 := by
    rw [← real_inner_comm (N t) N'] at hnn
    linarith
  have hbb' : inner ℝ B' (B t) = 0 := by
    rw [← real_inner_comm (B t) B'] at hbb
    linarith
  have hbn' : inner ℝ B' (N t) = -inner ℝ N' (B t) := by
    rw [← real_inner_comm (N t) B'] at hcross
    linarith
  have hbn : inner ℝ (B t) (N t) = 0 := (real_inner_comm _ _).trans (hnb t)
  have hD := ((hχ.cos).smul hN).add ((hχ.sin).smul hB)
  change inner ℝ (deriv (fun s => Real.cos (χ s) • N s + Real.sin (χ s) • B s) t)
    (-(Real.sin (χ t)) • N t + Real.cos (χ t) • B t) = _
  have hd : deriv (fun s => Real.cos (χ s) • N s + Real.sin (χ s) • B s) t = _ :=
    hD.deriv
  rw [hd]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hnn', hbb', hbn', hn t, hb t, hnb t, hbn, mul_zero, mul_one, add_zero, zero_add]
  linear_combination (inner ℝ N' (B t) + χ') * Real.sin_sq_add_cos_sq (χ t)

/-- Marker types distinguish passive frame angle from physical twist. -/
theorem physicalTwist_value_ne_implies_distinct (q α : ℝ) (hne : q ≠ α) :
    (PhysicalTwist.mk q).value ≠ (FrameAngle.mk α).value :=
  hne

/-- Recorded external Closure v0.1.2 issue: rotating a normal frame requires
rotating curvature components; not patched in Workbench during RC2. -/
def closureFrameRotationIssue : String :=
  "EXTERNAL_CLOSURE_V0_1_2_FRAME_ROTATION_CURVATURE_ISSUE"

theorem closure_frame_rotation_issue_recorded :
    closureFrameRotationIssue =
      "EXTERNAL_CLOSURE_V0_1_2_FRAME_ROTATION_CURVATURE_ISSUE" :=
  rfl

end SST.FiniteCore.TwistClosure
