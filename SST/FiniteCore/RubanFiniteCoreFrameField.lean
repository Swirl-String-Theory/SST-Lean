import SST.FiniteCore.RubanFiniteCoreLinking

/-! # RC7-V7: the finite-core field under passive normal-coordinate rotation -/

namespace SST.FiniteCore

open scoped ContDiff

theorem rubanCoordRotation_R2 (χ : ℝ → ℝ) (t u v : ℝ) :
    let q := rubanCoordRotation χ (t, u, v)
    rubanFiniteCoreR2 q.2.1 q.2.2 = rubanFiniteCoreR2 u v := by
  dsimp [rubanCoordRotation, rubanFiniteCoreR2]
  linear_combination (u ^ 2 + v ^ 2) * Real.cos_sq_add_sin_sq (χ t)

/-- Under a passive frame rotation the active phase becomes `ψ - χ`.
The actual `χ'` terms of the differential are essential. -/
theorem rubanFiniteCoreW_active_passive {ψ χ : ℝ → ℝ} (Γ aStar t u v : ℝ)
    (hψ : DifferentiableAt ℝ ψ t) (hχ : DifferentiableAt ℝ χ t) :
    rubanFiniteCoreW Γ aStar (fun s => ψ s - χ s) (rubanCoordRotation χ (t, u, v)) =
      rubanCoordRotationCLM χ t u v (rubanFiniteCoreW Γ aStar ψ (t, u, v)) := by
  let q := rubanCoordRotation χ (t, u, v)
  have hrad := rubanCoordRotation_R2 χ t u v
  have hg : rubanFiniteCoreG_uv Γ aStar q.2.1 q.2.2 =
      rubanFiniteCoreG_uv Γ aStar u v := by
    unfold rubanFiniteCoreG_uv rubanFiniteCoreXi
    change rubanFiniteCoreG Γ aStar (rubanFiniteCoreR2 q.2.1 q.2.2 / aStar ^ 2) = _
    rw [hrad]
    rfl
  have hder : deriv (fun s => ψ s - χ s) t = deriv ψ t - deriv χ t :=
    (hψ.hasDerivAt.sub hχ.hasDerivAt).deriv
  rw [rubanCoordRotationCLM_apply]
  change (rubanFiniteCoreG_uv Γ aStar q.2.1 q.2.2,
    rubanFiniteCoreG_uv Γ aStar q.2.1 q.2.2 * (-deriv (fun s => ψ s - χ s) t * q.2.2),
    rubanFiniteCoreG_uv Γ aStar q.2.1 q.2.2 * (deriv (fun s => ψ s - χ s) t * q.2.1)) = _
  rw [hg, hder]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    dsimp [q, rubanCoordRotation, rubanFiniteCoreW] <;> ring

/-- Coordinate Jacobian of the rotated chart as the composition of the native
chart and the inverse passive rotation, in the same oriented volume convention. -/
noncomputable def rubanFiniteCoreRotatedJ (R0 b : ℝ) (χ : ℝ → ℝ)
    (q : RubanTubeParameters) : ℝ :=
  rubanFiniteCoreJ R0 b (rubanCoordRotation (fun s => -χ s) q) *
    (rubanCoordRotationCLMMatrix (fun s => -χ s) q.1 q.2.1 q.2.2).det

theorem rubanFiniteCoreRotatedJ_eq (R0 b : ℝ) (χ : ℝ → ℝ) (t u v : ℝ) :
    rubanFiniteCoreRotatedJ R0 b χ (rubanCoordRotation χ (t, u, v)) =
      rubanFiniteCoreJ R0 b (t, u, v) := by
  rw [rubanFiniteCoreRotatedJ, rubanCoordRotation_left_inverse,
    rubanCoordRotationCLMMatrix_det, mul_one]

/-- Piola field computed with the actual Fréchet derivative in the rotated chart. -/
noncomputable def rubanFiniteCoreOmegaRotatedParam (R0 b Γ aStar : ℝ)
    (ψ χ : ℝ → ℝ) (q : RubanTubeParameters) : EulerSpace3 :=
  (rubanFiniteCoreRotatedJ R0 b χ q)⁻¹ •
    fderiv ℝ (rubanTubularMapRotatedProd R0 b χ) q
      (rubanFiniteCoreW Γ aStar (fun t => ψ t - χ t) q)

/-- Differential covariance and unit passive Jacobian give the same spatial
vorticity vector at the matching parameter point, for any signed circulation. -/
theorem rubanFiniteCoreOmegaRotatedParam_eq (g : RubanFiniteCoreGeometry)
    {ψ χ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hχ : ContDiff ℝ ∞ χ)
    (Γ t u v : ℝ) :
    rubanFiniteCoreOmegaRotatedParam g.R0 g.b Γ g.aStar ψ χ
        (rubanCoordRotation χ (t, u, v)) =
      rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar ψ) (t, u, v) := by
  have hD := rubanTubularMapRotated_fderiv_comp_coordRotation g.hR0 g.hb0 g.hb1 hχ t u v
  dsimp only at hD
  change _ = fderiv ℝ (rubanTubularLift g.R0 g.b) (t, u, v) at hD
  rw [rubanCoordRotation_fderiv hχ, ← rubanFiniteCoreA_eq_fderiv g.hR0 g.hb0 g.hb1] at hD
  rw [rubanFiniteCoreOmegaRotatedParam, rubanFiniteCoreOmegaParam, rubanFiniteCoreRotatedJ_eq,
    rubanFiniteCoreW_active_passive Γ g.aStar t u v (hψ t) (hχ.differentiable (by simp) t)]
  exact congrArg ((rubanFiniteCoreJ g.R0 g.b (t, u, v))⁻¹ • ·)
    (congrArg (fun A : RubanTubeParameters →L[ℝ] EulerSpace3 =>
      A (rubanFiniteCoreW Γ g.aStar ψ (t, u, v))) hD)

/-- Global zero extension of the field computed in passive coordinates.
Inside the tube the rotated inverse is the native inverse followed by `G_χ`. -/
noncomputable def rubanFiniteCoreOmegaRotatedGlobal (g : RubanFiniteCoreGeometry)
    (Γ : ℝ) (ψ χ : ℝ → ℝ) (x : EulerSpace3) : EulerSpace3 := by
  classical
  exact if hx : x ∈ rubanMetricTube g.R0 g.b g.a then
    rubanFiniteCoreOmegaRotatedParam g.R0 g.b Γ g.aStar ψ χ
      (rubanCoordRotation χ (rubanFiniteCoreGlobalInverseReal g x hx))
  else 0

theorem rubanFiniteCoreOmegaRotatedGlobal_eq (g : RubanFiniteCoreGeometry)
    {ψ χ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hχ : ContDiff ℝ ∞ χ) (Γ : ℝ) :
    rubanFiniteCoreOmegaRotatedGlobal g Γ ψ χ = rubanFiniteCoreOmegaGlobal g Γ ψ := by
  funext x
  by_cases hx : x ∈ rubanMetricTube g.R0 g.b g.a
  · rw [rubanFiniteCoreOmegaRotatedGlobal, rubanFiniteCoreOmegaGlobal, dite_eq_left hx, dite_eq_left hx]
    rcases rubanFiniteCoreGlobalInverseReal g x hx with ⟨t, u, v⟩
    exact rubanFiniteCoreOmegaRotatedParam_eq g hψ hχ Γ t u v
  · simp [rubanFiniteCoreOmegaRotatedGlobal, rubanFiniteCoreOmegaGlobal, hx]

/-- The change of winding on the longitudinal seam under a passive frame. -/
theorem rubanRelativeWindingIncrement {ψ χ : ℝ → ℝ} {m k : ℤ}
    (hψ : ψ (2 * Real.pi) = ψ 0 + (m : ℝ) * (2 * Real.pi))
    (hχ : χ (2 * Real.pi) = χ 0 + (k : ℝ) * (2 * Real.pi)) :
    ψ (2 * Real.pi) - χ (2 * Real.pi) =
      (ψ 0 - χ 0) + ((m - k : ℤ) : ℝ) * (2 * Real.pi) := by
  rw [hψ, hχ, Int.cast_sub]
  ring

/-- Spatial realization of a relative winding in a rotated frame. -/
noncomputable def rubanRotatedWindingCurve (R0 b r : ℝ) (χ θ : ℝ → ℝ) (t : ℝ) :
    EulerSpace3 :=
  rubanTubularMapRotated R0 b χ t (r * Real.cos (θ t)) (r * Real.sin (θ t))

/-- Passive rotation changes the relative phase while preserving every spatial
point of the winding curve. -/
theorem rubanRotatedWindingCurve_eq (R0 b r : ℝ) (ψ χ : ℝ → ℝ) :
    rubanRotatedWindingCurve R0 b r χ (fun t => ψ t - χ t) =
      rubanWindingCurve R0 b r ψ := by
  funext t
  have hq : rubanCoordRotation χ (t, r * Real.cos (ψ t), r * Real.sin (ψ t)) =
      (t, r * Real.cos (ψ t - χ t), r * Real.sin (ψ t - χ t)) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp [rubanCoordRotation]
      rw [Real.cos_sub]
      ring
    · dsimp [rubanCoordRotation]
      rw [Real.sin_sub]
      ring
  have h := rubanTubularMapRotated_comp_coordRotation R0 b χ
    t (r * Real.cos (ψ t)) (r * Real.sin (ψ t))
  rw [hq] at h
  exact h

/-- The reference edge of the rotated frame is the native-frame winding
curve of phase `χ`. This is an equality of spatial curves. -/
theorem rubanRotatedWindingCurve_zero_eq (R0 b r : ℝ) (χ : ℝ → ℝ) :
    rubanRotatedWindingCurve R0 b r χ (fun _ => 0) = rubanWindingCurve R0 b r χ := by
  simpa only [sub_self] using rubanRotatedWindingCurve_eq R0 b r χ χ

/-- The actual Gauss link of the rotated reference frame is `k - 6`. -/
theorem rubanRotatedReference_selfLinking (g : RubanFiniteCoreGeometry) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) g.aStar) {χ : ℝ → ℝ} {k : ℤ} (hχ : ContDiff ℝ ∞ χ)
    (hinc : χ (2 * Real.pi) = χ 0 + (k : ℝ) * (2 * Real.pi)) :
    rubanLk g.R0 g.b (rubanRotatedWindingCurve g.R0 g.b r χ (fun _ => 0)) = (k : ℝ) - 6 := by
  rw [rubanRotatedWindingCurve_zero_eq]
  exact rubanWindingCurve_linking_eq_winding_sub_six g hr hχ hinc

/-- The physical Gauss link, computed from the actual spatial edge in the
rotated coordinates, is the frame link plus the relative integer winding. -/
theorem rubanRotatedWindingCurve_selfLinking_add_relative (g : RubanFiniteCoreGeometry) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) g.aStar) {ψ χ : ℝ → ℝ} {m k : ℤ}
    (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    (hincψ : ψ (2 * Real.pi) = ψ 0 + (m : ℝ) * (2 * Real.pi))
    (hincχ : χ (2 * Real.pi) = χ 0 + (k : ℝ) * (2 * Real.pi)) :
    rubanLk g.R0 g.b (rubanRotatedWindingCurve g.R0 g.b r χ (fun t => ψ t - χ t)) =
      rubanLk g.R0 g.b (rubanRotatedWindingCurve g.R0 g.b r χ (fun _ => 0)) +
        ((m - k : ℤ) : ℝ) ∧
    rubanLk g.R0 g.b (rubanRotatedWindingCurve g.R0 g.b r χ (fun t => ψ t - χ t)) =
      (m : ℝ) - 6 := by
  have hp := rubanWindingCurve_linking_eq_winding_sub_six g hr hψ hincψ
  have hf := rubanRotatedReference_selfLinking g hr hχ hincχ
  rw [rubanRotatedWindingCurve_eq, hp, hf, Int.cast_sub]
  exact ⟨by ring, rfl⟩

end SST.FiniteCore
