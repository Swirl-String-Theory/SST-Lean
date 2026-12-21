import SSTEulerBridge.CauchyTransport
import SST.FiniteCore.MaterialTwistTransport

/-! T063 on the same constructed finite-horizon Euler flow as T049. -/

namespace SSTEulerBridge

open Set EulerSmoothBanachFlow EulerLinearDuhamel EulerVolterraConvolution
open SST SST.FiniteCore SST.ThinTube
open scoped ContDiff

/-- In the interior of a Ruban profile disk the signed initial vorticity
factor remains attached to each label. The later tangent is differentiated
through the actual constructed Euler flow, and the later vorticity is its
actual Euler curl. -/
theorem rubanStrand_weightedTangent_euler {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0 : ℝ) T) Space Space)
    {u : ℝ × Space → Space} {p : ℝ × Space → ℝ}
    (hfield : ∀ (r : Icc (0 : ℝ) T) x, A.field r x = u (r, x))
    (hu : ContDiffOn ℝ ∞ u (Icc (0 : ℝ) T ×ˢ univ))
    (hp : ∀ r ∈ Ioo (0 : ℝ) T, ContDiff ℝ ∞ (fun x => p (r, x)))
    (hEuler : IncompressibleEulerOn u p (Ioo 0 T) univ)
    (c : RubanFiniteCoreFieldCertificate) (m : ℤ)
    (hχ : ∀ q, c.χ (q + 2 * Real.pi) = c.χ q + (m : ℝ) * (2 * Real.pi))
    (hVelocity : (fun x => u (0, x)) = c.velocity)
    (t : Icc (0 : ℝ) T) {a : Space} {s : ℝ}
    (hs : (a, s) ∈ sampleSet)
    (ha : Complex.normSq ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩ < c.g.aStar ^ 2)
    (hinitial : DifferentiableAt ℝ u
      (0, (c.strandTube m hχ).position c.g.aStar (a, s)))
    (harrival : DifferentiableAt ℝ u (t, (flowData T hT A).forward t
      ((c.strandTube m hχ).position c.g.aStar (a, s)))) :
    let θ := 2 * Real.pi * s
    let z := rubanFiniteCorePhasePath c.χ 0 ⟨c.g.aStar * a 0, c.g.aStar * a 1⟩ θ
    let q : ℝ × ℝ × ℝ := (θ, z.re, z.im)
    let C := (c.strandTube m hχ).strand c.g.aStar hs.1
    let F := (flowData T hT A).forward t
    let D := C.pushForward F ((forward_contDiff T hT A t).of_le (by simp))
    (rubanFiniteCoreG_uv c.Γ c.g.aStar z.re z.im / rubanFiniteCoreJ c.g.R0 c.g.b q) •
      D.tangent s = (2 * Real.pi) • sstCurl u (t, D.position s) := by
  dsimp only
  let C := (c.strandTube m hχ).strand c.g.aStar hs.1
  let F := (flowData T hT A).forward t
  have hi : DifferentiableAt ℝ u (0, C.position s) := hinitial
  have hLift : DifferentiableAt ℝ (rubanFiniteCoreTimeIndependentLift c.velocity)
      (0, C.position s) :=
    rubanFiniteCoreTimeIndependentLift_differentiableAt
      ((c.velocity_contDiff.differentiable (by simp)).differentiableAt)
  have hInit : sstCurl u (0, C.position s) = c.omega (C.position s) := by
    rw [sstCurl_eq_vectorCurl hi, hVelocity]
    change EulerMeanCutoffCurl.vectorCurl (fun x => rubanFiniteCoreTimeIndependentLift c.velocity (0, x))
      (C.position s) = _
    rw [← sstCurl_eq_vectorCurl hLift]
    exact c.velocity_vorticity_eq_omega 0 (C.position s)
  have hTransport :
      sstCurl u (t, F (C.position s)) =
        fderiv ℝ F (C.position s) (c.omega (C.position s)) := by
    rw [← hInit]
    exact cauchyTransport_sstCurl hT A hfield hu hp hEuler t (C.position s) hinitial harrival
  exact C.pushForward_weightedTangent (F := F) (omega₀ := c.omega)
    (omega₁ := fun x => sstCurl u (t, x)) ((forward_contDiff T hT A t).of_le (by simp))
    hTransport (c.strandTube_weighted_tangent_eq_omega m hχ hs ha)

end SSTEulerBridge
