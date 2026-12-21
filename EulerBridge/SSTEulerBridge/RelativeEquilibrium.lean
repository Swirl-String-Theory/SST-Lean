import SSTEulerBridge.MaterialTwistTransport
import SST.FiniteCore.RelativeEquilibrium

/-! Conditional Euler relative equilibria use the T049 particle flow.
Rigid pose trajectories describe the profile and need not be particle paths. -/

namespace SSTEulerBridge

open Set EulerSmoothBanachFlow EulerLinearDuhamel EulerVolterraConvolution
open SST SST.FiniteCore SST.ThinTube
open scoped ContDiff

/-- Once the T064 pressure form is closed, the actual finite-horizon
Euler flow matching the rigid profile transports the T061 initial
vorticity by its label derivative. -/
theorem rubanRelativeEquilibrium_cauchyTransport {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0 : ℝ) T) Space Space)
    (c : RubanFiniteCoreFieldCertificate) (M : EulerRigidMotion)
    (hClosed : ∀ y w z, fderiv ℝ (M.pressureForm c.velocity) y w z =
      fderiv ℝ (M.pressureForm c.velocity) y z w)
    (hOrigin : M.origin 0 = 0)
    (hRotation : M.rotation 0 = LinearIsometryEquiv.refl ℝ Space)
    (hfield : ∀ (r : Icc (0 : ℝ) T) x, A.field r x = M.velocity c.velocity (r, x))
    (t : Icc (0 : ℝ) T) (a : Space) :
    sstCurl (M.velocity c.velocity) (t, (flowData T hT A).forward t a) =
      fderiv ℝ ((flowData T hT A).forward t) a (c.omega a) := by
  let u := M.velocity c.velocity
  obtain ⟨p, hp, he⟩ := (c.relativeEulerPressure_iff_closed M).mpr hClosed
  have hu : ContDiff ℝ ∞ u := M.velocity_contDiff c.velocity_contDiff
  have hEuler : IncompressibleEulerOn u p (Ioo 0 T) univ :=
    ⟨isOpen_univ, (hu.of_le (by simp)).contDiffOn, (hp.of_le (by simp)).contDiffOn,
      fun r _ => he.divergence_free r (mem_univ r),
      fun r _ => he.momentum r (mem_univ r)⟩
  have hpSlice (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) T) :
      ContDiff ℝ ∞ (fun x => p (r, x)) := hp.comp (contDiff_const.prodMk contDiff_id)
  have hd := hu.differentiable (by simp)
  have hVelocity : (fun x => u (0, x)) = c.velocity := by
    funext x
    simp [u, EulerRigidMotion.velocity, EulerRigidMotion.bodyPoint, hOrigin, hRotation]
    rfl
  have hOmega : sstCurl u (0, a) = c.omega a := by
    rw [sstCurl_eq_vectorCurl (hd (0, a)), hVelocity]
    have hLift : DifferentiableAt ℝ (rubanFiniteCoreTimeIndependentLift c.velocity) (0, a) :=
      rubanFiniteCoreTimeIndependentLift_differentiableAt
        ((c.velocity_contDiff.differentiable (by simp)) a)
    change EulerMeanCutoffCurl.vectorCurl
      (fun x => rubanFiniteCoreTimeIndependentLift c.velocity (0, x)) a = _
    rw [← sstCurl_eq_vectorCurl hLift]
    exact c.velocity_vorticity_eq_omega 0 a
  have hc := cauchyTransport_sstCurl hT A hfield hu.contDiffOn hpSlice hEuler t a
    (hd (0, a)) (hd (t, (flowData T hT A).forward t a))
  rw [hOmega] at hc
  exact hc

end SSTEulerBridge
