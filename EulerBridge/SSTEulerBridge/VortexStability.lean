import SSTEulerBridge.RelativeEquilibrium
import SST.FiniteCore.VortexStability
import Euler.OrdinaryEulerL2Stability

/-! Whole-space and material-coordinate finite-time estimates for a Ruban
relative equilibrium, using the existing certified Euler solution classes. -/

namespace SSTEulerBridge

open Set EulerSmoothBanachFlow EulerLinearDuhamel EulerVolterraConvolution
open SST SST.FiniteCore SST.ThinTube
open scoped ContDiff

/-- In the ordinary smooth L² Euler class, the whole-space norm of the
velocity error grows by at most `exp(K t)`. The first evolution is the
reference Ruban orbit, matched as an actual pointwise velocity. -/
theorem rubanRelativeEquilibrium_wholeSpace_L2_stability {T : ℝ} {hT : 0 ≤ T}
    (U V : EulerOrdinarySobolev.Evolution T hT)
    (c : RubanFiniteCoreFieldCertificate) (M : EulerRigidMotion) (K : ℝ)
    (hMatch : ∀ t, (U.velocity t).field = fun x => M.velocity c.velocity (t, x))
    (hK : ∀ (t : Icc (0 : ℝ) T) x, ‖fderiv ℝ (fun y => M.velocity c.velocity (t, y)) x‖ ≤ K)
    (t : Icc (0 : ℝ) T) :
    ‖(U.difference V t).toLp‖ ≤
      ‖(U.difference V ⟨0, le_rfl, hT⟩).toLp‖ * Real.exp (K * t) := by
  apply U.l2_stability V K _ t
  intro r x
  rw [hMatch r]
  exact hK r x

/-- T049 bounds the error of the actual vorticities along their two particle
flows at a common initial label, in terms of the two flow derivatives. -/
theorem rubanRelativeEquilibrium_materialVorticity_stability {T : ℝ} (hT : 0 ≤ T)
    (A B : SmoothTimeField (Icc (0 : ℝ) T) Space Space)
    (c : RubanFiniteCoreFieldCertificate) (M : EulerRigidMotion)
    (hClosed : ∀ y w z, fderiv ℝ (M.pressureForm c.velocity) y w z =
      fderiv ℝ (M.pressureForm c.velocity) y z w)
    (hOrigin : M.origin 0 = 0)
    (hRotation : M.rotation 0 = LinearIsometryEquiv.refl ℝ Space)
    (hRef : ∀ (r : Icc (0 : ℝ) T) x, A.field r x = M.velocity c.velocity (r, x))
    {u : ℝ × Space → Space} {p : ℝ × Space → ℝ}
    (hPert : ∀ (r : Icc (0 : ℝ) T) x, B.field r x = u (r, x))
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p)
    (hEuler : IncompressibleEulerOn u p (Ioo 0 T) univ)
    (t : Icc (0 : ℝ) T) (a : Space) :
    let X₀ := (flowData T hT A).forward t
    let X₁ := (flowData T hT B).forward t
    let D₀ := fderiv ℝ X₀ a
    let D₁ := fderiv ℝ X₁ a
    ‖sstCurl u (t, X₁ a) - sstCurl (M.velocity c.velocity) (t, X₀ a)‖ ≤
      ‖D₁‖ * ‖sstCurl u (0, a) - c.omega a‖ + ‖D₁ - D₀‖ * ‖c.omega a‖ := by
  dsimp only
  have hRefCurl := rubanRelativeEquilibrium_cauchyTransport hT A c M hClosed
    hOrigin hRotation hRef t a
  have hpSlice (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) T) :
      ContDiff ℝ ∞ (fun x => p (r, x)) := hp.comp (contDiff_const.prodMk contDiff_id)
  have hd := hu.differentiable (by simp)
  have hPertCurl := cauchyTransport_sstCurl hT B hPert hu.contDiffOn hpSlice hEuler t a
    (hd (0, a)) (hd (t, (flowData T hT B).forward t a))
  rw [hRefCurl, hPertCurl]
  exact cauchyTransport_norm_sub_bound _ _ _ _

end SSTEulerBridge
