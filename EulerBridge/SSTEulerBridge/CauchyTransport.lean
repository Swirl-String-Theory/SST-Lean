import Euler.SmoothFlowJacobian
import Euler.VorticityTransport
import Euler.CurlTransportAlgebra
import Euler.CurlTimeDerivative
import SST.Vorticity.Helicity

/-!
# Finite-horizon Cauchy transport (T036/T049)

The flow and its label derivative come from the same upstream
`SmoothTimeField`. The Euler theorem derives the material equation for
the actual spatial curl from SST's normalized-pressure momentum law.
-/

namespace SSTEulerBridge

open Set EulerSmoothBanachFlow EulerLinearDuhamel EulerVolterraConvolution
open scoped ContDiff InnerProductSpace Topology

/-- A material field with the stretching equation is the label derivative
applied to its initial value. Time derivatives are required on the open
interval and the conclusion holds on the closed interval. -/
theorem cauchyTransport_of_materialLaw {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0 : ℝ) T) E E) (vorticity : ℝ × E → E)
    (hvorticity : ContinuousOn vorticity (Icc (0 : ℝ) T ×ˢ (univ : Set E)))
    (hvorticitydiff : ∀ r ∈ Ioo (0 : ℝ) T, ∀ x, DifferentiableAt ℝ vorticity (r, x))
    (hmaterial : ∀ (r : Icc (0 : ℝ) T), (r : ℝ) ∈ Ioo (0 : ℝ) T → ∀ x,
      fderiv ℝ vorticity (r, x) (1, A.field r x) =
        fderiv ℝ (A.field r : E → E) x (vorticity (r, x)))
    (t : Icc (0 : ℝ) T) (a : E) :
    vorticity (t, (flowData T hT A).forward t a) =
      fderiv ℝ ((flowData T hT A).forward t) a (vorticity (0, a)) := by
  let X : ℝ → E := fun r => (flowData T hT A).forward r a
  let coefficient := A.derivative.superposition (pathFamily T hT A a)
  let J : Evolution T hT coefficient := jacobianEvolution T hT A a
  let B := extendPath T hT coefficient
  let F := extendPath T hT J.forward
  let initial := vorticity (0, a)
  let w : ℝ → E := fun r => vorticity (r, X r) - F r initial
  have hX : Continuous X :=
    (flowData T hT A).forward_joint_continuous.comp (continuous_id.prodMk continuous_const)
  have hB (r : Icc (0 : ℝ) T) :
      B r = fderiv ℝ (A.field r : E → E) (X r) := by
    change A.derivativeField (projIcc 0 T hT r) (X (projIcc 0 T hT r)) = _
    rw [projIcc_of_mem hT r.property]
    exact A.derivativeField_eq r (X r)
  have hF (r : Icc (0 : ℝ) T) : F r = J.forward r := by
    simp only [F, extendPath, projIcc_of_mem hT r.property]
  have hw : ContinuousOn w (Icc (0 : ℝ) T) := by
    apply ContinuousOn.sub
    · exact hvorticity.comp (continuous_id.prodMk hX).continuousOn (fun r hr => ⟨hr, mem_univ _⟩)
    · exact ((extendPath_continuous T hT J.forward).clm_apply continuous_const).continuousOn
  have hwd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) : HasDerivAt w (B r (w r)) r := by
    let s : Icc (0 : ℝ) T := ⟨r, Ioo_subset_Icc_self hr⟩
    have hnear := Icc_mem_nhds hr.1 hr.2
    have hx : HasDerivAt X (A.field s (X r)) r :=
      (pathFamily_hasDerivWithinAt T hT A a s).hasDerivAt hnear
    have hvorticityd : HasDerivAt (fun r => vorticity (r, X r)) (B r (vorticity (r, X r))) r := by
      have h := (hvorticitydiff r hr (X r)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk hx)
      have heq : fderiv ℝ vorticity (r, X r) (1, A.field s (X r)) = B r (vorticity (r, X r)) :=
        (hmaterial s hr (X r)).trans (congrArg (fun L => L (vorticity (r, X r))) (hB s).symm)
      rw [← heq]
      exact h
    have hd := ((J.derivative s).hasDerivAt hnear).clm_apply (hasDerivAt_const r initial)
    have hFd : HasDerivAt (fun r => F r initial) (B r (F r initial)) r := by
      change HasDerivAt (fun r => F r initial) (B (↑s) (F (↑s) initial)) (↑s)
      rw [hF s, show B (↑s) = coefficient s by simp only [B, extendPath, projIcc_of_mem hT s.property]]
      simpa only [F, map_zero, add_zero, ContinuousLinearMap.comp_apply] using hd
    change HasDerivAt (fun r => vorticity (r, X r) - F r initial)
      (B r (vorticity (r, X r) - F r initial)) r
    rw [map_sub]
    exact hvorticityd.fun_sub hFd
  have hw0 : w 0 = 0 := by
    let zeroTime : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
    have hinitial : J.forward zeroTime = ContinuousLinearMap.id ℝ E :=
      constructedEvolution_initial T hT coefficient
    have hx0 : X 0 = a := (flowData T hT A).forward_zero a
    change vorticity (0, X 0) - F zeroTime initial = 0
    rw [hx0, hF zeroTime, hinitial]
    exact sub_self _
  have heq := sub_eq_zero.mp
    (Euler.ComparatorBridge.linearODE_eq_zero w B T hw
      (extendPath_continuous T hT coefficient).continuousOn hwd hw0 t t.property)
  change vorticity (t, X t) = F t initial at heq
  rw [hF t, ← forward_fderiv T hT A t a] at heq
  exact heq

open EulerSmoothLimit EulerMeanCutoffCurl Euler.ComparatorBridge

private theorem eulerTimeRhs {T : ℝ} {u : ℝ × Space → Space} {p : ℝ × Space → ℝ}
    (hEuler : SST.IncompressibleEulerOn u p (Ioo 0 T) univ)
    {r : ℝ} (hr : r ∈ Ioo 0 T) (x : Space)
    (hu : DifferentiableAt ℝ u (r, x))
    (hp : DifferentiableAt ℝ p (r, x)) :
    deriv (fun s => u (s, x)) r =
      -fderiv ℝ (fun y => u (r, y)) x (u (r, x)) - gradient (fun y => p (r, y)) x := by
  have hacc : deriv (fun s => u (s, x)) r +
      fderiv ℝ (fun y => u (r, y)) x (u (r, x)) = fderiv ℝ u (r, x) (1, u (r, x)) := by
    rw [deriv_time_slice hu, fderiv_spatial_slice hu]
    change _ + fderiv ℝ u (r, x) (0, u (r, x)) = _
    rw [← map_add]
    simp
  have hpSlice : HasFDerivAt (fun y => p (r, y))
      ((fderiv ℝ p (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    hp.hasFDerivAt.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
  have hm : fderiv ℝ u (r, x) (1, u (r, x)) = -gradient (fun y => p (r, y)) x := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_neg_left, inner_gradient_left, hpSlice.fderiv]
    exact hEuler.momentum r hr x (mem_univ x) w
  rw [hm] at hacc
  rw [eq_sub_of_add_eq hacc]
  abel

/-- The Cauchy identity for literal curl in a smooth unforced, incompressible
Euler evolution on a finite interval. The Euler pressure is per unit mass. -/
theorem cauchyTransport_euler {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0 : ℝ) T) Space Space)
    {u : ℝ × Space → Space} {p : ℝ × Space → ℝ}
    (hfield : ∀ (r : Icc (0 : ℝ) T) x, A.field r x = u (r, x))
    (hu : ContDiffOn ℝ ∞ u (Icc (0 : ℝ) T ×ˢ univ))
    (hp : ∀ r ∈ Ioo (0 : ℝ) T, ContDiff ℝ ∞ (fun x => p (r, x)))
    (hEuler : SST.IncompressibleEulerOn u p (Ioo 0 T) univ)
    (t : Icc (0 : ℝ) T) (a : Space) :
    vectorCurl (fun x => u (t, x)) ((flowData T hT A).forward t a) =
      fderiv ℝ ((flowData T hT A).forward t) a (vectorCurl (fun x => u (0, x)) a) := by
  let vorticity : ℝ × Space → Space := fun q => vectorCurl (fun x => u (q.1, x)) q.2
  have hvorticity : ContDiffOn ℝ ∞ vorticity (Icc (0 : ℝ) T ×ˢ univ) := joint_vectorCurl_contDiffOn hu
  have hopen (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) (x : Space) :
      Icc (0 : ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 (r, x) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr, mem_univ x⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  refine cauchyTransport_of_materialLaw hT A vorticity hvorticity.continuousOn
    (fun r hr x => (hvorticity.contDiffAt (hopen r hr x)).differentiableAt (by simp)) ?_ t a
  intro r hr x
  have hAt (y : Space) := hu.contDiffAt (hopen r hr y)
  have hEq : (A.field r : Space → Space) = fun y => u (r, y) := funext (hfield r)
  have hSlice : ContDiff ℝ ∞ (fun y => u (r, y)) := by
    rw [← hEq]
    exact A.smooth r
  have hRhs : (fun y => deriv (fun s => u (s, y)) r) =
      fun y => -fderiv ℝ (fun z => u (r, z)) y (u (r, y)) - gradient (fun z => p (r, z)) y :=
    funext fun y => eulerTimeRhs hEuler hr y ((hAt y).differentiableAt (by simp))
      ((hEuler.pressure_smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨hr, mem_univ y⟩)).differentiableAt one_ne_zero)
  have hDiv : divergence (fun y => u (r, y)) x = 0 :=
    hEuler.divergence_free r hr x (mem_univ x)
  change fderiv ℝ vorticity (r, x) (1, (A.field r : Space → Space) x) =
    fderiv ℝ (A.field r : Space → Space) x (vorticity (r, x))
  unfold vorticity
  rw [hEq, joint_vectorCurl_fderiv_apply (hAt x), hRhs,
    EulerComparatorCurlTransport.vectorCurl_euler_rhs _ _ hSlice (hp r hr) x hDiv]
  exact sub_add_cancel _ _

/-- SST's Cartesian curl, packaged as a Euclidean vector. -/
noncomputable def sstCurl (u : ℝ × Space → Space) (q : ℝ × Space) : Space :=
  WithLp.toLp 2 (fun i => SST.Helicity.curl (SST.Helicity.components u) i q)

private theorem spacePartial_eq_slice {u : ℝ × Space → Space} {r : ℝ} {x : Space}
    (hu : DifferentiableAt ℝ u (r, x)) (i j : Fin 3) :
    SST.Helicity.spacePartial i (SST.Helicity.components u j) (r, x) =
      EulerVectorCalculus.partialDerivative (fun y => u (r, y) j) i x := by
  have hcomponent : DifferentiableAt ℝ (SST.Helicity.components u j) (r, x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (r, x) hu
  have hs : HasFDerivAt (fun y => u (r, y) j)
      ((fderiv ℝ (SST.Helicity.components u j) (r, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    hcomponent.hasFDerivAt.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ (SST.Helicity.components u j) (r, x) (SST.Helicity.spaceDirection i) =
    fderiv ℝ (fun y => u (r, y) j) x (EuclideanSpace.single i 1)
  rw [hs.fderiv]
  simp only [SST.Helicity.spaceDirection, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, EuclideanSpace.basisFun_apply]

/-- SST and the imported Euler library use the same oriented Cartesian curl. -/
theorem sstCurl_eq_vectorCurl {u : ℝ × Space → Space} {r : ℝ} {x : Space}
    (hu : DifferentiableAt ℝ u (r, x)) :
    sstCurl u (r, x) = vectorCurl (fun y => u (r, y)) x := by
  ext i
  change SST.Helicity.curl (SST.Helicity.components u) i (r, x) = _
  rw [vectorCurl, EulerVectorCalculus.curl_apply, ← spacePartial_eq_slice hu,
    ← spacePartial_eq_slice hu]
  fin_cases i <;> rfl

/-- The same identity for the ambient spacetime derivatives used by SST's
Cartesian curl. At the two evaluation points those derivatives must exist. -/
theorem cauchyTransport_sstCurl {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0 : ℝ) T) Space Space)
    {u : ℝ × Space → Space} {p : ℝ × Space → ℝ}
    (hfield : ∀ (r : Icc (0 : ℝ) T) x, A.field r x = u (r, x))
    (hu : ContDiffOn ℝ ∞ u (Icc (0 : ℝ) T ×ˢ univ))
    (hp : ∀ r ∈ Ioo (0 : ℝ) T, ContDiff ℝ ∞ (fun x => p (r, x)))
    (hEuler : SST.IncompressibleEulerOn u p (Ioo 0 T) univ)
    (t : Icc (0 : ℝ) T) (a : Space)
    (hinitial : DifferentiableAt ℝ u (0, a))
    (harrival : DifferentiableAt ℝ u (t, (flowData T hT A).forward t a)) :
    sstCurl u (t, (flowData T hT A).forward t a) =
      fderiv ℝ ((flowData T hT A).forward t) a (sstCurl u (0, a)) := by
  rw [sstCurl_eq_vectorCurl harrival, sstCurl_eq_vectorCurl hinitial]
  exact cauchyTransport_euler hT A hfield hu hp hEuler t a

end SSTEulerBridge
