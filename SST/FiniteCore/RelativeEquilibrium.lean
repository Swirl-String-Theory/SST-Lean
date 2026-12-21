import SST.FiniteCore.MaterialTwistTransport
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! T064 reduces whole-space Euler relative equilibrium to an exactness
condition on the acceleration in body coordinates. -/

namespace SST.FiniteCore

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3
local notation "End" => E →L[ℝ] E

/-- A rigid motion with constant body drift and angular generator.
Both operator families are smooth in the Euclidean operator norm. -/
structure EulerRigidMotion where
  origin : ℝ → E
  rotation : ℝ → E ≃ₗᵢ[ℝ] E
  drift : E
  spin : End
  origin_smooth : ContDiff ℝ ∞ origin
  rotation_smooth : ContDiff ℝ ∞
    (fun t => (rotation t).toContinuousLinearEquiv.toContinuousLinearMap)
  inverse_smooth : ContDiff ℝ ∞
    (fun t => (rotation t).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  origin_deriv : ∀ t, HasDerivAt origin (rotation t drift) t
  rotation_deriv : ∀ t, HasDerivAt
    (fun s => (rotation s).toContinuousLinearEquiv.toContinuousLinearMap)
    ((rotation t).toContinuousLinearEquiv.toContinuousLinearMap ∘L spin) t

namespace EulerRigidMotion

variable (M : EulerRigidMotion)

/-- The rigid image of a point with fixed body coordinates. -/
def point (q : ℝ × E) : E := M.origin q.1 + M.rotation q.1 q.2

/-- The inverse spatial map at the given time. -/
def bodyPoint (q : ℝ × E) : E := (M.rotation q.1).symm (q.2 - M.origin q.1)

/-- A velocity whose Eulerian profile follows the rigid spatial orbit. -/
def velocity (v : E → E) (q : ℝ × E) : E := M.rotation q.1 (v (M.bodyPoint q))

/-- The body acceleration after subtracting the motion of the coordinates
from the advecting velocity. The generator acts also on the velocity vectors. -/
def bodyAcceleration (v : E → E) (y : E) : E :=
  fderiv ℝ v y (v y - M.drift - M.spin y) + M.spin (v y)

/-- The pressure differential required in the body frame. -/
def pressureForm (v : E → E) (y : E) : E →L[ℝ] ℝ :=
  innerSL ℝ (-M.bodyAcceleration v y)

@[simp] theorem bodyPoint_point (t : ℝ) (y : E) :
    M.bodyPoint (t, M.point (t, y)) = y := by
  simp [bodyPoint, point]

@[simp] theorem point_bodyPoint (t : ℝ) (x : E) :
    M.point (t, M.bodyPoint (t, x)) = x := by
  simp [point, bodyPoint]

theorem point_contDiff : ContDiff ℝ ∞ M.point :=
  (M.origin_smooth.comp contDiff_fst).add
    ((M.rotation_smooth.comp contDiff_fst).clm_apply contDiff_snd)

theorem bodyPoint_contDiff : ContDiff ℝ ∞ M.bodyPoint :=
  (M.inverse_smooth.comp contDiff_fst).clm_apply
    (contDiff_snd.sub (M.origin_smooth.comp contDiff_fst))

theorem velocity_contDiff {v : E → E} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (M.velocity v) :=
  (M.rotation_smooth.comp contDiff_fst).clm_apply (hv.comp M.bodyPoint_contDiff)

theorem pressureForm_contDiff {v : E → E} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (M.pressureForm v) := by
  have hw : ContDiff ℝ ∞ (fun y => v y - M.drift - M.spin y) :=
    (hv.sub contDiff_const).sub M.spin.contDiff
  have ha : ContDiff ℝ ∞ (M.bodyAcceleration v) :=
    ((hv.fderiv_right (by simp)).clm_apply hw).add (M.spin.contDiff.comp hv)
  exact (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.comp ha.neg

/-- On the full Euclidean space, closedness of the required acceleration
one-form gives a globally smooth pressure by the convex Poincaré lemma. -/
theorem exists_bodyPressure_of_closed {v : E → E} (hv : ContDiff ℝ ∞ v)
    (hClosed : ∀ y w z, fderiv ℝ (M.pressureForm v) y w z =
      fderiv ℝ (M.pressureForm v) y z w) :
    ∃ P : E → ℝ, ContDiff ℝ ∞ P ∧ ∀ y, HasFDerivAt P (M.pressureForm v y) y := by
  have hf := M.pressureForm_contDiff hv
  have hConvex : Convex ℝ (univ : Set E) := convex_univ
  obtain ⟨P, hP⟩ := hConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
      (hf.differentiable (by simp)).differentiableOn (fun y _ => hClosed y)
  have hd y := hP y (mem_univ y)
  have hDeriv : fderiv ℝ P = M.pressureForm v := funext fun y => (hd y).fderiv
  refine ⟨P, contDiff_infty_iff_fderiv.mpr ⟨fun y => (hd y).differentiableAt, ?_⟩, hd⟩
  rwa [hDeriv]

private theorem hasFDerivAt_bodyPointSpace (t : ℝ) (x : E) :
    HasFDerivAt (fun z => M.bodyPoint (t, z))
      ((M.rotation t).symm.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  simpa only [bodyPoint, ContinuousLinearMap.comp_id, Function.comp_def, id_eq,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
    ((M.rotation t).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (M.origin t)))

private theorem hasFDerivAt_pointSpace (t : ℝ) (y : E) :
    HasFDerivAt (fun z => M.point (t, z))
      ((M.rotation t).toContinuousLinearEquiv.toContinuousLinearMap) y :=
  by
    change HasFDerivAt (fun z => M.origin t +
      (M.rotation t).toContinuousLinearEquiv.toContinuousLinearMap z) _ y
    exact ((M.rotation t).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      (x := y)).const_add (M.origin t)

/-- The spatial divergence is invariant under the rigid orbit. -/
theorem velocity_div_eq {v : E → E} (hv : ContDiff ℝ ∞ v) (t : ℝ) (x : E) :
    rubanFiniteCore_div_x (fun z => M.velocity v (t, z)) x =
      rubanFiniteCore_div_x v (M.bodyPoint (t, x)) := by
  let Q := M.rotation t
  have hd := (hv.differentiable (by simp) (M.bodyPoint (t, x))).hasFDerivAt.comp x
    (M.hasFDerivAt_bodyPointSpace t x)
  have h := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hd
  have hVel : (fun z => M.velocity v (t, z)) =
      Q.toContinuousLinearEquiv.toContinuousLinearMap ∘ v ∘ (fun z => M.bodyPoint (t, z)) := rfl
  rw [rubanFiniteCore_div_x, rubanFiniteCore_div_x, hVel, h.fderiv]
  exact LinearMap.trace_conj' (fderiv ℝ v (M.bodyPoint (t, x))).toLinearMap Q.toLinearEquiv

/-- Euler's material derivative at the rigid image equals the rotated body
acceleration. The particle direction uses the fluid velocity at that point. -/
theorem velocity_materialDerivative {v : E → E} (hv : ContDiff ℝ ∞ v) (t : ℝ) (y : E) :
    fderiv ℝ (M.velocity v) (t, M.point (t, y)) (1, M.velocity v (t, M.point (t, y))) =
      M.rotation t (M.bodyAcceleration v y) := by
  let d := v y - M.drift - M.spin y
  let Y : ℝ → E := fun r => y + (r - t) • d
  let X : ℝ → E := fun r => M.point (r, Y r)
  have hY₀ : Y t = y := by simp [Y]
  have hY : HasDerivAt Y d t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t).smul_const d).const_add y
  have hX : HasDerivAt X (M.velocity v (t, M.point (t, y))) t := by
    have h := (M.origin_deriv t).add ((M.rotation_deriv t).clm_apply hY)
    simp only [hY₀, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, ← map_add] at h
    have hsum : M.drift + (M.spin y + d) = v y := by dsimp [d]; abel
    rw [hsum] at h
    change HasDerivAt X (M.rotation t (v y)) t at h
    simpa only [velocity, M.bodyPoint_point] using h
  have hPath := (hasDerivAt_id' t).prodMk hX
  have hAt := ((M.velocity_contDiff hv).differentiable (by simp) (t, X t)).hasFDerivAt
  have hLhs := hAt.comp_hasDerivAt t hPath
  have hRhs := (M.rotation_deriv t).clm_apply
    ((hv.differentiable (by simp) (Y t)).hasFDerivAt.comp_hasDerivAt t hY)
  have heq : (fun r => M.velocity v (r, X r)) = fun r => M.rotation r (v (Y r)) := by
    funext r
    simp [X, velocity]
  change HasDerivAt (fun r => M.velocity v (r, X r)) _ t at hLhs
  rw [heq] at hLhs
  have h := hLhs.unique hRhs
  simpa only [X, hY₀, bodyAcceleration, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    map_add, Function.comp_apply, add_comm, d] using h

/-- A body pressure with the required differential produces an actual
whole-space Euler solution in the inertial frame. -/
theorem euler_of_bodyPressure {v : E → E} (hv : ContDiff ℝ ∞ v)
    (hDiv : ∀ y, rubanFiniteCore_div_x v y = 0)
    {P : E → ℝ} (hP : ContDiff ℝ ∞ P)
    (hPressure : ∀ y, HasFDerivAt P (M.pressureForm v y) y) :
    IncompressibleEulerOn (M.velocity v) (P ∘ M.bodyPoint) univ univ := by
  have hp := hP.comp M.bodyPoint_contDiff
  refine ⟨isOpen_univ, ((M.velocity_contDiff hv).of_le (by simp)).contDiffOn,
    (hp.of_le (by simp)).contDiffOn, ?_, ?_⟩
  · intro t _ x _
    exact (M.velocity_div_eq hv t x).trans (hDiv _)
  · intro t _ x _ w
    let y := M.bodyPoint (t, x)
    have hx : M.point (t, y) = x := M.point_bodyPoint t x
    have hm := M.velocity_materialDerivative hv t y
    rw [hx] at hm
    have hSlice := (hPressure y).comp x (M.hasFDerivAt_bodyPointSpace t x)
    have hIncl : HasFDerivAt (fun z : E => (t, z)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hAmbient := ((hp.differentiable (by simp) (t, x)).hasFDerivAt.comp x hIncl)
    have hgrad := congrArg (fun L : E →L[ℝ] ℝ => L w) (hAmbient.fderiv.symm.trans hSlice.fderiv)
    rw [hm]
    change fderiv ℝ (P ∘ M.bodyPoint) (t, x) (0, w) =
      M.pressureForm v y ((M.rotation t).symm w) at hgrad
    rw [hgrad, pressureForm, innerSL_apply_apply, inner_neg_left, neg_neg]
    rw [← (M.rotation t).apply_symm_apply w, (M.rotation t).inner_map_map]
    simp

/-- A smooth inertial pressure forces closedness of the body pressure form.
The proof uses its time-zero slice and symmetry of the second derivative. -/
theorem pressureForm_closed_of_euler {v : E → E} (hv : ContDiff ℝ ∞ v)
    {p : Helicity.ScalarField} (hp : ContDiff ℝ 2 p)
    (hEuler : IncompressibleEulerOn (M.velocity v) p univ univ) (y w z : E) :
    fderiv ℝ (M.pressureForm v) y w z = fderiv ℝ (M.pressureForm v) y z w := by
  let P : E → ℝ := fun x => p (0, M.point (0, x))
  have hP : ContDiff ℝ 2 P := hp.comp
    (contDiff_const.prodMk ((M.point_contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp
      (contDiff_const.prodMk contDiff_id)))
  have hDeriv : fderiv ℝ P = M.pressureForm v := by
    funext x
    apply ContinuousLinearMap.ext
    intro a
    have hpath := (hasFDerivAt_const (0 : ℝ) x).prodMk (M.hasFDerivAt_pointSpace 0 x)
    have hPderiv := ((hp.differentiable (by simp) (0, M.point (0, x))).hasFDerivAt.comp x hpath).fderiv
    change fderiv ℝ P x = _ at hPderiv
    rw [hPderiv]
    change fderiv ℝ p (0, M.point (0, x)) (0, M.rotation 0 a) = M.pressureForm v x a
    have hm := hEuler.momentum 0 (mem_univ _) (M.point (0, x)) (mem_univ _) (M.rotation 0 a)
    rw [M.velocity_materialDerivative hv, (M.rotation 0).inner_map_map] at hm
    rw [pressureForm, innerSL_apply_apply, inner_neg_left, hm, neg_neg]
  rw [← hDeriv]
  exact hP.contDiffAt.isSymmSndFDerivAt (by simp) w z

/-- Global pressure closure is equivalent to pointwise closedness of the
body pressure one-form. This criterion applies on all of `ℝ³`. -/
theorem exists_eulerPressure_iff_closed {v : E → E} (hv : ContDiff ℝ ∞ v)
    (hDiv : ∀ y, rubanFiniteCore_div_x v y = 0) :
    (∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity v) p univ univ) ↔
      ∀ y w z, fderiv ℝ (M.pressureForm v) y w z =
        fderiv ℝ (M.pressureForm v) y z w := by
  constructor
  · rintro ⟨p, hp, he⟩
    exact M.pressureForm_closed_of_euler hv (hp.of_le (by simp)) he
  · intro hc
    obtain ⟨P, hP, hDP⟩ := M.exists_bodyPressure_of_closed hv hc
    exact ⟨_, hP.comp M.bodyPoint_contDiff, M.euler_of_bodyPressure hv hDiv hP hDP⟩

/-- Uniform translation is a rigid motion with zero angular generator. -/
def translation (b : E) : EulerRigidMotion where
  origin := fun t => t • b
  rotation := fun _ => LinearIsometryEquiv.refl ℝ E
  drift := b
  spin := 0
  origin_smooth := contDiff_id.smul contDiff_const
  rotation_smooth := contDiff_const
  inverse_smooth := contDiff_const
  origin_deriv := fun t => by simpa using (hasDerivAt_id' t).smul_const b
  rotation_deriv := fun t => by
    let L : End := (LinearIsometryEquiv.refl ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have h : HasDerivAt (fun _ : ℝ => L) 0 t := hasDerivAt_const t L
    change HasDerivAt (fun _ : ℝ => L) (L ∘L 0) t
    simpa only [ContinuousLinearMap.comp_zero] using h

/-- In the traveling frame the convective direction is `v-b`. -/
theorem translation_bodyAcceleration (b : E) (v : E → E) (y : E) :
    (translation b).bodyAcceleration v y = fderiv ℝ v y (v y - b) := by
  simp [translation, bodyAcceleration]

end EulerRigidMotion

namespace RubanFiniteCoreFieldCertificate

open ThinTube

/-- The pressure criterion for the actual T061/T062 finite-core carrier.
It allows an arbitrary smooth inertial pressure in the existence statement. -/
theorem relativeEulerPressure_iff_closed (c : RubanFiniteCoreFieldCertificate) (M : EulerRigidMotion) :
    (∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity c.velocity) p univ univ) ↔
      ∀ y w z, fderiv ℝ (M.pressureForm c.velocity) y w z =
        fderiv ℝ (M.pressureForm c.velocity) y z w := by
  apply M.exists_eulerPressure_iff_closed c.velocity_contDiff
  intro y
  rw [← helicity_div_eq_rubanFiniteCore_div_x_of_contDiff c.velocity_contDiff y 0]
  exact c.velocity_helicity_div_eq_zero 0 y

/-- A nonzero antisymmetric derivative of the pressure form at one point
obstructs every globally smooth pressure for this prescribed rigid motion. -/
theorem relativeEulerPressure_obstruction (c : RubanFiniteCoreFieldCertificate)
    (M : EulerRigidMotion) (y w z : E)
    (h : fderiv ℝ (M.pressureForm c.velocity) y w z ≠
      fderiv ℝ (M.pressureForm c.velocity) y z w) :
    ¬ ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity c.velocity) p univ univ :=
  fun he => h ((c.relativeEulerPressure_iff_closed M).mp he y w z)

/-- The uniformly translating orbit is the actual Biot–Savart velocity of
the translated vorticity by T062. -/
theorem translatingVelocity_eq_biotSavart (c : RubanFiniteCoreFieldCertificate)
    (b : E) (t : ℝ) (x : E) :
    (EulerRigidMotion.translation b).velocity c.velocity (t, x) =
      biotSavartVelocity (fun y => c.omega (y - t • b)) x := by
  rw [biotSavartVelocity_translate]
  rfl

/-- The rigid image of the T061 strand pair stays in the same T063 linking
sector. The rigid pose labels describe the geometry of the traveling profile. -/
theorem rigidStrands_linking_eq_winding_sub_six (c : RubanFiniteCoreFieldCertificate)
    (M : EulerRigidMotion) (hInitial : ∀ x, M.point (0, x) = x)
    (m : ℤ) (hχ : ∀ q, c.χ (q + 2 * Real.pi) = c.χ q + (m : ℝ) * (2 * Real.pi))
    {a b : E} (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b) (t : ℝ) :
    gaussLinking (((c.strandTube m hχ).strand c.g.aStar ha).pushForward
        (fun x => M.point (t, x)) ((M.point_contDiff.comp
          (contDiff_const.prodMk contDiff_id)).of_le (by simp)))
      (((c.strandTube m hχ).strand c.g.aStar hb).pushForward
        (fun x => M.point (t, x)) ((M.point_contDiff.comp
          (contDiff_const.prodMk contDiff_id)).of_le (by simp))) = (m : ℝ) - 6 := by
  have hSlices (r : ℝ) : ContDiff ℝ 1 (fun x => M.point (r, x)) :=
    (M.point_contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hInj (r : ℝ) (_ : r ∈ (univ : Set ℝ)) : Function.Injective (fun x => M.point (r, x)) :=
    (show Function.LeftInverse (fun x => M.bodyPoint (r, x)) (fun x => M.point (r, x)) from
      fun x => M.bodyPoint_point r x).injective
  exact c.materialStrands_linking_eq_winding_sub_six m hχ ha hb ha₂ hb₂ hab
    (times := univ) isOpen_univ isPreconnected_univ
    (M.point_contDiff.of_le (by simp)).contDiffOn hSlices hInj hInitial (mem_univ _) (mem_univ _)

end RubanFiniteCoreFieldCertificate

end

end SST.FiniteCore
