import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import SST.FiniteCore.RubanTubularInverse

/-!
# Smooth structure for the Ruban tube (Block B5)

The explicit differential inverse gives a continuous linear equivalence.
Local inverse-function charts and the quotient circle charts identify smooth
real lifts of both directions of the global tubular homeomorphism. The normal
coordinates are Cartesian, including at the core axis. The status declarations
at the end preserve the RC6.5.1 compatibility markers.
-/

namespace SST.FiniteCore

open scoped ContDiff InnerProductSpace Topology

/-- ContDiff of the real tubular map at every parameter point. -/
theorem rubanTubularMap_contDiffAt {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => rubanTubularMap R0 b q.1 q.2.1 q.2.2) p :=
  (rubanTubularMap_contDiff hR0 hb0 hb1).contDiffAt

/-- HasFDerivAt at every parameter point (re-export of B1). -/
theorem rubanTubularMap_hasFDerivAt_point {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => rubanTubularMap R0 b q.1 q.2.1 q.2.2)
      (rubanTubularMapCLM R0 b t u v) (t, u, v) :=
  rubanTubularMap_hasFDerivAt hR0 hb0 hb1 t u v

noncomputable def rubanLongitudinal (R0 b t u v : ℝ) : EulerSpace3 :=
  deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
    v • deriv (rubanBinormal R0 b) t

private theorem ruban_frame_reconstruct {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1)
    (w : EulerSpace3) :
    w = ⟪rubanUnitTangent R0 b t, w⟫_ℝ • rubanUnitTangent R0 b t +
      ⟪rubanTorusNormal t, w⟫_ℝ • rubanTorusNormal t +
      ⟪rubanBinormal R0 b t, w⟫_ℝ • rubanBinormal R0 b t := by
  let e := OrthonormalBasis.mk
    (v := ![rubanUnitTangent R0 b t, rubanTorusNormal t, rubanBinormal R0 b t])
    (ruban_frame_orthonormalBasis hR0 hb) (ruban_frame_span_top hR0 hb)
  simpa [e, Fin.sum_univ_three] using (e.sum_repr' w).symm

theorem rubanTubularMapCLMInv_apply (R0 b t u v : ℝ) (w : EulerSpace3) :
    rubanTubularMapCLMInv R0 b t u v w =
      let dt := ⟪rubanUnitTangent R0 b t, w⟫_ℝ / rubanTubularJacobianAngular R0 b t u v
      (dt, ⟪rubanTorusNormal t, w⟫_ℝ - ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u v⟫_ℝ * dt,
        ⟪rubanBinormal R0 b t, w⟫_ℝ - ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ * dt) := by
  simp [rubanTubularMapCLMInv, rubanLongitudinal, innerSL_apply_apply,
    div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem rubanTubularMapCLM_leftInverse {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    Function.LeftInverse (rubanTubularMapCLMInv R0 b t u v) (rubanTubularMapCLM R0 b t u v) := by
  intro h
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  obtain ⟨_, hN, hB, hTN, hTB, hNB, _⟩ :=
    rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  have hNN := real_inner_self_eq_norm_sq (rubanTorusNormal t)
  have hBB := real_inner_self_eq_norm_sq (rubanBinormal R0 b t)
  rw [hN, one_pow] at hNN
  rw [hB, one_pow] at hBB
  have hBN : ⟪rubanBinormal R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    rwa [real_inner_comm]
  have hTD : ⟪rubanUnitTangent R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ =
      rubanTubularJacobianAngular R0 b t u v :=
    inner_unitTangent_tubularLongitudinal_eq_jacobianAngular hR0 hb0 hb1
  let w := h.1 • rubanLongitudinal R0 b t u v + h.2.1 • rubanTorusNormal t +
    h.2.2 • rubanBinormal R0 b t
  have hw : rubanTubularMapCLM R0 b t u v h = w := rubanTubularMapCLM_apply R0 b t u v h
  rw [hw, rubanTubularMapCLMInv_apply]
  dsimp only [w]
  simp only [inner_add_right, real_inner_smul_right,
    hTD, hTN, hTB, hNN, hNB, hBN, hBB, mul_zero, mul_one, add_zero, mul_div_cancel_right₀ _ hJ]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp only <;> ring

theorem rubanTubularMapCLM_rightInverse {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    Function.RightInverse (rubanTubularMapCLMInv R0 b t u v) (rubanTubularMapCLM R0 b t u v) := by
  intro w
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  let T := rubanUnitTangent R0 b t
  let N := rubanTorusNormal t
  let B := rubanBinormal R0 b t
  let D := rubanLongitudinal R0 b t u v
  let J := rubanTubularJacobianAngular R0 b t u v
  let dt := ⟪T, w⟫_ℝ / J
  have hTD : ⟪T, D⟫_ℝ = J := inner_unitTangent_tubularLongitudinal_eq_jacobianAngular hR0 hb0 hb1
  have hdt : dt * J = ⟪T, w⟫_ℝ := div_mul_cancel₀ _ hJ
  rw [rubanTubularMapCLMInv_apply, rubanTubularMapCLM_apply]
  change dt • D + (⟪N, w⟫_ℝ - ⟪N, D⟫_ℝ * dt) • N +
    (⟪B, w⟫_ℝ - ⟪B, D⟫_ℝ * dt) • B = w
  calc
    _ = ⟪T, w⟫_ℝ • T + ⟪N, w⟫_ℝ • N + ⟪B, w⟫_ℝ • B := by
      have hD := congrArg (dt • ·) (ruban_frame_reconstruct (t := t) hR0 hb D)
      change dt • D = dt • (⟪T, D⟫_ℝ • T + ⟪N, D⟫_ℝ • N + ⟪B, D⟫_ℝ • B) at hD
      rw [hD]
      simp only [smul_add, smul_smul, hTD, hdt]
      module
    _ = w := (ruban_frame_reconstruct hR0 hb w).symm

/-- The derivative and its explicit triangular inverse give a continuous linear equivalence. -/
noncomputable def rubanTubularMapCLE {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] EulerSpace3 :=
  ContinuousLinearEquiv.equivOfInverse (rubanTubularMapCLM R0 b t u v)
    (rubanTubularMapCLMInv R0 b t u v)
    (rubanTubularMapCLM_leftInverse hR0 hb0 hb1 hJ)
    (rubanTubularMapCLM_rightInverse hR0 hb0 hb1 hJ)

theorem rubanTubularMapCLE_toCLM {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    (rubanTubularMapCLE hR0 hb0 hb1 hJ : (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3) =
      rubanTubularMapCLM R0 b t u v := rfl

theorem rubanTubularMapCLE_symm_toCLM {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    ((rubanTubularMapCLE hR0 hb0 hb1 hJ).symm : EulerSpace3 →L[ℝ] (ℝ × ℝ × ℝ)) =
      rubanTubularMapCLMInv R0 b t u v := rfl

open Set Filter Topology

abbrev RubanTubeParameters := ℝ × ℝ × ℝ

noncomputable def rubanTubularLift (R0 b : ℝ) (p : RubanTubeParameters) : EulerSpace3 :=
  rubanTubularMap R0 b p.1 p.2.1 p.2.2

private theorem rubanWindow_nonneg {b : ℝ} (hb : (3 : ℝ) / 20 ≤ b) : 0 ≤ b :=
  (by norm_num : (0 : ℝ) ≤ 3 / 20).trans hb

private theorem rubanWindow_lt_one {b : ℝ} (hb : b ≤ 39 / 250) : b < 1 :=
  hb.trans_lt (by norm_num)

private theorem rubanWindow_abs {b : ℝ} (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250) :
    |b| < 1 := by rw [abs_of_nonneg (rubanWindow_nonneg hl)]; exact rubanWindow_lt_one hh

private theorem rubanWindow_ne_zero {b : ℝ} (hl : (3 : ℝ) / 20 ≤ b) : b ≠ 0 :=
  ((by norm_num : (0 : ℝ) < 3 / 20).trans_le hl).ne'

private theorem jacobian_ne_zero_in_disk {R0 b a : ℝ} {p : RubanTubeParameters}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) (hp : p.2 ∈ openDisk a) :
    rubanTubularJacobianAngular R0 b p.1 p.2.1 p.2.2 ≠ 0 := by
  have hr : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ a :=
    (Real.sqrt_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) ha.1.le).mpr hp |>.le
  exact (rubanTubularJacobianAngular_pos hR0 hl hh ha.1.le ha.2 hr).ne'

theorem rubanTubularMap_hasFDerivAt_equiv {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) (p : RubanTubeParameters) (hp : p.2 ∈ openDisk a) :
    HasFDerivAt (rubanTubularLift R0 b)
      (rubanTubularMapCLE hR0 (rubanWindow_nonneg hl) (rubanWindow_lt_one hh)
        (jacobian_ne_zero_in_disk hR0 hl hh ha hp) : RubanTubeParameters →L[ℝ] EulerSpace3) p :=
  rubanTubularMap_hasFDerivAt hR0 (rubanWindow_nonneg hl) (rubanWindow_lt_one hh) _ _ _

private theorem openDisk_isOpen (a : ℝ) : IsOpen (openDisk a) :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

def rubanTubularWindow (a t : ℝ) : Set RubanTubeParameters :=
  Ioo (t - Real.pi / 2) (t + Real.pi / 2) ×ˢ openDisk a

/-- Local inverse of the actual real lift on an angular window of length π
times the open Cartesian normal disk. Both sides are smooth on their open sets. -/
theorem rubanTubularMap_exists_contDiff_localInverse {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) (p : RubanTubeParameters) (hp : p.2 ∈ openDisk a) :
    ∃ e : OpenPartialHomeomorph RubanTubeParameters EulerSpace3,
      (e : RubanTubeParameters → EulerSpace3) = rubanTubularLift R0 b ∧
      p ∈ e.source ∧ e.source ⊆ rubanTubularWindow a p.1 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hSmooth : ContDiff ℝ ∞ (rubanTubularLift R0 b) :=
    rubanTubularMap_contDiff hR0 (rubanWindow_nonneg hl) (rubanWindow_lt_one hh)
  have hf' := rubanTubularMap_hasFDerivAt_equiv hR0 hl hh ha p hp
  let e := hSmooth.contDiffAt.toOpenPartialHomeomorph (rubanTubularLift R0 b) hf' (by simp)
  have he : p ∈ e.source :=
    hSmooth.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hopen : IsOpen (rubanTubularWindow a p.1) := isOpen_Ioo.prod (openDisk_isOpen a)
  let e' := e.restrOpen (rubanTubularWindow a p.1) hopen
  have hSource : e'.source = e.source ∩ rubanTubularWindow a p.1 :=
    OpenPartialHomeomorph.restrOpen_source e _ _
  refine ⟨e', rfl, ?_, ?_, hSmooth.contDiffOn, ?_⟩
  · rw [hSource]
    exact ⟨he, ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hp⟩⟩
  · rw [hSource]
    exact inter_subset_right
  · intro y hy
    have hq : (e'.symm y).2 ∈ openDisk a := by
      have h := e'.map_target hy
      rw [hSource] at h
      exact h.2.2
    exact (e'.contDiffAt_symm hy
      (rubanTubularMap_hasFDerivAt_equiv hR0 hl hh ha (e'.symm y) hq)
      hSmooth.contDiffAt).contDiffWithinAt

abbrev RubanTubeCircleCoordinates := AddCircle (2 * Real.pi) × ℝ × ℝ
abbrev RubanTubeDomain (a : ℝ) := AddCircle (2 * Real.pi) × ↥(openDisk a)

noncomputable def rubanTubeProject (p : RubanTubeParameters) : RubanTubeCircleCoordinates :=
  ((p.1 : AddCircle (2 * Real.pi)), p.2)

private theorem rubanTubeProject_openQuotient : IsOpenQuotientMap rubanTubeProject :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

theorem rubanTubularMapCircle_continuous_joint {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Continuous (fun q : RubanTubeCircleCoordinates => rubanTubularMapCircle R0 b q.1 q.2.1 q.2.2) := by
  apply rubanTubeProject_openQuotient.continuous_comp_iff.mp
  simpa only [Function.comp_def, rubanTubeProject, rubanTubularMapCircle_coe] using
    (rubanTubularMap_contDiff hR0 hb0 hb1).continuous

/-- Compatibility of any such real local inverse with the existing circle-valued global inverse. -/
theorem rubanTubularInverse_eq_project_localInverse {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) (e : OpenPartialHomeomorph RubanTubeParameters EulerSpace3)
    (hf : (e : RubanTubeParameters → EulerSpace3) = rubanTubularLift R0 b)
    {x : EulerSpace3} (hx : x ∈ rubanMetricTube R0 b a) (hxe : x ∈ e.target)
    (hd : (e.symm x).2 ∈ openDisk a) :
    rubanTubularInverse R0 b a hR0 (rubanWindow_ne_zero hl) hl hh ha x hx =
      rubanTubeProject (e.symm x) := by
  let q := rubanTubularInverse R0 b a hR0 (rubanWindow_ne_zero hl) hl hh ha x hx
  let p := e.symm x
  have hr : rubanTubularMapCircle R0 b q.1 q.2.1 q.2.2 = x :=
    rubanTubularInverse_right_inv hR0 (rubanWindow_ne_zero hl) hl hh ha hx
  have hp := e.right_inv hxe
  change e p = x at hp
  rw [hf] at hp
  have hp' : rubanTubularMapCircle R0 b (p.1 : AddCircle (2 * Real.pi)) p.2.1 p.2.2 = x := by
    simpa only [rubanTubularMapCircle_coe, rubanTubularLift] using hp
  have hq : q.2 ∈ openDisk a :=
    rubanTubularInverse_mem_disk hR0 (rubanWindow_ne_zero hl) hl hh ha hx
  obtain ⟨ht, hu, hv⟩ :=
    rubanTubularMapCircle_injective hR0 (rubanWindow_ne_zero hl) hl hh ha
      q.1 (p.1 : AddCircle (2 * Real.pi)) q.2.1 q.2.2 p.2.1 p.2.2 hq hd (hr.trans hp'.symm)
  exact Prod.ext ht (Prod.ext hu hv)

/-- The existing global inverse is continuous in circle-valued and Cartesian coordinates. -/
theorem rubanTubularInverse_continuous {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) :
    Continuous (fun x : ↥(rubanMetricTube R0 b a) =>
      rubanTubularInverse R0 b a hR0 (rubanWindow_ne_zero hl) hl hh ha x.1 x.2) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by linarith [Real.pi_pos]⟩
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨θ, u, v, huv, hfv⟩ :=
    exists_rubanTubularMapCircle_preimage hR0 (rubanWindow_ne_zero hl) hl hh ha x.2
  obtain ⟨t, _, rfl⟩ := AddCircle.eq_coe_Ico θ
  obtain ⟨e, he, hs, hd, _, _⟩ :=
    rubanTubularMap_exists_contDiff_localInverse hR0 hl hh ha (t, u, v) huv
  have hxt : x.1 ∈ e.target := by
    have h := e.map_source hs
    rw [he] at h
    simpa only [rubanTubularMapCircle_coe, rubanTubularLift] using hfv ▸ h
  have hc : ContinuousAt (fun y : ↥(rubanMetricTube R0 b a) =>
      rubanTubeProject (e.symm y.1)) x :=
    rubanTubeProject_openQuotient.continuous.continuousAt.comp
      ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hxt)).comp
        continuous_subtype_val.continuousAt)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(e.open_target.preimage continuous_subtype_val).mem_nhds hxt] with y hy
  exact rubanTubularInverse_eq_project_localInverse hR0 hl hh ha e he y.2 hy
    (hd (e.map_target hy)).2

/-- The actual quotient-domain map and B4 inverse are a global homeomorphism. -/
noncomputable def rubanTubularHomeomorph {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) :
    RubanTubeDomain a ≃ₜ ↥(rubanMetricTube R0 b a) where
  toFun q := ⟨rubanTubularMapCircle R0 b q.1 q.2.1.1 q.2.1.2,
    rubanTubularMapCircle_mem_metricTube hR0 hl hh ha q.1 q.2.2⟩
  invFun x :=
    let q := rubanTubularInverse R0 b a hR0 (rubanWindow_ne_zero hl) hl hh ha x.1 x.2
    (q.1, ⟨q.2, rubanTubularInverse_mem_disk hR0 (rubanWindow_ne_zero hl) hl hh ha x.2⟩)
  left_inv := by
    intro q
    have h := rubanTubularInverse_left_inv hR0 (rubanWindow_ne_zero hl) hl hh ha q.1 q.2.2
    exact Prod.ext (congrArg (fun z : RubanTubeCircleCoordinates => z.1) h)
      (Subtype.ext (congrArg (fun z : RubanTubeCircleCoordinates => z.2) h))
  right_inv := fun x => Subtype.ext
    (rubanTubularInverse_right_inv hR0 (rubanWindow_ne_zero hl) hl hh ha x.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (rubanTubularMapCircle_continuous_joint hR0 (rubanWindow_nonneg hl)
      (rubanWindow_lt_one hh)).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have h := rubanTubularInverse_continuous hR0 hl hh ha
    exact h.fst.prodMk (h.snd.subtype_mk _)

private theorem tubularAngleWindow_subset (t : ℝ) :
    Ioo (t - Real.pi / 2) (t + Real.pi / 2) ⊆ Ioo (t - Real.pi) (t - Real.pi + 2 * Real.pi) := by
  intro s hs
  exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩

/-- Real-coordinate chart from a short angular interval and the open normal disk.
The map on its source is the quotient projection, with no change of normal coordinates. -/
noncomputable def rubanTubeChart (a t : ℝ) :
    OpenPartialHomeomorph RubanTubeParameters RubanTubeCircleCoordinates :=
  letI : Fact (0 < 2 * Real.pi) := ⟨by linarith [Real.pi_pos]⟩
  ((AddCircle.openPartialHomeomorphCoe (2 * Real.pi) (t - Real.pi)).restrOpen
    (Ioo (t - Real.pi / 2) (t + Real.pi / 2)) isOpen_Ioo).prod
      (OpenPartialHomeomorph.ofSet (openDisk a) (openDisk_isOpen a))

theorem rubanTubeChart_source (a t : ℝ) :
    (rubanTubeChart a t).source = rubanTubularWindow a t := by
  simp only [rubanTubeChart, OpenPartialHomeomorph.prod_source,
    OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.ofSet_source,
    AddCircle.openPartialHomeomorphCoe_source, rubanTubularWindow,
    inter_eq_right.mpr (tubularAngleWindow_subset t)]

theorem rubanTubeChart_apply (a t : ℝ) (p : RubanTubeParameters) :
    rubanTubeChart a t p = rubanTubeProject p := rfl

/-- Every real representative is covered by the chart centered at that representative,
including the seam representatives 0 and 2π and points on the core axis. -/
theorem mem_rubanTubeChart_center {a : ℝ} (p : RubanTubeParameters) (hp : p.2 ∈ openDisk a) :
    p ∈ (rubanTubeChart a p.1).source := by
  rw [rubanTubeChart_source]
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hp⟩

private noncomputable def rubanShift (k : ℤ) (p : RubanTubeParameters) : RubanTubeParameters :=
  (p.1 + k • (2 * Real.pi), p.2)

private theorem rubanShift_contDiff (k : ℤ) : ContDiff ℝ ∞ (rubanShift k) := by
  unfold rubanShift
  fun_prop

private theorem rubanShift_project (k : ℤ) (p : RubanTubeParameters) :
    rubanTubeProject (rubanShift k p) = rubanTubeProject p := by
  apply Prod.ext
  · change ((p.1 + k • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = (p.1 : AddCircle (2 * Real.pi))
    simp only [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  · rfl

/-- On chart overlaps the coordinate transition is locally a single deck translation. -/
theorem rubanTubeChart_transition_eventually {a t₀ t₁ : ℝ} {p : RubanTubeParameters}
    (hp : rubanTubeChart a t₀ p ∈ (rubanTubeChart a t₁).target) :
    ∃ k : ℤ, (fun q => (rubanTubeChart a t₁).symm (rubanTubeChart a t₀ q)) =ᶠ[𝓝 p]
      fun q => (q.1 + k • (2 * Real.pi), q.2) := by
  let e := rubanTubeChart a t₁
  let w := e.symm (rubanTubeChart a t₀ p)
  have hw : w ∈ e.source := e.map_target hp
  have hproj : rubanTubeProject w = rubanTubeProject p :=
    e.right_inv hp
  have hang : (w.1 : AddCircle (2 * Real.pi)) = (p.1 : AddCircle (2 * Real.pi)) :=
    congrArg Prod.fst hproj
  have hzero : ((w.1 - p.1 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, hang, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hzero
  have hs : rubanShift k p = w := by
    apply Prod.ext
    · change p.1 + k • (2 * Real.pi) = w.1
      rw [hk]
      ring
    · exact (congrArg Prod.snd hproj).symm
  refine ⟨k, ?_⟩
  have he : ∀ᶠ q in 𝓝 p, rubanShift k q ∈ e.source :=
    (e.open_source.preimage (rubanShift_contDiff k).continuous).mem_nhds (show
      rubanShift k p ∈ e.source by rwa [hs])
  filter_upwards [he] with q hq
  have h := e.left_inv hq
  rw [show e (rubanShift k q) = rubanTubeChart a t₀ q from rubanShift_project k q] at h
  exact h

theorem rubanTubeChart_transition_contDiffAt {a t₀ t₁ : ℝ} {p : RubanTubeParameters}
    (hp : rubanTubeChart a t₀ p ∈ (rubanTubeChart a t₁).target) :
    ContDiffAt ℝ ∞ (fun q => (rubanTubeChart a t₁).symm (rubanTubeChart a t₀ q)) p := by
  obtain ⟨k, hk⟩ := rubanTubeChart_transition_eventually hp
  exact (rubanShift_contDiff k).contDiffAt.congr_of_eventuallyEq hk

/-- A single translation works on each connected component of a chart overlap. -/
theorem rubanTubeChart_transition_on_preconnected {a t₀ t₁ : ℝ} {S : Set RubanTubeParameters}
    (hS : IsPreconnected S)
    (hoverlap : ∀ q ∈ S, rubanTubeChart a t₀ q ∈ (rubanTubeChart a t₁).target)
    {p : RubanTubeParameters} (hp : p ∈ S) :
    ∃ k : ℤ, ∀ q ∈ S, (rubanTubeChart a t₁).symm (rubanTubeChart a t₀ q) =
      (q.1 + k • (2 * Real.pi), q.2) := by
  let transition : RubanTubeParameters → RubanTubeParameters :=
    fun q => (rubanTubeChart a t₁).symm (rubanTubeChart a t₀ q)
  let offset (q : S) := (transition q.1).1 - q.1.1
  have ho : IsLocallyConstant offset := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    obtain ⟨k, hk⟩ := rubanTubeChart_transition_eventually (hoverlap r.1 r.2)
    have hr : (transition r.1).1 = r.1.1 + k • (2 * Real.pi) :=
      congrArg (fun z : RubanTubeParameters => z.1) hk.self_of_nhds
    have hn : ∀ᶠ q : S in 𝓝 r, transition q.1 = rubanShift k q.1 :=
      continuous_subtype_val.continuousAt.eventually hk
    filter_upwards [hn] with q hq
    change (transition q.1).1 - q.1.1 = (transition r.1).1 - r.1.1
    rw [hq, hr]
    simp [rubanShift]
  obtain ⟨k, hk⟩ := rubanTubeChart_transition_eventually (hoverlap p hp)
  have hpk : (transition p).1 = p.1 + k • (2 * Real.pi) :=
    congrArg (fun z : RubanTubeParameters => z.1) hk.self_of_nhds
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  refine ⟨k, fun q hq => Prod.ext ?_ ?_⟩
  · have h := ho.apply_eq_of_preconnectedSpace (⟨q, hq⟩ : S) ⟨p, hp⟩
    change (transition q).1 - q.1 = (transition p).1 - p.1 at h
    rw [hpk] at h
    change (transition q).1 = q.1 + k • (2 * Real.pi)
    linarith
  · exact congrArg (fun z : RubanTubeCircleCoordinates => z.2)
      ((rubanTubeChart a t₁).right_inv (hoverlap q hq))

def rubanTubeDomainCoordinates {a : ℝ} (q : RubanTubeDomain a) : RubanTubeCircleCoordinates :=
  (q.1, q.2.1)

theorem rubanTubeChart_covers {a : ℝ} (q : RubanTubeDomain a) :
    ∃ t, rubanTubeDomainCoordinates q ∈ (rubanTubeChart a t).target := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by linarith [Real.pi_pos]⟩
  obtain ⟨t, _, ht⟩ := AddCircle.eq_coe_Ico q.1
  have hp := mem_rubanTubeChart_center (t, q.2.1) q.2.2
  refine ⟨t, ?_⟩
  have h := (rubanTubeChart a t).map_source hp
  simpa only [rubanTubeChart_apply, rubanTubeProject, ← ht, rubanTubeDomainCoordinates] using h

noncomputable def rubanTubeChartPoint {a t : ℝ} (p : RubanTubeParameters)
    (hp : p ∈ (rubanTubeChart a t).source) : RubanTubeDomain a :=
  ((p.1 : AddCircle (2 * Real.pi)), ⟨p.2, ((rubanTubeChart_source a t) ▸ hp).2⟩)

theorem rubanTubularHomeomorph_forward_chart {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) (t : ℝ) (p : RubanTubeParameters)
    (hp : p ∈ (rubanTubeChart a t).source) :
    (rubanTubularHomeomorph hR0 hl hh ha (rubanTubeChartPoint p hp)).1 =
      rubanTubularLift R0 b p :=
  rubanTubularMapCircle_coe R0 b p.1 p.2.1 p.2.2

/-- In every chart containing the global inverse of `x`, that inverse has a
smooth coordinate representative on an open spatial neighborhood of `x`. -/
theorem rubanTubularHomeomorph_inverse_chart {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) (t : ℝ) (x : ↥(rubanMetricTube R0 b a))
    (hx : rubanTubeDomainCoordinates ((rubanTubularHomeomorph hR0 hl hh ha).symm x) ∈
      (rubanTubeChart a t).target) :
    ∃ (V : Set EulerSpace3) (g : EulerSpace3 → RubanTubeParameters),
      IsOpen V ∧ x.1 ∈ V ∧ ∃ hV : V ⊆ rubanMetricTube R0 b a,
        ContDiffOn ℝ ∞ g V ∧ MapsTo g V (rubanTubeChart a t).source ∧
        ∀ y (hy : y ∈ V), (rubanTubeChart a t).symm
          (rubanTubeDomainCoordinates ((rubanTubularHomeomorph hR0 hl hh ha).symm ⟨y, hV hy⟩)) =
            g y := by
  let C := rubanTubeChart a t
  let q := rubanTubeDomainCoordinates ((rubanTubularHomeomorph hR0 hl hh ha).symm x)
  let p := C.symm q
  have hp : p ∈ C.source := C.map_target hx
  have hq : rubanTubeProject p = q := C.right_inv hx
  have hd : p.2 ∈ openDisk a := ((rubanTubeChart_source a t) ▸ hp).2
  have hfx : rubanTubularLift R0 b p = x.1 := by
    rw [← rubanTubularHomeomorph_forward_chart hR0 hl hh ha t p hp]
    have hn : (rubanTubeProject p).2 = q.2 := congrArg Prod.snd hq
    have hPoint : rubanTubeChartPoint p hp = (rubanTubularHomeomorph hR0 hl hh ha).symm x := by
      apply Prod.ext
      · exact congrArg (fun z : RubanTubeCircleCoordinates => z.1) hq
      · apply Subtype.ext
        change p.2 = q.2
        exact hn
    rw [hPoint, Homeomorph.apply_symm_apply]
  obtain ⟨e, he, hpe, hwin, _, hSmooth⟩ :=
    rubanTubularMap_exists_contDiff_localInverse hR0 hl hh ha p hd
  let E := e.restrOpen C.source C.open_source
  have hES : E.source = e.source ∩ C.source := rfl
  have hET : E.target = e.target ∩ e.symm ⁻¹' C.source := rfl
  have hEP : p ∈ E.source := by rw [hES]; exact ⟨hpe, hp⟩
  have hEX : x.1 ∈ E.target := by
    have h := E.map_source hEP
    change e p ∈ E.target at h
    rwa [he, hfx] at h
  have hV : E.target ⊆ rubanMetricTube R0 b a := by
    intro y hy
    have h := E.right_inv hy
    change e (E.symm y) = y at h
    rw [he] at h
    rw [← h]
    exact rubanTubularMap_mem_metricTube hR0 (rubanWindow_abs hl hh) ha.1.le
      (hwin (E.map_target hy).1).2
  refine ⟨E.target, E.symm, E.open_target, hEX, hV, ?_, fun _ hy => (E.map_target hy).2, ?_⟩
  · exact hSmooth.mono (by rw [hET]; exact inter_subset_left)
  · intro y hy
    have hY := E.map_target hy
    have hnew := rubanTubularInverse_eq_project_localInverse hR0 hl hh ha e he
      (hV hy) (show y ∈ e.target from hy.1) (hwin hY.1).2
    change C.symm (rubanTubularInverse R0 b a hR0 (rubanWindow_ne_zero hl) hl hh ha y (hV hy)) =
      E.symm y
    rw [hnew]
    exact C.left_inv hY.2

/-- Evidence for a diffeomorphism in the concrete short-window circle atlas
and Cartesian metric-tube charts. All chart properties refer to the actual maps. -/
structure RubanSmoothTubularDiffeomorphism {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) where
  homeomorph : RubanTubeDomain a ≃ₜ ↥(rubanMetricTube R0 b a)
  homeomorph_eq : homeomorph = rubanTubularHomeomorph hR0 hl hh ha
  chart_cover : ∀ p : RubanTubeParameters, p.2 ∈ openDisk a → p ∈ (rubanTubeChart a p.1).source
  quotient_cover : ∀ q : RubanTubeDomain a, ∃ t, rubanTubeDomainCoordinates q ∈ (rubanTubeChart a t).target
  chart_transition : ∀ t₀ t₁ (p : RubanTubeParameters),
    rubanTubeChart a t₀ p ∈ (rubanTubeChart a t₁).target →
      ContDiffAt ℝ ∞ (fun q => (rubanTubeChart a t₁).symm (rubanTubeChart a t₀ q)) p
  forward_lift : ContDiff ℝ ∞ (rubanTubularLift R0 b)
  forward_chart : ∀ t p (hp : p ∈ (rubanTubeChart a t).source),
    (homeomorph (rubanTubeChartPoint p hp)).1 = rubanTubularLift R0 b p
  inverse_chart : ∀ t x, rubanTubeDomainCoordinates (homeomorph.symm x) ∈ (rubanTubeChart a t).target →
    ∃ (V : Set EulerSpace3) (g : EulerSpace3 → RubanTubeParameters),
      IsOpen V ∧ x.1 ∈ V ∧ ∃ hV : V ⊆ rubanMetricTube R0 b a,
        ContDiffOn ℝ ∞ g V ∧ MapsTo g V (rubanTubeChart a t).source ∧
        ∀ y (hy : y ∈ V), (rubanTubeChart a t).symm
          (rubanTubeDomainCoordinates (homeomorph.symm ⟨y, hV hy⟩)) = g y

/-- Global smooth tubular diffeomorphism for the certified Ruban tube,
expressed in the concrete smooth atlas. -/
noncomputable def rubanTubularSmoothDiffeomorphism {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) :
    RubanSmoothTubularDiffeomorphism hR0 hl hh ha where
  homeomorph := rubanTubularHomeomorph hR0 hl hh ha
  homeomorph_eq := rfl
  chart_cover := mem_rubanTubeChart_center
  quotient_cover := rubanTubeChart_covers
  chart_transition := fun _ _ _ => rubanTubeChart_transition_contDiffAt
  forward_lift := rubanTubularMap_contDiff hR0 (rubanWindow_nonneg hl) (rubanWindow_lt_one hh)
  forward_chart := rubanTubularHomeomorph_forward_chart hR0 hl hh ha
  inverse_chart := rubanTubularHomeomorph_inverse_chart hR0 hl hh ha

/-- Kernel-checked endpoint for the full concrete-atlas smooth diffeomorphism. -/
theorem rubanTubularSmoothDiffeomorphism_exists {R0 b a : ℝ}
    (hR0 : 0 < R0) (hl : (3 : ℝ) / 20 ≤ b) (hh : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) :
    Nonempty (RubanSmoothTubularDiffeomorphism hR0 hl hh ha) :=
  ⟨rubanTubularSmoothDiffeomorphism hR0 hl hh ha⟩

/-- Historical RC6.5.1 Block B5 status retained for compatibility. -/
def rubanTubularSmoothStatus : String :=
  "PARTIAL: ContDiff+FDeriv+det+global inverse available; \
ContinuousLinearEquiv packaging of DΦ and ContDiffAt.to_localInverse atlas gluing remain open"

theorem rubanTubularSmoothStatus_partial :
    rubanTubularSmoothStatus =
      "PARTIAL: ContDiff+FDeriv+det+global inverse available; \
ContinuousLinearEquiv packaging of DΦ and ContDiffAt.to_localInverse atlas gluing remain open" :=
  rfl

/-- The full smooth quotient diffeomorphism claim is not asserted in RC6.5.1. -/
def RubanTubularQuotientDiffeomorphismClaimed : Prop := False

theorem rubanTubularQuotientDiffeomorphism_not_claimed :
    ¬ RubanTubularQuotientDiffeomorphismClaimed := fun h => h

end SST.FiniteCore
