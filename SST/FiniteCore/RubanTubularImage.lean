import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.AddCircle.Real
import SST.FiniteCore.RubanTubularDeterminant

/-!
# Exact tubular image and circle injectivity (RC6.5.1 Block B3)
-/

namespace SST.FiniteCore

open scoped ContDiff InnerProductSpace Topology

private theorem fact_two_pi_pos : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos⟩

private theorem windowAbs {b : ℝ}
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) : |b| < 1 :=
  abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0)
      (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo),
    lt_of_le_of_lt hb_hi (by norm_num : (39 : ℝ) / 250 < 1)⟩

theorem rubanTubularMapCircle_coe (R0 b t u v : ℝ) :
    rubanTubularMapCircle R0 b (t : AddCircle (2 * Real.pi)) u v =
      rubanTubularMap R0 b t u v := by
  let _ := fact_two_pi_pos
  simp [rubanTubularMapCircle, Function.Periodic.lift_coe]

theorem isUniqueNearestPt_centerline_orthogonal {R0 b t : ℝ} {x : EulerSpace3}
    (huniq : IsUniqueNearestPt (rubanCenterlineImage R0 b) x (rubanCenterline R0 b t)) :
    ⟪x - rubanCenterline R0 b t, rubanVelocity R0 b t⟫_ℝ = 0 := by
  have hmin : IsMinOn (fun s => ‖x - rubanCenterline R0 b s‖ ^ 2) Set.univ t := by
    intro s _
    have hs : rubanCenterline R0 b s ∈ rubanCenterlineImage R0 b := ⟨s, rfl⟩
    have := huniq.2.1 (rubanCenterline R0 b s) hs
    rw [dist_eq_norm, dist_eq_norm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hlocal : IsLocalMin (fun s => ‖x - rubanCenterline R0 b s‖ ^ 2) t :=
    hmin.isLocalMin Filter.univ_mem
  have hh : HasDerivAt (fun u => x - rubanCenterline R0 b u) (-rubanVelocity R0 b t) t :=
    (hasDerivAt_rubanCenterline R0 b t).const_sub x
  have hinter := HasDerivAt.inner (𝕜 := ℝ) (E := EulerSpace3) hh hh
  have hval :
      ⟪x - rubanCenterline R0 b t, -rubanVelocity R0 b t⟫_ℝ +
          ⟪-rubanVelocity R0 b t, x - rubanCenterline R0 b t⟫_ℝ =
        -2 * ⟪x - rubanCenterline R0 b t, rubanVelocity R0 b t⟫_ℝ := by
    simp [inner_neg_right, inner_neg_left, real_inner_comm]
    ring
  have hEq :
      (fun s => ‖x - rubanCenterline R0 b s‖ ^ 2) =ᶠ[𝓝 t]
        fun s => ⟪x - rubanCenterline R0 b s, x - rubanCenterline R0 b s⟫_ℝ :=
    Filter.Eventually.of_forall fun s => (real_inner_self_eq_norm_sq _).symm
  have hderiv :=
    (hinter.congr_deriv hval).congr_of_eventuallyEq hEq
  have hzero := hlocal.hasDerivAt_eq_zero hderiv
  linarith [hzero]

theorem rubanTubularMapCircle_injective {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) :
    ∀ θ φ : AddCircle (2 * Real.pi), ∀ u v p q,
      (u, v) ∈ openDisk a →
      (p, q) ∈ openDisk a →
      rubanTubularMapCircle R0 b θ u v = rubanTubularMapCircle R0 b φ p q →
      θ = φ ∧ u = p ∧ v = q := by
  let _ := fact_two_pi_pos
  intro θ φ u v p q huv hpq heq
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico θ
  obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico φ
  have heq' :
      rubanTubularMap R0 b t u v = rubanTubularMap R0 b s p q := by
    simpa [rubanTubularMapCircle_coe] using heq
  have hinj :=
    rubanTubularMap_injOn_period_disk (R0 := R0) (b := b) (a := a)
      hR0 hb₀ hb_lo hb_hi ha t s u v p q ht hs huv hpq heq'
  refine ⟨?_, hinj.2.1, hinj.2.2⟩
  exact congrArg (fun w : ℝ => (w : AddCircle (2 * Real.pi))) hinj.1

theorem rubanMetricTube_isOpen (R0 b a : ℝ) :
    IsOpen (rubanMetricTube R0 b a) := by
  have hEq :
      rubanMetricTube R0 b a =
        ⋃ p ∈ rubanCenterlineImage R0 b, Metric.ball p a := by
    ext x; simp [rubanMetricTube, Metric.mem_ball]
  rw [hEq]
  exact isOpen_biUnion fun _ _ => Metric.isOpen_ball

private theorem metricTube_mem_implies_unique_nearest {R0 b a : ℝ} {x : EulerSpace3}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    (hx : x ∈ rubanMetricTube R0 b a) :
    ∃ t : ℝ, IsUniqueNearestPt (rubanCenterlineImage R0 b) x (rubanCenterline R0 b t) ∧
      dist x (rubanCenterline R0 b t) < a := by
  obtain ⟨p, hp, hdist⟩ := hx
  have hreach := rubanReach_ge_certifiedRadius (R0 := R0) (b := b) hR0 hb_lo hb_hi
  have hxρ : ∃ q ∈ rubanCenterlineImage R0 b, dist x q < rubanReachCandidate R0 :=
    ⟨p, hp, lt_trans hdist ha.2⟩
  obtain ⟨p0, huniq⟩ := hreach x hxρ
  obtain ⟨t, ht⟩ := huniq.1
  have hnearest_le : dist x p0 ≤ dist x p := huniq.2.1 p hp
  have hlt : dist x p0 < a := lt_of_le_of_lt hnearest_le hdist
  refine ⟨t, ?_, by simpa [ht] using hlt⟩
  simpa [ht] using huniq

theorem ruban_frame_orthonormalBasis {R0 b t : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    Orthonormal ℝ ![rubanUnitTangent R0 b t, rubanTorusNormal t, rubanBinormal R0 b t] := by
  have hfr := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  have hNT : ⟪rubanTorusNormal t, rubanUnitTangent R0 b t⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans hfr.2.2.2.1
  have hBT : ⟪rubanBinormal R0 b t, rubanUnitTangent R0 b t⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans hfr.2.2.2.2.1
  have hBN : ⟪rubanBinormal R0 b t, rubanTorusNormal t⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans hfr.2.2.2.2.2.1
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
      hNT, hBT, hBN, one_pow]

theorem ruban_frame_span_top {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ⊤ ≤
      Submodule.span ℝ
        (Set.range ![rubanUnitTangent R0 b t, rubanTorusNormal t, rubanBinormal R0 b t]) := by
  have hon := ruban_frame_orthonormalBasis (R0 := R0) (b := b) (t := t) hR0 hb
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ EulerSpace3 := by
    simp [EulerSpace3]
  exact (hon.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge

private theorem normal_coords_of_orthogonal {R0 b t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb : |b| < 1)
    (horth : ⟪n, rubanVelocity R0 b t⟫_ℝ = 0) :
    n =
      ⟪n, rubanTorusNormal t⟫_ℝ • rubanTorusNormal t +
        ⟪n, rubanBinormal R0 b t⟫_ℝ • rubanBinormal R0 b t := by
  set T := rubanUnitTangent R0 b t
  set N := rubanTorusNormal t
  set B := rubanBinormal R0 b t
  have hTV : T = (‖rubanVelocity R0 b t‖)⁻¹ • rubanVelocity R0 b t :=
    rubanUnitTangent_eq_norm_inv hR0.le
  have horthT : ⟪T, n⟫_ℝ = 0 := by
    rw [hTV, real_inner_smul_left, real_inner_comm n, horth, mul_zero]
  have hon := ruban_frame_orthonormalBasis (R0 := R0) (b := b) (t := t) hR0 hb
  have hsp := ruban_frame_span_top (R0 := R0) (b := b) (t := t) hR0 hb
  set bF := OrthonormalBasis.mk (v := ![T, N, B]) hon (by simpa [T, N, B] using hsp)
  have hsum := bF.sum_repr' n
  have hb0 : bF 0 = T := by simp [bF]
  have hb1 : bF 1 = N := by simp [bF]
  have hb2 : bF 2 = B := by simp [bF]
  rw [Fin.sum_univ_three, hb0, hb1, hb2, horthT, zero_smul, zero_add] at hsum
  -- `sum_repr'` uses ⟨b i, n⟩; rewrite to ⟨n, ·⟩.
  simpa [N, B, real_inner_comm] using hsum.symm

/-- Image of the circle tubular map over the open disk. -/
def rubanTubularMapCircleImage (R0 b a : ℝ) : Set EulerSpace3 :=
  {x | ∃ θ : AddCircle (2 * Real.pi), ∃ u v : ℝ,
    (u, v) ∈ openDisk a ∧ rubanTubularMapCircle R0 b θ u v = x}

theorem rubanTubularMapCircle_range_eq_metricTube {R0 b a : ℝ}
    (hR0 : 0 < R0) (_hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) :
    rubanTubularMapCircleImage R0 b a = rubanMetricTube R0 b a := by
  let _ := fact_two_pi_pos
  have hb := windowAbs hb_lo hb_hi
  ext x
  constructor
  · intro ⟨θ, u, v, huv, hxθ⟩
    obtain ⟨t, _, rfl⟩ := AddCircle.eq_coe_Ico θ
    rw [← hxθ, rubanTubularMapCircle_coe]
    exact rubanTubularMap_mem_metricTube (R0 := R0) (b := b) (a := a) (t := t)
      (u := u) (v := v) hR0 hb ha.1.le huv
  · intro hx
    obtain ⟨t, huniq, hdist⟩ :=
      metricTube_mem_implies_unique_nearest (x := x) hR0 hb_lo hb_hi ha hx
    have horth := isUniqueNearestPt_centerline_orthogonal huniq
    set n := x - rubanCenterline R0 b t
    have hn_orth : ⟪n, rubanVelocity R0 b t⟫_ℝ = 0 := by simpa [n] using horth
    have hdecomp :=
      normal_coords_of_orthogonal (R0 := R0) (b := b) (t := t) (n := n) hR0 hb hn_orth
    set u := ⟪n, rubanTorusNormal t⟫_ℝ
    set v := ⟪n, rubanBinormal R0 b t⟫_ℝ
    have hxPhi : rubanTubularMap R0 b t u v = x := by
      unfold rubanTubularMap
      have hsum :
          u • rubanTorusNormal t + v • rubanBinormal R0 b t = n := hdecomp.symm
      rw [add_assoc, hsum]
      simp [n]
    have hn_norm : ‖n‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      have hfr := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
      have horthNB :
          ⟪u • rubanTorusNormal t, v • rubanBinormal R0 b t⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hfr.2.2.2.2.2.1, mul_zero, mul_zero]
      have huN : ‖u • rubanTorusNormal t‖ ^ 2 = u ^ 2 := by
        rw [norm_smul, hfr.2.1, mul_one, Real.norm_eq_abs, sq_abs]
      have hvB : ‖v • rubanBinormal R0 b t‖ ^ 2 = v ^ 2 := by
        rw [norm_smul, hfr.2.2.1, mul_one, Real.norm_eq_abs, sq_abs]
      have hpy :=
        norm_add_sq_eq_norm_sq_add_norm_sq_real
          (x := u • rubanTorusNormal t) (y := v • rubanBinormal R0 b t) horthNB
      have : ‖n‖ ^ 2 = u ^ 2 + v ^ 2 := by
        rw [hdecomp, pow_two, hpy, ← pow_two, ← pow_two, huN, hvB]
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      simpa [Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg v))] using this
    have huv : (u, v) ∈ openDisk a := by
      change u ^ 2 + v ^ 2 < a ^ 2
      have hlt : ‖n‖ < a := by simpa [n, dist_eq_norm] using hdist
      exact (Real.sqrt_lt (add_nonneg (sq_nonneg u) (sq_nonneg v)) ha.1.le).mp
        (by rwa [← hn_norm])
    refine ⟨(t : AddCircle (2 * Real.pi)), u, v, huv, ?_⟩
    rw [rubanTubularMapCircle_coe, hxPhi]

end SST.FiniteCore
