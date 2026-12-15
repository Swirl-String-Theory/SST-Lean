import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.AddCircle.Real
import SST.FiniteCore.RubanAnalytic
import SST.FiniteCore.RubanChordBounds
import SST.FiniteCore.RubanCurvatureComponents
import SST.FiniteCore.RubanFrameOrthonormal
import SST.FiniteCore.RubanFraming
import SST.FiniteCore.RubanReach
import SST.FiniteCore.RubanTwistedRibbon
import SST.FiniteCore.TwistClosure.CircularTubeFrame

/-!
# Ruban tubular map (RC6.5)

```
Φ(t,u,v) = X_b(t) + u N(t) + v B(t),   u²+v² < a²
```

with `0 < a < rubanReachCandidate R0`. Coordinate-level embedding, injectivity via
RC6.4 unique nearest point, Amendment F Jacobian bound, and T047-aligned frame
covariance. Full smooth `S¹ × openDisk` diffeomorphism remains PARTIAL.
-/

namespace SST.FiniteCore

open Real
open scoped InnerProductSpace ContDiff

/-! ### Domain and map -/

def openDisk (a : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 ^ 2 + p.2 ^ 2 < a ^ 2 }

theorem mem_openDisk {a u v : ℝ} :
    (u, v) ∈ openDisk a ↔ u ^ 2 + v ^ 2 < a ^ 2 := Iff.rfl

theorem openDisk_mono {a a' : ℝ} (ha : 0 ≤ a) (h : a ≤ a') :
    openDisk a ⊆ openDisk a' := by
  intro p hp
  have hp' : p.1 ^ 2 + p.2 ^ 2 < a ^ 2 := hp
  have hsq : a ^ 2 ≤ a' ^ 2 := (sq_le_sq₀ ha (le_trans ha h)).mpr h
  exact lt_of_lt_of_le hp' hsq

noncomputable def rubanTubularMap (R0 b : ℝ) (t u v : ℝ) : EulerSpace3 :=
  rubanCenterline R0 b t + u • rubanTorusNormal t + v • rubanBinormal R0 b t

def RubanTubeRadiusAdmissible (R0 a : ℝ) : Prop :=
  0 < a ∧ a < rubanReachCandidate R0

theorem rubanTubularMap_periodic (R0 b t u v : ℝ) :
    rubanTubularMap R0 b (t + 2 * Real.pi) u v = rubanTubularMap R0 b t u v := by
  unfold rubanTubularMap
  rw [rubanCenterline_periodic R0 b t, rubanTorusNormal_periodic t,
    rubanBinormal_periodic t]

theorem rubanTubularMap_periodic_t (R0 b u v : ℝ) :
    Function.Periodic (fun t => rubanTubularMap R0 b t u v) (2 * Real.pi) :=
  fun t => rubanTubularMap_periodic R0 b t u v

theorem rubanTubularMap_contDiff {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2 := by
  have hC : ContDiff ℝ ∞ (rubanCenterline R0 b) := by
    unfold rubanCenterline; fun_prop
  have hN : ContDiff ℝ ∞ rubanTorusNormal := (rubanTorusNormal_geometry 1 0).2.1
  have hB := rubanBinormal_contDiff hR0 hb0 hb1
  change ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      rubanCenterline R0 b p.1 + p.2.1 • rubanTorusNormal p.1 +
        p.2.2 • rubanBinormal R0 b p.1
  fun_prop

theorem rubanTubularMap_normal_displacement (R0 b t u v : ℝ) :
    rubanTubularMap R0 b t u v - rubanCenterline R0 b t =
      u • rubanTorusNormal t + v • rubanBinormal R0 b t := by
  unfold rubanTubularMap
  abel

theorem rubanTubularMap_displacement_norm {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ‖rubanTubularMap R0 b t u v - rubanCenterline R0 b t‖ =
      Real.sqrt (u ^ 2 + v ^ 2) := by
  have h := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  have horth : ⟪u • rubanTorusNormal t, v • rubanBinormal R0 b t⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, h.2.2.2.2.2.1, mul_zero, mul_zero]
  have hu : ‖u • rubanTorusNormal t‖ ^ 2 = u ^ 2 := by
    rw [norm_smul, h.2.1, mul_one, Real.norm_eq_abs, sq_abs]
  have hv : ‖v • rubanBinormal R0 b t‖ ^ 2 = v ^ 2 := by
    rw [norm_smul, h.2.2.1, mul_one, Real.norm_eq_abs, sq_abs]
  have hpy :=
    norm_add_sq_eq_norm_sq_add_norm_sq_real
      (x := u • rubanTorusNormal t) (y := v • rubanBinormal R0 b t) horth
  have hw : ‖u • rubanTorusNormal t + v • rubanBinormal R0 b t‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [pow_two, hpy, ← pow_two, ← pow_two, hu, hv]
  rw [rubanTubularMap_normal_displacement]
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  simpa [Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg v))] using hw

noncomputable def rubanTubularMapCircle (R0 b : ℝ) (θ : AddCircle (2 * Real.pi))
    (u v : ℝ) : EulerSpace3 :=
  (rubanTubularMap_periodic_t R0 b u v).lift θ

def rubanMetricTube (R0 b a : ℝ) : Set EulerSpace3 :=
  { x | ∃ p ∈ rubanCenterlineImage R0 b, dist x p < a }

theorem rubanTubularMap_mem_metricTube {R0 b a t u v : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) (ha : 0 ≤ a)
    (huv : u ^ 2 + v ^ 2 < a ^ 2) :
    rubanTubularMap R0 b t u v ∈ rubanMetricTube R0 b a := by
  refine ⟨rubanCenterline R0 b t, ⟨t, rfl⟩, ?_⟩
  rw [dist_eq_norm, rubanTubularMap_displacement_norm hR0 hb]
  exact (Real.sqrt_lt (add_nonneg (sq_nonneg u) (sq_nonneg v)) ha).mpr huv

/-! ### Orthogonality of normal displacement -/

theorem rubanTubular_displacement_orthogonal_velocity {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    ⟪u • rubanTorusNormal t + v • rubanBinormal R0 b t, rubanVelocity R0 b t⟫_ℝ = 0 := by
  have hTN := rubanUnitTangent_orthogonal_normal (R0 := R0) (b := b) (t := t) hR0 hb
  have hTB := rubanBinormal_orthogonal_tangent (R0 := R0) (b := b) (t := t)
  have hσ := rubanSpeed_pos (t := t) hR0 hb
  have hV_from_T :
      rubanVelocity R0 b t = rubanSpeed R0 b t • rubanUnitTangent R0 b t := by
    have hT := rubanUnitTangent_eq_norm_inv (R0 := R0) (b := b) (t := t) hR0.le
    have hrew : (rubanSpeed R0 b t)⁻¹ • rubanVelocity R0 b t = rubanUnitTangent R0 b t := by
      simpa [rubanSpeed] using hT.symm
    calc rubanVelocity R0 b t
        = rubanSpeed R0 b t • ((rubanSpeed R0 b t)⁻¹ • rubanVelocity R0 b t) := by
          rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      _ = rubanSpeed R0 b t • rubanUnitTangent R0 b t := by rw [hrew]
  have hVN0 : ⟪rubanTorusNormal t, rubanVelocity R0 b t⟫_ℝ = 0 := by
    rw [hV_from_T, real_inner_smul_right, real_inner_comm, hTN, mul_zero]
  have hVB0 : ⟪rubanBinormal R0 b t, rubanVelocity R0 b t⟫_ℝ = 0 := by
    rw [hV_from_T, real_inner_smul_right, real_inner_comm, hTB, mul_zero]
  simp [inner_add_left, real_inner_smul_left, hVN0, hVB0]

/-! ### Unique nearest point -/

private theorem rubanWindowAbs {b : ℝ}
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) : |b| < 1 := by
  have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  exact abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩

theorem rubanTubularMap_unique_nearest {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (hnorm : Real.sqrt (u ^ 2 + v ^ 2) < rubanReachCandidate R0) :
    IsUniqueNearestPt (rubanCenterlineImage R0 b)
      (rubanTubularMap R0 b t u v) (rubanCenterline R0 b t) := by
  have hb := rubanWindowAbs hb_lo hb_hi
  set x := rubanTubularMap R0 b t u v
  set p0 := rubanCenterline R0 b t
  set n := u • rubanTorusNormal t + v • rubanBinormal R0 b t
  have hx : x = p0 + n := by
    simp only [x, p0, n, rubanTubularMap, add_assoc]
  have hn_eq : x - p0 = n := by simp [hx]
  have hnormn : ‖n‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
    have h := rubanTubularMap_displacement_norm (R0 := R0) (b := b) (t := t)
      (u := u) (v := v) hR0 hb
    rw [rubanTubularMap_normal_displacement] at h
    exact h
  have hnlt : ‖n‖ < rubanReachCandidate R0 := by rwa [hnormn]
  have horth : ⟪n, rubanVelocity R0 b t⟫_ℝ = 0 :=
    rubanTubular_displacement_orthogonal_velocity hR0 hb
  refine ⟨⟨t, rfl⟩, ?min, ?uniq⟩
  · intro q hq
    obtain ⟨s, rfl⟩ := hq
    rw [dist_eq_norm (a := x), dist_eq_norm (a := x), hn_eq]
    by_cases hst : s = t
    · rw [hst, show x - rubanCenterline R0 b t = n from hn_eq]
    · obtain ⟨s', hs'eq, hd'⟩ := ruban_periodic_reduction R0 b t s
      by_cases hst' : s' = t
      · have : rubanCenterline R0 b s = p0 := by
          simp only [p0]; rw [← hs'eq, hst']
        rw [this, show x - p0 = n from hn_eq]
      · have hne' : t ≠ s' := Ne.symm hst'
        have hnearest :=
          rubanNormal_all_nearest_point_certified (R0 := R0) (b := b) (s := t) (t := s')
            (n := n) hR0 hb_lo hb_hi horth hnlt hne' (d := |t - s'|) rfl hd'
        have hX : ‖x - rubanCenterline R0 b s'‖ ^ 2 = ‖p0 + n - rubanCenterline R0 b s'‖ ^ 2 := by
          simp [hx]
        have hss : ‖x - rubanCenterline R0 b s‖ ^ 2 = ‖x - rubanCenterline R0 b s'‖ ^ 2 := by
          rw [hs'eq]
        have : ‖n‖ ^ 2 < ‖x - rubanCenterline R0 b s‖ ^ 2 := by
          rwa [hss, hX]
        exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this)
  · intro q hq hdeq
    obtain ⟨s, rfl⟩ := hq
    by_contra hne
    rw [dist_eq_norm, dist_eq_norm, hn_eq] at hdeq
    obtain ⟨s', hs'eq, hd'⟩ := ruban_periodic_reduction R0 b t s
    by_cases hst' : s' = t
    · apply hne
      have : rubanCenterline R0 b s = p0 := by
        simp only [p0]; rw [← hs'eq, hst']
      exact this
    · have hne' : t ≠ s' := Ne.symm hst'
      have hnearest :=
        rubanNormal_all_nearest_point_certified (R0 := R0) (b := b) (s := t) (t := s')
          (n := n) hR0 hb_lo hb_hi horth hnlt hne' (d := |t - s'|) rfl hd'
      have hX : ‖x - rubanCenterline R0 b s'‖ ^ 2 = ‖p0 + n - rubanCenterline R0 b s'‖ ^ 2 := by
        simp [hx]
      have : ‖x - rubanCenterline R0 b s'‖ ^ 2 = ‖n‖ ^ 2 := by
        rw [hs'eq, hdeq]
      linarith [hnearest, this, hX]

/-! ### Injectivity -/

theorem rubanTubularMap_eq_implies_centerline_eq {R0 b t s u v p q : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (hu : Real.sqrt (u ^ 2 + v ^ 2) < rubanReachCandidate R0)
    (hp : Real.sqrt (p ^ 2 + q ^ 2) < rubanReachCandidate R0)
    (heq : rubanTubularMap R0 b t u v = rubanTubularMap R0 b s p q) :
    rubanCenterline R0 b t = rubanCenterline R0 b s := by
  have hUt := rubanTubularMap_unique_nearest (t := t) (u := u) (v := v) hR0 hb_lo hb_hi hu
  have hUs := rubanTubularMap_unique_nearest (t := s) (u := p) (v := q) hR0 hb_lo hb_hi hp
  have hs_pt : rubanCenterline R0 b s ∈ rubanCenterlineImage R0 b := ⟨s, rfl⟩
  have ht_pt : rubanCenterline R0 b t ∈ rubanCenterlineImage R0 b := ⟨t, rfl⟩
  have h1 := hUs.2.1 (rubanCenterline R0 b t) ht_pt
  rw [← heq] at h1
  have h2 := hUt.2.1 (rubanCenterline R0 b s) hs_pt
  have hdist :
      dist (rubanTubularMap R0 b t u v) (rubanCenterline R0 b s) =
        dist (rubanTubularMap R0 b t u v) (rubanCenterline R0 b t) :=
    le_antisymm h1 h2
  exact (hUt.2.2 (rubanCenterline R0 b s) hs_pt hdist).symm

private theorem proj_N {R0 b t u v : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ⟪u • rubanTorusNormal t + v • rubanBinormal R0 b t, rubanTorusNormal t⟫_ℝ = u := by
  have h := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  have hBN : ⟪rubanBinormal R0 b t, rubanTorusNormal t⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans h.2.2.2.2.2.1
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, h.2.1, hBN]
  ring

private theorem proj_B {R0 b t u v : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ⟪u • rubanTorusNormal t + v • rubanBinormal R0 b t, rubanBinormal R0 b t⟫_ℝ = v := by
  have h := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, h.2.2.1, h.2.2.2.2.2.1]
  ring

theorem rubanTubularMap_injOn_period_disk {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb₀ : b ≠ 0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) :
    ∀ t s u v p q,
      t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u, v) ∈ openDisk a →
      (p, q) ∈ openDisk a →
      rubanTubularMap R0 b t u v = rubanTubularMap R0 b s p q →
      t = s ∧ u = p ∧ v = q := by
  intro t s u v p q ht hs huv hpq heq
  have hb := rubanWindowAbs hb_lo hb_hi
  have hu : Real.sqrt (u ^ 2 + v ^ 2) < rubanReachCandidate R0 := by
    have hsq := (Real.sqrt_lt (add_nonneg (sq_nonneg u) (sq_nonneg v)) ha.1.le).mpr huv
    exact lt_trans hsq ha.2
  have hp : Real.sqrt (p ^ 2 + q ^ 2) < rubanReachCandidate R0 := by
    have hsq := (Real.sqrt_lt (add_nonneg (sq_nonneg p) (sq_nonneg q)) ha.1.le).mpr hpq
    exact lt_trans hsq ha.2
  have hC := rubanTubularMap_eq_implies_centerline_eq hR0 hb_lo hb_hi hu hp heq
  have ht_eq : t = s := rubanCenterline_injOn_period hR0 hb₀ hb ht hs hC
  have heq' : rubanTubularMap R0 b s u v = rubanTubularMap R0 b s p q := by
    rwa [ht_eq] at heq
  have hdisp :
      u • rubanTorusNormal s + v • rubanBinormal R0 b s =
        p • rubanTorusNormal s + q • rubanBinormal R0 b s := by
    have h := congrArg (fun z => z - rubanCenterline R0 b s) heq'
    simpa [rubanTubularMap_normal_displacement] using h
  have huN : u = p := by
    have hL := congrArg (fun z => ⟪z, rubanTorusNormal s⟫_ℝ) hdisp
    rw [proj_N hR0 hb, proj_N hR0 hb] at hL
    exact hL
  have hvB : v = q := by
    have hL := congrArg (fun z => ⟪z, rubanBinormal R0 b s⟫_ℝ) hdisp
    rw [proj_B hR0 hb, proj_B hR0 hb] at hL
    exact hL
  exact ⟨ht_eq, huN, hvB⟩

/-! ### Inverse coordinates -/

noncomputable def rubanTubularInverseCoords (R0 b t : ℝ) (x : EulerSpace3) : ℝ × ℝ :=
  (⟪x - rubanCenterline R0 b t, rubanTorusNormal t⟫_ℝ,
    ⟪x - rubanCenterline R0 b t, rubanBinormal R0 b t⟫_ℝ)

theorem rubanTubularInverseCoords_right_inv {R0 b t u v : ℝ}
    (hR0 : 0 < R0) (hb : |b| < 1) :
    rubanTubularInverseCoords R0 b t (rubanTubularMap R0 b t u v) = (u, v) := by
  unfold rubanTubularInverseCoords
  rw [rubanTubularMap_normal_displacement, proj_N hR0 hb, proj_B hR0 hb]

/-! ### Jacobian -/

noncomputable def rubanTubularJacobianFactor (R0 b t u v : ℝ) : ℝ :=
  1 - rubanKappa1 R0 b t * u - rubanKappa2 R0 b t * v

noncomputable def rubanTubularJacobianAngular (R0 b t u v : ℝ) : ℝ :=
  rubanSpeed R0 b t * rubanTubularJacobianFactor R0 b t u v

theorem ruban_kappa_dot_coords_le {R0 b t u v : ℝ} :
    |rubanKappa1 R0 b t * u + rubanKappa2 R0 b t * v| ≤
      rubanKappaNorm R0 b t * Real.sqrt (u ^ 2 + v ^ 2) := by
  set z := rubanKappa1 R0 b t * u + rubanKappa2 R0 b t * v
  set A := rubanKappa1 R0 b t ^ 2 + rubanKappa2 R0 b t ^ 2
  set B := u ^ 2 + v ^ 2
  have hsq : z ^ 2 ≤ A * B := by
    nlinarith [sq_nonneg (rubanKappa1 R0 b t * v - rubanKappa2 R0 b t * u)]
  have hnnA : 0 ≤ A := by positivity
  have hnnB : 0 ≤ B := by positivity
  have : |z| ≤ Real.sqrt A * Real.sqrt B := by
    have hz2 : |z| ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
      calc |z| ^ 2 = z ^ 2 := sq_abs z
        _ ≤ A * B := hsq
        _ = (Real.sqrt A * Real.sqrt B) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hz2
  simpa [z, A, B, rubanKappaNorm] using this

theorem rubanTubularJacobianFactor_ge {R0 b t u v a : ℝ}
    (hκa_nonneg : 0 ≤ rubanKappaNorm R0 b t)
    (huv : Real.sqrt (u ^ 2 + v ^ 2) ≤ a) :
    rubanTubularJacobianFactor R0 b t u v ≥ 1 - rubanKappaNorm R0 b t * a := by
  unfold rubanTubularJacobianFactor
  have hle := ruban_kappa_dot_coords_le (R0 := R0) (b := b) (t := t) (u := u) (v := v)
  have hκrad : rubanKappaNorm R0 b t * Real.sqrt (u ^ 2 + v ^ 2) ≤
      rubanKappaNorm R0 b t * a :=
    mul_le_mul_of_nonneg_left huv hκa_nonneg
  have hdot : rubanKappa1 R0 b t * u + rubanKappa2 R0 b t * v ≤
      rubanKappaNorm R0 b t * a :=
    le_trans (le_abs_self _) (le_trans hle hκrad)
  linarith

theorem rubanTubularJacobianFactor_gt_amendmentF {R0 b t u v a : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : 0 ≤ a) (ha_lt : a < rubanReachCandidate R0)
    (huv : Real.sqrt (u ^ 2 + v ^ 2) ≤ a) :
    rubanTubularJacobianFactor R0 b t u v > (0.6875 : ℝ) := by
  have hκbound := rubanKappaNorm_le_window_certificate (t := t) hR0 hb_lo hb_hi
  have hκnn : 0 ≤ rubanKappaNorm R0 b t := Real.sqrt_nonneg _
  have hge := rubanTubularJacobianFactor_ge (R0 := R0) (b := b) (t := t)
    (u := u) (v := v) (a := a) hκnn huv
  have hκa : rubanKappaNorm R0 b t * a ≤ (2.2251 : ℝ) / R0 * a :=
    mul_le_mul_of_nonneg_right hκbound ha
  have hreach : a < (0.140385 : ℝ) * R0 := by simpa [rubanReachCandidate] using ha_lt
  have hprod : (2.2251 : ℝ) / R0 * a < (2.2251 : ℝ) * (0.140385 : ℝ) := by
    calc (2.2251 : ℝ) / R0 * a
        = 2.2251 * (a / R0) := by ring
      _ < 2.2251 * 0.140385 := by
          apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 2.2251)
          exact (div_lt_iff₀ hR0).mpr (by linarith)
  have hnum : (2.2251 : ℝ) * (0.140385 : ℝ) < 1 - (0.6875 : ℝ) := by norm_num
  have hgap : (0.6875 : ℝ) < 1 - rubanKappaNorm R0 b t * a := by
    nlinarith [hκa, hprod, hnum]
  exact lt_of_lt_of_le hgap hge

theorem rubanTubularJacobianAngular_pos {R0 b t u v a : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : 0 ≤ a) (ha_lt : a < rubanReachCandidate R0)
    (huv : Real.sqrt (u ^ 2 + v ^ 2) ≤ a) :
    0 < rubanTubularJacobianAngular R0 b t u v := by
  have hb := rubanWindowAbs hb_lo hb_hi
  have hσ := rubanSpeed_pos (t := t) hR0 hb
  have hh := rubanTubularJacobianFactor_gt_amendmentF (t := t) (u := u) (v := v)
    hR0 hb_lo hb_hi ha ha_lt huv
  unfold rubanTubularJacobianAngular
  exact mul_pos hσ (lt_trans (by norm_num : (0 : ℝ) < 0.6875) hh)

/-! ### Frame covariance -/

noncomputable def rubanRotatedFrame (R0 b t χ : ℝ) : EulerSpace3 × EulerSpace3 :=
  TwistClosure.rotatedFrame (rubanTorusNormal t) (rubanBinormal R0 b t) χ

theorem rubanTubularMap_frame_rotated (R0 b t u v χ : ℝ) :
    let fr := rubanRotatedFrame R0 b t χ
    let uvχ := TwistClosure.rotatedNormalCoords u v χ
    rubanCenterline R0 b t + uvχ.1 • fr.1 + uvχ.2 • fr.2 =
      rubanTubularMap R0 b t u v := by
  -- Expand both frames and cancel trigonometric coefficients.
  dsimp [rubanRotatedFrame, rubanTubularMap, TwistClosure.rotatedFrame,
    TwistClosure.rotatedNormalCoords]
  set N := rubanTorusNormal t
  set B := rubanBinormal R0 b t
  have hc : Real.cos χ ^ 2 + Real.sin χ ^ 2 = 1 := Real.cos_sq_add_sin_sq χ
  -- Distribute scalar multiplications
  have hL :
      (Real.cos χ * u + Real.sin χ * v) • (Real.cos χ • N + Real.sin χ • B) +
          (-Real.sin χ * u + Real.cos χ * v) • (-(Real.sin χ) • N + Real.cos χ • B) =
        ((Real.cos χ * u + Real.sin χ * v) * Real.cos χ +
            (-Real.sin χ * u + Real.cos χ * v) * (-Real.sin χ)) • N +
          ((Real.cos χ * u + Real.sin χ * v) * Real.sin χ +
            (-Real.sin χ * u + Real.cos χ * v) * Real.cos χ) • B := by
    simp [smul_add, smul_smul, smul_neg, add_smul, add_assoc,
      add_left_comm, add_comm]
  have hNcoef :
      (Real.cos χ * u + Real.sin χ * v) * Real.cos χ +
          (-Real.sin χ * u + Real.cos χ * v) * (-Real.sin χ) = u := by
    linear_combination u * hc
  have hBcoef :
      (Real.cos χ * u + Real.sin χ * v) * Real.sin χ +
          (-Real.sin χ * u + Real.cos χ * v) * Real.cos χ = v := by
    linear_combination v * hc
  have hreassoc :
      rubanCenterline R0 b t +
            (Real.cos χ * u + Real.sin χ * v) • (Real.cos χ • N + Real.sin χ • B) +
            (-Real.sin χ * u + Real.cos χ * v) • (-(Real.sin χ) • N + Real.cos χ • B) =
          rubanCenterline R0 b t +
            ((Real.cos χ * u + Real.sin χ * v) • (Real.cos χ • N + Real.sin χ • B) +
              (-Real.sin χ * u + Real.cos χ * v) • (-(Real.sin χ) • N + Real.cos χ • B)) := by
    abel
  rw [hreassoc, hL, hNcoef, hBcoef]
  abel

theorem rubanTubularJacobianFactor_frame_invariant (R0 b t u v χ : ℝ) :
    TwistClosure.tubularJacobian
        (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) χ).1
        (TwistClosure.rotatedCurvature (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) χ).2
        (TwistClosure.rotatedNormalCoords u v χ).1
        (TwistClosure.rotatedNormalCoords u v χ).2 =
      rubanTubularJacobianFactor R0 b t u v := by
  simpa [rubanTubularJacobianFactor, TwistClosure.tubularJacobian] using
    TwistClosure.tubularJacobian_frame_invariant
      (rubanKappa1 R0 b t) (rubanKappa2 R0 b t) u v χ

/-- Amendment G status: coordinate-level embedding with injectivity/Jacobian;
full smooth `S¹ × disk` diffeomorphism remains PARTIAL. -/
def rubanTubularManifoldLevelStatus : String :=
  "COORDINATE_LEVEL_EMBEDDING_WITH_INJECTIVITY_AND_JACOBIAN; FULL_S1_DISK_DIFFEO_PARTIAL"

theorem rubanTubularManifoldLevelStatus_recorded :
    rubanTubularManifoldLevelStatus =
      "COORDINATE_LEVEL_EMBEDDING_WITH_INJECTIVITY_AND_JACOBIAN; FULL_S1_DISK_DIFFEO_PARTIAL" :=
  rfl

end SST.FiniteCore
