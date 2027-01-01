import SST.Relativity.LorentzGroup
import SST.Relativity.OpticalMetricPPN
import Mathlib.Tactic

/-! # Radar metrology, conformal data and the isotropic weak-field remainder -/

open scoped BigOperators Matrix
open SST.Relativity

namespace SST.Penrose.OperationalGeometry

noncomputable section

structure RadarLength where
  value : ℝ

structure MaterialRodLength where
  value : ℝ

def radarReading (c emission reception : ℝ) : RadarLength :=
  ⟨radarDistance c emission reception⟩

def rodReading (spatialFactor backgroundLength : ℝ) : MaterialRodLength :=
  ⟨spatialFactor * backgroundLength⟩

def roundTripClock (lapse backgroundLength propagation : ℝ) : ℝ :=
  lapse * (2 * backgroundLength / propagation)

def independentTwoWaySpeed (lapse spatialFactor propagation : ℝ) : ℝ :=
  spatialFactor * propagation / lapse

def coordinateLightSpeed (c lapse spatialFactor : ℝ) : ℝ := c*lapse/spatialFactor

theorem radar_definition_identity (c emission reception : ℝ) (h : emission < reception) :
    twoWayRadarSpeed (radarReading c emission reception).value (reception-emission) = c := by
  have hdt : reception-emission ≠ 0 := sub_ne_zero.mpr h.ne'
  unfold twoWayRadarSpeed radarReading radarDistance
  field_simp

theorem independent_speed_from_clock_rod {A B L u : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hu : 0 < u) :
    twoWayRadarSpeed (rodReading B L).value (roundTripClock A L u) =
      independentTwoWaySpeed A B u := by
  have hA' := ne_of_gt hA
  have hL' := ne_of_gt hL
  have hu' := ne_of_gt hu
  unfold twoWayRadarSpeed rodReading roundTripClock independentTwoWaySpeed
  field_simp

theorem independent_speed_eq_iff {A B u c : ℝ} (hA : 0 < A) (hB : 0 < B) :
    independentTwoWaySpeed A B u = c ↔ u = coordinateLightSpeed c A B := by
  unfold independentTwoWaySpeed coordinateLightSpeed
  rw [div_eq_iff (ne_of_gt hA), eq_div_iff (ne_of_gt hB), mul_comm B u]

theorem radar_rod_counterexample :
    twoWayRadarSpeed (radarReading 1 0 1).value 1 = 1 ∧
      twoWayRadarSpeed (rodReading 1 1).value (roundTripClock 1 1 2) = 2 := by
  norm_num [twoWayRadarSpeed, radarReading, radarDistance, rodReading, roundTripClock]

theorem same_clock_different_spatial_scale {c A B₁ B₂ : ℝ} (hc : 0 < c) (hA : 0 < A)
    (h₁ : 0 < B₁) (h₂ : 0 < B₂) (hne : B₁ ≠ B₂) :
    coordinateLightSpeed c A B₁ ≠ coordinateLightSpeed c A B₂ := by
  intro h
  have hnum := mul_ne_zero (ne_of_gt hc) (ne_of_gt hA)
  unfold coordinateLightSpeed at h
  have he := (div_eq_div_iff (ne_of_gt h₁) (ne_of_gt h₂)).mp h
  exact hne (mul_left_cancel₀ hnum he).symm

theorem common_positive_scale_speed {c A B Ω : ℝ} (hΩ : 0 < Ω) (hB : 0 < B) :
    coordinateLightSpeed c (Ω*A) (Ω*B) = coordinateLightSpeed c A B := by
  have ho := ne_of_gt hΩ
  have hb := ne_of_gt hB
  unfold coordinateLightSpeed
  field_simp

theorem isotropic_null_speed_iff {c A B dt speed : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (ht : 0 < dt) (hs : 0 ≤ speed) :
    -(c*A*dt)^2+(B*speed)^2 = 0 ↔ speed/dt = coordinateLightSpeed c A B := by
  have hct := mul_pos (mul_pos hc hA) ht
  have hbs := mul_nonneg hB.le hs
  have hb := ne_of_gt hB
  have hd := ne_of_gt ht
  unfold coordinateLightSpeed
  rw [div_eq_div_iff hd hb]
  constructor
  · intro h
    have he : (B*speed)^2 = (c*A*dt)^2 := by linarith
    have hz : B*speed = c*A*dt := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by linarith)
    linarith only [hz]
  · intro h
    have he : B*speed = c*A*dt := by linarith only [h]
    rw [he, neg_add_cancel]

theorem conformal_vector_cone {q Ω : ℝ} (hΩ : 0 < Ω) : Ω^2*q=0 ↔ q=0 := by
  simp [mul_eq_zero, ne_of_gt hΩ]

theorem conformal_cometric_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g inverse : Matrix ι ι ℝ) (h : g*inverse=1) {Ω : ℝ} (hΩ : 0 < Ω) :
    (Ω^2 • g) * ((Ω^2)⁻¹ • inverse) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hΩ)), one_smul]

theorem conformal_covector_cone {q Ω : ℝ} (hΩ : 0 < Ω) :
    (Ω^2)⁻¹*q = 0 ↔ q=0 := by
  simp [mul_eq_zero, ne_of_gt hΩ]

theorem conformal_pregeodesic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k gradient acceleration : V) (q directional f : ℝ) (hn : q=0)
    (hg : acceleration=f • k) :
    acceleration + (2*directional) • k - q • gradient = (f+2*directional) • k := by
  rw [hn, hg, zero_smul, sub_zero, add_smul]

def exponential_conformal_scalar (κ Ω : ℝ) : ℝ :=
  (-(2*κ^2)+0-(2*κ^2)-(2*κ^2))/Ω^2

theorem conformal_scalar_counterexample {κ Ω : ℝ} (hk : κ ≠ 0) (hΩ : 0 < Ω) :
    exponential_conformal_scalar κ Ω = -6*κ^2/Ω^2 ∧ exponential_conformal_scalar κ Ω ≠ 0 := by
  have h : exponential_conformal_scalar κ Ω = -6*κ^2/Ω^2 := by unfold exponential_conformal_scalar; ring
  exact ⟨h, by
    rw [h]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))
      (pow_ne_zero _ (ne_of_gt hΩ))⟩

theorem ppn_index_weak_field_bound (w γ q d₀ : ℝ)
    (h₀ : 0 < d₀) (hd : d₀ ≤ 1+2*w) (hq : 0 ≤ q)
    (hindex : (1+2*w)*q^2 = 1-2*γ*w) :
    |q-(1-(1+γ)*w)| ≤
      (2*|1+γ|/d₀ + 2*(1+γ)^2/d₀^2)*w^2 := by
  let d : ℝ := 1+2*w
  let C : ℝ := 1+γ
  let r : ℝ := q+1
  have hd' : 0 < d := h₀.trans_le hd
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr' : 0 < r := by linarith
  have hd0 : d ≠ 0 := ne_of_gt hd'
  have hr0 : r ≠ 0 := ne_of_gt hr'
  have hdev : q-1 = -2*C*w/(d*r) := by
    apply (eq_div_iff (mul_ne_zero hd0 hr0)).mpr
    dsimp [d,C,r]
    linear_combination hindex
  have hprod : d*r-2 = 2*w*r+(q-1) := by
    dsimp [d,r]
    ring
  have hrem : q-(1-C*w) = 2*C*w^2/d - 2*C^2*w^2/(d*r)^2 := by
    calc
      _ = C*w*(d*r-2)/(d*r) := by
        rw [show q-(1-C*w)=(q-1)+C*w by ring, hdev]
        field_simp
        ring
      _ = _ := by
        rw [hprod,hdev]
        field_simp
        ring
  have hdr : d₀ ≤ d*r := hd.trans (by simpa using mul_le_mul_of_nonneg_left hr hd'.le)
  have hsq : d₀^2 ≤ (d*r)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdr) (by linarith : 0 ≤ d*r+d₀)]
  change |q-(1-C*w)| ≤ (2 * |C| / d₀ + 2*C^2/d₀^2)*w^2
  rw [hrem]
  calc
    _ ≤ |2*C*w^2/d| + |2*C^2*w^2/(d*r)^2| := abs_sub _ _
    _ = 2 * |C| * w^2/d + 2*C^2*w^2/(d*r)^2 := by
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w),
        abs_of_pos hd', abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)*C^2*w^2),
        abs_of_nonneg (sq_nonneg (d*r))]
      norm_num
    _ ≤ 2 * |C| * w^2/d₀ + 2*C^2*w^2/d₀^2 :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) h₀ hd)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
    _ = _ := by ring

end
end SST.Penrose.OperationalGeometry
