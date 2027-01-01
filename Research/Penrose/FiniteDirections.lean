import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Finite-size estimates in the coherent preparation model -/

open Filter
open scoped Topology

namespace SST.Penrose

noncomputable section

def probeUpper (n : ℕ) (q : ℝ) : ℝ := (1 + n*q)/(n+1)

theorem probeUpper_dicke (n : ℕ) (q : ℝ) :
    probeUpper n q = q + (1-q)/(n+1) := by
  have hn : (0 : ℝ) < n+1 := by positivity
  unfold probeUpper
  field_simp
  ring

theorem probeUpper_bias_bound (n : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ probeUpper n q - q ∧ probeUpper n q - q ≤ 1/(n+1) := by
  rw [probeUpper_dicke, add_sub_cancel_left]
  exact ⟨div_nonneg (by linarith [hq.2]) (by positivity),
    div_le_div_of_nonneg_right (by linarith [hq.1]) (by positivity)⟩

theorem probeUpper_monotone (n : ℕ) : Monotone (probeUpper n) := by
  intro q q' h
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr

theorem probeUpper_zero_spin (q : ℝ) : probeUpper 0 q = 1 := by norm_num [probeUpper]

theorem probeUpper_range (n : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    probeUpper n q ∈ Set.Icc (1/((n : ℝ)+1)) 1 := by
  have hl := probeUpper_monotone n hq.1
  have hu := probeUpper_monotone n hq.2
  have hn : (0 : ℝ) < n+1 := by positivity
  refine ⟨?_, ?_⟩
  · simpa [probeUpper] using hl
  · simpa [probeUpper, add_comm, ne_of_gt hn] using hu

theorem probeInverse_of_pos {n : ℕ} (h : 0 < n) (q : ℝ) :
    (((n : ℝ)+1)*probeUpper n q-1)/n = q := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have hn' : 0 < (n : ℝ)+1 := by positivity
  unfold probeUpper
  field_simp
  ring

theorem probeUpper_tendsto (q : ℝ) : Tendsto (fun n => probeUpper n q) atTop (𝓝 q) := by
  have h := (tendsto_const_nhds (x := (1-q : ℝ))).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [probeUpper_dicke, ← div_eq_mul_one_div, mul_zero, add_zero] using
    (tendsto_const_nhds (x := q)).add h

def coherentAttenuation (j k : ℝ) : ℝ := Real.sqrt ((j/(j+1))*(k/(k+1)))

def coherentVariance (j k t : ℝ) : ℝ :=
  ((j+k)/2*(1-t^2) + (1-t)^2/4)/((j+1)*(k+1))

theorem coherentVariance_bound {j k t : ℝ} (hj : 0 < j) (hk : 0 < k)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ coherentVariance j k t ∧
      coherentVariance j k t ≤ ((j+k)/2+1)/((j+1)*(k+1)) := by
  have h1 : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1] : 0 ≤ 1+t)]
  have h2 : (1-t)^2 ≤ 4 := by
    nlinarith [mul_nonneg (by linarith [ht.1] : 0 ≤ 1+t) (by linarith [ht.2] : 0 ≤ 3-t)]
  exact ⟨div_nonneg (by positivity) (by positivity),
    div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (by positivity : 0 ≤ (j+k)/2) (sq_nonneg t)])
      (by positivity)⟩

theorem attenuation_bias_bound {j k : ℝ} (hj : 0 < j) (hk : 0 < k) :
    0 ≤ 1 - coherentAttenuation j k ∧
      1 - coherentAttenuation j k ≤ 1/(j+1) + 1/(k+1) := by
  have hj' : 0 < j+1 := by positivity
  have hk' : 0 < k+1 := by positivity
  have hju : j/(j+1) ≤ 1 := (div_le_one hj').2 (by linarith)
  have hku : k/(k+1) ≤ 1 := (div_le_one hk').2 (by linarith)
  have hu : j/(j+1)*(k/(k+1)) ≤ 1 := by
    simpa using mul_le_mul hju hku (by positivity : 0 ≤ k/(k+1)) (by norm_num : (0 : ℝ) ≤ 1)
  have hs : 0 ≤ coherentAttenuation j k := Real.sqrt_nonneg _
  have hsu : coherentAttenuation j k ≤ 1 := by
    simpa only [coherentAttenuation, Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have hsq : (coherentAttenuation j k)^2 = j/(j+1)*(k/(k+1)) :=
    Real.sq_sqrt (by positivity)
  have hdiff : 1 - j/(j+1)*(k/(k+1)) ≤ 1/(j+1)+1/(k+1) := by
    apply (le_of_lt ?_)
    field_simp
    nlinarith
  exact ⟨by linarith, by nlinarith [mul_nonneg hs (sub_nonneg.mpr hsu)]⟩

theorem coherentVariance_antiparallel (j k : ℝ) :
    coherentVariance j k (-1) = 1/((j+1)*(k+1)) := by
  norm_num [coherentVariance]

theorem spinDot_casimir_bound_ordered {j k r : ℝ} (hj : 0 < j) (hjk : j ≤ k)
    (hr₁ : k-j ≤ r) (hr₂ : r ≤ j+k) :
    |(r*(r+1)-j*(j+1)-k*(k+1))/2| ≤ Real.sqrt (j*(j+1)*k*(k+1)) := by
  have hk : 0 < k := hj.trans_le hjk
  have hr : 0 ≤ r := (sub_nonneg.mpr hjk).trans hr₁
  have hlo : (k-j)*(k-j+1) ≤ r*(r+1) :=
    mul_le_mul hr₁ (by linarith) (by linarith) hr
  have hhi : r*(r+1) ≤ (j+k)*(j+k+1) :=
    mul_le_mul hr₂ (by linarith) (by linarith) (by positivity)
  have hneg : j*(k+1) ≤ Real.sqrt (j*(j+1)*k*(k+1)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg (by positivity : 0 ≤ j*(k+1)) (sub_nonneg.mpr hjk)]
  have hpos : j*k ≤ Real.sqrt (j*(j+1)*k*(k+1)) := by
    calc
      j*k ≤ j*(k+1) := mul_le_mul_of_nonneg_left (by linarith) hj.le
      _ ≤ _ := hneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coherent_joint_error_bound {j k t : ℝ} (hj : 0 < j) (hk : 0 < k)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    coherentVariance j k t + ((coherentAttenuation j k - 1)*t)^2 ≤
      (3/2)*(1/(j+1)+1/(k+1)) := by
  have hj' : 0 < j+1 := by positivity
  have hk' : 0 < k+1 := by positivity
  have heq : ((j+k)/2+1)/((j+1)*(k+1)) = (1/(j+1)+1/(k+1))/2 := by
    field_simp
    ring
  have hv := (coherentVariance_bound hj hk ht).2
  rw [heq] at hv
  have h := attenuation_bias_bound hj hk
  have hb : 1 - coherentAttenuation j k ≤ 1 :=
    sub_le_self _ (Real.sqrt_nonneg _)
  have hbs : (1 - coherentAttenuation j k)^2 ≤ 1 - coherentAttenuation j k := by
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hb)]
  have hts : t^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1] : 0 ≤ 1+t)]
  have hms := mul_le_mul_of_nonneg_left hts (sq_nonneg (1 - coherentAttenuation j k))
  rw [mul_one] at hms
  rw [show (coherentAttenuation j k - 1)*t = -((1-coherentAttenuation j k)*t) by ring,
    neg_sq, mul_pow]
  linarith [h.2]

end
end SST.Penrose
