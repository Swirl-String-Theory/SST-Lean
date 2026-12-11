import SST.FiniteCore.RadiusReduction
import Mathlib.MeasureTheory.Integral.Prod

namespace SST.FiniteCore

open MeasureTheory Set Filter
open scoped InnerProductSpace NNReal Topology

noncomputable section

/-- Periodic arclength lift of the centreline. The tangent has Lipschitz constant K. -/
structure BSFilament (L : ℝ) (K : ℝ≥0) where
  position : ℝ → EulerSpace3
  tangent : ℝ → EulerSpace3
  periodic : Function.Periodic position L
  velocity : ∀ s, HasDerivAt position (tangent s) s
  unit : ∀ s, ‖tangent s‖ = 1
  regular : LipschitzWith K tangent

variable {L : ℝ} {K : ℝ≥0}

namespace BSFilament

def chord (G : BSFilament L K) (s e u : ℝ) : ℝ := ‖G.position (s + e*u) - G.position s‖

/-- Strict Euclidean distance mask in the archived v9.3 pair interaction. -/
def kernel (G : BSFilament L K) (a e s u : ℝ) : ℝ :=
  if a < G.chord s e u then inner ℝ (G.tangent s) (G.tangent (s + e*u)) / G.chord s e u else 0

def row (G : BSFilament L K) (a e s : ℝ) : ℝ := ∫ u in 0..L/2, G.kernel a e s u

/-- Ordered pairs on the periodic filament in forward and backward arclength offsets.
The energy is divided by density times circulation squared times length. -/
def normalizedEnergy (G : BSFilament L K) (a : ℝ) : ℝ :=
  ((∫ s in 0..L, G.row a 1 s) + (∫ s in 0..L, G.row a (-1) s)) / (8 * Real.pi * L)

/-- Quantitative off-diagonal separation beyond the local arclength window h. -/
def Separated (G : BSFilament L K) (h d : ℝ) : Prop :=
  ∀ s ∈ Icc 0 L, ∀ e : ℝ, |e| = 1 → ∀ u ∈ Icc h (L/2), d ≤ G.chord s e u

private theorem tangent_change (G : BSFilament L K) (s e : ℝ) {u : ℝ}
    (he : |e| = 1) (hu : 0 ≤ u) :
    ‖G.tangent (s + e*u) - G.tangent s‖ ≤ K * u := by
  simpa [dist_eq_norm, Real.norm_eq_abs, abs_mul, he, abs_of_nonneg hu] using
    G.regular.dist_le_mul (s + e*u) s

/-- The chord differs from its arclength by at most K u² on either side of the diagonal. -/
theorem chord_error (G : BSFilament L K) (s e : ℝ) {u : ℝ} (he : |e| = 1) (hu : 0 ≤ u) :
    |G.chord s e u - u| ≤ K * u^2 := by
  let f := fun t : ℝ => G.position (s + e*t) - (e*t) • G.tangent s
  have hf (t : ℝ) : HasDerivAt f (e • (G.tangent (s + e*t) - G.tangent s)) t := by
    have hg := (hasDerivAt_id' t).const_mul e
    rw [mul_one] at hg
    simpa only [f, smul_sub, Function.comp_def, Pi.sub_def] using ((G.velocity _).scomp t (hg.const_add s)).sub (hg.smul_const _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := u)
    (fun t _ => (hf t).hasDerivWithinAt) (C := K*u) (by
      intro t ht
      rw [norm_smul, Real.norm_eq_abs, he, one_mul]
      exact (G.tangent_change s e he ht.1).trans (mul_le_mul_of_nonneg_left ht.2.le K.coe_nonneg))
    u ⟨hu, le_rfl⟩
  have herr : ‖(G.position (s+e*u) - G.position s) - (e*u) • G.tangent s‖ ≤ K*u^2 := by
    simpa [f, sub_right_comm, pow_two, mul_assoc] using h
  have hnorm : ‖(e*u) • G.tangent s‖ = u := by
    simp [norm_smul, Real.norm_eq_abs, he, abs_of_nonneg hu, G.unit]
  simpa only [chord, hnorm] using (abs_norm_sub_norm_le _ _).trans herr

private theorem abs_dot (G : BSFilament L K) (s t : ℝ) :
    |inner ℝ (G.tangent s) (G.tangent t)| ≤ 1 := by
  simpa only [G.unit, mul_one] using abs_real_inner_le_norm (G.tangent s) (G.tangent t)

private theorem abs_kernel (G : BSFilament L K) {a : ℝ} (ha : 0 < a) (e s u : ℝ) :
    |G.kernel a e s u| ≤ 1 / a := by
  unfold kernel
  split_ifs with h
  · rw [abs_div, abs_of_pos (ha.trans h)]
    exact div_le_div₀ zero_le_one (G.abs_dot _ _) ha h.le
  · simp [ha.le]

private theorem measurable_kernel (G : BSFilament L K) (a e : ℝ) :
    Measurable fun q : ℝ × ℝ => G.kernel a e q.1 q.2 := by
  have hpos : Continuous G.position := continuous_iff_continuousAt.mpr fun s => (G.velocity s).continuousAt
  have ht := G.regular.continuous
  unfold kernel chord
  apply Measurable.ite
  · apply measurableSet_lt measurable_const
    fun_prop
  · fun_prop
  · exact measurable_const

private theorem kernel_integrable (G : BSFilament L K) {a : ℝ} (ha : 0 < a) (e s b c : ℝ) :
    IntervalIntegrable (G.kernel a e s) volume b c := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top ((G.measurable_kernel a e).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (1/a)
  exact Eventually.of_forall fun u => (Real.norm_eq_abs _).symm ▸ G.abs_kernel ha e s u

private theorem near_kernel (G : BSFilament L K) {a e s u h : ℝ} (he : |e| = 1)
    (ha : 0 < a) (hu : 2*a < u) (huh : u ≤ h) (hK : (K : ℝ)*h ≤ 1/2) :
    |G.kernel a e s u - u⁻¹| ≤ 4*K := by
  have up : 0 < u := by linarith
  have hc := G.chord_error s e he up.le
  have hsmall := (mul_le_mul_of_nonneg_left huh K.coe_nonneg).trans hK
  have hd : u/2 ≤ G.chord s e u := by
    have := (abs_le.mp hc).1
    nlinarith [mul_le_mul_of_nonneg_right hsmall up.le]
  have dp : 0 < G.chord s e u := by linarith
  let n := inner ℝ (G.tangent s) (G.tangent (s+e*u))
  have hn : |n-1| ≤ K*u := by
    have hself : inner ℝ (G.tangent s) (G.tangent s) = 1 := by simp [G.unit]
    change |inner ℝ _ _ - 1| ≤ _
    rw [← hself, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [G.unit, one_mul] using G.tangent_change s e he up.le)
  simp only [kernel, show a < G.chord s e u by linarith, ite_true]
  change |n / G.chord s e u - u⁻¹| ≤ _
  rw [show n / G.chord s e u - u⁻¹ =
    ((n-1)*u + (u - G.chord s e u))/(G.chord s e u*u) by field_simp; ring,
    abs_div, abs_of_pos (mul_pos dp up), div_le_iff₀ (mul_pos dp up)]
  have hsum := abs_add_le ((n-1)*u) (u - G.chord s e u)
  rw [abs_mul, abs_of_pos up, abs_sub_comm u] at hsum
  nlinarith [mul_le_mul_of_nonneg_right hn up.le,
    mul_le_mul_of_nonneg_right hd (mul_nonneg K.coe_nonneg up.le)]

/-- Uniform error per oriented half of the filament, before the 1/(8π) prefactor. -/
def errorBound (L K h d : ℝ) : ℝ :=
  2 + 4*K*h + (L/2)/d + |Real.log (h/(2*L))|

private theorem integral_bound {f : ℝ → ℝ} {b c M : ℝ} (hbc : b ≤ c)
    (hf : ∀ u ∈ Ioc b c, |f u| ≤ M) : |∫ u in b..c, f u| ≤ M * (c-b) := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbc)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := b) (b := c) (C := M)
      (by simpa only [uIoc_of_le hbc, Real.norm_eq_abs] using hf))

private theorem row_remainder (G : BSFilament L K) {a e s h d : ℝ} (he : |e| = 1)
    (ha : 0 < a) (hah : 2*a ≤ h) (hhL : h ≤ L/2) (hd : 0 < d)
    (hK : (K : ℝ)*h ≤ 1/2) (hs : s ∈ Icc 0 L) (hsep : G.Separated h d) :
    |G.row a e s - Real.log (L/a)| ≤ errorBound L K h d := by
  let f := G.kernel a e s
  have fi := G.kernel_integrable ha e s
  have h0 : 0 < 2*a := by positivity
  have hh := h0.trans_le hah
  have hL : 0 < L := by linarith
  have small := integral_bound h0.le (f := f) (fun u _ => G.abs_kernel ha e s u)
  have near := integral_bound hah (f := fun u => f u - u⁻¹)
    (fun u hu => G.near_kernel he ha hu.1 hu.2 hK)
  have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (2*a) h :=
    (continuousOn_inv₀.mono (by
      rw [uIcc_of_le hah]
      exact fun _ hx => (h0.trans_le hx.1).ne')).intervalIntegrable
  rw [intervalIntegral.integral_sub (fi _ _) hi, integral_inv_of_pos h0 hh] at near
  have far := integral_bound hhL (f := f) (M := 1/d) (by
    intro u hu
    have hc := hsep s hs e he u ⟨hu.1.le, hu.2⟩
    dsimp only [f, kernel]
    split_ifs
    · rw [abs_div, abs_of_pos (hd.trans_le hc)]
      exact div_le_div₀ zero_le_one (G.abs_dot _ _) hd hc
    · simp [hd.le])
  have split : G.row a e s = (∫ u in 0..2*a, f u) + (∫ u in 2*a..h, f u) +
      (∫ u in h..L/2, f u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (fi _ _) (fi _ _),
      intervalIntegral.integral_add_adjacent_intervals (fi _ _) (fi _ _)]
    rfl
  have logs : Real.log (h/(2*a)) - Real.log (L/a) = Real.log (h/(2*L)) := by
    rw [Real.log_div hh.ne' h0.ne', Real.log_div hL.ne' ha.ne', Real.log_div hh.ne' (mul_ne_zero (by norm_num) hL.ne'), Real.log_mul (by norm_num) ha.ne', Real.log_mul (by norm_num) hL.ne']
    ring
  have hsmall : (1/a)*(2*a-0) = 2 := by field_simp; ring
  have hnear : 4*(K:ℝ)*(h-2*a) ≤ 4*K*h := by nlinarith [mul_nonneg K.coe_nonneg ha.le]
  have hfar : 1/d*(L/2-h) ≤ (L/2)/d := by
    rw [one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  rw [hsmall] at small
  rw [split, errorBound]
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp small).1, (abs_le.mp near).1, (abs_le.mp far).1, neg_abs_le (Real.log (h/(2*L)))]
  · linarith [(abs_le.mp small).2, (abs_le.mp near).2, (abs_le.mp far).2, le_abs_self (Real.log (h/(2*L)))]

private theorem row_integrable (G : BSFilament L K) {a : ℝ} (ha : 0 < a) (hL : 0 < L) (e : ℝ) :
    IntervalIntegrable (G.row a e) volume 0 L := by
  have hp : (0:ℝ) ≤ L/2 := by linarith
  have hm : StronglyMeasurable (G.row a e) := by
    change StronglyMeasurable (fun s => ∫ u in 0..L/2, G.kernel a e s u)
    simp only [intervalIntegral.integral_of_le hp]
    exact (G.measurable_kernel a e).stronglyMeasurable.integral_prod_right'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable ((1/a)*(L/2-0))
  exact Eventually.of_forall fun s => (Real.norm_eq_abs _).symm ▸
    integral_bound hp (fun u _ => G.abs_kernel ha e s u)

private theorem side_remainder (G : BSFilament L K) {a e h d : ℝ} (he : |e| = 1)
    (ha : 0 < a) (hah : 2*a ≤ h) (hhL : h ≤ L/2) (hd : 0 < d)
    (hK : (K : ℝ)*h ≤ 1/2) (hsep : G.Separated h d) :
    |(∫ s in 0..L, G.row a e s) - L * Real.log (L/a)| ≤ errorBound L K h d * L := by
  have hL : 0 < L := by linarith
  have hb := integral_bound hL.le (f := fun s => G.row a e s - Real.log (L/a))
    (fun s hs => G.row_remainder he ha hah hhL hd hK ⟨hs.1.le, hs.2⟩ hsep)
  simpa only [intervalIntegral.integral_sub (G.row_integrable ha hL e) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hb

/-- Uniform, finite-cutoff bound for the v9.3 normalized continuum energy. -/
theorem normalizedEnergy_log_remainder (G : BSFilament L K) {a h d : ℝ}
    (ha : 0 < a) (hah : 2*a ≤ h) (hhL : h ≤ L/2) (hd : 0 < d)
    (hK : (K : ℝ)*h ≤ 1/2) (hsep : G.Separated h d) :
    |G.normalizedEnergy a - 1/(4*Real.pi) * Real.log (L/a)| ≤
      errorBound L K h d / (4*Real.pi) := by
  have hL : 0 < L := by linarith
  have hp : 0 < 8*Real.pi*L := by positivity
  have a1 := G.side_remainder (e := 1) (by norm_num) ha hah hhL hd hK hsep
  have a2 := G.side_remainder (e := -1) (by norm_num) ha hah hhL hd hK hsep
  rw [normalizedEnergy, div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [show 8*Real.pi*L*(1/(4*Real.pi)*Real.log (L/a)) = 2*L*Real.log (L/a) by field_simp; ring,
    show errorBound L K h d / (4*Real.pi) * (8*Real.pi*L) = 2*(errorBound L K h d * L) by field_simp; ring]
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp a1).1, (abs_le.mp a2).1]
  · linarith [(abs_le.mp a1).2, (abs_le.mp a2).2]

/-- A fixed positive factor in the distance cutoff changes the uniform error
by at most |log κ|/(4π) when the reference logarithm is log(L/a). -/
theorem scaledCutoff_log_remainder (G : BSFilament L K) {a κ h d : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hah : 2*(κ*a) ≤ h) (hhL : h ≤ L/2) (hd : 0 < d)
    (hK : (K : ℝ)*h ≤ 1/2) (hsep : G.Separated h d) :
    |G.normalizedEnergy (κ*a) - 1/(4*Real.pi) * Real.log (L/a)| ≤
      (errorBound L K h d + |Real.log κ|) / (4*Real.pi) := by
  have hp := Real.pi_pos
  have hL : 0 < L := by linarith [mul_pos hκ ha]
  have hb := G.normalizedEnergy_log_remainder (mul_pos hκ ha) hah hhL hd hK hsep
  have hlog : Real.log (L/(κ*a)) = Real.log (L/a) - Real.log κ := by
    rw [Real.log_div hL.ne' (mul_pos hκ ha).ne', Real.log_div hL.ne' ha.ne',
      Real.log_mul hκ.ne' ha.ne']
    ring
  rw [hlog] at hb
  have eqn : G.normalizedEnergy (κ*a) - 1/(4*Real.pi)*Real.log (L/a) =
      (G.normalizedEnergy (κ*a) - 1/(4*Real.pi)*(Real.log (L/a)-Real.log κ)) -
        Real.log κ / (4*Real.pi) := by ring
  rw [eqn, add_div]
  exact (abs_sub _ _).trans (add_le_add hb (by rw [abs_div, abs_of_pos (by positivity : 0 < 4*Real.pi)]))

/-- The normalized log coefficient is independent of the embedding and the fixed cutoff factor. -/
theorem normalizedEnergy_log_coefficient (G : BSFilament L K) {κ h d : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hhL : h ≤ L/2) (hd : 0 < d)
    (hK : (K : ℝ)*h ≤ 1/2) (hsep : G.Separated h d) :
    Tendsto (fun a => G.normalizedEnergy (κ*a) / Real.log (L/a)) (𝓝[>] 0) (𝓝 (1/(4*Real.pi))) := by
  have hL : 0 < L := by linarith
  have hlog : Tendsto (fun a : ℝ => Real.log (L/a)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (by
      change Tendsto (fun a : ℝ => L/a) (𝓝[>] 0) atTop
      simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop hL))
  let C := (errorBound L K h d + |Real.log κ|) / (4*Real.pi)
  have hc : Tendsto (fun a : ℝ => C / Real.log (L/a)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
  · exact Eventually.of_forall fun _ => dist_nonneg
  · have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < h/(2*κ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hsmall, self_mem_nhdsWithin, hlog.eventually_gt_atTop 0] with a has hap hpos
    have ha : 0 < a := hap
    have hah : 2*(κ*a) ≤ h := by linarith [(lt_div_iff₀ (by positivity : 0 < 2*κ)).mp has]
    have hb := G.scaledCutoff_log_remainder ha hκ hah hhL hd hK hsep
    rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, mul_comm (Real.log _)]
    exact div_le_div_of_nonneg_right hb hpos.le

/-- Dimensional T019 comparison, including the same additive term on both sides.
The contact-free, legacy-contact and T022 anchored models use different choices of penalty. -/
theorem radiusEnergy_exterior_error (G : BSFilament L K) (ρ Γ v : ℝ) (penalty : ℝ → ℝ)
    {a h d : ℝ} (ha : 0 < a) (hah : 2*a ≤ h) (hhL : h ≤ L/2) (hd : 0 < d)
    (hK : (K : ℝ)*h ≤ 1/2) (hsep : G.Separated h d) :
    |(ρ*Γ^2*L * G.normalizedEnergy a + Real.pi/2*ρ*v^2*a^2*L + penalty a) -
      (radiusEnergy ρ Γ L (1/(4*Real.pi)) 0 v a + penalty a)| ≤
      |ρ*Γ^2*L| * (errorBound L K h d / (4*Real.pi)) := by
  have hL : 0 < L := by linarith
  rw [radiusEnergy_log_ratio _ _ _ _ _ _ hL ha, add_zero]
  calc
    _ = |ρ*Γ^2*L| * |G.normalizedEnergy a - 1/(4*Real.pi) * Real.log (L/a)| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.normalizedEnergy_log_remainder ha hah hhL hd hK hsep)
      (abs_nonneg (ρ*Γ^2*L))

end BSFilament
end
end SST.FiniteCore
