import SST.FiniteCore.RubanMeridionalTools
import SST.FiniteCore.RubanNormalSeparation
import SST.FiniteCore.RubanFraming
import SST.FiniteCore.RubanLinking

/-!
# S1.5a — flattening and tilting for the Ruban meridian (RC6.3)

M1 (width invariance, T013), M3 (flatten z ↦ μ z with the normal-plane meridian fixed) and M2
(tilt the meridian into the xz-plane after flattening). No linking value is assumed.
-/

namespace SST.FiniteCore

open SST.ThinTube MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

noncomputable section

/-! ### Coordinate form of the (flattened) Ruban centerline -/

def flatX (R0 b t : ℝ) : ℝ := R0 * ((1 + b * Real.cos (3 * t)) * Real.cos (2 * t))
def flatY (R0 b t : ℝ) : ℝ := R0 * ((1 + b * Real.cos (3 * t)) * Real.sin (2 * t))
def flatZ (R0 b t : ℝ) : ℝ := R0 * (b * Real.sin (3 * t))

def flatDX (R0 b t : ℝ) : ℝ :=
  R0 * ((b * (-Real.sin (3 * t) * 3)) * Real.cos (2 * t) +
    (1 + b * Real.cos (3 * t)) * (-Real.sin (2 * t) * 2))
def flatDY (R0 b t : ℝ) : ℝ :=
  R0 * ((b * (-Real.sin (3 * t) * 3)) * Real.sin (2 * t) +
    (1 + b * Real.cos (3 * t)) * (Real.cos (2 * t) * 2))
def flatDZ (R0 b t : ℝ) : ℝ := R0 * (b * (Real.cos (3 * t) * 3))

/-- Centerline with vertical coordinate scaled by `μ` (`μ = 1`: the Ruban centerline,
`μ = 0`: its planar projection). -/
def flatCurve (R0 b μ t : ℝ) : Space := vec3 (flatX R0 b t) (flatY R0 b t) (μ * flatZ R0 b t)

def flatVel (R0 b μ t : ℝ) : Space := vec3 (flatDX R0 b t) (flatDY R0 b t) (μ * flatDZ R0 b t)

theorem flatCurve_one (R0 b t : ℝ) : flatCurve R0 b 1 t = rubanCenterline R0 b t := by
  apply space_ext_coords <;>
    simp [flatCurve, flatX, flatY, flatZ, rubanCenterline_x, rubanCenterline_y,
      rubanCenterline_z]

theorem flatVel_one (R0 b t : ℝ) : flatVel R0 b 1 t = rubanVelocity R0 b t := by
  apply space_ext_coords <;>
    simp [flatVel, flatDX, flatDY, flatDZ, rubanVelocity_x, rubanVelocity_y, rubanVelocity_z]

theorem hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_cos (k * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul k)

theorem hasDerivAt_sin_mul (k t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_sin (k * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul k)

theorem hasDerivAt_flatX (R0 b t : ℝ) : HasDerivAt (flatX R0 b) (flatDX R0 b t) t := by
  have hr := ((hasDerivAt_cos_mul 3 t).const_mul b).const_add 1
  exact (hr.mul (hasDerivAt_cos_mul 2 t)).const_mul R0

theorem hasDerivAt_flatY (R0 b t : ℝ) : HasDerivAt (flatY R0 b) (flatDY R0 b t) t := by
  have hr := ((hasDerivAt_cos_mul 3 t).const_mul b).const_add 1
  exact (hr.mul (hasDerivAt_sin_mul 2 t)).const_mul R0

theorem hasDerivAt_flatZ (R0 b t : ℝ) : HasDerivAt (flatZ R0 b) (flatDZ R0 b t) t :=
  ((hasDerivAt_sin_mul 3 t).const_mul b).const_mul R0

theorem hasDerivAt_flatCurve (R0 b μ t : ℝ) :
    HasDerivAt (flatCurve R0 b μ) (flatVel R0 b μ t) t :=
  hasDerivAt_vec3 (hasDerivAt_flatX R0 b t) (hasDerivAt_flatY R0 b t)
    ((hasDerivAt_flatZ R0 b t).const_mul μ)

theorem continuous_flatVel (R0 b μ : ℝ) : Continuous (flatVel R0 b μ) := by
  unfold flatVel flatDX flatDY flatDZ
  exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

theorem contDiff_flatCurve (R0 b : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ => flatCurve R0 b q.1 q.2) := by
  unfold flatCurve flatX flatY flatZ
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

private theorem periodic_trig (k : ℕ) (t : ℝ) :
    Real.cos ((k : ℝ) * (t + 2 * Real.pi)) = Real.cos ((k : ℝ) * t) ∧
      Real.sin ((k : ℝ) * (t + 2 * Real.pi)) = Real.sin ((k : ℝ) * t) := by
  have h : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h]
  exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

theorem flatCurve_periodic (R0 b μ : ℝ) :
    Function.Periodic (flatCurve R0 b μ) (2 * Real.pi) := by
  intro t
  have h2 := periodic_trig 2 t
  have h3 := periodic_trig 3 t
  simp only [Nat.cast_ofNat] at h2 h3
  simp [flatCurve, flatX, flatY, flatZ, h2.1, h2.2, h3.1, h3.2]

theorem flatVel_periodic (R0 b μ : ℝ) :
    Function.Periodic (flatVel R0 b μ) (2 * Real.pi) := by
  intro t
  have h2 := periodic_trig 2 t
  have h3 := periodic_trig 3 t
  simp only [Nat.cast_ofNat] at h2 h3
  simp [flatVel, flatDX, flatDY, flatDZ, h2.1, h2.2, h3.1, h3.2]

/-! ### Meridian circles in coordinates -/

/-- Meridian circle `P + ε (cos φ e_x + sin φ (vy e_y + vz e_z))`, `φ = 2π σ`, with
`P = (px, 0, 0)`. -/
def merid3 (px ε vy vz σ : ℝ) : Space :=
  vec3 (px + ε * Real.cos (2 * Real.pi * σ)) (ε * vy * Real.sin (2 * Real.pi * σ))
    (ε * vz * Real.sin (2 * Real.pi * σ))

def meridVel3 (ε vy vz σ : ℝ) : Space :=
  vec3 (ε * (-Real.sin (2 * Real.pi * σ) * (2 * Real.pi)))
    (ε * vy * (Real.cos (2 * Real.pi * σ) * (2 * Real.pi)))
    (ε * vz * (Real.cos (2 * Real.pi * σ) * (2 * Real.pi)))

theorem hasDerivAt_merid3 (px ε vy vz σ : ℝ) :
    HasDerivAt (merid3 px ε vy vz) (meridVel3 ε vy vz σ) σ := by
  have hc := hasDerivAt_cos_mul (2 * Real.pi) σ
  have hs := hasDerivAt_sin_mul (2 * Real.pi) σ
  refine hasDerivAt_vec3 ?_ ?_ ?_
  · exact (hc.const_mul ε).const_add px
  · exact (hs.const_mul (ε * vy))
  · exact (hs.const_mul (ε * vz))

theorem continuous_meridVel3 (ε vy vz : ℝ) : Continuous (meridVel3 ε vy vz) := by
  unfold meridVel3
  exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

theorem merid3_closed (px ε vy vz : ℝ) : merid3 px ε vy vz 0 = merid3 px ε vy vz 1 := by
  simp [merid3]

theorem contDiff_merid3 (px vy vz : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ => merid3 px q.1 vy vz q.2) := by
  unfold merid3
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

theorem contDiff_merid3_fixed (px ε vy vz : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ => merid3 px ε vy vz q.2) := by
  unfold merid3
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

theorem contDiff_merid3_tilt (px ε : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ => merid3 px ε ((1 - q.1) * 1) (q.1 * 1) q.2) := by
  unfold merid3
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

/-- Meridian core around `(px,0,0)`. -/
def meridCore (px ε vy vz : ℝ) : Core :=
  mkCore (merid3 px ε vy vz) (meridVel3 ε vy vz) (hasDerivAt_merid3 px ε vy vz)
    (continuous_meridVel3 ε vy vz) 0 1 (merid3_closed px ε vy vz)

/-- Speed factor of the Ruban centerline at `t = 0`: `√(4(1+b)² + 9b²)`. -/
def rubanB0norm (b : ℝ) : ℝ := Real.sqrt (4 * (1 + b) ^ 2 + 9 * b ^ 2)

theorem rubanB0norm_pos {b : ℝ} (hb : 0 < b) : 0 < rubanB0norm b := by
  unfold rubanB0norm
  apply Real.sqrt_pos.mpr
  positivity

theorem rubanB0norm_sq (b : ℝ) : rubanB0norm b ^ 2 = 4 * (1 + b) ^ 2 + 9 * b ^ 2 := by
  unfold rubanB0norm
  exact Real.sq_sqrt (by positivity)

/-- Binormal `B(0) = (3b e_y − 2(1+b) e_z) / √(4(1+b)² + 9b²)`, components. -/
def rubanB0y (b : ℝ) : ℝ := 3 * b / rubanB0norm b
def rubanB0z (b : ℝ) : ℝ := -(2 * (1 + b)) / rubanB0norm b

theorem rubanB0_unit {b : ℝ} (hb : 0 < b) : rubanB0y b ^ 2 + rubanB0z b ^ 2 = 1 := by
  have hn := (rubanB0norm_pos hb).ne'
  have hsq := rubanB0norm_sq b
  unfold rubanB0y rubanB0z
  field_simp
  linear_combination -hsq

/-- Meridian `M_ε(φ) = P + ε (cos φ N(0) + sin φ B(0))`, `P = R0 (1+b) e_x`, as a closed core. -/
def rubanMeridianCore (R0 b ε : ℝ) : Core :=
  meridCore (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b)

theorem inner_vec3 (a b c x y z : ℝ) :
    ⟪vec3 a b c, vec3 x y z⟫_ℝ = a * x + b * y + c * z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

theorem rubanVelocity_zero (R0 b : ℝ) :
    rubanVelocity R0 b 0 = vec3 0 (2 * R0 * (1 + b)) (3 * R0 * b) := by
  rw [← flatVel_one]
  unfold flatVel flatDX flatDY flatDZ
  congr 1 <;> simp <;> ring

theorem rubanCenterline_zero (R0 b : ℝ) :
    rubanCenterline R0 b 0 = vec3 (R0 * (1 + b)) 0 0 := by
  rw [← flatCurve_one]
  simp [flatCurve, flatX, flatY, flatZ]

/-- Periodic reduction into `(-π, π]`. -/
theorem exists_rep_Ioc {f : ℝ → Space} (hf : Function.Periodic f (2 * Real.pi)) (τ : ℝ) :
    ∃ t ∈ Ioc (-Real.pi) Real.pi, f t = f τ := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨toIocMod hp (-Real.pi) τ, ?_, ?_⟩
  · have := toIocMod_mem_Ioc hp (-Real.pi) τ
    constructor
    · exact this.1
    · linarith [this.2]
  · have h := self_sub_toIocMod hp (-Real.pi) τ
    have hτ : τ = toIocMod hp (-Real.pi) τ + (toIocDiv hp (-Real.pi) τ : ℤ) * (2 * Real.pi) := by
      rw [zsmul_eq_mul] at h
      linarith
    conv_rhs => rw [hτ]
    exact ((hf.int_mul _) _).symm

/-- Periodic reduction into `(a, a + 2π]`. -/
theorem exists_rep_Ioc_at {α : Type*} {f : ℝ → α} (hf : Function.Periodic f (2 * Real.pi))
    (a τ : ℝ) : ∃ t ∈ Ioc a (a + 2 * Real.pi), f t = f τ := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨toIocMod hp a τ, toIocMod_mem_Ioc hp a τ, ?_⟩
  have h := self_sub_toIocMod hp a τ
  have hτ : τ = toIocMod hp a τ + (toIocDiv hp a τ : ℤ) * (2 * Real.pi) := by
    rw [zsmul_eq_mul] at h
    linarith
  conv_rhs => rw [hτ]
  exact ((hf.int_mul _) _).symm

/-- M1 input: the unflattened Ruban centerline never meets the meridian of admissible width. -/
theorem ruban_ne_meridian {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) (τ σ : ℝ) :
    rubanCenterline R0 b τ ≠ merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b) σ := by
  intro hEq
  obtain ⟨t, ht, htEq⟩ := exists_rep_Ioc (rubanCenterline_periodic R0 b) τ
  rw [← htEq] at hEq
  set φ := 2 * Real.pi * σ
  let n : Space := vec3 (ε * Real.cos φ) (ε * rubanB0y b * Real.sin φ)
    (ε * rubanB0z b * Real.sin φ)
  have hPt : merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b) σ =
      rubanCenterline R0 b 0 + n := by
    rw [rubanCenterline_zero, vec3_add]
    simp only [merid3, φ, zero_add]
  have hnorm : ‖n‖ = ε := by
    have h2 : ‖n‖ ^ 2 = ε ^ 2 := by
      simp only [n]
      rw [norm_sq_vec3]
      have h1 := rubanB0_unit hb0
      have hsc := Real.sin_sq_add_cos_sq φ
      linear_combination ε ^ 2 * hsc + (ε * Real.sin φ) ^ 2 * h1
    nlinarith [norm_nonneg n, h2, hε]
  have horth : ⟪n, rubanVelocity R0 b 0⟫_ℝ = 0 := by
    rw [rubanVelocity_zero, inner_vec3]
    have hB : 2 * (1 + b) * rubanB0y b + 3 * b * rubanB0z b = 0 := by
      unfold rubanB0y rubanB0z
      ring
    have : ε * Real.cos φ * 0 + ε * rubanB0y b * Real.sin φ * (2 * R0 * (1 + b)) +
        ε * rubanB0z b * Real.sin φ * (3 * R0 * b) =
        ε * Real.sin φ * R0 * (2 * (1 + b) * rubanB0y b + 3 * b * rubanB0z b) := by ring
    rw [this, hB, mul_zero]
  have hlt : ‖n‖ < rubanSafeRadius R0 b := by rwa [hnorm]
  rw [hPt] at hEq
  by_cases h0 : t = 0
  · rw [h0] at hEq
    have : n = 0 := by simpa using hEq.symm
    rw [this, norm_zero] at hnorm
    exact hε.ne hnorm
  · have hnear := rubanNormal_all_nearest_point (R0 := R0) (b := b) (s := 0) (t := t) (n := n)
      hR0 hb0 hb1 horth hlt (Ne.symm h0) (d := |0 - t|) rfl
      (by rw [zero_sub, abs_neg]; exact abs_le.mpr ⟨ht.1.le, ht.2⟩)
    rw [← hEq, sub_self, norm_zero] at hnear
    simp at hnear
    nlinarith [sq_nonneg ‖n‖, hnorm, hε]

/-! ### Flattened-family cores and the angular core -/

theorem flatCurve_closed (R0 b μ : ℝ) :
    flatCurve R0 b μ 0 = flatCurve R0 b μ (2 * Real.pi) := by
  have := flatCurve_periodic R0 b μ 0
  rw [zero_add] at this
  exact this.symm

/-- Closed core of the `μ`-flattened centerline over one period. -/
def flatCore (R0 b μ : ℝ) : Core :=
  mkCore (flatCurve R0 b μ) (flatVel R0 b μ) (hasDerivAt_flatCurve R0 b μ)
    (continuous_flatVel R0 b μ) 0 (2 * Real.pi) (flatCurve_closed R0 b μ)

theorem rubanAngularCore_linking_eq_flat (R0 b : ℝ) (D : Core) :
    gaussLinking (rubanAngularCore R0 b) D = gaussLinking (flatCore R0 b 1) D := by
  refine gaussLinking_congr ?_ ?_ rfl rfl
  · funext s
    change rubanCenterline R0 b ((2 * Real.pi) * s) = flatCurve R0 b 1 (0 + (2 * Real.pi - 0) * s)
    rw [flatCurve_one]
    ring_nf
  · funext s
    change (2 * Real.pi) • deriv (rubanCenterline R0 b) ((2 * Real.pi) * s) =
      (2 * Real.pi - 0) • flatVel R0 b 1 (0 + (2 * Real.pi - 0) * s)
    rw [(hasDerivAt_rubanCenterline R0 b _).deriv, flatVel_one]
    ring_nf

/-! ### Elementary trigonometric inputs for the flattening separation -/

theorem flatY_neg (R0 b u : ℝ) : flatY R0 b (-u) = -flatY R0 b u := by
  simp [flatY, Real.cos_neg, Real.sin_neg]

theorem flatZ_neg (R0 b u : ℝ) : flatZ R0 b (-u) = -flatZ R0 b u := by
  simp [flatZ, Real.sin_neg]

theorem sin_three_le {u : ℝ} (h0 : 0 < u) (h1 : u ≤ Real.pi / 3) :
    Real.sin (3 * u) ≤ 3 / 2 * Real.sin (2 * u) := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc1 : Real.cos u ≤ 1 := Real.cos_le_one u
  have hc0 : 1 / 2 ≤ Real.cos u := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) h1
    rwa [Real.cos_pi_div_three] at this
  have hsc := Real.sin_sq_add_cos_sq u
  rw [Real.sin_three_mul, Real.sin_two_mul]
  have hprod : 0 ≤ Real.sin u * ((1 - Real.cos u) * (1 + 4 * Real.cos u)) :=
    mul_nonneg hs.le (mul_nonneg (by linarith) (by linarith))
  nlinarith [hprod, hsc]

theorem flat_near_pos {R0 b μ u : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (_hb1 : b < 1)
    (hμ : -(1 - b ^ 2) < 3 * b ^ 2 * μ) (hu0 : 0 < u) (hu1 : u ≤ Real.pi / 3) :
    0 < 2 * (1 + b) * flatY R0 b u + 3 * b * (μ * flatZ R0 b u) := by
  have hs2 : 0 < Real.sin (2 * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs3 : 0 ≤ Real.sin (3 * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h32 := sin_three_le hu0 hu1
  have hr : 1 - b ≤ 1 + b * Real.cos (3 * u) := by
    nlinarith [Real.neg_one_le_cos (3 * u), hb0]
  have hrpos : 0 < 1 + b * Real.cos (3 * u) := by linarith
  have hexpr : 2 * (1 + b) * flatY R0 b u + 3 * b * (μ * flatZ R0 b u) =
      R0 * (2 * (1 + b) * ((1 + b * Real.cos (3 * u)) * Real.sin (2 * u)) +
        3 * b ^ 2 * μ * Real.sin (3 * u)) := by
    unfold flatY flatZ; ring
  rw [hexpr]
  refine mul_pos hR0 ?_
  have hA : 0 < 2 * (1 + b) * ((1 + b * Real.cos (3 * u)) * Real.sin (2 * u)) := by positivity
  by_cases hμ0 : 0 ≤ μ
  · have : 0 ≤ 3 * b ^ 2 * μ * Real.sin (3 * u) := by positivity
    linarith
  · rw [not_le] at hμ0
    have h1 : μ * (3 / 2 * Real.sin (2 * u)) ≤ μ * Real.sin (3 * u) :=
      mul_le_mul_of_nonpos_left h32 hμ0.le
    have h2 : 3 * b ^ 2 * (μ * (3 / 2 * Real.sin (2 * u))) ≤
        3 * b ^ 2 * (μ * Real.sin (3 * u)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hbr : 0 < 2 * (1 + b) * (1 + b * Real.cos (3 * u)) + 9 / 2 * b ^ 2 * μ := by
      nlinarith [mul_le_mul_of_nonneg_left hr (by linarith : (0 : ℝ) ≤ 2 * (1 + b))]
    have h3 : 0 < Real.sin (2 * u) *
        (2 * (1 + b) * (1 + b * Real.cos (3 * u)) + 9 / 2 * b ^ 2 * μ) :=
      mul_pos hs2 hbr
    nlinarith [h3, h2]

theorem flat_gap_pos {R0 b t : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (ht0 : Real.pi / 3 ≤ t) (ht1 : t ≤ 5 * Real.pi / 3) :
    0 < (flatX R0 b t - R0 * (1 + b)) ^ 2 + (flatY R0 b t) ^ 2 := by
  by_contra hcon
  have hle : (flatX R0 b t - R0 * (1 + b)) ^ 2 + (flatY R0 b t) ^ 2 ≤ 0 := not_lt.mp hcon
  have hx : flatX R0 b t = R0 * (1 + b) := by
    nlinarith [sq_nonneg (flatX R0 b t - R0 * (1 + b)), sq_nonneg (flatY R0 b t)]
  have hy : flatY R0 b t = 0 := by
    nlinarith [sq_nonneg (flatX R0 b t - R0 * (1 + b)), sq_nonneg (flatY R0 b t)]
  unfold flatX at hx
  unfold flatY at hy
  set r := 1 + b * Real.cos (3 * t) with hrdef
  have hr : 0 < r := by
    have := ruban_radius_factor_pos (b := b) (t := t) (abs_lt.mpr ⟨by linarith, hb1⟩)
    simpa [hrdef] using this
  have hrle : r ≤ 1 + b := by
    have := Real.cos_le_one (3 * t)
    nlinarith
  have hs2 : Real.sin (2 * t) = 0 := by
    have : r * Real.sin (2 * t) = 0 := by
      have := mul_left_cancel₀ hR0.ne' (hy.trans (mul_zero R0).symm)
      exact this
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  have hc2sq : Real.cos (2 * t) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (2 * t)
    rw [hs2] at this
    linarith
  have hrc : r * Real.cos (2 * t) = 1 + b := mul_left_cancel₀ hR0.ne' hx
  have hrr : r = 1 + b := by
    have hsq : r ^ 2 = (1 + b) ^ 2 := by
      calc r ^ 2 = r ^ 2 * Real.cos (2 * t) ^ 2 := by rw [hc2sq, mul_one]
        _ = (r * Real.cos (2 * t)) ^ 2 := by ring
        _ = (1 + b) ^ 2 := by rw [hrc]
    nlinarith
  have hc2 : Real.cos (2 * t) = 1 := by
    rw [hrr] at hrc
    exact mul_left_cancel₀ (by linarith : (1 + b) ≠ 0) (by linarith)
  have hc3 : Real.cos (3 * t) = 1 := by
    have : b * Real.cos (3 * t) = b := by linarith
    exact mul_left_cancel₀ hb0.ne' (by linarith)
  have hct : Real.cos t = 1 := by
    have h := Real.cos_sub (3 * t) (2 * t)
    rw [show 3 * t - 2 * t = t by ring, hc3, hc2, hs2, mul_zero, mul_one, add_zero] at h
    exact h
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff t).mp hct
  rcases le_or_gt n 0 with hn0 | hn0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith [Real.pi_pos]

theorem exists_flat_gap {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ δ > 0, ∀ t ∈ Icc (Real.pi / 3) (5 * Real.pi / 3),
      δ ≤ (flatX R0 b t - R0 * (1 + b)) ^ 2 + (flatY R0 b t) ^ 2 := by
  have hcont : Continuous
      (fun t => (flatX R0 b t - R0 * (1 + b)) ^ 2 + (flatY R0 b t) ^ 2) := by
    unfold flatX flatY; fun_prop
  obtain ⟨t0, ht0, hmin⟩ := (isCompact_Icc (a := Real.pi / 3) (b := 5 * Real.pi / 3)).exists_isMinOn
    ⟨Real.pi / 3, le_rfl, by linarith [Real.pi_pos]⟩ hcont.continuousOn
  exact ⟨_, flat_gap_pos hR0 hb0 hb1 ht0.1 ht0.2, fun t ht => hmin ht⟩

/-- Separation of every `μ`-flattened centerline (with `3b²μ > -(1-b²)`) from the
normal-plane meridian of width `ε`, `ε² < δ`. -/
theorem flat_ne_meridian {R0 b μ ε δ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hμ : -(1 - b ^ 2) < 3 * b ^ 2 * μ) (hε : 0 < ε) (hεδ : ε ^ 2 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / 3) (5 * Real.pi / 3),
      δ ≤ (flatX R0 b t - R0 * (1 + b)) ^ 2 + (flatY R0 b t) ^ 2) (τ σ : ℝ) :
    flatCurve R0 b μ τ ≠ merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b) σ := by
  intro h
  obtain ⟨t, ht, hteq⟩ := exists_rep_Ioc_at (flatCurve_periodic R0 b μ) (-(Real.pi / 3)) τ
  rw [← hteq] at h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [flatCurve, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hB := rubanB0_unit hb0
  have hGB : 2 * (1 + b) * rubanB0y b + 3 * b * rubanB0z b = 0 := by
    unfold rubanB0y rubanB0z; ring
  have hG : 2 * (1 + b) * flatY R0 b t + 3 * b * (μ * flatZ R0 b t) = 0 := by
    rw [hy, hz]
    linear_combination (ε * Real.sin φ) * hGB
  have hsum : (flatX R0 b t - R0 * (1 + b)) ^ 2 + (flatY R0 b t) ^ 2 +
      (μ * flatZ R0 b t) ^ 2 = ε ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hy, hz, hx]
    linear_combination ε ^ 2 * hsc + (ε * Real.sin φ) ^ 2 * hB
  rcases le_or_gt t (Real.pi / 3) with hnear | hfar
  · -- near `t = 0`
    rcases lt_trichotomy t 0 with hneg | hzero | hpos
    · have hu : 0 < -t := by linarith
      have hu1 : -t ≤ Real.pi / 3 := by linarith [ht.1]
      have := flat_near_pos hR0 hb0 hb1 hμ hu hu1 (μ := μ)
      rw [flatY_neg, flatZ_neg] at this
      linarith
    · subst hzero
      have : (flatX R0 b 0 - R0 * (1 + b)) ^ 2 + (flatY R0 b 0) ^ 2 +
          (μ * flatZ R0 b 0) ^ 2 = 0 := by
        simp [flatX, flatY, flatZ]
      rw [this] at hsum
      nlinarith
    · have := flat_near_pos hR0 hb0 hb1 hμ hpos hnear (μ := μ)
      linarith
  · have hgap := hδ t ⟨hfar.le, by linarith [ht.2]⟩
    nlinarith [sq_nonneg (μ * flatZ R0 b t)]

/-- Smallness threshold for the flattening and `μ`-range for T013. -/
def flattenKappa (b : ℝ) : ℝ := (1 - b ^ 2) / (3 * b ^ 2)

theorem flattenKappa_cond {b μ : ℝ} (hb0 : 0 < b) (_hb1 : b < 1) (hμ : -flattenKappa b < μ) :
    -(1 - b ^ 2) < 3 * b ^ 2 * μ := by
  have hb2 : 0 < 3 * b ^ 2 := by positivity
  have h := mul_lt_mul_of_pos_left hμ hb2
  have : 3 * b ^ 2 * -flattenKappa b = -(1 - b ^ 2) := by
    unfold flattenKappa
    field_simp
  linarith

theorem flattenKappa_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < flattenKappa b := by
  unfold flattenKappa
  have : 0 < 1 - b ^ 2 := by nlinarith
  positivity

theorem rubanMeridianCore_eq (R0 b ε : ℝ) :
    rubanMeridianCore R0 b ε = meridCore (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b) := rfl

theorem meridCore_congr {px ε vy vz vy' vz' : ℝ} (hy : vy = vy') (hz : vz = vz') :
    meridCore px ε vy vz = meridCore px ε vy' vz' := by
  subst hy hz; rfl

/-- M3: flattening `z ↦ μ z` with the normal-plane meridian held fixed (T013). -/
theorem rubanFlatten_linking_eq {R0 b ε δ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεδ : ε ^ 2 < δ)
    (hδ : ∀ t ∈ Icc (Real.pi / 3) (5 * Real.pi / 3),
      δ ≤ (flatX R0 b t - R0 * (1 + b)) ^ 2 + (flatY R0 b t) ^ 2) :
    gaussLinking (flatCore R0 b 0) (rubanMeridianCore R0 b ε) =
      gaussLinking (flatCore R0 b 1) (rubanMeridianCore R0 b ε) := by
  exact gaussLinking_eq_of_family (a := 0) (b := 2 * Real.pi) (c := 0) (d := 1)
    (Φ := fun μ => flatCurve R0 b μ) (Φ' := fun μ => flatVel R0 b μ)
    (Ψ := fun _ => merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b))
    (Ψ' := fun _ => meridVel3 ε (rubanB0y b) (rubanB0z b))
    (hd := fun μ t => hasDerivAt_flatCurve R0 b μ t)
    (hc := fun μ => continuous_flatVel R0 b μ)
    (he := fun _ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun _ => continuous_meridVel3 ε _ _)
    (hcl := fun μ => flatCurve_closed R0 b μ)
    (hcl' := fun _ => merid3_closed _ ε _ _)
    (contDiff_flatCurve R0 b)
    (contDiff_merid3_fixed (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b))
    (times := Ioi (-flattenKappa b)) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun μ hμ s _ t _ =>
      flat_ne_meridian hR0 hb0 hb1 (flattenKappa_cond hb0 hb1 hμ) hε hεδ hδ _ _)
    (μ₀ := 1) (μ₁ := 0)
    (show (1 : ℝ) ∈ Ioi (-flattenKappa b) from by
      have := flattenKappa_pos hb0 hb1
      simp only [mem_Ioi]; linarith)
    (show (0 : ℝ) ∈ Ioi (-flattenKappa b) from by
      simpa using flattenKappa_pos hb0 hb1)

/-! ### M2 (after flattening) — tilting the meridian into the `xz`-plane -/

theorem rubanB0z_bounds {b : ℝ} (hb0 : 0 < b) : -1 < rubanB0z b ∧ rubanB0z b < -(1 / 2) := by
  have hn := rubanB0norm_pos hb0
  have hsq := rubanB0norm_sq b
  have hgt : 2 * (1 + b) < rubanB0norm b := by nlinarith
  have hlt : rubanB0norm b < 4 * (1 + b) := by nlinarith
  unfold rubanB0z
  constructor
  · rw [neg_div, neg_lt_neg_iff, div_lt_one hn]; exact hgt
  · rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hn]; nlinarith

theorem flat_axis_x {R0 b τ : ℝ} (h : Real.sin (2 * τ) = 0) :
    flatX R0 b τ = R0 * (1 + b) ∨ flatX R0 b τ = R0 * (1 - b) ∨ flatX R0 b τ = -R0 := by
  have h2 : 2 * Real.sin τ * Real.cos τ = 0 := by rw [← Real.sin_two_mul]; exact h
  have hsc := Real.sin_sq_add_cos_sq τ
  unfold flatX
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have hs : Real.sin τ = 0 := by linarith
    have hc : Real.cos τ ^ 2 = 1 := by rw [hs] at hsc; linarith
    have hc2 : Real.cos (2 * τ) = 1 := by rw [Real.cos_two_mul, hc]; norm_num
    have hc3 : Real.cos (3 * τ) = Real.cos τ := by
      rw [Real.cos_three_mul]; linear_combination (4 * Real.cos τ) * hc
    rw [hc2, hc3]
    have : Real.cos τ = 1 ∨ Real.cos τ = -1 := by
      have : (Real.cos τ - 1) * (Real.cos τ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · left; rw [h]; ring
    · right; left; rw [h]; ring
  · have hc : Real.cos τ = 0 := h3
    have hc2 : Real.cos (2 * τ) = -1 := by rw [Real.cos_two_mul, hc]; norm_num
    have hc3 : Real.cos (3 * τ) = 0 := by rw [Real.cos_three_mul, hc]; norm_num
    rw [hc2, hc3]
    right; right; ring

theorem tilt_vz_neg {b ℓ : ℝ} (hb0 : 0 < b) (hℓ : -1 < ℓ) :
    (1 - ℓ) * rubanB0z b - ℓ < 0 := by
  obtain ⟨h1, h2⟩ := rubanB0z_bounds hb0
  nlinarith [mul_pos (by linarith : 0 < ℓ + 1) (by linarith : 0 < rubanB0z b + 1)]

theorem flat0_ne_tilt {R0 b ε ℓ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) (hℓ : -1 < ℓ) (τ σ : ℝ) :
    flatCurve R0 b 0 τ ≠
      merid3 (R0 * (1 + b)) ε ((1 - ℓ) * rubanB0y b) ((1 - ℓ) * rubanB0z b - ℓ) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [flatCurve, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two, zero_mul] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hvz := tilt_vz_neg hb0 hℓ
  have hsin : Real.sin φ = 0 := by
    have : ε * ((1 - ℓ) * rubanB0z b - ℓ) * Real.sin φ = 0 := hz.symm
    rcases mul_eq_zero.mp this with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h | h
      · exact hε.ne' h
      · exact hvz.ne h
    · exact h
  have hcos : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hr : 0 < 1 + b * Real.cos (3 * τ) :=
    ruban_radius_factor_pos (b := b) (t := τ) (abs_lt.mpr ⟨by linarith, hb1⟩)
  have hy0 : Real.sin (2 * τ) = 0 := by
    have hyz : flatY R0 b τ = 0 := by rw [hy, hsin, mul_zero]
    have : R0 * ((1 + b * Real.cos (3 * τ)) * Real.sin (2 * τ)) = 0 := hyz
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hR0.ne'
    · exact (mul_eq_zero.mp h).resolve_left hr.ne'
  have hxa := flat_axis_x (R0 := R0) (b := b) hy0
  have hxb : flatX R0 b τ = R0 * (1 + b) + ε * Real.cos φ := hx
  have hbR : 0 < b * R0 := mul_pos hb0 hR0
  rcases hcos with hc | hc <;> rw [hc] at hxb <;> rcases hxa with ha | ha | ha <;>
    nlinarith

/-- M2: tilting the meridian of the planar centerline from `B(0)` to `-e_z`. -/
theorem rubanTilt_linking_eq {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) :
    gaussLinking (flatCore R0 b 0) (meridCore (R0 * (1 + b)) ε 0 (-1)) =
      gaussLinking (flatCore R0 b 0) (rubanMeridianCore R0 b ε) := by
  have h := gaussLinking_eq_of_family
    (Φ := fun _ => flatCurve R0 b 0) (Φ' := fun _ => flatVel R0 b 0)
    (Ψ := fun ℓ => merid3 (R0 * (1 + b)) ε ((1 - ℓ) * rubanB0y b)
      ((1 - ℓ) * rubanB0z b - ℓ))
    (Ψ' := fun ℓ => meridVel3 ε ((1 - ℓ) * rubanB0y b) ((1 - ℓ) * rubanB0z b - ℓ))
    (hd := fun _ t => hasDerivAt_flatCurve R0 b 0 t)
    (hc := fun _ => continuous_flatVel R0 b 0)
    (he := fun ℓ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun ℓ => continuous_meridVel3 ε _ _)
    (hcl := fun _ => flatCurve_closed R0 b 0)
    (hcl' := fun ℓ => merid3_closed _ ε _ _)
    ((contDiff_flatCurve R0 b).comp (contDiff_const.prodMk contDiff_snd))
    (by
      unfold merid3
      exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (times := Ioi (-1 : ℝ)) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun ℓ hℓ s _ t _ => flat0_ne_tilt hR0 hb0 hb1 hε hε2 hℓ _ _)
    (μ₀ := 0) (μ₁ := 1) (by simp) (by simp)
  calc gaussLinking (flatCore R0 b 0) (meridCore (R0 * (1 + b)) ε 0 (-1))
      = gaussLinking (flatCore R0 b 0)
          (meridCore (R0 * (1 + b)) ε ((1 - (1 : ℝ)) * rubanB0y b)
            ((1 - (1 : ℝ)) * rubanB0z b - 1)) := by
        rw [meridCore_congr (px := R0 * (1 + b)) (ε := ε) (vy := 0) (vz := -1)
          (vy' := (1 - (1 : ℝ)) * rubanB0y b) (vz' := (1 - (1 : ℝ)) * rubanB0z b - 1)
          (by simp) (by simp)]
    _ = gaussLinking (flatCore R0 b 0)
          (meridCore (R0 * (1 + b)) ε ((1 - (0 : ℝ)) * rubanB0y b)
            ((1 - (0 : ℝ)) * rubanB0z b - 0)) := h
    _ = gaussLinking (flatCore R0 b 0) (rubanMeridianCore R0 b ε) := by
        rw [rubanMeridianCore_eq,
          meridCore_congr (px := R0 * (1 + b)) (ε := ε) (vy := (1 - (0 : ℝ)) * rubanB0y b)
            (vz := (1 - (0 : ℝ)) * rubanB0z b - 0) (vy' := rubanB0y b) (vz' := rubanB0z b)
            (by simp) (by simp)]
/-! ### M1 — width invariance -/

theorem rubanMeridian_width_invariant {R0 b ε₁ ε₂ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b)
    (hb1 : b < 1) (h₁ : ε₁ ∈ Ioo 0 (rubanSafeRadius R0 b))
    (h₂ : ε₂ ∈ Ioo 0 (rubanSafeRadius R0 b)) :
    gaussLinking (rubanAngularCore R0 b) (rubanMeridianCore R0 b ε₂) =
      gaussLinking (rubanAngularCore R0 b) (rubanMeridianCore R0 b ε₁) := by
  rw [rubanAngularCore_linking_eq_flat, rubanAngularCore_linking_eq_flat]
  exact gaussLinking_eq_of_family
    (Φ := fun _ => flatCurve R0 b 1) (Φ' := fun _ => flatVel R0 b 1)
    (Ψ := fun ε => merid3 (R0 * (1 + b)) ε (rubanB0y b) (rubanB0z b))
    (Ψ' := fun ε => meridVel3 ε (rubanB0y b) (rubanB0z b))
    (hd := fun _ t => hasDerivAt_flatCurve R0 b 1 t)
    (hc := fun _ => continuous_flatVel R0 b 1)
    (he := fun ε σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun ε => continuous_meridVel3 ε _ _)
    (hcl := fun _ => flatCurve_closed R0 b 1)
    (hcl' := fun ε => merid3_closed _ ε _ _)
    ((contDiff_flatCurve R0 b).comp (contDiff_const.prodMk contDiff_snd))
    (by
      have := contDiff_merid3 (R0 * (1 + b)) (rubanB0y b) (rubanB0z b)
      exact this)
    (times := Ioo 0 (rubanSafeRadius R0 b)) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun ε hε s _ t _ => by
      rw [flatCurve_one]
      exact ruban_ne_meridian hR0 hb0 hb1 hε.1 hε.2 _ _)
    h₁ h₂

end

end SST.FiniteCore
