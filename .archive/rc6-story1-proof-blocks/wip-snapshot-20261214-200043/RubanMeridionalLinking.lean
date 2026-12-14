import SST.FiniteCore.RubanMeridionalFlatten

/-!
# S1.5 — meridional Gauss linking of the Ruban T(2,3) centerline (RC6.3)

Proof route (planar Hopf reduction, M1–M5 of the campaign brief), with **no assumed linking
value**:

1. `rubanMeridian_width_invariant` (M1): T013 over the width `ε ∈ (0, safeRadius)`.
2. flatten `z ↦ μ z` (M3) with the normal-plane meridian held fixed; separation is a sign
   argument near `t = 0` plus a compactness gap away from it (`RubanMeridionalFlatten`);
3. tilt the meridian into the `xz`-plane after flattening (M2, performed in the order
   flatten-then-tilt: the tilted meridian meets the planar curve only on the axis);
4. split the planar closed curve into its two loops at the self-crossing and contract/deform
   each loop by T013 (M4, per-loop homotopies avoid any `C²` seam);
5. evaluate: inner loop by contraction to a point, outer loop by a circle and the actual
   `hopf_linking_eq_neg_one` (M5).
-/

namespace SST.FiniteCore

open SST.ThinTube MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

noncomputable section

/-! ### Values of the planar curve at the axis crossings -/

theorem cos_two_mul_odd_half_pi (k : ℤ) :
    Real.cos (2 * (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2))) = -1 := by
  have h : 2 * (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) = Real.pi + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_pi]

theorem sin_two_mul_odd_half_pi (k : ℤ) :
    Real.sin (2 * (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2))) = 0 := by
  have h : 2 * (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) = Real.pi + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi, Real.sin_pi]

theorem cos_three_mul_odd_half_pi (k : ℤ) :
    Real.cos (3 * (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2))) = 0 := by
  rw [Real.cos_eq_zero_iff]
  exact ⟨3 * k + 1, by push_cast; ring⟩

/-- At the odd multiples of `π/2` the planar curve passes through `(-R0, 0, 0)`. -/
theorem flat_odd_half_pi (R0 b : ℝ) (k : ℤ) :
    flatX R0 b (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) = -R0 ∧
      flatY R0 b (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) = 0 := by
  constructor
  · simp only [flatX, cos_two_mul_odd_half_pi, cos_three_mul_odd_half_pi]; ring
  · simp only [flatY, sin_two_mul_odd_half_pi]; ring

theorem flat_zero_pt (R0 b : ℝ) :
    flatX R0 b 0 = R0 * (1 + b) ∧ flatY R0 b 0 = 0 := by
  simp [flatX, flatY]

theorem flat_pi_pt (R0 b : ℝ) :
    flatX R0 b Real.pi = R0 * (1 - b) ∧ flatY R0 b Real.pi = 0 := by
  have h2 : Real.cos (2 * Real.pi) = 1 := by simp
  have h3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 1 * (2 * Real.pi) by ring]
    simp
  constructor
  · simp only [flatX, h2, h3]; ring
  · simp [flatY]

/-- The odd half-turn labels `-π/2`, `π/2`, `3π/2`. -/
theorem neg_half_pi_eq : -(Real.pi / 2) = (((2 * (-1) + 1 : ℤ) : ℝ) * (Real.pi / 2)) := by
  push_cast; ring

theorem half_pi_eq : Real.pi / 2 = (((2 * 0 + 1 : ℤ) : ℝ) * (Real.pi / 2)) := by
  push_cast; ring

theorem three_half_pi_eq : 3 * Real.pi / 2 = (((2 * 1 + 1 : ℤ) : ℝ) * (Real.pi / 2)) := by
  push_cast; ring

/-! ### Zero sets of `sin 2τ` on the two loop windows -/

theorem sin_two_zero_loopA {τ : ℝ} (h : Real.sin (2 * τ) = 0)
    (h1 : -(Real.pi / 2) ≤ τ) (h2 : τ ≤ Real.pi / 2) :
    τ = -(Real.pi / 2) ∨ τ = 0 ∨ τ = Real.pi / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hπ := Real.pi_pos
  have hlo : (-1 : ℝ) ≤ n := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hhi : (n : ℝ) ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hlo' : (-1 : ℤ) ≤ n := by exact_mod_cast hlo
  have hhi' : n ≤ 1 := by exact_mod_cast hhi
  interval_cases n
  · left; push_cast at hn; linarith
  · right; left; push_cast at hn; linarith
  · right; right; push_cast at hn; linarith

theorem sin_two_zero_loopB {τ : ℝ} (h : Real.sin (2 * τ) = 0)
    (h1 : Real.pi / 2 ≤ τ) (h2 : τ ≤ 3 * Real.pi / 2) :
    τ = Real.pi / 2 ∨ τ = Real.pi ∨ τ = 3 * Real.pi / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hπ := Real.pi_pos
  have hlo : (1 : ℝ) ≤ n := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hhi : (n : ℝ) ≤ 3 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hlo' : (1 : ℤ) ≤ n := by exact_mod_cast hlo
  have hhi' : n ≤ 3 := by exact_mod_cast hhi
  interval_cases n
  · left; push_cast at hn; linarith
  · right; left; push_cast at hn; linarith
  · right; right; push_cast at hn; linarith

/-! ### The two planar loops and the split of the Gauss integral -/

theorem flatCurve0_odd (R0 b : ℝ) (k : ℤ) :
    flatCurve R0 b 0 (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) = vec3 (-R0) 0 0 := by
  obtain ⟨hx, hy⟩ := flat_odd_half_pi R0 b k
  unfold flatCurve
  rw [hx, hy, zero_mul]

theorem flatCurve0_neg_half (R0 b : ℝ) : flatCurve R0 b 0 (-(Real.pi / 2)) = vec3 (-R0) 0 0 := by
  rw [neg_half_pi_eq]; exact flatCurve0_odd R0 b (-1)

theorem flatCurve0_half (R0 b : ℝ) : flatCurve R0 b 0 (Real.pi / 2) = vec3 (-R0) 0 0 := by
  rw [half_pi_eq]; exact flatCurve0_odd R0 b 0

theorem flatCurve0_three_half (R0 b : ℝ) :
    flatCurve R0 b 0 (3 * Real.pi / 2) = vec3 (-R0) 0 0 := by
  rw [three_half_pi_eq]; exact flatCurve0_odd R0 b 1

theorem flatLoopA_closed (R0 b : ℝ) :
    flatCurve R0 b 0 (-(Real.pi / 2)) = flatCurve R0 b 0 (Real.pi / 2) := by
  rw [flatCurve0_neg_half, flatCurve0_half]

theorem flatLoopB_closed (R0 b : ℝ) :
    flatCurve R0 b 0 (Real.pi / 2) = flatCurve R0 b 0 (3 * Real.pi / 2) := by
  rw [flatCurve0_half, flatCurve0_three_half]

theorem flatLoopAll_closed (R0 b : ℝ) :
    flatCurve R0 b 0 (-(Real.pi / 2)) = flatCurve R0 b 0 (3 * Real.pi / 2) := by
  rw [flatCurve0_neg_half, flatCurve0_three_half]

/-- The loop `t ∈ [-π/2, π/2]` of the planar curve (outer loop through `(R0 (1+b), 0, 0)`). -/
def flatLoopA (R0 b : ℝ) : Core :=
  mkCore (flatCurve R0 b 0) (flatVel R0 b 0) (hasDerivAt_flatCurve R0 b 0)
    (continuous_flatVel R0 b 0) (-(Real.pi / 2)) (Real.pi / 2) (flatLoopA_closed R0 b)

/-- The loop `t ∈ [π/2, 3π/2]` of the planar curve (inner loop through `(R0 (1-b), 0, 0)`). -/
def flatLoopB (R0 b : ℝ) : Core :=
  mkCore (flatCurve R0 b 0) (flatVel R0 b 0) (hasDerivAt_flatCurve R0 b 0)
    (continuous_flatVel R0 b 0) (Real.pi / 2) (3 * Real.pi / 2) (flatLoopB_closed R0 b)

/-- The tilted meridian in the `xz`-plane: `P + ε (cos φ e_x − sin φ e_z)`. -/
def rubanMeridianEz (R0 b ε : ℝ) : Core := meridCore (R0 * (1 + b)) ε 0 (-1)

theorem flat0_ne_meridEz {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) (τ σ : ℝ) :
    flatCurve R0 b 0 τ ≠ merid3 (R0 * (1 + b)) ε 0 (-1) σ := by
  have := flat0_ne_tilt hR0 hb0 hb1 hε hε2 (ℓ := 1) (by norm_num) τ σ
  simpa using this

/-- Additivity: the Gauss integral of the planar curve splits at the self-crossing. -/
theorem flat0_linking_split {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) :
    gaussLinking (flatCore R0 b 0) (rubanMeridianEz R0 b ε) =
      gaussLinking (flatLoopA R0 b) (rubanMeridianEz R0 b ε) +
        gaussLinking (flatLoopB R0 b) (rubanMeridianEz R0 b ε) := by
  have hne := flat0_ne_meridEz hR0 hb0 hb1 hε hε2
  have hshift := gaussLinking_mkCore_periodic_shift
    (X := flatCurve R0 b 0) (X' := flatVel R0 b 0)
    (hd := hasDerivAt_flatCurve R0 b 0) (hc := continuous_flatVel R0 b 0)
    (Y := merid3 (R0 * (1 + b)) ε 0 (-1)) (Y' := meridVel3 ε 0 (-1))
    (he := hasDerivAt_merid3 _ ε _ _) (hc' := continuous_meridVel3 ε _ _) (c := 0) (d := 1)
    (hcl' := merid3_closed _ ε _ _) (p := 2 * Real.pi) (a := 0) (a' := -(Real.pi / 2))
    (b := 2 * Real.pi) (b' := 3 * Real.pi / 2)
    (hcl := flatCurve_closed R0 b 0) (hcl2 := flatLoopAll_closed R0 b)
    (flatCurve_periodic R0 b 0) (flatVel_periodic R0 b 0) (by ring) (by ring) hne
  have hadd := gaussLinking_mkCore_add
    (X := flatCurve R0 b 0) (X' := flatVel R0 b 0)
    (hd := hasDerivAt_flatCurve R0 b 0) (hc := continuous_flatVel R0 b 0)
    (Y := merid3 (R0 * (1 + b)) ε 0 (-1)) (Y' := meridVel3 ε 0 (-1))
    (he := hasDerivAt_merid3 _ ε _ _) (hc' := continuous_meridVel3 ε _ _) (c := 0) (d := 1)
    (hcl' := merid3_closed _ ε _ _) (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (e := 3 * Real.pi / 2) (hab := flatLoopA_closed R0 b) (hbe := flatLoopB_closed R0 b)
    (hae := flatLoopAll_closed R0 b) hne
  exact hshift.trans hadd

theorem mem_Icc_affine {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * s ∈ Icc a b :=
  ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

theorem gaussLinking_of_tangent_zero {C : Core} (D : Core) (hC : ∀ s, C.tangent s = 0) :
    gaussLinking C D = 0 := by
  unfold gaussLinking coreKernel
  simp [hC, gaussKernel_zero_left]

/-! ### The inner loop contracts to a point (M5, inner circle) -/

/-- Homothety of the planar curve about the crossing point `Q = (-R0, 0, 0)`. -/
def contractCurve (R0 b μ t : ℝ) : Space :=
  vec3 (-R0 + (1 - μ) * (flatX R0 b t + R0)) ((1 - μ) * flatY R0 b t) 0

def contractVel (R0 b μ t : ℝ) : Space :=
  vec3 ((1 - μ) * flatDX R0 b t) ((1 - μ) * flatDY R0 b t) 0

theorem hasDerivAt_contractCurve (R0 b μ t : ℝ) :
    HasDerivAt (contractCurve R0 b μ) (contractVel R0 b μ t) t := by
  refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const t 0)
  · exact (((hasDerivAt_flatX R0 b t).add_const R0).const_mul (1 - μ)).const_add (-R0)
  · exact (hasDerivAt_flatY R0 b t).const_mul (1 - μ)

theorem continuous_contractVel (R0 b μ : ℝ) : Continuous (contractVel R0 b μ) := by
  unfold contractVel flatDX flatDY
  exact continuous_vec3 (by fun_prop) (by fun_prop) continuous_const

theorem contDiff_contractCurve (R0 b : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ => contractCurve R0 b q.1 q.2) := by
  unfold contractCurve flatX flatY
  exact contDiff_vec3 (by fun_prop) (by fun_prop) contDiff_const

theorem contractCurve_zero (R0 b t : ℝ) : contractCurve R0 b 0 t = flatCurve R0 b 0 t := by
  unfold contractCurve flatCurve
  congr 1 <;> ring

theorem contractVel_zero (R0 b t : ℝ) : contractVel R0 b 0 t = flatVel R0 b 0 t := by
  unfold contractVel flatVel
  congr 1 <;> ring

theorem contractCurve_one (R0 b t : ℝ) : contractCurve R0 b 1 t = vec3 (-R0) 0 0 := by
  unfold contractCurve
  congr 1 <;> ring

theorem contractVel_one (R0 b t : ℝ) : contractVel R0 b 1 t = 0 := by
  unfold contractVel
  rw [← vec3_zero]
  congr 1 <;> ring

theorem contractCurve_odd (R0 b μ : ℝ) (k : ℤ) :
    contractCurve R0 b μ (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) = vec3 (-R0) 0 0 := by
  obtain ⟨hx, hy⟩ := flat_odd_half_pi R0 b k
  unfold contractCurve
  rw [hx, hy]
  congr 1 <;> ring

theorem contractCurve_closed (R0 b μ : ℝ) :
    contractCurve R0 b μ (Real.pi / 2) = contractCurve R0 b μ (3 * Real.pi / 2) := by
  have h1 : contractCurve R0 b μ (Real.pi / 2) = vec3 (-R0) 0 0 := by
    rw [half_pi_eq]; exact contractCurve_odd R0 b μ 0
  have h2 : contractCurve R0 b μ (3 * Real.pi / 2) = vec3 (-R0) 0 0 := by
    rw [three_half_pi_eq]; exact contractCurve_odd R0 b μ 1
  rw [h1, h2]

/-- Lower end of the admissible contraction parameters. -/
def contractLo (R0 b ε : ℝ) : ℝ := 1 - (R0 * (2 + b) - ε) / (R0 * (2 - b))

theorem contractLo_cond {R0 b ε μ : ℝ} (hR0 : 0 < R0) (hb1 : b < 1)
    (hμ : contractLo R0 b ε < μ) : (1 - μ) * (R0 * (2 - b)) < R0 * (2 + b) - ε := by
  have hD : 0 < R0 * (2 - b) := mul_pos hR0 (by linarith)
  unfold contractLo at hμ
  have h : 1 - μ < (R0 * (2 + b) - ε) / (R0 * (2 - b)) := by linarith
  exact (lt_div_iff₀ hD).mp h

theorem contractLo_neg {R0 b ε : ℝ} (hR0 : 0 < R0) (hb1 : b < 1) (hε2 : ε < 2 * b * R0) :
    contractLo R0 b ε < 0 := by
  have hD : 0 < R0 * (2 - b) := mul_pos hR0 (by linarith)
  unfold contractLo
  have : 1 < (R0 * (2 + b) - ε) / (R0 * (2 - b)) := by
    rw [lt_div_iff₀ hD]
    nlinarith
  linarith

theorem contractLo_lt_one {R0 b ε : ℝ} (hR0 : 0 < R0) (hb1 : b < 1) (hε : ε < 2 * b * R0)
    (hb0 : 0 < b) : contractLo R0 b ε < 1 := by
  have hD : 0 < R0 * (2 - b) := mul_pos hR0 (by linarith)
  unfold contractLo
  have : 0 < (R0 * (2 + b) - ε) / (R0 * (2 - b)) := by
    apply div_pos _ hD
    nlinarith
  linarith

theorem contract_ne_meridEz {R0 b ε μ τ σ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) (hμ : (1 - μ) * (R0 * (2 - b)) < R0 * (2 + b) - ε)
    (hτ : τ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2)) :
    contractCurve R0 b μ τ ≠ merid3 (R0 * (1 + b)) ε 0 (-1) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [contractCurve, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hsin : Real.sin φ = 0 := by
    have : ε * (-1) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; nlinarith
    · exact h
  have hcos : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hbR : 0 < b * R0 := mul_pos hb0 hR0
  -- the axis value `-R0` is never on the meridian
  have hQ : -R0 ≠ R0 * (1 + b) + ε * Real.cos φ := by
    rcases hcos with hc | hc <;> rw [hc] <;> intro hne <;> nlinarith
  by_cases hμ1 : μ = 1
  · apply hQ
    rw [hμ1] at hx
    linarith
  · have hμ' : (1 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
    have hyz : flatY R0 b τ = 0 := by
      have : (1 - μ) * flatY R0 b τ = 0 := by
        rw [hy]; ring
      exact (mul_eq_zero.mp this).resolve_left hμ'
    have hr : 0 < 1 + b * Real.cos (3 * τ) :=
      ruban_radius_factor_pos (b := b) (t := τ) (abs_lt.mpr ⟨by linarith, hb1⟩)
    have hs2 : Real.sin (2 * τ) = 0 := by
      have : R0 * ((1 + b * Real.cos (3 * τ)) * Real.sin (2 * τ)) = 0 := hyz
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hR0.ne'
      · exact (mul_eq_zero.mp h).resolve_left hr.ne'
    rcases sin_two_zero_loopB hs2 hτ.1 hτ.2 with hτ' | hτ' | hτ'
    · apply hQ
      have := (flat_odd_half_pi R0 b 0).1
      rw [← half_pi_eq] at this
      rw [hτ'] at hx
      rw [this] at hx
      linarith
    · have hxπ := (flat_pi_pt R0 b).1
      rw [hτ', hxπ] at hx
      rcases hcos with hc | hc <;> rw [hc] at hx <;> nlinarith
    · apply hQ
      have := (flat_odd_half_pi R0 b 1).1
      rw [← three_half_pi_eq] at this
      rw [hτ'] at hx
      rw [this] at hx
      linarith

/-- The inner loop of the planar curve links the tilted meridian zero times: it is contracted
to the point `(-R0, 0, 0)` by T013, and a constant loop has vanishing tangent. -/
theorem flatLoopB_linking_eq_zero {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) :
    gaussLinking (flatLoopB R0 b) (rubanMeridianEz R0 b ε) = 0 := by
  have h := gaussLinking_eq_of_family (a := Real.pi / 2) (b := 3 * Real.pi / 2) (c := 0) (d := 1)
    (Φ := fun μ => contractCurve R0 b μ) (Φ' := fun μ => contractVel R0 b μ)
    (Ψ := fun _ => merid3 (R0 * (1 + b)) ε 0 (-1)) (Ψ' := fun _ => meridVel3 ε 0 (-1))
    (hd := fun μ t => hasDerivAt_contractCurve R0 b μ t)
    (hc := fun μ => continuous_contractVel R0 b μ)
    (he := fun _ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun _ => continuous_meridVel3 ε _ _)
    (hcl := fun μ => contractCurve_closed R0 b μ)
    (hcl' := fun _ => merid3_closed _ ε _ _)
    (contDiff_contractCurve R0 b) (contDiff_merid3_fixed (R0 * (1 + b)) ε 0 (-1))
    (times := Ioi (contractLo R0 b ε)) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun μ hμ s hs t _ =>
      contract_ne_meridEz hR0 hb0 hb1 hε hε2 (contractLo_cond hR0 hb1 hμ)
        (mem_Icc_affine (by linarith [Real.pi_pos]) hs))
    (μ₀ := 0) (μ₁ := 1)
    (show (0 : ℝ) ∈ Ioi (contractLo R0 b ε) from contractLo_neg hR0 hb1 hε2)
    (show (1 : ℝ) ∈ Ioi (contractLo R0 b ε) from contractLo_lt_one hR0 hb1 hε2 hb0)
  have hOne : gaussLinking
      (mkCore (contractCurve R0 b 1) (contractVel R0 b 1) (hasDerivAt_contractCurve R0 b 1)
        (continuous_contractVel R0 b 1) (Real.pi / 2) (3 * Real.pi / 2)
        (contractCurve_closed R0 b 1)) (rubanMeridianEz R0 b ε) = 0 := by
    apply gaussLinking_of_tangent_zero
    intro s
    simp [contractVel_one]
  have hZero : gaussLinking
      (mkCore (contractCurve R0 b 0) (contractVel R0 b 0) (hasDerivAt_contractCurve R0 b 0)
        (continuous_contractVel R0 b 0) (Real.pi / 2) (3 * Real.pi / 2)
        (contractCurve_closed R0 b 0)) (rubanMeridianEz R0 b ε) =
      gaussLinking (flatLoopB R0 b) (rubanMeridianEz R0 b ε) := by
    refine gaussLinking_congr ?_ ?_ rfl rfl
    · funext s
      simp only [mkCore_position, flatLoopB, contractCurve_zero]
    · funext s
      simp only [mkCore_tangent, flatLoopB, contractVel_zero]
  exact hZero.symm.trans (h.symm.trans hOne)

/-! ### Circle versus meridian: reduction to the actual Hopf pair (M5, outer circle) -/

/-- Circle in the `xy`-plane, traversed once for `t ∈ [-π/2, π/2]`. -/
def circ (c r t : ℝ) : Space := vec3 (c + r * Real.cos (2 * t)) (r * Real.sin (2 * t)) 0

def circVel (_c r t : ℝ) : Space :=
  vec3 (r * (-Real.sin (2 * t) * 2)) (r * (Real.cos (2 * t) * 2)) 0

theorem hasDerivAt_circ (c r t : ℝ) : HasDerivAt (circ c r) (circVel c r t) t := by
  refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const t 0)
  · exact ((hasDerivAt_cos_mul 2 t).const_mul r).const_add c
  · exact (hasDerivAt_sin_mul 2 t).const_mul r

theorem continuous_circVel (c r : ℝ) : Continuous (circVel c r) := by
  unfold circVel
  exact continuous_vec3 (by fun_prop) (by fun_prop) continuous_const

theorem circ_closed (c r : ℝ) : circ c r (-(Real.pi / 2)) = circ c r (Real.pi / 2) := by
  have h1 : Real.cos (2 * -(Real.pi / 2)) = -1 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
  have h2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have h3 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  have h4 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  simp only [circ, h1, h2, h3, h4]

/-- The circle loop as a core. -/
def circCore (c r : ℝ) : Core :=
  mkCore (circ c r) (circVel c r) (hasDerivAt_circ c r) (continuous_circVel c r)
    (-(Real.pi / 2)) (Real.pi / 2) (circ_closed c r)

theorem circ_ne_merid {c r : ℝ} (hr : 0 < r) (τ σ : ℝ) :
    circ c r τ ≠ merid3 (c + r) r 0 (-1) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [circ, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hsin : Real.sin φ = 0 := by
    have : r * (-1) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; nlinarith
    · exact h
  have hs2 : Real.sin (2 * τ) = 0 := by
    have : r * Real.sin (2 * τ) = 0 := by rw [hy]; ring
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  have hcφ : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hcτ : Real.cos (2 * τ) = 1 ∨ Real.cos (2 * τ) = -1 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * τ)
    rw [hs2] at hsc
    have : (Real.cos (2 * τ) - 1) * (Real.cos (2 * τ) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hxx : r * Real.cos (2 * τ) = r + r * Real.cos φ := by linarith
  rcases hcτ with h1 | h1 <;> rcases hcφ with h2 | h2 <;> rw [h1, h2] at hxx <;> nlinarith

theorem hopfCTangent_add_one (s : ℝ) : Hopf.hopfCTangent (s + 1) = Hopf.hopfCTangent s := by
  simp only [Hopf.hopfCTangent, show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hopfDTangent_add_one (s : ℝ) : Hopf.hopfDTangent (s + 1) = Hopf.hopfDTangent s := by
  simp only [Hopf.hopfDTangent, show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The kernel of the actual Hopf pair (`gk` form), integrated over the second variable. -/
def hopfK (s u : ℝ) : ℝ :=
  gk Hopf.hopfC Hopf.hopfCTangent Hopf.hopfD Hopf.hopfDTangent s u

theorem hopfC_closed' : Hopf.hopfC 0 = Hopf.hopfC 1 := by
  simpa using (Hopf.hopfC_add_one 0).symm

theorem hopfD_closed' : Hopf.hopfD 0 = Hopf.hopfD 1 := by
  simpa using (Hopf.hopfD_add_one 0).symm

/-- The actual Hopf pair as `mkCore`s: its Gauss integral is `-1` (`hopf_linking_eq_neg_one`). -/
theorem hopf_double_integral :
    (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, hopfK s u) = -1 := by
  have hC : Continuous Hopf.hopfCTangent := Hopf.hopfCoreC.continuous_tangent
  have hD : Continuous Hopf.hopfDTangent := Hopf.hopfCoreD.continuous_tangent
  have hEq : gaussLinking Hopf.hopfCoreC Hopf.hopfCoreD =
      gaussLinking
        (mkCore Hopf.hopfC Hopf.hopfCTangent Hopf.hopfC_hasDerivAt hC 0 1 hopfC_closed')
        (mkCore Hopf.hopfD Hopf.hopfDTangent Hopf.hopfD_hasDerivAt hD 0 1 hopfD_closed') := by
    refine gaussLinking_congr ?_ ?_ ?_ ?_ <;> funext s <;> simp [Hopf.hopfCoreC, Hopf.hopfCoreD, mkCore_position, mkCore_tangent]
  rw [← Hopf.hopf_linking_eq_neg_one, hEq,
    gaussLinking_mkCore (fun s _ t _ => by
      intro h
      exact Hopf.hopfDiff_ne_zero (0 + (1 - 0) * s) (0 + (1 - 0) * t) (sub_eq_zero.mpr h.symm))]
  rfl

/-- Vector identities: the circle and the meridian are the translate/dilate of the Hopf pair. -/
theorem circ_eq (c r τ : ℝ) :
    circ c r τ = c • Hopf.e0 + r • Hopf.hopfC (τ / Real.pi) := by
  have h : 2 * Real.pi * (τ / Real.pi) = 2 * τ := by field_simp
  apply space_ext_coords <;> simp [circ, Hopf.e0, h]

theorem circVel_eq (c r τ : ℝ) :
    circVel c r τ = (1 / Real.pi) • (r • Hopf.hopfCTangent (τ / Real.pi)) := by
  have h : 2 * Real.pi * (τ / Real.pi) = 2 * τ := by field_simp
  apply space_ext_coords <;> simp [circVel, h] <;> field_simp

theorem merid_eq (c r σ : ℝ) :
    merid3 (c + r) r 0 (-1) σ = c • Hopf.e0 + r • Hopf.hopfD (-σ) := by
  apply space_ext_coords
  · simp [merid3, Hopf.e0]; ring
  · simp [merid3, Hopf.e0]
  · simp [merid3, Hopf.e0]

theorem meridVel_eq (r σ : ℝ) :
    meridVel3 r 0 (-1) σ = (-1 : ℝ) • (r • Hopf.hopfDTangent (-σ)) := by
  apply space_ext_coords <;> simp [meridVel3]

theorem gk_circ_merid (c r : ℝ) (hr : 0 < r) (τ σ : ℝ) :
    gk (circ c r) (circVel c r) (merid3 (c + r) r 0 (-1)) (meridVel3 r 0 (-1)) τ σ =
      (1 / Real.pi) * (-1) * hopfK (τ / Real.pi) (-σ) := by
  unfold gk hopfK
  rw [circ_eq, circVel_eq, merid_eq, meridVel_eq, gaussKernel_smul_both,
    gaussKernel_affine (c • Hopf.e0) hr]
  rfl

/-- The outer circle links the (reversed) Hopf meridian once: this is the Gauss integral of
the actual Hopf pair, `hopf_linking_eq_neg_one`, with one orientation reversed. -/
theorem circCore_meridian_linking_eq_one {c r : ℝ} (hr : 0 < r) :
    gaussLinking (circCore c r) (meridCore (c + r) r 0 (-1)) = 1 := by
  unfold circCore meridCore
  rw [gaussLinking_mkCore (fun s _ t _ => circ_ne_merid hr _ _)]
  simp_rw [gk_circ_merid c r hr]
  -- inner integral: reflect and shift the periodic variable
  have hpers : ∀ s, Function.Periodic (fun u => hopfK s u) 1 := by
    intro s u
    simp only [hopfK, gk, Hopf.hopfD_add_one, hopfDTangent_add_one]
  have hperc : Function.Periodic (fun s => ∫ u in (0 : ℝ)..1, hopfK s u) 1 := by
    intro s
    simp only [hopfK, gk, Hopf.hopfC_add_one, hopfCTangent_add_one]
  have hinner : ∀ s, (∫ σ in (0 : ℝ)..1, hopfK s (-σ)) = ∫ u in (0 : ℝ)..1, hopfK s u := by
    intro s
    rw [intervalIntegral.integral_comp_neg (fun u => hopfK s u)]
    have := (hpers s).intervalIntegral_add_eq (-1) 0
    simpa using this
  simp_rw [intervalIntegral.integral_const_mul, hinner]
  have hdiv := intervalIntegral.integral_comp_div (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun s => ∫ u in (0 : ℝ)..1, hopfK s u) Real.pi_pos.ne'
  have hrange : (-(Real.pi / 2)) / Real.pi = -(1 / 2) ∧ (Real.pi / 2) / Real.pi = 1 / 2 := by
    constructor <;> field_simp
  rw [hrange.1, hrange.2] at hdiv
  rw [hdiv]
  have hshift := hperc.intervalIntegral_add_eq (-(1 / 2)) 0
  have : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [this, zero_add] at hshift
  rw [hshift, hopf_double_integral]
  simp only [smul_eq_mul]
  field_simp

/-! ### The outer loop deforms to a circle through the crossing points (M4/M5) -/

/-- Centre `bR0/2` and radius `R0 (1 + b/2)` of the outer circle through `(R0(1+b),0,0)` and
`(-R0,0,0)`. -/
def outerC (R0 b : ℝ) : ℝ := b * R0 / 2
def outerR (R0 b : ℝ) : ℝ := R0 * (1 + b / 2)

theorem outerC_add_outerR (R0 b : ℝ) : outerC R0 b + outerR R0 b = R0 * (1 + b) := by
  unfold outerC outerR; ring

theorem outerC_sub_outerR (R0 b : ℝ) : outerC R0 b - outerR R0 b = -R0 := by
  unfold outerC outerR; ring

theorem outerR_pos {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) : 0 < outerR R0 b := by
  unfold outerR; positivity

/-- Straight-line homotopy from the planar centerline (`μ = 0`) to the outer circle (`μ = 1`),
in the common parameter `t` (both have `y = ρ sin 2t` with `ρ > 0`). -/
def homA (R0 b μ t : ℝ) : Space :=
  vec3 ((1 - μ) * flatX R0 b t + μ * (outerC R0 b + outerR R0 b * Real.cos (2 * t)))
    ((1 - μ) * flatY R0 b t + μ * (outerR R0 b * Real.sin (2 * t))) 0

def homAVel (R0 b μ t : ℝ) : Space :=
  vec3 ((1 - μ) * flatDX R0 b t + μ * (outerR R0 b * (-Real.sin (2 * t) * 2)))
    ((1 - μ) * flatDY R0 b t + μ * (outerR R0 b * (Real.cos (2 * t) * 2))) 0

theorem hasDerivAt_homA (R0 b μ t : ℝ) : HasDerivAt (homA R0 b μ) (homAVel R0 b μ t) t := by
  refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const t 0)
  · exact ((hasDerivAt_flatX R0 b t).const_mul (1 - μ)).add
      ((((hasDerivAt_cos_mul 2 t).const_mul (outerR R0 b)).const_add (outerC R0 b)).const_mul μ)
  · exact ((hasDerivAt_flatY R0 b t).const_mul (1 - μ)).add
      (((hasDerivAt_sin_mul 2 t).const_mul (outerR R0 b)).const_mul μ)

theorem continuous_homAVel (R0 b μ : ℝ) : Continuous (homAVel R0 b μ) := by
  unfold homAVel flatDX flatDY
  exact continuous_vec3 (by fun_prop) (by fun_prop) continuous_const

theorem contDiff_homA (R0 b : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ => homA R0 b q.1 q.2) := by
  unfold homA flatX flatY outerC outerR
  exact contDiff_vec3 (by fun_prop) (by fun_prop) contDiff_const

theorem homA_zero (R0 b t : ℝ) : homA R0 b 0 t = flatCurve R0 b 0 t := by
  unfold homA flatCurve
  congr 1 <;> ring

theorem homAVel_zero (R0 b t : ℝ) : homAVel R0 b 0 t = flatVel R0 b 0 t := by
  unfold homAVel flatVel
  congr 1 <;> ring

theorem homA_one (R0 b t : ℝ) : homA R0 b 1 t = circ (outerC R0 b) (outerR R0 b) t := by
  unfold homA circ
  congr 1 <;> ring

theorem homAVel_one (R0 b t : ℝ) :
    homAVel R0 b 1 t = circVel (outerC R0 b) (outerR R0 b) t := by
  unfold homAVel circVel
  congr 1 <;> ring

theorem homA_odd (R0 b μ : ℝ) (k : ℤ) :
    homA R0 b μ (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) = vec3 (-R0) 0 0 := by
  obtain ⟨hx, hy⟩ := flat_odd_half_pi R0 b k
  unfold homA
  rw [hx, hy, cos_two_mul_odd_half_pi, sin_two_mul_odd_half_pi]
  have := outerC_sub_outerR R0 b
  congr 1
  · linear_combination μ * this
  · ring

theorem homA_zero_pt (R0 b μ : ℝ) : homA R0 b μ 0 = vec3 (R0 * (1 + b)) 0 0 := by
  obtain ⟨hx, hy⟩ := flat_zero_pt R0 b
  unfold homA
  rw [hx, hy]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  have := outerC_add_outerR R0 b
  congr 1
  · linear_combination μ * this
  · ring

theorem homA_closed (R0 b μ : ℝ) :
    homA R0 b μ (-(Real.pi / 2)) = homA R0 b μ (Real.pi / 2) := by
  have h1 : homA R0 b μ (-(Real.pi / 2)) = vec3 (-R0) 0 0 := by
    rw [neg_half_pi_eq]; exact homA_odd R0 b μ (-1)
  have h2 : homA R0 b μ (Real.pi / 2) = vec3 (-R0) 0 0 := by
    rw [half_pi_eq]; exact homA_odd R0 b μ 0
  rw [h1, h2]

/-- `μ`-range for the loop homotopy: `ρ_μ > 0` throughout. -/
def homAKappa (b : ℝ) : ℝ := (1 - b) / 2

theorem homA_rho_pos {b μ c : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hμ0 : -homAKappa b < μ) (hμ1 : μ < 1 + homAKappa b) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    0 < (1 - μ) * (1 + b * c) + μ * (1 + b / 2) := by
  unfold homAKappa at hμ0 hμ1
  rcases le_or_gt c (1 / 2) with hc | hc
  · have h1 : 0 ≤ (1 + (1 - b) / 2) * (c + 1) := by
      apply mul_nonneg <;> linarith
    have h2 : 0 ≤ (μ + (1 - b) / 2) * (1 / 2 - c) := by
      apply mul_nonneg <;> linarith
    nlinarith [mul_nonneg hb0.le h1, mul_nonneg hb0.le h2]
  · have h1 : 0 ≤ (1 + (1 - b) / 2 - μ) * (c - 1 / 2) := by
      apply mul_nonneg <;> linarith
    nlinarith [mul_nonneg hb0.le h1, mul_nonneg hb0.le (sub_nonneg.mpr hc2)]

theorem homA_ne_meridEz {R0 b ε μ τ σ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) (hμ0 : -homAKappa b < μ) (hμ1 : μ < 1 + homAKappa b)
    (hτ : τ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    homA R0 b μ τ ≠ merid3 (R0 * (1 + b)) ε 0 (-1) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [homA, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hsin : Real.sin φ = 0 := by
    have : ε * (-1) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; nlinarith
    · exact h
  have hcos : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hbR : 0 < b * R0 := mul_pos hb0 hR0
  have hρ := homA_rho_pos hb0 hb1 hμ0 hμ1 (Real.neg_one_le_cos (3 * τ)) (Real.cos_le_one _)
  have hyz : R0 * (((1 - μ) * (1 + b * Real.cos (3 * τ)) + μ * (1 + b / 2)) *
      Real.sin (2 * τ)) = 0 := by
    have : (1 - μ) * flatY R0 b τ + μ * (outerR R0 b * Real.sin (2 * τ)) = 0 := by
      rw [hy]; ring
    unfold flatY outerR at this
    linear_combination this
  have hs2 : Real.sin (2 * τ) = 0 := by
    rcases mul_eq_zero.mp hyz with h | h
    · exact absurd h hR0.ne'
    · exact (mul_eq_zero.mp h).resolve_left hρ.ne'
  have hQ : -R0 ≠ R0 * (1 + b) + ε * Real.cos φ := by
    rcases hcos with hc | hc <;> rw [hc] <;> intro hne <;> nlinarith
  have hP : R0 * (1 + b) ≠ R0 * (1 + b) + ε * Real.cos φ := by
    rcases hcos with hc | hc <;> rw [hc] <;> intro hne <;> nlinarith
  rcases sin_two_zero_loopA hs2 hτ.1 hτ.2 with hτ' | hτ' | hτ'
  · apply hQ
    have := homA_closed R0 b μ
    rw [hτ', this, half_pi_eq, homA_odd] at h
    have hh := congrArg (fun v : Space => v 0) h
    simpa [merid3] using hh
  · apply hP
    rw [hτ', homA_zero_pt] at h
    have hh := congrArg (fun v : Space => v 0) h
    simpa [merid3] using hh
  · apply hQ
    rw [hτ', half_pi_eq, homA_odd] at h
    have hh := congrArg (fun v : Space => v 0) h
    simpa [merid3] using hh

theorem homA_family_linking {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) :
    gaussLinking (flatLoopA R0 b) (rubanMeridianEz R0 b ε) =
      gaussLinking (circCore (outerC R0 b) (outerR R0 b)) (rubanMeridianEz R0 b ε) := by
  have hκ : 0 < homAKappa b := by unfold homAKappa; linarith
  have h := gaussLinking_eq_of_family (a := -(Real.pi / 2)) (b := Real.pi / 2) (c := 0) (d := 1)
    (Φ := fun μ => homA R0 b μ) (Φ' := fun μ => homAVel R0 b μ)
    (Ψ := fun _ => merid3 (R0 * (1 + b)) ε 0 (-1)) (Ψ' := fun _ => meridVel3 ε 0 (-1))
    (hd := fun μ t => hasDerivAt_homA R0 b μ t)
    (hc := fun μ => continuous_homAVel R0 b μ)
    (he := fun _ σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun _ => continuous_meridVel3 ε _ _)
    (hcl := fun μ => homA_closed R0 b μ)
    (hcl' := fun _ => merid3_closed _ ε _ _)
    (contDiff_homA R0 b) (contDiff_merid3_fixed (R0 * (1 + b)) ε 0 (-1))
    (times := Ioo (-homAKappa b) (1 + homAKappa b)) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun μ hμ s hs t _ =>
      homA_ne_meridEz hR0 hb0 hb1 hε hε2 hμ.1 hμ.2
        (mem_Icc_affine (by linarith [Real.pi_pos]) hs))
    (μ₀ := 0) (μ₁ := 1)
    (show (0 : ℝ) ∈ Ioo (-homAKappa b) (1 + homAKappa b) from ⟨by linarith, by linarith⟩)
    (show (1 : ℝ) ∈ Ioo (-homAKappa b) (1 + homAKappa b) from ⟨by linarith, by linarith⟩)
  have hOne : gaussLinking
      (mkCore (homA R0 b 1) (homAVel R0 b 1) (hasDerivAt_homA R0 b 1)
        (continuous_homAVel R0 b 1) (-(Real.pi / 2)) (Real.pi / 2) (homA_closed R0 b 1))
      (rubanMeridianEz R0 b ε) =
      gaussLinking (circCore (outerC R0 b) (outerR R0 b)) (rubanMeridianEz R0 b ε) := by
    refine gaussLinking_congr ?_ ?_ rfl rfl
    · funext s
      simp only [mkCore_position, circCore, homA_one]
    · funext s
      simp only [mkCore_tangent, circCore, homAVel_one]
  have hZero : gaussLinking
      (mkCore (homA R0 b 0) (homAVel R0 b 0) (hasDerivAt_homA R0 b 0)
        (continuous_homAVel R0 b 0) (-(Real.pi / 2)) (Real.pi / 2) (homA_closed R0 b 0))
      (rubanMeridianEz R0 b ε) = gaussLinking (flatLoopA R0 b) (rubanMeridianEz R0 b ε) := by
    refine gaussLinking_congr ?_ ?_ rfl rfl
    · funext s
      simp only [mkCore_position, flatLoopA, homA_zero]
    · funext s
      simp only [mkCore_tangent, flatLoopA, homAVel_zero]
  exact hZero.symm.trans (h.symm.trans hOne)

/-! ### Width of the meridian around the outer circle -/

theorem circ_ne_merid_width {c r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε2 : ε < 2 * r)
    (τ σ : ℝ) : circ c r τ ≠ merid3 (c + r) ε 0 (-1) σ := by
  intro h
  have hx := congrArg (fun v : Space => v 0) h
  have hy := congrArg (fun v : Space => v 1) h
  have hz := congrArg (fun v : Space => v 2) h
  simp only [circ, merid3, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hx hy hz
  set φ := 2 * Real.pi * σ
  have hsin : Real.sin φ = 0 := by
    have : ε * (-1) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; nlinarith
    · exact h
  have hs2 : Real.sin (2 * τ) = 0 := by
    have : r * Real.sin (2 * τ) = 0 := by rw [hy]; ring
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  have hcφ : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsc
    have : (Real.cos φ - 1) * (Real.cos φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hcτ : Real.cos (2 * τ) = 1 ∨ Real.cos (2 * τ) = -1 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * τ)
    rw [hs2] at hsc
    have : (Real.cos (2 * τ) - 1) * (Real.cos (2 * τ) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hxx : r * Real.cos (2 * τ) = r + ε * Real.cos φ := by linarith
  rcases hcτ with h1 | h1 <;> rcases hcφ with h2 | h2 <;> rw [h1, h2] at hxx <;> nlinarith

theorem circCore_width_invariant {c r ε₁ ε₂ : ℝ} (hr : 0 < r) (h₁ : ε₁ ∈ Ioo 0 (2 * r))
    (h₂ : ε₂ ∈ Ioo 0 (2 * r)) :
    gaussLinking (circCore c r) (meridCore (c + r) ε₂ 0 (-1)) =
      gaussLinking (circCore c r) (meridCore (c + r) ε₁ 0 (-1)) :=
  gaussLinking_eq_of_family (a := -(Real.pi / 2)) (b := Real.pi / 2) (c := 0) (d := 1)
    (Φ := fun _ => circ c r) (Φ' := fun _ => circVel c r)
    (Ψ := fun ε => merid3 (c + r) ε 0 (-1)) (Ψ' := fun ε => meridVel3 ε 0 (-1))
    (hd := fun _ t => hasDerivAt_circ c r t)
    (hc := fun _ => continuous_circVel c r)
    (he := fun ε σ => hasDerivAt_merid3 _ ε _ _ σ)
    (hc' := fun ε => continuous_meridVel3 ε _ _)
    (hcl := fun _ => circ_closed c r)
    (hcl' := fun ε => merid3_closed _ ε _ _)
    (by
      have : ContDiff ℝ 2 (fun q : ℝ × ℝ => circ c r q.2) := by
        unfold circ; exact contDiff_vec3 (by fun_prop) (by fun_prop) contDiff_const
      exact this)
    (contDiff_merid3 (c + r) 0 (-1))
    (times := Ioo 0 (2 * r)) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun ε hε s _ t _ => circ_ne_merid_width hr hε.1 hε.2 _ _) h₁ h₂

theorem circCore_meridian_linking_width {c r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Ioo 0 (2 * r)) :
    gaussLinking (circCore c r) (meridCore (c + r) ε 0 (-1)) = 1 :=
  (circCore_width_invariant (c := c) (r := r) (ε₁ := r) (ε₂ := ε) hr ⟨hr, by linarith⟩ hε).trans
    (circCore_meridian_linking_eq_one hr)

/-! ### Planar curve versus the tilted meridian, and the endpoint -/

/-- The planar (flattened) Ruban centerline links the `xz`-plane meridian exactly once:
inner loop `0` (contraction), outer loop `1` (circle, then the Hopf pair). -/
theorem flat0_meridEz_linking_eq_one {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hε2 : ε < 2 * b * R0) :
    gaussLinking (flatCore R0 b 0) (rubanMeridianEz R0 b ε) = 1 := by
  rw [flat0_linking_split hR0 hb0 hb1 hε hε2, flatLoopB_linking_eq_zero hR0 hb0 hb1 hε hε2,
    add_zero, homA_family_linking hR0 hb0 hb1 hε hε2]
  have hpx : R0 * (1 + b) = outerC R0 b + outerR R0 b := (outerC_add_outerR R0 b).symm
  have hw : ε ∈ Ioo 0 (2 * outerR R0 b) := ⟨hε, by unfold outerR; nlinarith⟩
  unfold rubanMeridianEz
  rw [hpx]
  exact circCore_meridian_linking_width (outerR_pos hR0 hb0) hw

/-- **S1.5 endpoint.** For the analytic Ruban T(2,3) centerline the Gauss linking number with
its meridian circle `M_ε(φ) = P + ε (cos φ N(0) + sin φ B(0))` (`P = R0(1+b) e_x`,
`N(0) = e_x`, `B(0) = (3b e_y − 2(1+b) e_z)/√(4(1+b)²+9b²)`) equals `1` for every width
`0 < ε < rubanSafeRadius R0 b`. -/
theorem rubanMeridian_linking_eq_one {R0 b ε : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (hεsafe : ε < rubanSafeRadius R0 b) :
    gaussLinking (rubanAngularCore R0 b) (rubanMeridianCore R0 b ε) = 1 := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_flat_gap hR0 hb0 hb1
  set ε0 := min ε (min 1 (δ / 2)) with hε0def
  have hε0pos : 0 < ε0 := lt_min hε (lt_min one_pos (half_pos hδ0))
  have hε0le : ε0 ≤ ε := min_le_left _ _
  have hε0one : ε0 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε0δ : ε0 ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsafe0 : ε0 < rubanSafeRadius R0 b := lt_of_le_of_lt hε0le hεsafe
  have hε0sq : ε0 ^ 2 < δ := by nlinarith
  have h2b : ε0 < 2 * b * R0 := by
    have := rubanSafeRadius_le_half_b (b := b) hR0.le
    nlinarith [mul_pos hb0 hR0]
  calc gaussLinking (rubanAngularCore R0 b) (rubanMeridianCore R0 b ε)
      = gaussLinking (rubanAngularCore R0 b) (rubanMeridianCore R0 b ε0) :=
        rubanMeridian_width_invariant hR0 hb0 hb1 ⟨hε0pos, hsafe0⟩ ⟨hε, hεsafe⟩
    _ = gaussLinking (flatCore R0 b 1) (rubanMeridianCore R0 b ε0) :=
        rubanAngularCore_linking_eq_flat R0 b _
    _ = gaussLinking (flatCore R0 b 0) (rubanMeridianCore R0 b ε0) :=
        (rubanFlatten_linking_eq hR0 hb0 hb1 hε0pos hε0sq hδ).symm
    _ = gaussLinking (flatCore R0 b 0) (rubanMeridianEz R0 b ε0) :=
        (rubanTilt_linking_eq hR0 hb0 hb1 hε0pos h2b).symm
    _ = 1 := flat0_meridEz_linking_eq_one hR0 hb0 hb1 hε0pos h2b

/-- S1.5 status: meridional Gauss linking of the analytic Ruban centerline is closed. -/
def rubanS15Status : String :=
  "S1.5_MERIDIONAL_LINKING_EQ_ONE_CLOSED_PLANAR_HOPF_ROUTE"

theorem rubanS15Status_recorded :
    rubanS15Status = "S1.5_MERIDIONAL_LINKING_EQ_ONE_CLOSED_PLANAR_HOPF_ROUTE" := rfl

end

end SST.FiniteCore
