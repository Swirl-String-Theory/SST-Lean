import SST.FiniteCore.RubanReach
import SST.FiniteCore.RubanStrandProfile
import SST.FiniteCore.TorusMeridionalLinking
import SST.Vorticity.SelfHelicity
import Verification.TorusTubularCertificates

/-!
# Story 03 · Quantitative Torus Tube Geometry for `T(3, 2)` (Even `q = 2`)

Freezes one positive coprime torus knot with **even meridional winding** —
`T(3, 2)` at `R₀ = 1`, `b = 77/500` — and proves **four explicitly separated
quantitative claims** without conflating ribbon width, tubular injectivity,
metric reach, or T015 coherent-tube realization:

1. **Genuine Federer metric reach (`T32_reach_ge_certifiedRadius`):**
   `HasReachAtLeast (torusCenterlineImage 3 2 1 (77/500)) (28077/400000)` —
   every point within distance `28077/400000` of the `T(3, 2)` centerline has a
   **unique nearest point** (`IsUniqueNearestPt`), proved via exact 1D chord bounds,
   double-MVT normal acceleration bounds, periodicity, compactness, and Fermat's
   theorem.
2. **Tubular chart Jacobian & global injectivity (kept separate from metric reach):**
   `cert_T32` (`J > 0` on `closedDisk (28077/400000)`) and `T32_tubularMap_injective`
   (global injectivity on `[0, 2π) × openDisk (28077/400000)`), registered separately
   from `HasReachAtLeast`.
3. **Constructive safe ribbon width & even-`q` T056 self-linking (`T32_woundRibbon_selfLinking_explicit`):**
   Eliminates every existential `∃ a > 0` for `T(3, 2)`:
   - Constructive normal separation `T32_uniform_normal_separation` at explicit
     `ε₀ = 28077/400000`;
   - Constructive even-`q` meridian axial gap `g = 1/8` (`T32_center_circle_gap_explicit`)
     yielding `gaussLinking (torusAngularCore 3 2 1 (77/500)) (torusMeridianCore ... ε) = 1`
     for every `ε ∈ Ioo 0 (1/8)` (`T32_meridian_linking_eq_one_explicit`);
   - All native push-offs, path homotopies (`torusLk_path_homotopy`), and L-path
     splittings (`torusLk_L_path`) verified on the explicit safe width
     `ε ∈ Ioo 0 (28077/400000)`, yielding `(T32_woundRibbon m).selfLinking ε = m - 6`
     for every `m : ℤ` and every `ε ∈ Ioo 0 (28077/400000)` (with zero-linking
     control at `m = 6`).
4. **Concrete `CoherentRibbon` strand tube for T015 (`T32_strandTube_coherentRibbon`,
   `T32_coherentTube_total_helicity`):**
   Constructs a concrete smooth `Tube` on the `T(3, 2)` centerline with transverse
   support radius `aStar = 28077/800000` and atomless planar bump profile
   `T32_strandProfile`, proves `CoherentRibbon` at reference ribbon width
   `aStar / 3 = 28077/2400000`, and discharges T015 to give
   `Helicity.total u region t = Γ² (m - 6)` for any `SelfRealization` without
   existential width or abstract coherence hypotheses (plus `Γ = 0` and `m = 6` controls).

Research verification module only; no new `SST_T…` registry ID is allocated here.
-/

namespace SST.Verification.QuantitativeTorusGeometry

open FiniteCore ThinTube MeasureTheory Set
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

/-! ### 0. Frozen `T(3, 2)` parameters and explicitly separated quantitative radii -/

/-- Frozen positive coprime windings `(p, q) = (3, 2)` (even `q = 2`). -/
def T32_p : ℕ := 3
def T32_q : ℕ := 2
def T32_R0 : ℝ := 1
def T32_b : ℝ := 77 / 500

/-- Explicit axial gap certifying the even-`q` meridian linking homotopy (`ε < 1/8`). -/
def T32_meridianGap : ℝ := 1 / 8

/-- Certified tubular chart radius (`J > 0` on `closedDisk` and injective on `openDisk`). -/
def T32_tubeRadius : ℝ := 28077 / 400000

/-- Certified Federer metric reach lower bound (`HasReachAtLeast` with `IsUniqueNearestPt`). -/
def T32_reachRadius : ℝ := 28077 / 400000

/-- Explicit constructive safe ribbon width for `T(3, 2)` push-offs and homotopies. -/
def T32_safeRibbonWidth : ℝ := 28077 / 400000

/-- Concrete transverse support radius `aStar = a / 2` for the T015 coherent strand tube. -/
def T32_supportRadius : ℝ := 28077 / 800000

/-- Concrete reference ribbon width `aStar / 3` used inside `CoherentRibbon`. -/
def T32_coherentRibbonWidth : ℝ := 28077 / 2400000

theorem T32_coprime : Nat.Coprime T32_p T32_q := by decide
theorem T32_p_ne_zero : T32_p ≠ 0 := by decide
theorem T32_q_ne_zero : T32_q ≠ 0 := by decide
theorem T32_q_even : Even T32_q := ⟨1, rfl⟩

/-- Explicit ordering of the separate quantitative radii for `T(3, 2)`. -/
theorem T32_radii_hierarchy :
    0 < T32_coherentRibbonWidth ∧
    T32_coherentRibbonWidth < T32_supportRadius ∧
    T32_supportRadius < T32_tubeRadius ∧
    T32_safeRibbonWidth = T32_reachRadius ∧
    T32_safeRibbonWidth < T32_meridianGap ∧
    T32_meridianGap < T32_R0 * (1 - T32_b) := by
  unfold T32_coherentRibbonWidth T32_supportRadius T32_tubeRadius
    T32_safeRibbonWidth T32_reachRadius T32_meridianGap T32_R0 T32_b
  norm_num

/-- Image set of the `(p, q)` torus centerline in `ℝ³`. -/
def torusCenterlineImage (p q R0 b : ℝ) : Set E :=
  Set.range (torusCenterline p q R0 b)

private theorem T32_centerline_periodic :
    Function.Periodic (torusCenterline 3 2 T32_R0 T32_b) (2 * Real.pi) := by
  simpa using torusCenterline_periodic 3 2 T32_R0 T32_b

private theorem T32_normal_periodic :
    Function.Periodic (torusNativeNormal 3 2) (2 * Real.pi) := by
  simpa using torusNativeNormal_periodic 3 2

private theorem T32_binormal_periodic :
    Function.Periodic (torusNativeBinormal 3 2 T32_R0 T32_b) (2 * Real.pi) := by
  simpa using torusBinormal_periodic 3 2 T32_R0 T32_b

private theorem core_eq_of_position_tangent {C D : Core}
    (hpos : C.position = D.position) (htan : C.tangent = D.tangent) : C = D := by
  cases C; cases D; simp only [Core.mk.injEq]; exact ⟨hpos, htan⟩

/-- Frozen `T(3, 2)` wound ribbon `torusWoundRibbon` for integer winding `m`. -/
def T32_woundRibbon (m : ℤ) : Ribbon :=
  torusWoundRibbon T32_coprime T32_q_ne_zero (R0 := T32_R0) (b := T32_b)
    (by norm_num [T32_R0]) (by norm_num [T32_b])
    (by rw [abs_of_pos (by norm_num [T32_b])]; norm_num [T32_b]) m

/-! ### 1. Exact 1D chord lower bounds (far and near) for `T(3, 2)` -/

/-- Far-region 1D chord lower bound for `T(3, 2)`: for every `Δ ∈ [1/20, π/2]`,
the chord expression `4 ((1 - b)² sin²(3Δ) + b² sin²(2Δ))` exceeds `(2 · T32_reachRadius)²`. -/
theorem T32_far_chord_trig_ge {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (1 / 20 : ℝ) (Real.pi / 2)) :
    (2 * T32_reachRadius) ^ 2 ≤
      4 * T32_R0 ^ 2 * ((1 - T32_b) ^ 2 * Real.sin (3 * Δ) ^ 2 +
        T32_b ^ 2 * Real.sin (2 * Δ) ^ 2) := by
  unfold T32_reachRadius T32_R0 T32_b
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  by_cases h1 : Δ ≤ Real.pi / 6
  · have hsin : (2 / Real.pi) * (3 * Δ) ≤ Real.sin (3 * Δ) :=
      Real.mul_le_sin (by linarith [hΔ.1]) (by linarith)
    have hlb : (3 / 32 : ℝ) ≤ Real.sin (3 * Δ) := by
      have h2 : (3 / 32 : ℝ) ≤ (2 / Real.pi) * (3 * (1 / 20)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
      have h3 : (2 / Real.pi) * (3 * (1 / 20)) ≤ (2 / Real.pi) * (3 * Δ) := by
        have hpos : 0 ≤ 2 / Real.pi := by positivity
        nlinarith [hΔ.1]
      linarith
    have hsq : (3 / 32 : ℝ) ^ 2 ≤ Real.sin (3 * Δ) ^ 2 := by nlinarith
    have hnum : (2 * (28077 / 400000 : ℝ)) ^ 2 ≤
        4 * 1 ^ 2 * ((1 - 77 / 500) ^ 2 * (3 / 32) ^ 2) := by norm_num
    nlinarith [sq_nonneg (Real.sin (2 * Δ))]
  · have h1' : Real.pi / 6 < Δ := not_le.mp h1
    by_cases h2 : Δ ≤ Real.pi / 4
    · have hsin : (2 / Real.pi) * (Real.pi - 3 * Δ) ≤ Real.sin (3 * Δ) := by
        rw [← Real.sin_pi_sub]
        exact Real.mul_le_sin (by linarith) (by linarith)
      have hlb : (1 / 2 : ℝ) ≤ Real.sin (3 * Δ) := by
        have : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (Real.pi / 4) := by
          field_simp [Real.pi_pos.ne']; norm_num
        have : (2 / Real.pi) * (Real.pi / 4) ≤ (2 / Real.pi) * (Real.pi - 3 * Δ) := by
          have hpos : 0 ≤ 2 / Real.pi := by positivity
          nlinarith
        linarith
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.sin (3 * Δ) ^ 2 := by nlinarith
      have hnum : (2 * (28077 / 400000 : ℝ)) ^ 2 ≤
          4 * 1 ^ 2 * ((1 - 77 / 500) ^ 2 * (1 / 2) ^ 2) := by norm_num
      nlinarith [sq_nonneg (Real.sin (2 * Δ))]
    · have h2' : Real.pi / 4 < Δ := not_le.mp h2
      by_cases h3 : Δ ≤ 5 * Real.pi / 12
      · have hsin_exact : (1 / 2 : ℝ) ≤ Real.sin (2 * Δ) := by
          rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith) (by linarith)
        have hsq2 : (1 / 2 : ℝ) ^ 2 ≤ Real.sin (2 * Δ) ^ 2 := by nlinarith
        have hnum : (2 * (28077 / 400000 : ℝ)) ^ 2 ≤
            4 * 1 ^ 2 * ((77 / 500) ^ 2 * (1 / 2) ^ 2) := by norm_num
        nlinarith [sq_nonneg (Real.sin (3 * Δ))]
      · have h3' : 5 * Real.pi / 12 < Δ := not_le.mp h3
        have hsin : (2 / Real.pi) * (3 * Δ - Real.pi) ≤ -Real.sin (3 * Δ) := by
          rw [← Real.sin_sub_pi]
          exact Real.mul_le_sin (by linarith) (by linarith [hΔ.2])
        have hlb : (1 / 2 : ℝ) ≤ -Real.sin (3 * Δ) := by
          have : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (Real.pi / 4) := by
            field_simp [Real.pi_pos.ne']; norm_num
          have : (2 / Real.pi) * (Real.pi / 4) ≤ (2 / Real.pi) * (3 * Δ - Real.pi) := by
            have hpos : 0 ≤ 2 / Real.pi := by positivity
            nlinarith
          linarith
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.sin (3 * Δ) ^ 2 := by nlinarith
        have hnum : (2 * (28077 / 400000 : ℝ)) ^ 2 ≤
            4 * 1 ^ 2 * ((1 - 77 / 500) ^ 2 * (1 / 2) ^ 2) := by norm_num
        nlinarith [sq_nonneg (Real.sin (2 * Δ))]

/-- Far-region chord lower bound in Euclidean norm: for `1/10 ≤ |s - t| ≤ π`,
`2 * T32_reachRadius ≤ ‖C(s) - C(t)‖`. -/
theorem T32_far_chord_ge {s t : ℝ} (hlo : (1 / 10 : ℝ) ≤ |s - t|) (hhi : |s - t| ≤ Real.pi) :
    2 * T32_reachRadius ≤
      ‖torusCenterline 3 2 T32_R0 T32_b s - torusCenterline 3 2 T32_R0 T32_b t‖ := by
  set Δ := |s - t| / 2
  have hΔ : Δ ∈ Set.Icc (1 / 20 : ℝ) (Real.pi / 2) := ⟨by dsimp [Δ]; linarith, by dsimp [Δ]; linarith⟩
  have htrig := T32_far_chord_trig_ge hΔ
  have hge := TorusTubularCertificates.torusCenterline_dist_sq_ge (p := 3) (q := 2)
    (R0 := T32_R0) (b := T32_b) (by norm_num [T32_R0]) (by norm_num [T32_b])
    (by norm_num [T32_b]) s t
  have hsin_eq (k : ℝ) : Real.sin (k * (s - t) / 2) ^ 2 = Real.sin (k * Δ) ^ 2 := by
    rcases le_total 0 (s - t) with h | h
    · rw [show Δ = (s - t) / 2 by dsimp [Δ]; rw [abs_of_nonneg h]]; ring_nf
    · rw [show Δ = -(s - t) / 2 by dsimp [Δ]; rw [abs_of_nonpos h]]
      rw [show k * (-(s - t) / 2) = -(k * (s - t) / 2) by ring, Real.sin_neg, neg_sq]
  rw [hsin_eq 3, hsin_eq 2] at hge
  have hsq : (2 * T32_reachRadius) ^ 2 ≤
      ‖torusCenterline 3 2 T32_R0 T32_b s - torusCenterline 3 2 T32_R0 T32_b t‖ ^ 2 :=
    htrig.trans hge
  have hnn : 0 ≤ 2 * T32_reachRadius := by unfold T32_reachRadius; norm_num
  nlinarith [norm_nonneg (torusCenterline 3 2 T32_R0 T32_b s - torusCenterline 3 2 T32_R0 T32_b t)]

/-- Near-region quadratic chord lower bound: for `0 ≤ |s - t| ≤ 1/10`,
`4 (423/500)² (20/21)² |s - t|² ≤ ‖C(s) - C(t)‖²`. -/
theorem T32_near_chord_sq_ge {s t : ℝ} (hhi : |s - t| ≤ 1 / 10) :
    4 * (423 / 500 : ℝ) ^ 2 * (20 / 21 : ℝ) ^ 2 * |s - t| ^ 2 ≤
      ‖torusCenterline 3 2 T32_R0 T32_b s - torusCenterline 3 2 T32_R0 T32_b t‖ ^ 2 := by
  set d := |s - t|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin : (2 / Real.pi) * (3 * d / 2) ≤ Real.sin (3 * d / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hlin : (20 / 21 : ℝ) * d ≤ Real.sin (3 * d / 2) := by
    have hcoeff : (20 / 21 : ℝ) ≤ 3 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    have h1 : (20 / 21 : ℝ) * d ≤ (3 / Real.pi) * d := mul_le_mul_of_nonneg_right hcoeff hd0
    have h2 : (3 / Real.pi) * d = (2 / Real.pi) * (3 * d / 2) := by ring
    linarith
  have hsq_sin : ((20 / 21 : ℝ) * d) ^ 2 ≤ Real.sin (3 * d / 2) ^ 2 := by
    have hnn : 0 ≤ (20 / 21 : ℝ) * d := by positivity
    nlinarith
  have hge := TorusTubularCertificates.torusCenterline_dist_sq_ge (p := 3) (q := 2)
    (R0 := T32_R0) (b := T32_b) (by norm_num [T32_R0]) (by norm_num [T32_b])
    (by norm_num [T32_b]) s t
  have hsin_eq : Real.sin (3 * (s - t) / 2) ^ 2 = Real.sin (3 * d / 2) ^ 2 := by
    rcases le_total 0 (s - t) with h | h
    · rw [show d = s - t by dsimp [d]; exact abs_of_nonneg h]
    · rw [show d = -(s - t) by dsimp [d]; exact abs_of_nonpos h,
        show 3 * -(s - t) / 2 = -(3 * (s - t) / 2) by ring, Real.sin_neg, neg_sq]
  rw [hsin_eq] at hge
  have h1 : 4 * (423 / 500 : ℝ) ^ 2 * (20 / 21 : ℝ) ^ 2 * d ^ 2 ≤
      4 * T32_R0 ^ 2 * ((1 - T32_b) ^ 2 * Real.sin (3 * d / 2) ^ 2 +
        T32_b ^ 2 * Real.sin (2 * (s - t) / 2) ^ 2) := by
    unfold T32_R0 T32_b
    nlinarith [sq_nonneg (Real.sin (2 * (s - t) / 2))]
  exact h1.trans hge

/-! ### 2. Claim 1: Genuine Federer metric reach (`HasReachAtLeast`, `IsUniqueNearestPt`) -/

private theorem T32_normal_proj_le {s : ℝ} {n : E} {h : ℝ}
    (hn : ⟪n, torusCenterlineVelocity 3 2 T32_R0 T32_b s⟫_ℝ = 0) :
    |⟪n, torusCenterline 3 2 T32_R0 T32_b (s + h) - torusCenterline 3 2 T32_R0 T32_b s⟫_ℝ| ≤
      (6733 / 500 : ℝ) * ‖n‖ * h ^ 2 := by
  let f : ℝ → ℝ := fun u =>
    ⟪n, torusCenterline 3 2 T32_R0 T32_b (s + u) - torusCenterline 3 2 T32_R0 T32_b s⟫_ℝ
  let f' : ℝ → ℝ := fun u => ⟪n, torusCenterlineVelocity 3 2 T32_R0 T32_b (s + u)⟫_ℝ
  let f'' : ℝ → ℝ := fun u =>
    ⟪n, TorusTubularCertificates.torusCenterlineAccel 3 2 T32_R0 T32_b (s + u)⟫_ℝ
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : f' 0 = 0 := by simpa [f', add_zero] using hn
  have hf : ∀ u, HasDerivAt f (f' u) u := by
    intro u
    have hshift : HasDerivAt (fun x : ℝ => s + x) 1 u := by
      simpa using (hasDerivAt_id' u).const_add s
    have hC := ((hasDerivAt_torusCenterline 3 2 T32_R0 T32_b (s + u)).scomp u hshift).sub_const
      (torusCenterline 3 2 T32_R0 T32_b s)
    have h1 := ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt u hC)
    simpa only [f, f', Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      one_smul, mul_one] using h1
  have hf' : ∀ u, HasDerivAt f' (f'' u) u := by
    intro u
    have hshift : HasDerivAt (fun x : ℝ => s + x) 1 u := by
      simpa using (hasDerivAt_id' u).const_add s
    have hV := (TorusTubularCertificates.hasDerivAt_torusCenterlineVelocity 3 2 T32_R0 T32_b
      (s + u)).scomp u hshift
    have h1 := ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt u hV)
    simpa only [f', f'', Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      one_smul, mul_one] using h1
  have hbound : ∀ u, |f'' u| ≤ (6733 / 500 : ℝ) * ‖n‖ := by
    intro u
    have hA := TorusTubularCertificates.norm_torusCenterlineAccel_le (p := 3) (q := 2)
      (R0 := T32_R0) (b := T32_b) (by norm_num) (by norm_num) (by norm_num [T32_R0])
      (by norm_num [T32_b]) (s + u)
    have hA' : ‖TorusTubularCertificates.torusCenterlineAccel 3 2 T32_R0 T32_b (s + u)‖ ≤
        6733 / 500 := by
      unfold T32_R0 T32_b at hA ⊢; linarith
    calc |f'' u| ≤ ‖n‖ * ‖TorusTubularCertificates.torusCenterlineAccel 3 2 T32_R0 T32_b (s + u)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖n‖ * (6733 / 500) := mul_le_mul_of_nonneg_left hA' (norm_nonneg _)
      _ = (6733 / 500) * ‖n‖ := by ring
  exact abs_of_double_mvt hf0 hf'0 hf hf' hbound (by positivity)

/-- All-normal strict nearest-point inequality for `T(3, 2)` at the certified reach
radius `T32_reachRadius = 28077 / 400000`, for `0 < |s - t| ≤ π`. -/
theorem T32_normal_nearest_point_strict {s t : ℝ} {n : E}
    (hn : ⟪n, torusCenterlineVelocity 3 2 T32_R0 T32_b s⟫_ℝ = 0)
    (hnorm : ‖n‖ < T32_reachRadius)
    (hne : s ≠ t) (hdπ : |s - t| ≤ Real.pi) :
    ‖n‖ ^ 2 <
      ‖torusCenterline 3 2 T32_R0 T32_b s + n - torusCenterline 3 2 T32_R0 T32_b t‖ ^ 2 := by
  set d := |s - t|
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases le_total d (1 / 10 : ℝ) with hnear | hfar
  · have hchord := T32_near_chord_sq_ge hnear
    have hident := rubanNormalDisplacement_sq_diff
      (torusCenterline 3 2 T32_R0 T32_b s) (torusCenterline 3 2 T32_R0 T32_b t) n
    have hproj : |⟪n, torusCenterline 3 2 T32_R0 T32_b s -
        torusCenterline 3 2 T32_R0 T32_b t⟫_ℝ| ≤ (6733 / 500 : ℝ) * ‖n‖ * d ^ 2 := by
      have heq : ⟪n, torusCenterline 3 2 T32_R0 T32_b s - torusCenterline 3 2 T32_R0 T32_b t⟫_ℝ =
          -⟪n, torusCenterline 3 2 T32_R0 T32_b (s + (t - s)) -
            torusCenterline 3 2 T32_R0 T32_b s⟫_ℝ := by
        rw [show s + (t - s) = t by ring, ← neg_sub, inner_neg_right]
      rw [heq, abs_neg]
      have hle := T32_normal_proj_le (s := s) (n := n) (h := t - s) hn
      have hdd : (t - s) ^ 2 = d ^ 2 := by
        dsimp only [d]; rw [abs_sub_comm, sq_abs]
      simpa only [hdd] using hle
    have hlo : -(2 * (6733 / 500 : ℝ) * ‖n‖ * d ^ 2) ≤
        2 * ⟪n, torusCenterline 3 2 T32_R0 T32_b s - torusCenterline 3 2 T32_R0 T32_b t⟫_ℝ := by
      linarith [neg_le_of_abs_le hproj]
    have hmargin : 0 < (4 * (423 / 500 : ℝ) ^ 2 * (20 / 21 : ℝ) ^ 2 -
        2 * (6733 / 500 : ℝ) * ‖n‖) := by
      unfold T32_reachRadius at hnorm; linarith
    have hpos : 0 < (4 * (423 / 500 : ℝ) ^ 2 * (20 / 21 : ℝ) ^ 2 -
        2 * (6733 / 500 : ℝ) * ‖n‖) * d ^ 2 :=
      mul_pos hmargin (sq_pos_of_pos hd0)
    linarith [hident, hchord, hlo, hpos]
  · have hch := T32_far_chord_ge hfar hdπ
    exact rubanNormal_nearest_of_chord (by linarith)

private theorem T32_periodic_reduction (s t : ℝ) :
    ∃ t' : ℝ, torusCenterline 3 2 T32_R0 T32_b t' = torusCenterline 3 2 T32_R0 T32_b t ∧
      |s - t'| ≤ Real.pi := by
  obtain ⟨t', ht', heq⟩ := exists_rep_Ioc_at T32_centerline_periodic (s - Real.pi) t
  refine ⟨t', heq, abs_le.mpr ⟨by linarith [ht'.2], by linarith [ht'.1]⟩⟩

private def T32_distSq (x : E) (s : ℝ) : ℝ :=
  ⟪x - torusCenterline 3 2 T32_R0 T32_b s, x - torusCenterline 3 2 T32_R0 T32_b s⟫_ℝ

private theorem T32_distSq_hasDerivAt (x : E) (s : ℝ) :
    HasDerivAt (T32_distSq x)
      (-2 * ⟪x - torusCenterline 3 2 T32_R0 T32_b s,
        torusCenterlineVelocity 3 2 T32_R0 T32_b s⟫_ℝ) s := by
  have hh : HasDerivAt (fun u => x - torusCenterline 3 2 T32_R0 T32_b u)
      (-torusCenterlineVelocity 3 2 T32_R0 T32_b s) s :=
    (hasDerivAt_torusCenterline 3 2 T32_R0 T32_b s).const_sub x
  refine (HasDerivAt.inner (𝕜 := ℝ) hh hh).congr_deriv ?_
  have hc := real_inner_comm (torusCenterlineVelocity 3 2 T32_R0 T32_b s)
    (x - torusCenterline 3 2 T32_R0 T32_b s)
  simp only [inner_neg_right, inner_neg_left]
  linarith

/-- **Story 03 Claim 1 — Genuine Federer metric reach for `T(3, 2)` (even `q = 2`):**
Every point `x ∈ ℝ³` within distance `T32_reachRadius = 28077 / 400000` of the
`T(3, 2)` centerline image has a **unique nearest point** (`IsUniqueNearestPt`).
This is a certified metric-reach lower bound, explicitly separate from tubular
injectivity and ribbon width. -/
theorem T32_reach_ge_certifiedRadius :
    HasReachAtLeast (torusCenterlineImage 3 2 T32_R0 T32_b) T32_reachRadius := by
  intro x hx
  have hcont : Continuous (T32_distSq x) :=
    continuous_iff_continuousAt.mpr fun s => (T32_distSq_hasDerivAt x s).continuousAt
  obtain ⟨s0, _, hs0_icc⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
      ⟨0, le_rfl, by positivity⟩ hcont.continuousOn
  have hs0 : IsMinOn (T32_distSq x) Set.univ s0 := by
    intro t _
    obtain ⟨t', ht', heq⟩ := exists_rep_Ioc_at T32_centerline_periodic 0 t
    have ht_icc : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht'.1.le, by linarith [ht'.2]⟩
    calc T32_distSq x s0 ≤ T32_distSq x t' := hs0_icc ht_icc
      _ = T32_distSq x t := by simp only [T32_distSq, heq]
  have horth : ⟪x - torusCenterline 3 2 T32_R0 T32_b s0,
      torusCenterlineVelocity 3 2 T32_R0 T32_b s0⟫_ℝ = 0 := by
    have h0 := (hs0.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (T32_distSq_hasDerivAt x s0)
    linarith
  set p0 := torusCenterline 3 2 T32_R0 T32_b s0
  set n := x - p0
  have hXn : p0 + n = x := by simp [n]
  obtain ⟨pw, ⟨tw, rfl⟩, hpw_lt⟩ := hx
  have hnorm_le : ‖n‖ ^ 2 ≤ ‖x - torusCenterline 3 2 T32_R0 T32_b tw‖ ^ 2 := by
    simpa [T32_distSq, real_inner_self_eq_norm_sq, n, p0] using hs0 (Set.mem_univ tw)
  have hpw_norm : ‖x - torusCenterline 3 2 T32_R0 T32_b tw‖ < T32_reachRadius := by
    rwa [dist_eq_norm] at hpw_lt
  have hρpos : 0 < T32_reachRadius := by unfold T32_reachRadius; norm_num
  have hnlt : ‖n‖ < T32_reachRadius := by
    nlinarith [norm_nonneg n, norm_nonneg (x - torusCenterline 3 2 T32_R0 T32_b tw)]
  refine ⟨p0, ⟨s0, rfl⟩, ?_, ?_⟩
  · rintro q ⟨t, rfl⟩
    have hle2 : ‖x - p0‖ ^ 2 ≤ ‖x - torusCenterline 3 2 T32_R0 T32_b t‖ ^ 2 := by
      simpa [T32_distSq, real_inner_self_eq_norm_sq, p0] using hs0 (Set.mem_univ t)
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_sq_le_sq hle2 (norm_nonneg _)
  · rintro q ⟨t, rfl⟩ hdeq
    by_contra hne
    rw [dist_eq_norm, dist_eq_norm] at hdeq
    obtain ⟨t', ht'eq, hd'⟩ := T32_periodic_reduction s0 t
    by_cases hst : s0 = t'
    · exact hne (by rw [← ht'eq, ← hst])
    · have hlt := T32_normal_nearest_point_strict horth hnlt hst hd'
      rw [hXn, ht'eq] at hlt
      have hsq : ‖x - torusCenterline 3 2 T32_R0 T32_b t‖ ^ 2 = ‖n‖ ^ 2 := by
        rw [hdeq]
      linarith

/-! ### 3. Claim 2 (kept separate from metric reach): Tubular chart Jacobian & injectivity -/

/-- Separate tubular chart Jacobian claim (`J > 0` on `closedDisk T32_tubeRadius`). -/
theorem T32_tubular_jacobian_claim :
    ∀ t u v, (u, v) ∈ closedDisk T32_tubeRadius →
      0 < TorusTubularCertificates.torusTubularJacobian 3 2 T32_R0 T32_b t u v :=
  TorusTubularCertificates.cert_T32.J_pos

/-- Separate global tubular injectivity claim on `[0, 2π) × openDisk T32_tubeRadius`. -/
theorem T32_tubular_injective_claim :
    ∀ t₁ t₂ u₁ v₁ u₂ v₂,
      t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u₁, v₁) ∈ openDisk T32_tubeRadius →
      (u₂, v₂) ∈ openDisk T32_tubeRadius →
      TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t₁ u₁ v₁ =
        TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t₂ u₂ v₂ →
      t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂ :=
  TorusTubularCertificates.T32_tubularMap_injective

/-! ### 4. Claim 3: Constructive safe ribbon width & even-`q` T056 self-linking (`SL = m - 6`) -/

/-- **Constructive uniform normal separation for `T(3, 2)` at `ε₀ = T32_safeRibbonWidth`:**
Eliminates the existential `∃ aSep > 0` of `torusCenterline_uniform_normal_separation`. -/
theorem T32_uniform_normal_separation :
    ∀ (s t : ℝ) (n : E),
      ⟪n, torusCenterlineVelocity 3 2 T32_R0 T32_b t⟫_ℝ = 0 →
      0 < ‖n‖ → ‖n‖ < T32_safeRibbonWidth →
      torusCenterline 3 2 T32_R0 T32_b s ≠ torusCenterline 3 2 T32_R0 T32_b t + n := by
  intro s t n hn hnpos hnlt heq
  obtain ⟨s', hs'eq, hd'⟩ := T32_periodic_reduction t s
  by_cases hst : t = s'
  · have hCeq : torusCenterline 3 2 T32_R0 T32_b s = torusCenterline 3 2 T32_R0 T32_b t := by
      rw [← hs'eq, ← hst]
    have hn0 : n = 0 := by
      have := hCeq.symm.trans heq
      simpa using this.symm
    rw [hn0, norm_zero] at hnpos
    exact lt_irrefl 0 hnpos
  · have hlt := T32_normal_nearest_point_strict hn hnlt hst hd'
    rw [hs'eq, ← heq, sub_self, norm_zero] at hlt
    nlinarith [norm_nonneg n]

/-- **Constructive axial gap for the even-`q` (`q = 2`) meridian homotopy:**
On `t ∈ [-π, π]` with `|t| ≥ π/6`, both `C_{3,2}(t)₀` and the round circle `torusCirc`
lie at least `T32_meridianGap = 1/8` strictly behind the outer equator `1 + b`. -/
theorem T32_center_circle_gap_explicit :
    ∀ t ∈ Icc (-Real.pi) Real.pi, Real.pi / 6 ≤ |t| →
      torusCenterline 3 2 T32_R0 T32_b t 0 ≤ T32_R0 * (1 + T32_b) - T32_meridianGap ∧
        torusCirc 1 (T32_R0 * (1 + T32_b) - 1) 1 t 0 ≤
          T32_R0 * (1 + T32_b) - T32_meridianGap := by
  intro t ht hat
  set u := |t|
  have hu_le : u ≤ Real.pi := abs_le.mpr ht
  have hcos_abs (k : ℝ) : Real.cos (k * t) = Real.cos (k * u) := by
    rcases le_total 0 t with h | h
    · rw [show u = t by dsimp [u]; exact abs_of_nonneg h]
    · rw [show u = -t by dsimp [u]; exact abs_of_nonpos h, mul_neg, Real.cos_neg]
  have hcos_u : Real.cos u ≤ 7 / 8 := by
    have h1 : Real.cos u ≤ Real.cos (Real.pi / 6) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hu_le⟩ hat
    rw [Real.cos_pi_div_six] at h1
    have hsq3 : Real.sqrt 3 ≤ 7 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hcos_pi4 : Real.cos (Real.pi / 4) ≤ 3 / 4 := by
    rw [Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  constructor
  · rw [torusCenterline_apply_zero, hcos_abs 2, hcos_abs 3]
    unfold T32_R0 T32_b T32_meridianGap
    have hr_pos : 0 ≤ 1 + (77 / 500 : ℝ) * Real.cos (2 * u) := by
      linarith [Real.neg_one_le_cos (2 * u)]
    have hr_le : 1 + (77 / 500 : ℝ) * Real.cos (2 * u) ≤ 1 + 77 / 500 := by
      linarith [Real.cos_le_one (2 * u)]
    by_cases h1 : u ≤ Real.pi / 2
    · have hc3 : Real.cos (3 * u) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith
    · have h1' : Real.pi / 2 < u := not_le.mp h1
      by_cases h2 : u ≤ 7 * Real.pi / 12
      · have hc3 : Real.cos (3 * u) ≤ 3 / 4 := by
          have heq : Real.cos (3 * u) = Real.cos (2 * Real.pi - 3 * u) := by
            rw [Real.cos_two_pi_sub]
          rw [heq]
          have hanti : Real.cos (2 * Real.pi - 3 * u) ≤ Real.cos (Real.pi / 4) :=
            Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
              ⟨by linarith, by linarith⟩ (by linarith)
          linarith
        nlinarith
      · have h2' : 7 * Real.pi / 12 < u := not_le.mp h2
        by_cases h3 : u ≤ 3 * Real.pi / 4
        · have hc2 : Real.cos (2 * u) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          have hr1 : 1 + (77 / 500 : ℝ) * Real.cos (2 * u) ≤ 1 := by linarith
          have hc3 : Real.cos (3 * u) ≤ 1 := Real.cos_le_one _
          nlinarith
        · have h3' : 3 * Real.pi / 4 < u := not_le.mp h3
          have hc3 : Real.cos (3 * u) ≤ 3 / 4 := by
            have heq : Real.cos (3 * u) = Real.cos (3 * u - 2 * Real.pi) := by
              rw [Real.cos_sub_two_pi]
            rw [heq]
            have hanti : Real.cos (3 * u - 2 * Real.pi) ≤ Real.cos (Real.pi / 4) :=
              Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
                ⟨by linarith, by linarith⟩ (by linarith)
            linarith
          nlinarith
  · simp only [torusCirc, vec3_apply_zero, Nat.cast_one, one_mul]
    rw [show Real.cos t = Real.cos u by simpa using hcos_abs 1]
    unfold T32_R0 T32_b T32_meridianGap
    linarith

private theorem mix_pos {l x y : ℝ} (hl : l ∈ Icc 0 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - l) * x + l * y := by
  by_cases h : l = 0
  · simpa [h] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl.2) hx.le)
      (mul_pos (lt_of_le_of_ne hl.1 (Ne.symm h)) hy)

private theorem sin_mul_label_pos {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0)
    (hkt : k * |t| < Real.pi) : 0 < Real.sin (k * t) * t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [abs_of_neg h, mul_neg] at hkt
    have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (mul_neg_of_pos_of_neg hk h)) hkt
    rw [Real.sin_neg] at hs
    exact mul_pos_of_neg_of_neg (neg_pos.mp hs) h
  · rw [abs_of_pos h] at hkt
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk h) hkt) h

private theorem T32_meridian_family_separated {ε : ℝ}
    (hε : 0 < ε) (hεg : ε < T32_meridianGap) {l y z t s : ℝ} (hl : l ∈ Icc 0 1)
    (hy : 0 ≤ y) (hz : z < 0) (ht : t ∈ Icc (-Real.pi) Real.pi) :
    (1 - l) • torusCenterline 3 2 T32_R0 T32_b t +
      l • torusCirc 1 (T32_R0 * (1 + T32_b) - 1) 1 t ≠
      merid3 (T32_R0 * (1 + T32_b)) ε y z s := by
  intro heq
  have hw : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
  have hx := congrArg (fun v : Space => v 0) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, merid3, vec3_apply_zero] at hx
  by_cases hfar : Real.pi / 6 ≤ |t|
  · obtain ⟨hc, hd⟩ := T32_center_circle_gap_explicit t ht hfar
    linarith [mul_le_mul_of_nonneg_left hc hw, mul_le_mul_of_nonneg_left hd hl.1,
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * Real.pi * s)) hε.le]
  have h₁ := congrArg (fun v : Space => v 1) heq
  have h₂ := congrArg (fun v : Space => v 2) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, merid3, vec3_apply_one,
    torusCenterline_apply_one, torusCirc, Nat.cast_one, one_mul] at h₁
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, merid3, vec3_apply_two,
    torusCenterline_apply_two, torusCirc, mul_zero, add_zero] at h₂
  by_cases ht0 : t = 0
  · subst t
    simp only [torusCenterline_apply_zero, torusCirc, vec3_apply_zero, mul_zero,
      Real.cos_zero, mul_one, sub_add_cancel] at hx
    simp only [mul_zero, Real.sin_zero] at h₂
    have hc : Real.cos (2 * Real.pi * s) = 0 :=
      (mul_eq_zero.mp (show ε * Real.cos (2 * Real.pi * s) = 0 by linarith)).resolve_left hε.ne'
    have hs : Real.sin (2 * Real.pi * s) = 0 :=
      (mul_eq_zero.mp h₂.symm).resolve_left (mul_ne_zero hε.ne' hz.ne)
    simpa [hs, hc] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  · have hnear : |t| < Real.pi / 6 := lt_of_not_ge hfar
    have hpy := sin_mul_label_pos (k := 3) (by norm_num) ht0 (by linarith [Real.pi_pos])
    have hqz := sin_mul_label_pos (k := 2) (by norm_num) ht0 (by linarith [Real.pi_pos])
    have hcy := sin_mul_label_pos (k := 1) one_pos ht0 (by linarith [Real.pi_pos])
    simp only [one_mul] at hcy
    have hρ : 0 < 1 + T32_b * Real.cos (2 * t) := by
      unfold T32_b; linarith [Real.neg_one_le_cos (2 * t)]
    have hy' := mix_pos hl (mul_pos (mul_pos (by norm_num [T32_R0] : 0 < T32_R0) hρ) hpy) hcy
    have hz' := mul_nonneg hw
      (mul_nonneg (mul_nonneg (by norm_num [T32_R0] : (0 : ℝ) ≤ T32_R0)
        (by norm_num [T32_b] : (0 : ℝ) ≤ T32_b)) hqz.le)
    have hY : 0 < ε * y * Real.sin (2 * Real.pi * s) * t := by nlinarith only [hy', congrArg (· * t) h₁]
    have hZ : 0 ≤ ε * z * Real.sin (2 * Real.pi * s) * t := by nlinarith only [hz', congrArg (· * t) h₂]
    linarith [mul_neg_of_neg_of_pos hz hY, mul_nonneg hy hZ]

/-- **Explicit-width even-`q` meridian linking `+1` for `T(3, 2)`:**
For every `ε ∈ Ioo 0 T32_meridianGap` (`0 < ε < 1/8`), the straight-line homotopy
from `T(3, 2)` to the round outer circle stays disjoint from the meridian and yields
exact Gauss linking `+1`. -/
theorem T32_meridian_linking_eq_one_explicit {ε : ℝ} (hε : ε ∈ Ioo 0 T32_meridianGap) :
    gaussLinking (torusAngularCore 3 2 T32_R0 T32_b) (torusMeridianCore 3 2 T32_R0 T32_b ε) = 1 := by
  have hε2 : ε ∈ Ioo 0 (2 * (1 : ℝ)) := ⟨hε.1, by unfold T32_meridianGap at hε; linarith [hε.2]⟩
  let P := T32_R0 * (1 + T32_b)
  let blend := Real.smoothTransition
  let Y (u : ℝ) := (1 - blend u) * torusMeridianDirY 3 2 T32_b
  let Z (u : ℝ) := (1 - blend u) * torusMeridianDirZ 3 2 T32_b - blend u
  let F (u t : ℝ) := (1 - blend u) • torusCenterline 3 2 T32_R0 T32_b t +
    blend u • torusCirc 1 (P - 1) 1 t
  let V (u t : ℝ) := (1 - blend u) • torusCenterlineVelocity 3 2 T32_R0 T32_b t +
    blend u • torusCircVel 1 (P - 1) 1 t
  have hBlend (u : ℝ) : blend u ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hY (u : ℝ) : 0 ≤ Y u := by
    have hs := torusCenterlineSpeed_pos (q := 2) (b := T32_b) (by norm_num)
      (by norm_num [T32_b]) 3 0
    exact mul_nonneg (sub_nonneg.mpr (hBlend u).2)
      (div_nonneg (by norm_num [T32_b]) hs.le)
  have hZ (u : ℝ) : Z u < 0 := by
    have hz := (torusMeridianDirZ_bounds (p := 3) (q := 2) (b := T32_b)
      (by norm_num) (by norm_num) (by norm_num [T32_b])).2
    have hh := mix_pos (hBlend u) (neg_pos.mpr hz) (show (0 : ℝ) < 1 by norm_num)
    dsimp [Z]; linarith
  have hCircPer : Function.Periodic (torusCirc 1 (P - 1) 1) (2 * Real.pi) := fun t => by
    simp [torusCirc, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hFc (u : ℝ) : Function.Periodic (F u) (2 * Real.pi) := fun t => by
    simp only [F, T32_centerline_periodic t, hCircPer t]
  have hsep (u t s : ℝ) : F u t ≠ merid3 P ε (Y u) (Z u) s := by
    obtain ⟨t', ht', heq⟩ := exists_rep_Ioc_at (hFc u) (-Real.pi) t
    rw [← heq]
    exact T32_meridian_family_separated hε.1 hε.2 (hBlend u) (hY u) (hZ u)
      ⟨ht'.1.le, by linarith [ht'.2]⟩
  have hD (u t : ℝ) : HasDerivAt (F u) (V u t) t :=
    ((hasDerivAt_torusCenterline 3 2 T32_R0 T32_b t).const_smul (1 - blend u)).add
      ((hasDerivAt_torusCirc 1 (P - 1) 1 t).const_smul (blend u))
  have hV (u : ℝ) : Continuous (V u) := by
    have hC : Continuous (torusCenterlineVelocity 3 2 T32_R0 T32_b) := by
      rw [← show deriv (torusCenterline 3 2 T32_R0 T32_b) =
          torusCenterlineVelocity 3 2 T32_R0 T32_b from
        funext fun t => (hasDerivAt_torusCenterline 3 2 T32_R0 T32_b t).deriv]
      exact (torusCenterline_smooth 3 2 T32_R0 T32_b).continuous_deriv (by simp)
    exact (hC.const_smul (1 - blend u)).add
      ((continuous_torusCircVel 1 (P - 1) 1).const_smul (blend u))
  have hBlends : ContDiff ℝ 2 (fun w : ℝ × ℝ => blend w.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hFs : ContDiff ℝ 2 (fun w : ℝ × ℝ => F w.1 w.2) := by
    have hRound : ContDiff ℝ 2 (fun w : ℝ × ℝ => torusCirc 1 (P - 1) 1 w.2) := by
      unfold torusCirc; exact contDiff_vec3 (by fun_prop) (by fun_prop) contDiff_const
    exact ((contDiff_const.sub hBlends).smul
      (((torusCenterline_smooth 3 2 T32_R0 T32_b).of_le (by simp)).comp contDiff_snd)).add
      (hBlends.smul hRound)
  have hMs : ContDiff ℝ 2 (fun w : ℝ × ℝ => merid3 P ε (Y w.1) (Z w.1) w.2) := by
    have hYs : ContDiff ℝ 2 (fun w : ℝ × ℝ => Y w.1) :=
      (contDiff_const.sub hBlends).mul contDiff_const
    have hZs : ContDiff ℝ 2 (fun w : ℝ × ℝ => Z w.1) :=
      ((contDiff_const.sub hBlends).mul contDiff_const).sub hBlends
    unfold merid3; exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hHom := gaussLinking_eq_of_family (Φ := F) (Φ' := V)
    (Ψ := fun u => merid3 P ε (Y u) (Z u)) (Ψ' := fun u => meridVel3 ε (Y u) (Z u))
    (hd := hD) (hc := hV) (he := fun u => hasDerivAt_merid3 P ε (Y u) (Z u))
    (hc' := fun u => continuous_meridVel3 ε (Y u) (Z u))
    (hcl := fun u => (hFc u).eq.symm) (hcl' := fun u => merid3_closed P ε (Y u) (Z u))
    hFs hMs isOpen_univ isPreconnected_univ (fun u _ t _ s _ => hsep u _ _)
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  let D := meridCore P ε 0 (-1)
  let E0 := mkCore (torusCirc 1 (P - 1) 1) (torusCircVel 1 (P - 1) 1)
    (hasDerivAt_torusCirc 1 (P - 1) 1) (continuous_torusCircVel 1 (P - 1) 1)
    0 (2 * Real.pi) hCircPer.eq.symm
  have hEq : gaussLinking E0 D =
      gaussLinking (torusAngularCore 3 2 T32_R0 T32_b) (torusMeridianCore 3 2 T32_R0 T32_b ε) := by
    convert hHom using 1 <;> apply gaussLinking_congr <;> funext t <;>
      simp [E0, D, F, V, Y, Z, blend, P, torusAngularCore, torusMeridianCore, meridCore,
        mkCore_position, mkCore_tangent, Real.smoothTransition.zero, Real.smoothTransition.one]
  rw [← hEq]
  have hPerV : Function.Periodic (torusCircVel 1 (P - 1) 1) (2 * Real.pi) := fun t => by
    simp [torusCircVel, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hSepFinal (t s : ℝ) : torusCirc 1 (P - 1) 1 t ≠ merid3 P ε 0 (-1) s := by
    simpa [F, Y, Z, blend, Real.smoothTransition.one] using hsep 1 t s
  have hshift : gaussLinking E0 D = gaussLinking (torusCircCore 1 (P - 1) 1 one_ne_zero) D := by
    unfold E0 D torusCircCore meridCore
    exact gaussLinking_mkCore_periodic_shift hCircPer hPerV (by ring) (by norm_num; ring) hSepFinal
  rw [hshift]
  simpa only [sub_add_cancel, D] using
    (torusCircCore_meridian_linking_width (p := 1) (c := P - 1) one_ne_zero one_pos hε2)

/-- **Explicit-width push-off, path homotopy, L-path splitting, and self-linking `SL = m - 6`
for `T(3, 2)` (even `q = 2`):**
For EVERY integer winding `m : ℤ` and EVERY `ε ∈ Ioo 0 T32_safeRibbonWidth`
(`0 < ε < 28077/400000`), without any existential width witness:
1. the native outward push-off has `Lk(C, Y₀) = -6`,
2. the meridian circle has `Lk(C, M_ε) = +1`,
3. the straight-line covering homotopy and L-path splitting hold on `Ioo 0 (28077/400000)`,
4. `(T32_woundRibbon m).selfLinking ε = m - 6`. -/
theorem T32_woundRibbon_selfLinking_explicit (m : ℤ) {ε : ℝ}
    (hε : ε ∈ Ioo 0 T32_safeRibbonWidth) :
    torusLk 3 2 T32_R0 T32_b (fun t => torusNormalCircle 3 2 T32_R0 T32_b ε t 0) = -6 ∧
    torusLk 3 2 T32_R0 T32_b (fun φ => torusNormalCircle 3 2 T32_R0 T32_b ε 0 φ) = 1 ∧
    (T32_woundRibbon m).selfLinking ε = (m : ℝ) - 6 := by
  have hR0 : 0 < T32_R0 := by norm_num [T32_R0]
  have hb0 : 0 < T32_b := by norm_num [T32_b]
  have hb1 : T32_b < 1 := by norm_num [T32_b]
  have hbAbs : |T32_b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hε_mer : ε ∈ Ioo 0 T32_meridianGap :=
    ⟨hε.1, hε.2.trans T32_radii_hierarchy.2.2.2.2.1⟩
  have hε_nat : ε < T32_R0 * (1 - T32_b) :=
    hε.2.trans (T32_radii_hierarchy.2.2.2.2.1.trans T32_radii_hierarchy.2.2.2.2.2)
  have hNative : torusLk 3 2 T32_R0 T32_b (fun t => torusNormalCircle 3 2 T32_R0 T32_b ε t 0) = -6 := by
    have h := torusLk_native_eq_neg_mul T32_coprime T32_q_ne_zero hR0 hb0 hb1 hε.1 hε_nat
    norm_num [T32_p, T32_q] at h ⊢
    exact h
  have hMer : torusLk 3 2 T32_R0 T32_b (fun φ => torusNormalCircle 3 2 T32_R0 T32_b ε 0 φ) = 1 := by
    have h := torusLk_meridian_eq_gaussLinking_meridianCore T32_coprime T32_q_ne_zero hR0 hb0 hb1
      T32_uniform_normal_separation hε
    norm_num [T32_p, T32_q] at h
    rw [h]
    exact T32_meridian_linking_eq_one_explicit hε_mer
  have hHom := torusLk_path_homotopy T32_coprime T32_q_ne_zero hR0 hb0.ne' hbAbs
    T32_uniform_normal_separation hε m
    (x0 := fun t => t) (y0 := fun t => (m : ℝ) * t) (x1 := torusR1) (y1 := torusR2 m)
    contDiff_id (contDiff_const.mul contDiff_id) torusR1_contDiff (torusR2_contDiff m)
    rfl (by simp) torusR1_zero (torusR2_zero m) rfl (by ring) torusR1_two_pi (torusR2_two_pi m)
  have hSplit := hHom.symm.trans
    (torusLk_L_path T32_coprime T32_q_ne_zero hR0 hb0.ne' hbAbs T32_uniform_normal_separation hε m)
  have hSL : (T32_woundRibbon m).selfLinking ε = (m : ℝ) - 6 := by
    unfold T32_woundRibbon
    rw [torusWoundRibbon_selfLinking_eq_torusLk T32_coprime T32_q_ne_zero hR0 hb0 hb1 m
      T32_uniform_normal_separation hε, hSplit]
    norm_num [T32_p, T32_q]
    rw [hNative, hMer]
    ring
  exact ⟨hNative, hMer, hSL⟩

/-- Explicit zero-linking control at `m = 6` on the full safe width `Ioo 0 T32_safeRibbonWidth`. -/
theorem T32_woundRibbon_selfLinking_zero_control {ε : ℝ} (hε : ε ∈ Ioo 0 T32_safeRibbonWidth) :
    (T32_woundRibbon 6).selfLinking ε = 0 := by
  have h := (T32_woundRibbon_selfLinking_explicit 6 hε).2.2
  norm_num at h
  exact h

/-! ### 5. Claim 4: Concrete `CoherentRibbon` strand tube for `T(3, 2)` and T015 realization -/

/-- Transverse profile geometry matching `aStar = 28077/800000 = T32_supportRadius`. -/
def T32_profileGeometry : RubanFiniteCoreGeometry :=
  rubanFiniteCoreGeometry_halfReach 1 (77 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T32_profileGeometry_aStar : T32_profileGeometry.aStar = T32_supportRadius := by
  dsimp [T32_profileGeometry, T32_supportRadius, rubanFiniteCoreGeometry_halfReach,
    rubanFiniteCoreGeometry_ofCertificate, rubanTubularCertificate_halfReach,
    rubanEmbeddedTubularCertificate, rubanReachCandidate]
  norm_num

/-- Atomless planar probability profile on the unit label disk for `T(3, 2)`. -/
def T32_strandProfile : Profile := rubanStrandProfile T32_profileGeometry

private def T32_strandNormal (m : ℤ) (t : ℝ) : E :=
  rotatedNormal (torusNativeNormal 3 2 t) (torusNativeBinormal 3 2 T32_R0 T32_b t) ((m : ℝ) * t)

private def T32_strandBinormal (m : ℤ) (t : ℝ) : E :=
  rotatedBinormal (torusNativeNormal 3 2 t) (torusNativeBinormal 3 2 T32_R0 T32_b t) ((m : ℝ) * t)

private theorem T32_strandNormal_smooth (m : ℤ) : ContDiff ℝ ∞ (T32_strandNormal m) := by
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => (m : ℝ) * t) := by fun_prop
  have hB := torusBinormal_smooth (p := 3) (q := 2) (R0 := T32_R0) (b := T32_b)
    (by norm_num [T32_R0]) (by norm_num) (by norm_num [T32_b])
  exact (hφ.cos.smul (torusNativeNormal_smooth 3 2)).add (hφ.sin.smul hB)

private theorem T32_strandBinormal_smooth (m : ℤ) : ContDiff ℝ ∞ (T32_strandBinormal m) := by
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => (m : ℝ) * t) := by fun_prop
  have hB := torusBinormal_smooth (p := 3) (q := 2) (R0 := T32_R0) (b := T32_b)
    (by norm_num [T32_R0]) (by norm_num) (by norm_num [T32_b])
  exact (hφ.sin.neg.smul (torusNativeNormal_smooth 3 2)).add (hφ.cos.smul hB)

private def T32_strandOffset (m : ℤ) (q : Sample) : E :=
  q.1 0 • T32_strandNormal m ((2 * Real.pi) * q.2) +
    q.1 1 • T32_strandBinormal m ((2 * Real.pi) * q.2)

private def T32_strandOffsetTangent (m : ℤ) (q : Sample) : E :=
  (2 * Real.pi) • (q.1 0 • deriv (T32_strandNormal m) ((2 * Real.pi) * q.2) +
    q.1 1 • deriv (T32_strandBinormal m) ((2 * Real.pi) * q.2))

private theorem T32_strandNormal_periodic (m : ℤ) :
    Function.Periodic (T32_strandNormal m) (2 * Real.pi) := by
  intro t
  unfold T32_strandNormal rotatedNormal
  rw [T32_normal_periodic t, T32_binormal_periodic t,
    show (m : ℝ) * (t + 2 * Real.pi) = (m : ℝ) * t + (m : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem T32_strandBinormal_periodic (m : ℤ) :
    Function.Periodic (T32_strandBinormal m) (2 * Real.pi) := by
  intro t
  unfold T32_strandBinormal rotatedBinormal
  rw [T32_normal_periodic t, T32_binormal_periodic t,
    show (m : ℝ) * (t + 2 * Real.pi) = (m : ℝ) * t + (m : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem T32_strandOffset_norm_sq (m : ℤ) (q : Sample) :
    ‖T32_strandOffset m q‖ ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
  let t := (2 * Real.pi) * q.2
  have hN := norm_torusNativeNormal 3 2 t
  have hB := norm_torusNativeBinormal (p := 3) (q := 2) (R0 := T32_R0) (b := T32_b)
    (by norm_num [T32_R0]) (by norm_num) (by norm_num [T32_b]) t
  have hNB : ⟪torusNativeNormal 3 2 t, torusNativeBinormal 3 2 T32_R0 T32_b t⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      torusNativeBinormal, euclidCross, Helicity.fromCoordinates, crossProduct]
    ring
  have hn : ‖T32_strandNormal m t‖ = 1 := rotatedNormal_unit hN hB hNB
  have hb : ‖T32_strandBinormal m t‖ = 1 := rotatedBinormal_unit hN hB hNB
  have hnB : ⟪T32_strandNormal m t, T32_strandBinormal m t⟫_ℝ = 0 :=
    rotatedNormal_orthogonal_rotatedBinormal hN hB hNB
  have hbN : ⟪T32_strandBinormal m t, T32_strandNormal m t⟫_ℝ = 0 := by rwa [real_inner_comm]
  change ‖q.1 0 • T32_strandNormal m t + q.1 1 • T32_strandBinormal m t‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hnB, hbN, real_inner_self_eq_norm_sq]
  rw [norm_smul, norm_smul, hn, hb, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  simp

/-- Concrete smooth coherent strand tube for `T(3, 2)` at integer winding `m`. -/
def T32_strandTube (m : ℤ) : Tube where
  core := (T32_woundRibbon m).core
  offset := T32_strandOffset m
  offsetTangent := T32_strandOffsetTangent m
  continuous_offset := by
    have hN := (T32_strandNormal_smooth m).continuous
    have hB := (T32_strandBinormal_smooth m).continuous
    have he (i : Fin 3) : Continuous (fun q : Sample => q.1 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_fst
    exact ((he 0).smul (hN.comp (continuous_const.mul continuous_snd))).add
      ((he 1).smul (hB.comp (continuous_const.mul continuous_snd)))
  continuous_offsetTangent := by
    have hN := ((T32_strandNormal_smooth m).of_le (by simp)).continuous_deriv_one
    have hB := ((T32_strandBinormal_smooth m).of_le (by simp)).continuous_deriv_one
    have he (i : Fin 3) : Continuous (fun q : Sample => q.1 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_fst
    exact (((he 0).smul (hN.comp (continuous_const.mul continuous_snd))).add
      ((he 1).smul (hB.comp (continuous_const.mul continuous_snd)))).const_smul (2 * Real.pi)
  hasDerivAt_offset := by
    intro a s _
    have hscale : HasDerivAt (fun r : ℝ => (2 * Real.pi) * r) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
    have hN := ((T32_strandNormal_smooth m).differentiable (by simp) _).hasDerivAt.scomp s hscale
    have hB := ((T32_strandBinormal_smooth m).differentiable (by simp) _).hasDerivAt.scomp s hscale
    have htot := (hN.const_smul (a 0)).add (hB.const_smul (a 1))
    refine htot.congr_deriv ?_
    unfold T32_strandOffsetTangent
    module
  closed_offset := by
    intro a _
    unfold T32_strandOffset
    have hN := T32_strandNormal_periodic m 0
    have hB := T32_strandBinormal_periodic m 0
    rw [zero_add] at hN hB
    simp only [mul_zero, mul_one, hN, hB]
  offset_bound := by
    intro q hq
    have h : ‖q.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
    have hs : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hs
    simp only [Real.norm_eq_abs, sq_abs] at hs
    have ho := T32_strandOffset_norm_sq m q
    nlinarith [norm_nonneg (T32_strandOffset m q), sq_nonneg (q.1 2)]

private theorem T32_strandTube_position_eq_tubularMap (m : ℤ) (a : E) (s : ℝ) :
    let t := 2 * Real.pi * s
    let u := T32_supportRadius * (a 0 * Real.cos ((m : ℝ) * t) - a 1 * Real.sin ((m : ℝ) * t))
    let v := T32_supportRadius * (a 0 * Real.sin ((m : ℝ) * t) + a 1 * Real.cos ((m : ℝ) * t))
    (T32_strandTube m).position T32_supportRadius (a, s) =
      TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t u v := by
  intro t u v
  change torusCenterline 3 2 T32_R0 T32_b t +
      T32_supportRadius • (a 0 • T32_strandNormal m t + a 1 • T32_strandBinormal m t) =
    torusCenterline 3 2 T32_R0 T32_b t +
      u • torusNativeNormal 3 2 t + v • torusNativeBinormal 3 2 T32_R0 T32_b t
  unfold T32_strandNormal T32_strandBinormal rotatedNormal rotatedBinormal
  dsimp only [u, v]
  module

private theorem T32_strandTube_position_ne_of_distinct_labels (m : ℤ)
    {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b) (s₁ s₂ : ℝ) :
    (T32_strandTube m).position T32_supportRadius (a, s₁) ≠
      (T32_strandTube m).position T32_supportRadius (b, s₂) := by
  intro heq
  rw [T32_strandTube_position_eq_tubularMap, T32_strandTube_position_eq_tubularMap] at heq
  set t₁ := 2 * Real.pi * s₁
  set t₂ := 2 * Real.pi * s₂
  set u₁ := T32_supportRadius * (a 0 * Real.cos ((m : ℝ) * t₁) - a 1 * Real.sin ((m : ℝ) * t₁))
  set v₁ := T32_supportRadius * (a 0 * Real.sin ((m : ℝ) * t₁) + a 1 * Real.cos ((m : ℝ) * t₁))
  set u₂ := T32_supportRadius * (b 0 * Real.cos ((m : ℝ) * t₂) - b 1 * Real.sin ((m : ℝ) * t₂))
  set v₂ := T32_supportRadius * (b 0 * Real.sin ((m : ℝ) * t₂) + b 1 * Real.cos ((m : ℝ) * t₂))
  have hdisk (c : E) (hc : ‖c‖ ≤ 1) (t : ℝ) :
      (T32_supportRadius * (c 0 * Real.cos ((m : ℝ) * t) - c 1 * Real.sin ((m : ℝ) * t)),
       T32_supportRadius * (c 0 * Real.sin ((m : ℝ) * t) + c 1 * Real.cos ((m : ℝ) * t))) ∈
        openDisk T32_tubeRadius := by
    change (T32_supportRadius * (c 0 * Real.cos ((m : ℝ) * t) - c 1 * Real.sin ((m : ℝ) * t))) ^ 2 +
      (T32_supportRadius * (c 0 * Real.sin ((m : ℝ) * t) + c 1 * Real.cos ((m : ℝ) * t))) ^ 2 <
      T32_tubeRadius ^ 2
    have hnorm : c 0 ^ 2 + c 1 ^ 2 ≤ 1 := by
      have hsq : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg (c 2)]
    have hrot : (c 0 * Real.cos ((m : ℝ) * t) - c 1 * Real.sin ((m : ℝ) * t)) ^ 2 +
        (c 0 * Real.sin ((m : ℝ) * t) + c 1 * Real.cos ((m : ℝ) * t)) ^ 2 = c 0 ^ 2 + c 1 ^ 2 := by
      linear_combination (c 0 ^ 2 + c 1 ^ 2) * Real.cos_sq_add_sin_sq ((m : ℝ) * t)
    have hrad : T32_supportRadius ^ 2 < T32_tubeRadius ^ 2 := by
      unfold T32_supportRadius T32_tubeRadius; norm_num
    have h1 : (T32_supportRadius * (c 0 * Real.cos ((m : ℝ) * t) - c 1 * Real.sin ((m : ℝ) * t))) ^ 2 +
        (T32_supportRadius * (c 0 * Real.sin ((m : ℝ) * t) + c 1 * Real.cos ((m : ℝ) * t))) ^ 2 =
        T32_supportRadius ^ 2 * (c 0 ^ 2 + c 1 ^ 2) := by
      linear_combination T32_supportRadius ^ 2 * hrot
    rw [h1]
    nlinarith [sq_nonneg T32_supportRadius]
  have hper (u v : ℝ) : Function.Periodic
      (fun t => TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t u v) (2 * Real.pi) := by
    intro t
    change torusCenterline 3 2 T32_R0 T32_b (t + 2 * Real.pi) +
        u • torusNativeNormal 3 2 (t + 2 * Real.pi) +
        v • torusNativeBinormal 3 2 T32_R0 T32_b (t + 2 * Real.pi) =
      torusCenterline 3 2 T32_R0 T32_b t + u • torusNativeNormal 3 2 t +
        v • torusNativeBinormal 3 2 T32_R0 T32_b t
    rw [T32_centerline_periodic t, T32_normal_periodic t, T32_binormal_periodic t]
  have hrep (t u v : ℝ) : ∃ t' ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (∃ k : ℤ, t' = t + (k : ℝ) * (2 * Real.pi)) ∧
      TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t' u v =
        TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t u v := by
    let p := 2 * Real.pi
    have hp : 0 < p := by dsimp [p]; positivity
    let k : ℤ := -⌊t / p⌋
    refine ⟨t + (k : ℝ) * p, ?_, ⟨k, rfl⟩, (hper u v).int_mul k t⟩
    have hfl := Int.floor_le (t / p)
    have hlt := Int.lt_floor_add_one (t / p)
    have h1 : (⌊t / p⌋ : ℝ) * p ≤ t := (le_div_iff₀ hp).mp hfl
    have h2 : t < ((⌊t / p⌋ : ℝ) + 1) * p := (div_lt_iff₀ hp).mp hlt
    constructor <;> (dsimp only [k]; push_cast; linarith)
  obtain ⟨t₁', ht₁', ⟨k₁, hk₁⟩, hmap₁⟩ := hrep t₁ u₁ v₁
  obtain ⟨t₂', ht₂', ⟨k₂, hk₂⟩, hmap₂⟩ := hrep t₂ u₂ v₂
  have heq' : TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t₁' u₁ v₁ =
      TorusTubularCertificates.torusTubularMap 3 2 T32_R0 T32_b t₂' u₂ v₂ := by
    rw [hmap₁, hmap₂]; exact heq
  obtain ⟨ht_eq, hu_eq, hv_eq⟩ := T32_tubular_injective_claim t₁' t₂' u₁ v₁ u₂ v₂
    ht₁' ht₂' (hdisk a ha t₁) (hdisk b hb t₂) heq'
  have hshift : (m : ℝ) * t₁ = (m : ℝ) * t₂ + ((m * (k₂ - k₁) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    have hdiff : t₁ = t₂ + ((k₂ : ℝ) - (k₁ : ℝ)) * (2 * Real.pi) := by linarith
    rw [hdiff]; ring
  have hcos_eq : Real.cos ((m : ℝ) * t₁) = Real.cos ((m : ℝ) * t₂) := by
    rw [hshift, Real.cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin ((m : ℝ) * t₁) = Real.sin ((m : ℝ) * t₂) := by
    rw [hshift, Real.sin_add_int_mul_two_pi]
  have hr_ne : T32_supportRadius ≠ 0 := by unfold T32_supportRadius; norm_num
  have hu' : a 0 * Real.cos ((m : ℝ) * t₂) - a 1 * Real.sin ((m : ℝ) * t₂) =
      b 0 * Real.cos ((m : ℝ) * t₂) - b 1 * Real.sin ((m : ℝ) * t₂) := by
    have := mul_left_cancel₀ hr_ne hu_eq
    simpa only [hcos_eq, hsin_eq] using this
  have hv' : a 0 * Real.sin ((m : ℝ) * t₂) + a 1 * Real.cos ((m : ℝ) * t₂) =
      b 0 * Real.sin ((m : ℝ) * t₂) + b 1 * Real.cos ((m : ℝ) * t₂) := by
    have := mul_left_cancel₀ hr_ne hv_eq
    simpa only [hcos_eq, hsin_eq] using this
  have ha0 : a 0 = b 0 := by
    linear_combination Real.cos ((m : ℝ) * t₂) * hu' + Real.sin ((m : ℝ) * t₂) * hv' -
      (a 0 - b 0) * Real.cos_sq_add_sin_sq ((m : ℝ) * t₂)
  have ha1 : a 1 = b 1 := by
    linear_combination -Real.sin ((m : ℝ) * t₂) * hu' + Real.cos ((m : ℝ) * t₂) * hv' -
      (a 1 - b 1) * Real.cos_sq_add_sin_sq ((m : ℝ) * t₂)
  apply hab
  exact WithLp.ofLp_injective 2 (funext fun i => by
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha₂.trans hb₂.symm)

private def T32_pairBlend (τ : ℝ) : ℝ := (1 - Real.cos (Real.pi * τ)) / 2

private theorem T32_pairBlend_mem (τ : ℝ) : T32_pairBlend τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold T32_pairBlend; linarith [Real.cos_le_one (Real.pi * τ)],
    by unfold T32_pairBlend; linarith [Real.neg_one_le_cos (Real.pi * τ)]⟩

private def T32_refLabel : E := WithLp.toLp 2 ![1, 0, 0]

private def T32_rotateLabel (θ : ℝ) (a : E) : E :=
  WithLp.toLp 2 ![Real.cos θ * a 0 - Real.sin θ * a 1,
    Real.sin θ * a 0 + Real.cos θ * a 1, a 2]

private theorem T32_rotateLabel_norm (θ : ℝ) (a : E) : ‖T32_rotateLabel θ a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change (Real.cos θ * a 0 - Real.sin θ * a 1) ^ 2 +
    (Real.sin θ * a 0 + Real.cos θ * a 1) ^ 2 + a 2 ^ 2 = _
  linear_combination (a 0 ^ 2 + a 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private theorem T32_rotateLabel_injective (θ : ℝ) : Function.Injective (T32_rotateLabel θ) := by
  intro a b h
  have h0 := congrArg (fun x : E => x 0) h
  have h1 := congrArg (fun x : E => x 1) h
  have h2 := congrArg (fun x : E => x 2) h
  change Real.cos θ * a 0 - Real.sin θ * a 1 = Real.cos θ * b 0 - Real.sin θ * b 1 at h0
  change Real.sin θ * a 0 + Real.cos θ * a 1 = Real.sin θ * b 0 + Real.cos θ * b 1 at h1
  have hh0 : a 0 = b 0 := by
    linear_combination Real.cos θ * h0 + Real.sin θ * h1 -
      (a 0 - b 0) * Real.cos_sq_add_sin_sq θ
  have hh1 : a 1 = b 1 := by
    linear_combination -Real.sin θ * h0 + Real.cos θ * h1 -
      (a 1 - b 1) * Real.cos_sq_add_sin_sq θ
  exact WithLp.ofLp_injective 2 (funext fun i => by
    fin_cases i
    · exact hh0
    · exact hh1
    · exact h2)

private theorem T32_rotateLabel_zero_phase (a : E) : T32_rotateLabel 0 a = a := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [T32_rotateLabel]

private theorem T32_rotateLabel_smooth {θ : ℝ → ℝ} {a : ℝ → E}
    (hθ : ContDiff ℝ 2 θ) (ha : ContDiff ℝ 2 a) :
    ContDiff ℝ 2 (fun t => T32_rotateLabel (θ t) (a t)) := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun t => a t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ha
  let f (t : ℝ) : Fin 3 → ℝ :=
    ![Real.cos (θ t) * (a t) 0 - Real.sin (θ t) * (a t) 1,
      Real.sin (θ t) * (a t) 0 + Real.cos (θ t) * (a t) 1, (a t) 2]
  have hf : ContDiff ℝ 2 f := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (hθ.cos.mul (h 0)).sub (hθ.sin.mul (h 1))
    · exact (hθ.sin.mul (h 0)).add (hθ.cos.mul (h 1))
    · exact h 2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hf

private theorem T32_alignDifference_eq (d : E) (hd : d ≠ 0) (hd₂ : d 2 = 0) :
    let z : ℂ := ⟨d 0, d 1⟩
    T32_rotateLabel (-z.arg) ((1 / (3 * ‖d‖)) • d) = (1 / 3 : ℝ) • T32_refLabel := by
  let z : ℂ := ⟨d 0, d 1⟩
  have hnorm : ‖z‖ = ‖d‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, hd₂]
    simp only [Real.norm_eq_abs, sq_abs]
    change d 0 * d 0 + d 1 * d 1 = _
    ring
  have hrot : z * Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) = (‖z‖ : ℂ) := by
    calc _ = ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) *
            Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
          rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul,
            add_neg_cancel, Complex.exp_zero, mul_one]
  rw [Complex.exp_mul_I] at hrot
  have hre := congrArg Complex.re hrot
  have him := congrArg Complex.im hrot
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im] at hre him
  change d 0 * Real.cos (-z.arg) - d 1 * Real.sin (-z.arg) = ‖z‖ at hre
  change d 0 * Real.sin (-z.arg) + d 1 * Real.cos (-z.arg) = 0 at him
  rw [hnorm] at hre
  have hdn := norm_ne_zero_iff.mpr hd
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change Real.cos (-z.arg) * ((1 / (3 * ‖d‖)) * d 0) -
      Real.sin (-z.arg) * ((1 / (3 * ‖d‖)) * d 1) = 1 / 3 * 1
    field_simp [hdn]; linarith [hre]
  · change Real.sin (-z.arg) * ((1 / (3 * ‖d‖)) * d 0) +
      Real.cos (-z.arg) * ((1 / (3 * ‖d‖)) * d 1) = 1 / 3 * 0
    field_simp [hdn]; linarith [him]
  · change (1 / (3 * ‖d‖)) * d 2 = 1 / 3 * 0
    rw [hd₂, mul_zero, mul_zero]

private theorem T32_labelMotion_smooth (m : ℤ) {a : ℝ → E}
    (h : ContDiff ℝ 2 a) (ha : ∀ τ, a τ ∈ Metric.closedBall 0 1) :
    ContDiff ℝ 2 (coreMotion (fun τ => (T32_strandTube m).strand T32_supportRadius (ha τ))) := by
  change ContDiff ℝ 2 (fun p : ℝ × ℝ =>
    torusCenterline 3 2 T32_R0 T32_b (2 * Real.pi * p.2) +
      T32_supportRadius • ((a p.1) 0 • T32_strandNormal m (2 * Real.pi * p.2) +
        (a p.1) 1 • T32_strandBinormal m (2 * Real.pi * p.2)))
  have ht : ContDiff ℝ 2 (fun p : ℝ × ℝ => 2 * Real.pi * p.2) :=
    contDiff_const.mul contDiff_snd
  have hC := (torusCenterline_smooth 3 2 T32_R0 T32_b).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hN := (T32_strandNormal_smooth m).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hB := (T32_strandBinormal_smooth m).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have he (i : Fin 3) : ContDiff ℝ 2 (fun p : ℝ × ℝ => (a p.1) i) :=
    (EuclideanSpace.proj i).contDiff.comp (h.comp contDiff_fst)
  exact (hC.comp ht).add ((((he 0).smul (hN.comp ht)).add
    ((he 1).smul (hB.comp ht))).const_smul T32_supportRadius)

private theorem T32_strand_eq_pushOff (m : ℤ)
    (h : (1 / 3 : ℝ) • T32_refLabel ∈ Metric.closedBall 0 1) :
    (T32_strandTube m).strand T32_supportRadius h =
      (T32_woundRibbon m).pushOff T32_coherentRibbonWidth := by
  have hratio : T32_supportRadius * (1 / 3 : ℝ) = T32_coherentRibbonWidth := by
    unfold T32_supportRadius T32_coherentRibbonWidth; norm_num
  apply core_eq_of_position_tangent
  · funext s
    change torusCenterline 3 2 T32_R0 T32_b (2 * Real.pi * s) +
        T32_supportRadius • (((1 / 3 : ℝ) * 1) • T32_strandNormal m (2 * Real.pi * s) +
          ((1 / 3 : ℝ) * 0) • T32_strandBinormal m (2 * Real.pi * s)) =
      torusCenterline 3 2 T32_R0 T32_b (2 * Real.pi * s) +
        T32_coherentRibbonWidth • T32_strandNormal m (2 * Real.pi * s)
    simp only [mul_one, mul_zero, zero_smul, add_zero, smul_smul, hratio]
  · funext s
    change (2 * Real.pi) • deriv (torusCenterline 3 2 T32_R0 T32_b) (2 * Real.pi * s) +
        T32_supportRadius • ((2 * Real.pi) • (((1 / 3 : ℝ) * 1) •
            deriv (T32_strandNormal m) (2 * Real.pi * s) +
          ((1 / 3 : ℝ) * 0) • deriv (T32_strandBinormal m) (2 * Real.pi * s))) =
      (2 * Real.pi) • deriv (torusCenterline 3 2 T32_R0 T32_b) (2 * Real.pi * s) +
        T32_coherentRibbonWidth • ((2 * Real.pi) • deriv (T32_strandNormal m) (2 * Real.pi * s))
    simp only [mul_one, mul_zero, zero_smul, add_zero, smul_smul]
    congr 2
    rw [← hratio]
    ring

private theorem T32_strandPairDeformation (m : ℤ)
    {a b : E} (ha : a ∈ Metric.closedBall 0 1) (hb : b ∈ Metric.closedBall 0 1)
    (ha₂ : a 2 = 0) (hb₂ : b 2 = 0) (hab : a ≠ b) :
    RibbonPairDeformation ((T32_strandTube m).strand T32_supportRadius ha)
      ((T32_strandTube m).strand T32_supportRadius hb)
      (T32_woundRibbon m) T32_coherentRibbonWidth := by
  let d := b - a
  let z : ℂ := ⟨d 0, d 1⟩
  let r := 1 / (3 * ‖d‖)
  let d' : E := r • d
  let θ (τ : ℝ) := -T32_pairBlend τ * z.arg
  let A (τ : ℝ) := T32_rotateLabel (θ τ) ((1 - T32_pairBlend τ) • a + T32_pairBlend τ • (0 : E))
  let B (τ : ℝ) := T32_rotateLabel (θ τ) ((1 - T32_pairBlend τ) • b + T32_pairBlend τ • d')
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hr : 0 < r := by dsimp [r]; positivity
  have hd₂ : d 2 = 0 := by simp [d, ha₂, hb₂]
  have hd' : ‖d'‖ ≤ 1 := by
    dsimp only [d']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    dsimp only [r]; field_simp; linarith
  have ha' : ‖a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
  have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hblend (u v : E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (τ : ℝ) :
      (1 - T32_pairBlend τ) • u + T32_pairBlend τ • v ∈ Metric.closedBall 0 1 := by
    have h := T32_pairBlend_mem τ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h.2), abs_of_nonneg h.1]
    linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.2), mul_le_mul_of_nonneg_left hv h.1]
  have hA τ : A τ ∈ Metric.closedBall 0 1 := by
    simpa [A, Metric.mem_closedBall, dist_zero_right, T32_rotateLabel_norm] using
      hblend a 0 ha' (by simp) τ
  have hB τ : B τ ∈ Metric.closedBall 0 1 := by
    simpa [B, Metric.mem_closedBall, dist_zero_right, T32_rotateLabel_norm] using
      hblend b d' hb' hd' τ
  have hθ : ContDiff ℝ 2 θ := by unfold θ T32_pairBlend; fun_prop
  have hAs : ContDiff ℝ 2 A := T32_rotateLabel_smooth hθ (by unfold T32_pairBlend; fun_prop)
  have hBs : ContDiff ℝ 2 B := T32_rotateLabel_smooth hθ (by unfold T32_pairBlend; fun_prop)
  let T := T32_strandTube m
  let C (τ : ℝ) := T.strand T32_supportRadius (hA τ)
  let D (τ : ℝ) := T.strand T32_supportRadius (hB τ)
  have hDisjoint : DisjointCoreMotion C D Set.univ := by
    intro τ _
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, _, rfl⟩ ⟨t, _, heq⟩
    have hne : A τ ≠ B τ := by
      intro he
      have hh := T32_rotateLabel_injective (θ τ) he
      have hh' : (1 - T32_pairBlend τ + T32_pairBlend τ * r) • d = 0 := by
        calc _ = ((1 - T32_pairBlend τ) • b + T32_pairBlend τ • d') -
              ((1 - T32_pairBlend τ) • a + T32_pairBlend τ • (0 : E)) := by dsimp [d', d]; module
          _ = 0 := sub_eq_zero.mpr hh.symm
      have hc : 0 < 1 - T32_pairBlend τ + T32_pairBlend τ * r := by
        rcases lt_or_ge (T32_pairBlend τ) 1 with h | h
        · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg (T32_pairBlend_mem τ).1 hr.le)
        · have hh := le_antisymm (T32_pairBlend_mem τ).2 h
          simpa [hh] using hr
      exact smul_ne_zero hc.ne' hd hh'
    have hA₂ : A τ 2 = 0 := by simp [A, T32_rotateLabel, ha₂]
    have hB₂ : B τ 2 = 0 := by simp [B, T32_rotateLabel, d', hd₂, hb₂]
    exact T32_strandTube_position_ne_of_distinct_labels m
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hA τ)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hB τ) hA₂ hB₂ hne s t heq.symm
  have h0 : T32_pairBlend 0 = 0 := by simp [T32_pairBlend]
  have h1 : T32_pairBlend 1 = 1 := by norm_num [T32_pairBlend, Real.cos_pi]
  have hA0 : A 0 = a := by simp [A, θ, h0, T32_rotateLabel_zero_phase]
  have hB0 : B 0 = b := by simp [B, θ, h0, T32_rotateLabel_zero_phase]
  have hA1 : A 1 = 0 := by simp [A, h1, T32_rotateLabel]
  have hB1 : B 1 = (1 / 3 : ℝ) • T32_refLabel := by
    simpa [B, θ, h1, d', r] using T32_alignDifference_eq d hd hd₂
  refine ⟨C, D, Set.univ, isOpen_univ, isPreconnected_univ, Set.mem_univ _, Set.mem_univ _,
    (T32_labelMotion_smooth m hAs hA).contDiffOn,
    (T32_labelMotion_smooth m hBs hB).contDiffOn, hDisjoint, ?_, ?_, ?_, ?_⟩
  · change T.strand T32_supportRadius (hA 0) = T.strand T32_supportRadius ha; congr 1
  · change T.strand T32_supportRadius (hB 0) = T.strand T32_supportRadius hb; congr 1
  · apply core_eq_of_position_tangent
    · funext s
      change T.position T32_supportRadius (A 1, s) = T.core.position s
      simp [hA1, T, Tube.position, T32_strandTube, T32_strandOffset]
    · funext s
      change T.tangent T32_supportRadius (A 1, s) = T.core.tangent s
      simp [hA1, T, Tube.tangent, T32_strandTube, T32_strandOffsetTangent]
  · have hlabel : (1 / 3 : ℝ) • T32_refLabel ∈ Metric.closedBall 0 1 := hB1 ▸ hB 1
    refine Eq.trans ?_ (T32_strand_eq_pushOff m hlabel)
    change T.strand T32_supportRadius (hB 1) = T.strand T32_supportRadius hlabel; congr 1

/-- **Story 03 Claim 4a — Concrete `CoherentRibbon` realization for `T(3, 2)` (even `q = 2`):**
All distinct transverse labels in the planar support disk of `T32_strandProfile` deform
isotopically inside the certified `T(3, 2)` tube to `T32_woundRibbon m` at explicit
reference width `T32_coherentRibbonWidth = 28077 / 2400000`. -/
theorem T32_strandTube_coherentRibbon (m : ℤ) :
    CoherentRibbon (T32_strandTube m) T32_strandProfile (T32_woundRibbon m)
      T32_supportRadius T32_coherentRibbonWidth where
  axis := rfl
  transport := by
    filter_upwards [rubanStrandProfile_ae_third_eq_zero T32_profileGeometry] with a ha₂
    filter_upwards [rubanStrandProfile_ae_third_eq_zero T32_profileGeometry] with b hb₂
    intro ha hb hab
    exact T32_strandPairDeformation m ha hb ha₂ hb₂ hab

/-- **Story 03 Claim 4b — Concrete T015 total-helicity theorem for `T(3, 2)` (even `q = 2`):**
For any velocity field realizing the concrete `T32_strandTube m` with profile
`T32_strandProfile` and circulation `Γ` at explicit thickness `T32_supportRadius = 28077/800000`,
total helicity equals `Γ² (m - 6)` — discharging the existential width, atomless-profile,
and `CoherentRibbon` hypotheses of `torus_total_helicity_eq_m_sub_pq`. -/
theorem T32_coherentTube_total_helicity (m : ℤ) {u : Velocity}
    {region : Set Helicity.Coordinates} {t Γ : ℝ}
    (hReal : SelfRealization u region t (T32_strandTube m) T32_strandProfile Γ T32_supportRadius) :
    Helicity.total u region t = Γ ^ 2 * ((m : ℝ) - 6) := by
  have hw : T32_coherentRibbonWidth ∈ Ioo 0 T32_safeRibbonWidth :=
    ⟨T32_radii_hierarchy.1,
      T32_radii_hierarchy.2.1.trans (T32_radii_hierarchy.2.2.1.trans_le
        (by unfold T32_tubeRadius T32_safeRibbonWidth; exact le_rfl))⟩
  rw [total_eq_ribbonSelfHelicity hReal (rubanStrandProfile_measure_singleton T32_profileGeometry)
    (T32_strandTube_coherentRibbon m), (T32_woundRibbon_selfLinking_explicit m hw).2.2]

/-- Zero-circulation control (`Γ = 0 ⇒ H = 0`) on the concrete `T(3, 2)` coherent tube. -/
theorem T32_coherentTube_helicity_zero_circulation (m : ℤ) {u : Velocity}
    {region : Set Helicity.Coordinates} {t : ℝ}
    (hReal : SelfRealization u region t (T32_strandTube m) T32_strandProfile 0 T32_supportRadius) :
    Helicity.total u region t = 0 := by
  rw [T32_coherentTube_total_helicity m hReal]; ring

/-- Zero-linking control (`m = 6 ⇒ H = 0`) on the concrete `T(3, 2)` coherent tube. -/
theorem T32_coherentTube_helicity_zero_linking {u : Velocity}
    {region : Set Helicity.Coordinates} {t Γ : ℝ}
    (hReal : SelfRealization u region t (T32_strandTube 6) T32_strandProfile Γ T32_supportRadius) :
    Helicity.total u region t = 0 := by
  rw [T32_coherentTube_total_helicity 6 hReal]; ring

end

end SST.Verification.QuantitativeTorusGeometry
