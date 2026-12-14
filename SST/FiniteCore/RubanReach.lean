import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import SST.FiniteCore.RubanChordBounds
import SST.FiniteCore.RubanCurvature

/-!
# S2.3 — Quantitative Ruban metric reach (RC6.4)

Closes the RC6.4 primary obligation: for `R0 > 0` and `0.150 ≤ b ≤ 0.156`, the analytic
Ruban centerline `X_b` has metric reach at least `rubanReachCandidate R0 = 0.140385 * R0`
(Federer-style reach: every point within that distance of the curve has a unique nearest
point on the curve).

## Route

Amendment D strengthens the near-diagonal region of `RubanNormalSeparation.lean` by
replacing the coarse acceleration bound `19 R0` with the exact `(4+15b) R0` bound from
`RubanAcceleration.lean`. Combined with the (unchanged) intermediate/antipodal region
estimates, this gives three region-specific normal-radius thresholds; each exceeds
`rubanReachCandidate R0` throughout the primary window `3/20 ≤ b ≤ 39/250`. The periodic
reduction of `RubanChordBounds.lean` extends the resulting all-normal strict nearest-point
inequality from `|s-t| ≤ π` to arbitrary real parameters, and compactness of the (closed,
periodic) centerline image supplies existence of a nearest point. Together these give the
kernel-checked metric reach lower bound `rubanReach_ge_certifiedRadius`.

This is a **lower bound**, not a claim of the exact reach value, and not a claim that the
curvature certificates of `RubanCurvature.lean` alone constitute a reach theorem.
-/

namespace SST.FiniteCore

open Real Filter
open scoped InnerProductSpace

/-! ### Amendment D near-diagonal MVT bounds (replacing the coarse `19 R0` bound) -/

/-- Amendment D pointwise acceleration-projection bound: `(4+15b) R0 ‖n‖` in place of the
coarse `19 R0 ‖n‖` bound of `abs_inner_rubanAcceleration_le`. Needs only `b, R0 ≥ 0`. -/
theorem abs_inner_rubanAcceleration_le_D {R0 b s : ℝ} {n : EulerSpace3} {u : ℝ}
    (hR0 : 0 ≤ R0) (hb0 : 0 ≤ b) :
    |⟪n, rubanAcceleration R0 b (s + u)⟫_ℝ| ≤ (4 + 15 * b) * R0 * ‖n‖ := by
  have hAnorm : ‖rubanAcceleration R0 b (s + u)‖ ≤ (4 + 15 * b) * R0 :=
    rubanAcceleration_norm_le_of_nonneg hR0 hb0
  have hCS : |⟪n, rubanAcceleration R0 b (s + u)⟫_ℝ| ≤
      ‖n‖ * ‖rubanAcceleration R0 b (s + u)‖ := abs_real_inner_le_norm _ _
  calc |⟪n, rubanAcceleration R0 b (s + u)⟫_ℝ|
      ≤ ‖n‖ * ‖rubanAcceleration R0 b (s + u)‖ := hCS
    _ ≤ ‖n‖ * ((4 + 15 * b) * R0) := mul_le_mul_of_nonneg_left hAnorm (norm_nonneg _)
    _ = (4 + 15 * b) * R0 * ‖n‖ := by ring

/-- Amendment D scalar double-MVT bound on the normal projection: `|f(h)| ≤ (4+15b) R0 ‖n‖
h²`, sharpening `abs_rubanNormalProj_le`'s `19 R0 ‖n‖ h²`. Reuses the generic double-MVT
helper `abs_of_double_mvt` from `RubanNormalSeparation.lean`. -/
theorem abs_rubanNormalProj_le_D {R0 b s : ℝ} {n : EulerSpace3} {h : ℝ}
    (hR0 : 0 ≤ R0) (hb0 : 0 ≤ b)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0) :
    |rubanNormalProj R0 b s n h| ≤ (4 + 15 * b) * R0 * ‖n‖ * h ^ 2 := by
  let f := rubanNormalProj R0 b s n
  let f' := fun u : ℝ => ⟪n, rubanVelocity R0 b (s + u)⟫_ℝ
  let f'' := fun u : ℝ => ⟪n, rubanAcceleration R0 b (s + u)⟫_ℝ
  have hf0 : f 0 = 0 := rubanNormalProj_zero R0 b s n
  have hf'0 : f' 0 = 0 := by simpa [f', add_zero] using hn
  have hf : ∀ x, HasDerivAt f (f' x) x := hasDerivAt_rubanNormalProj R0 b s n
  have hf' : ∀ x, HasDerivAt f' (f'' x) x := hasDerivAt_rubanNormalProj_deriv R0 b s n
  have hbound : ∀ x, |f'' x| ≤ (4 + 15 * b) * R0 * ‖n‖ := fun x =>
    abs_inner_rubanAcceleration_le_D (s := s) (u := x) hR0 hb0
  have hM : 0 ≤ (4 + 15 * b) * R0 * ‖n‖ := by positivity
  simpa [f] using abs_of_double_mvt (f := f) (f' := f') (f'' := f'')
    hf0 hf'0 hf hf' hbound hM

/-- Amendment D near-region strict nearest-point gap, parametrized directly by an explicit
normal-radius threshold (rather than `rubanSafeRadius`): for `‖n‖` below the threshold
`R0 * (9801/2500) * (1-b)² / (2(4+15b))`, the squared nearest-point gap is strictly
positive. Same chord/MVT structure as `rubanNormal_near_region_strict`, with the
Amendment D acceleration bound `(4+15b) R0` in place of `19 R0`. -/
theorem rubanNormal_near_region_strict_D {R0 b s t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0)
    (hnorm : ‖n‖ < R0 * (9801 / 2500) * (1 - b) ^ 2 / (2 * (4 + 15 * b)))
    {d : ℝ} (hd : d = |t - s|)
    (hd0 : 0 < d) (hd1 : d ≤ rubanChordSplitDelta) :
    0 < ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 - ‖n‖ ^ 2 := by
  have hchord :=
    rubanCenterline_near_chord_le (R0 := R0) (b := b) (s := s) (t := t)
      hR0 hb0 hb1 (d := d) (by rw [hd, abs_sub_comm]) hd0 hd1
  have hident := rubanNormalDisplacement_sq_diff
    (rubanCenterline R0 b s) (rubanCenterline R0 b t) n
  have hproj :
      |⟪n, rubanCenterline R0 b s - rubanCenterline R0 b t⟫_ℝ| ≤
        (4 + 15 * b) * R0 * ‖n‖ * d ^ 2 := by
    have hEq :
        ⟪n, rubanCenterline R0 b s - rubanCenterline R0 b t⟫_ℝ =
          -rubanNormalProj R0 b s n (t - s) := by
      have : rubanCenterline R0 b t = rubanCenterline R0 b (s + (t - s)) := by simp
      rw [this, rubanNormalProj, ← neg_sub, inner_neg_right]
    rw [hEq, abs_neg]
    have hle :=
      abs_rubanNormalProj_le_D (R0 := R0) (b := b) (s := s) (n := n) (h := t - s)
        hR0.le hb0.le hn
    have hdd : (t - s) ^ 2 = d ^ 2 := by rw [hd, sq_abs]
    simpa [hdd] using hle
  have hchord_sq :
      (9801 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 ≤
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := by
    set a := (99 / 50 : ℝ) * (1 - b) * R0 * d
    have ha_nonneg : 0 ≤ a := by positivity
    have hmul := mul_self_le_mul_self ha_nonneg hchord
    have ha : a * a = (9801 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 := by
      simp only [a]; ring
    have hb :
        ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ *
            ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ =
          ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ ^ 2 := (pow_two _).symm
    rwa [ha, hb] at hmul
  have hcross :
      2 * ⟪n, rubanCenterline R0 b s - rubanCenterline R0 b t⟫_ℝ ≥
        -(2 * (4 + 15 * b) * R0 * ‖n‖ * d ^ 2) := by
    have h := neg_le_of_abs_le hproj
    linarith
  have hgap :
      ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 - ‖n‖ ^ 2 ≥
        (9801 / 2500) * (1 - b) ^ 2 * R0 ^ 2 * d ^ 2 -
          2 * (4 + 15 * b) * R0 * ‖n‖ * d ^ 2 := by
    rw [hident]
    linarith [hchord_sq, hcross]
  have hposdenom : 0 < 2 * (4 + 15 * b) := by positivity
  have hmulthresh :
      2 * (4 + 15 * b) * ‖n‖ <
        2 * (4 + 15 * b) * (R0 * (9801 / 2500) * (1 - b) ^ 2 / (2 * (4 + 15 * b))) :=
    mul_lt_mul_of_pos_left hnorm hposdenom
  have heqthresh :
      2 * (4 + 15 * b) * (R0 * (9801 / 2500) * (1 - b) ^ 2 / (2 * (4 + 15 * b))) =
        R0 * (9801 / 2500) * (1 - b) ^ 2 := by
    field_simp
  rw [heqthresh] at hmulthresh
  have hfactor : 0 < R0 * d ^ 2 := mul_pos hR0 (pow_pos hd0 2)
  have hstep :
      0 < R0 * d ^ 2 * ((9801 / 2500) * (1 - b) ^ 2 * R0 - 2 * (4 + 15 * b) * ‖n‖) := by
    apply mul_pos hfactor
    nlinarith [hmulthresh]
  nlinarith [hgap, hstep]

/-! ### Window threshold comparisons: each region threshold exceeds `rubanReachCandidate` -/

/-- Near-region threshold comparison (RC6.4 key inequality): at the worst-case window
endpoint `b = 39/250`, `(9801/2500)(1-b)²/(2(4+15b)) ≈ 0.220 > 0.140385`. The coefficient
is decreasing in `b`, so the window minimum occurs at `b = 39/250`. -/
theorem ruban_reachCandidate_lt_near_threshold {R0 b : ℝ} (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    rubanReachCandidate R0 < R0 * (9801 / 2500) * (1 - b) ^ 2 / (2 * (4 + 15 * b)) := by
  have hposb : 0 < 4 + 15 * b := by nlinarith [hb_lo]
  have hpos2 : 0 < 2 * (4 + 15 * b) := by linarith
  have hcoeff : (0.140385 : ℝ) * (2 * (4 + 15 * b)) < (9801 / 2500) * (1 - b) ^ 2 := by
    nlinarith [hb_lo, hb_hi, sq_nonneg (b - 39 / 250),
      mul_nonneg (sub_nonneg.mpr hb_lo) (sub_nonneg.mpr hb_hi)]
  have hmul := mul_lt_mul_of_pos_left hcoeff hR0
  rw [rubanReachCandidate, lt_div_iff₀ hpos2]
  nlinarith [hmul]

/-- Intermediate-region threshold comparison: `(19/100)(1-b) ≥ 0.140385` for `b ≤ 0.156`. -/
theorem ruban_reachCandidate_le_intermediate_threshold {R0 b : ℝ} (hR0 : 0 < R0)
    (hb_hi : b ≤ 39 / 250) :
    rubanReachCandidate R0 ≤ (19 / 100) * (1 - b) * R0 := by
  have hcoeff : (0.140385 : ℝ) ≤ (19 / 100) * (1 - b) := by nlinarith [hb_hi]
  unfold rubanReachCandidate
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hR0.le]

/-- Antipodal-region threshold comparison: `(191/200) b ≥ 0.140385` for `b ≥ 0.150`. -/
theorem ruban_reachCandidate_le_antipodal_threshold {R0 b : ℝ} (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) :
    rubanReachCandidate R0 ≤ (191 / 200) * b * R0 := by
  have hcoeff : (0.140385 : ℝ) ≤ (191 / 200) * b := by nlinarith [hb_lo]
  unfold rubanReachCandidate
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hR0.le]

/-! ### Certified all-normal nearest-point inequality on the primary window -/

/-- All-normal strict nearest-point inequality at the certified radius
`rubanReachCandidate R0`, for `0 < |s-t| ≤ π` and `b` in the RC6.4 primary window
`3/20 ≤ b ≤ 39/250`. Strengthens `rubanNormal_all_nearest_point` (which uses the coarse
`rubanSafeRadius`) via the Amendment D near-region bound and the window threshold
comparisons above. -/
theorem rubanNormal_all_nearest_point_certified {R0 b s t : ℝ} {n : EulerSpace3}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (hn : ⟪n, rubanVelocity R0 b s⟫_ℝ = 0)
    (hnorm : ‖n‖ < rubanReachCandidate R0)
    (hne : s ≠ t)
    {d : ℝ} (hd : d = |s - t|) (hdπ : d ≤ Real.pi) :
    ‖n‖ ^ 2 < ‖rubanCenterline R0 b s + n - rubanCenterline R0 b t‖ ^ 2 := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  have hd0 : 0 < d := by
    rw [hd, abs_pos]; exact sub_ne_zero.mpr hne
  rcases le_total d rubanChordSplitDelta with hnear | hmid
  · have hnlt : ‖n‖ < R0 * (9801 / 2500) * (1 - b) ^ 2 / (2 * (4 + 15 * b)) :=
      lt_trans hnorm (ruban_reachCandidate_lt_near_threshold hR0 hb_lo hb_hi)
    have hgap :=
      rubanNormal_near_region_strict_D (R0 := R0) (b := b) (s := s) (t := t) (n := n)
        hR0 hb0 hb1 hn hnlt (d := d) (by rw [hd, abs_sub_comm]) hd0 hnear
    linarith [hgap]
  · rcases le_total d (Real.pi - rubanChordSplitDelta) with hint | hanti
    · have hthresh := ruban_reachCandidate_le_intermediate_threshold (R0 := R0) (b := b) hR0 hb_hi
      have hlt : ‖n‖ < (19 / 100) * (1 - b) * R0 := lt_of_lt_of_le hnorm hthresh
      have hhalf :=
        rubanCenterline_intermediate_half_chord_le (R0 := R0) (b := b) (s := s) (t := t)
          hR0 hb0 hb1 (d := d) hd hmid hint
      have hchord : 2 * ‖n‖ < ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ := by
        have h2 : 2 * ‖n‖ < 2 * ((19 / 100) * (1 - b) * R0) :=
          mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
        linarith [hhalf, h2]
      exact rubanNormal_nearest_of_chord hchord
    · have hthresh := ruban_reachCandidate_le_antipodal_threshold (R0 := R0) (b := b) hR0 hb_lo
      have hlt : ‖n‖ < (191 / 200) * b * R0 := lt_of_lt_of_le hnorm hthresh
      have hhalf :=
        rubanCenterline_antipodal_half_chord_le (R0 := R0) (b := b) (s := s) (t := t)
          hR0 hb0 hb1 (d := d) hd hanti hdπ
      have hchord : 2 * ‖n‖ < ‖rubanCenterline R0 b s - rubanCenterline R0 b t‖ := by
        have h2 : 2 * ‖n‖ < 2 * ((191 / 200) * b * R0) :=
          mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
        linarith [hhalf, h2]
      exact rubanNormal_nearest_of_chord hchord

/-! ### Metric reach packaging -/

/-- Image set of the analytic Ruban centerline. -/
noncomputable def rubanCenterlineImage (R0 b : ℝ) : Set EulerSpace3 :=
  Set.range (rubanCenterline R0 b)

/-- `p` is the unique nearest point to `x` on `S` (Federer's local reach predicate):
`p ∈ S` minimizes distance to `x` over `S`, and is the only minimizer. -/
def IsUniqueNearestPt (S : Set EulerSpace3) (x p : EulerSpace3) : Prop :=
  p ∈ S ∧ (∀ q ∈ S, dist x p ≤ dist x q) ∧ (∀ q ∈ S, dist x q = dist x p → q = p)

/-- `S` has metric reach at least `ρ`: every point within distance `ρ` of some point of `S`
has a unique nearest point on `S`. This is the standard (Federer 1959) local-reach lower
bound predicate, specialized to a nonempty subset of Euclidean space. -/
def HasReachAtLeast (S : Set EulerSpace3) (ρ : ℝ) : Prop :=
  ∀ x : EulerSpace3, (∃ p ∈ S, dist x p < ρ) → ∃ p, IsUniqueNearestPt S x p

/-- The squared-distance function to a point `x`, as a real function of the angular
parameter: `g(s) = ⟪x - X_b(s), x - X_b(s)⟫`. -/
private noncomputable def rubanDistSq (R0 b : ℝ) (x : EulerSpace3) (s : ℝ) : ℝ :=
  ⟪x - rubanCenterline R0 b s, x - rubanCenterline R0 b s⟫_ℝ

private theorem rubanDistSq_eq_norm_sq (R0 b : ℝ) (x : EulerSpace3) (s : ℝ) :
    rubanDistSq R0 b x s = ‖x - rubanCenterline R0 b s‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

private theorem rubanDistSq_continuous (R0 b : ℝ) (x : EulerSpace3) :
    Continuous (rubanDistSq R0 b x) := by
  have hcont : Continuous (fun s => x - rubanCenterline R0 b s) :=
    continuous_const.sub
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_rubanCenterline R0 b s).continuousAt)
  exact hcont.inner hcont

private theorem rubanDistSq_hasDerivAt (R0 b : ℝ) (x : EulerSpace3) (s : ℝ) :
    HasDerivAt (rubanDistSq R0 b x)
      (-2 * ⟪x - rubanCenterline R0 b s, rubanVelocity R0 b s⟫_ℝ) s := by
  have hh : HasDerivAt (fun u => x - rubanCenterline R0 b u) (-rubanVelocity R0 b s) s :=
    (hasDerivAt_rubanCenterline R0 b s).const_sub x
  have hinter := HasDerivAt.inner (𝕜 := ℝ) hh hh
  have hc := real_inner_comm (rubanVelocity R0 b s) (x - rubanCenterline R0 b s)
  have hval :
      ⟪x - rubanCenterline R0 b s, -rubanVelocity R0 b s⟫_ℝ +
          ⟪-rubanVelocity R0 b s, x - rubanCenterline R0 b s⟫_ℝ =
        -2 * ⟪x - rubanCenterline R0 b s, rubanVelocity R0 b s⟫_ℝ := by
    simp only [inner_neg_right, inner_neg_left]
    linarith [hc]
  rw [hval] at hinter
  exact hinter

/-- Every real parameter has a representative in `Ioc 0 (2π)` giving the same `rubanDistSq`
value (periodic reduction specialized to the fundamental domain `[0,2π]`). -/
private theorem rubanDistSq_periodic_rep (R0 b : ℝ) (x : EulerSpace3) (t : ℝ) :
    ∃ t' ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), rubanDistSq R0 b x t' = rubanDistSq R0 b x t := by
  obtain ⟨t', ht'mem, ht'eq⟩ := exists_rep_Ioc_at (rubanCenterline_periodic R0 b) 0 t
  exact ⟨t', by simpa using ht'mem, by simp [rubanDistSq, ht'eq]⟩

/-- A global minimizer of `rubanDistSq` over the compact fundamental domain `[0,2π]` is a
global minimizer over *all* reals, via the periodic representative above. -/
private theorem rubanDistSq_isMinOn_univ {R0 b : ℝ} (x : EulerSpace3) {s0 : ℝ}
    (hs0 : IsMinOn (rubanDistSq R0 b x) (Set.Icc 0 (2 * Real.pi)) s0) :
    IsMinOn (rubanDistSq R0 b x) Set.univ s0 := by
  intro t _
  obtain ⟨t', ht'mem, ht'eq⟩ := rubanDistSq_periodic_rep R0 b x t
  have ht'Icc : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht'mem.1.le, ht'mem.2⟩
  calc rubanDistSq R0 b x s0 ≤ rubanDistSq R0 b x t' := hs0 ht'Icc
    _ = rubanDistSq R0 b x t := ht'eq

/-- Existence of a global angular minimizer of distance-squared to any point `x`, via
compactness of `[0,2π]` and the periodicity upgrade above. -/
private theorem ruban_exists_global_nearest_param (R0 b : ℝ) (x : EulerSpace3) :
    ∃ s0 : ℝ, IsMinOn (rubanDistSq R0 b x) Set.univ s0 := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_rfl, by positivity⟩
  obtain ⟨s0, _, hmin⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn hne
      (rubanDistSq_continuous R0 b x).continuousOn
  exact ⟨s0, rubanDistSq_isMinOn_univ x hmin⟩

/-- **RC6.4 main theorem.** For `R0 > 0` and `3/20 ≤ b ≤ 39/250` (i.e. `0.150 ≤ b ≤
0.156`), the analytic Ruban centerline image has metric reach at least
`rubanReachCandidate R0 = 0.140385 * R0`. This is a certified lower bound on the reach,
not a claim of the exact value. -/
theorem rubanReach_ge_certifiedRadius {R0 b : ℝ} (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    HasReachAtLeast (rubanCenterlineImage R0 b) (rubanReachCandidate R0) := by
  intro x hx
  obtain ⟨s0, hs0min⟩ := ruban_exists_global_nearest_param R0 b x
  -- Step 1: Fermat's theorem gives orthogonality of the displacement `n` to the tangent.
  have hlocalmin : IsLocalMin (rubanDistSq R0 b x) s0 := hs0min.isLocalMin Filter.univ_mem
  have hderiv := rubanDistSq_hasDerivAt R0 b x s0
  have hzero := hlocalmin.hasDerivAt_eq_zero hderiv
  have horth : ⟪x - rubanCenterline R0 b s0, rubanVelocity R0 b s0⟫_ℝ = 0 := by
    linarith [hzero]
  set p0 := rubanCenterline R0 b s0 with hp0_def
  set n := x - p0 with hn_def
  have hXn : p0 + n = x := by simp [hn_def]
  -- Step 2: `‖n‖ < rubanReachCandidate R0`, from global minimality and the witness in `hx`.
  obtain ⟨pw, ⟨tw, hpw_eq⟩, hpw_lt⟩ := hx
  have hgtw : rubanDistSq R0 b x s0 ≤ rubanDistSq R0 b x tw := hs0min (Set.mem_univ tw)
  have hnormn : ‖n‖ ^ 2 ≤ ‖x - rubanCenterline R0 b tw‖ ^ 2 := by
    simpa [rubanDistSq_eq_norm_sq, hn_def, hp0_def] using hgtw
  have hpwdist : ‖x - rubanCenterline R0 b tw‖ < rubanReachCandidate R0 := by
    have : dist x pw = ‖x - rubanCenterline R0 b tw‖ := by rw [dist_eq_norm, hpw_eq]
    rwa [this] at hpw_lt
  have hρpos : 0 < rubanReachCandidate R0 := by unfold rubanReachCandidate; positivity
  have hnlt : ‖n‖ < rubanReachCandidate R0 := by
    have hsqlt : ‖n‖ ^ 2 < rubanReachCandidate R0 ^ 2 := by
      have hwnn : 0 ≤ ‖x - rubanCenterline R0 b tw‖ := norm_nonneg _
      calc ‖n‖ ^ 2 ≤ ‖x - rubanCenterline R0 b tw‖ ^ 2 := hnormn
        _ < rubanReachCandidate R0 ^ 2 := by
            have := mul_self_lt_mul_self hwnn hpwdist
            simpa [pow_two] using this
    have hnnn : 0 ≤ ‖n‖ := norm_nonneg _
    nlinarith [hsqlt, hnnn, hρpos]
  -- Step 3: `p0` is the unique nearest point.
  refine ⟨p0, ⟨s0, rfl⟩, ?_, ?_⟩
  · rintro q ⟨t, rfl⟩
    have hgt : rubanDistSq R0 b x s0 ≤ rubanDistSq R0 b x t := hs0min (Set.mem_univ t)
    have hle2 : ‖x - p0‖ ^ 2 ≤ ‖x - rubanCenterline R0 b t‖ ^ 2 := by
      simpa [rubanDistSq_eq_norm_sq, hp0_def] using hgt
    have h1 : dist x p0 = ‖x - p0‖ := dist_eq_norm x p0
    have h2 : dist x (rubanCenterline R0 b t) = ‖x - rubanCenterline R0 b t‖ :=
      dist_eq_norm x (rubanCenterline R0 b t)
    rw [h1, h2]
    exact le_of_sq_le_sq hle2 (norm_nonneg _)
  · rintro q ⟨t, rfl⟩ hdeq
    by_contra hne
    have h1 : dist x (rubanCenterline R0 b t) = ‖x - rubanCenterline R0 b t‖ :=
      dist_eq_norm x (rubanCenterline R0 b t)
    have h2 : dist x p0 = ‖x - p0‖ := dist_eq_norm x p0
    rw [h1, h2] at hdeq
    have hdeqsq : ‖x - rubanCenterline R0 b t‖ ^ 2 = ‖n‖ ^ 2 := by
      rw [hdeq]
    obtain ⟨t', ht'eq, hd'⟩ := ruban_periodic_reduction R0 b s0 t
    by_cases hst : t' = s0
    · apply hne
      rw [← ht'eq, hst]
    · have hne' : s0 ≠ t' := Ne.symm hst
      have hnearest :=
        rubanNormal_all_nearest_point_certified (R0 := R0) (b := b) (s := s0) (t := t')
          (n := n) hR0 hb_lo hb_hi horth hnlt hne' (d := |s0 - t'|) rfl hd'
      have hXeq : p0 + n - rubanCenterline R0 b t' = x - rubanCenterline R0 b t' := by
        rw [hXn]
      rw [hXeq] at hnearest
      have : ‖x - rubanCenterline R0 b t'‖ ^ 2 = ‖n‖ ^ 2 := by
        rw [ht'eq]; exact hdeqsq
      linarith [hnearest, this]

/-! ### Scaling and dimensional consistency (RC6.4 §18) -/

/-- The analytic centerline is homogeneous of degree one in the torus scale `R0`. -/
theorem rubanCenterline_smul (c R0 b t : ℝ) :
    rubanCenterline (c * R0) b t = c • rubanCenterline R0 b t := by
  simp [rubanCenterline, mul_assoc, smul_add, smul_smul]

/-- Image homogeneity: scaling `R0` scales the entire centerline image. -/
theorem rubanCenterlineImage_smul (c R0 b : ℝ) :
    rubanCenterlineImage (c * R0) b =
      (fun x : EulerSpace3 => c • x) '' rubanCenterlineImage R0 b := by
  ext x
  simp only [rubanCenterlineImage, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨rubanCenterline R0 b t, ⟨t, rfl⟩, ?_⟩
    exact (rubanCenterline_smul c R0 b t).symm
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ?_⟩
    exact rubanCenterline_smul c R0 b t

/-- The certified reach candidate scales with `R0`. -/
theorem rubanReachCandidate_smul (c R0 : ℝ) :
    rubanReachCandidate (c * R0) = c * rubanReachCandidate R0 := by
  unfold rubanReachCandidate
  ring

/-- Scaled reach lower bound: for positive uniform scale `c`,
`reach(c · X_b) ≥ c · 0.140385 · R0` on the primary amplitude window. -/
theorem rubanReach_ge_certifiedRadius_scale {R0 c b : ℝ} (hc : 0 < c) (hR0 : 0 < R0)
    (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250) :
    HasReachAtLeast (rubanCenterlineImage (c * R0) b) (c * rubanReachCandidate R0) := by
  have h := rubanReach_ge_certifiedRadius (R0 := c * R0) (b := b)
    (mul_pos hc hR0) hb_lo hb_hi
  rwa [rubanReachCandidate_smul] at h

/-- Dimensional bookkeeping (documentation only): `R0` and reach have length dimension;
`b` and angular labels are dimensionless; curvature has inverse-length dimension.
Do not identify `b·R0`, ribbon width, physical `r_c`, or geometric reach. -/
def rubanReachDimensionalNotes : String :=
  "R0_LENGTH; b_DIMENSIONLESS; angular_label_DIMENSIONLESS; curvature_INV_LENGTH; reach_LENGTH; NOT_IDENTIFIED_WITH_bR0_OR_rc"

theorem rubanReachDimensionalNotes_recorded :
    rubanReachDimensionalNotes =
      "R0_LENGTH; b_DIMENSIONLESS; angular_label_DIMENSIONLESS; curvature_INV_LENGTH; reach_LENGTH; NOT_IDENTIFIED_WITH_bR0_OR_rc" :=
  rfl

/-! ### Status / obligation closure -/

/-- RC6.4 main obligation status: the certified lower bound `rubanReach_ge_certifiedRadius`
closes the quantitative reach obligation for the primary window. This records a lower
bound on the metric reach, not the exact reach value. -/
def rubanAnalyticReachStatus : String :=
  "CLOSED_A008_ANALYTIC_REACH_LOWER_BOUND_0p150_0p156"

theorem ruban_analytic_reach_status_recorded :
    rubanAnalyticReachStatus = "CLOSED_A008_ANALYTIC_REACH_LOWER_BOUND_0p150_0p156" :=
  rfl

end SST.FiniteCore
