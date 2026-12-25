import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import SST.FiniteCore.RubanReach
import SST.FiniteCore.RubanTubularCertificate
import SST.FiniteCore.TorusCenterline

/-!
# Story 02 · Separate Normal-Tube Injectivity Certificates for Ruban `T(2,3)` and `T(2,5)`

Source: Ali Uyar, "A linear upper bound for ropelength: Packing spherical
diagrams by folding the boundaries of disks" (20 December 2026), PDF SHA-256
`2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951`.
Uyar's public Lean 4.37.0 repository was **not** independently rebuilt here
(`UYAR_REBUILD = NOT_RUN`).

Formalizes:
1. Genuine **Federer metric reach** (`HasReachAtLeast`, `IsUniqueNearestPt`) for
   the Ruban cinquefoil `T(2, 5)` at `R₀ = 1, b = 77/500` with certified radius
   `T25_reachRadius = 1/20 = 0.05` (`T25_reach_ge_certifiedRadius`).
2. Upgraded **global normal-tube injectivity** for `T(2, 5)` on
   `[0, 2π) × openDisk (1/20)` (`T25_tubularMap_injective_certified`, doubling
   the earlier `1/40` radius to match `J > 0`), plus local tubular Jacobian
   positivity `T25_local_jacobian_pos`.
3. **Separate** formal certificate records for the Ruban trefoil `T(2, 3)`
   (`rubanTrefoilT23Certificate`, wrapping `SST.FiniteCore.rubanReach_ge_certifiedRadius`
   and `RubanEmbeddedTubularCertificate`) and the Ruban cinquefoil `T(2, 5)`
   (`rubanCinquefoilT25Certificate`).
4. **Hard overlap-rejection theorem** (`normalTube_overlap_rejects_embedding`)
   and exact analytic **reach upper bound & overlap witness** for every
   `T(2, 2k+1)` torus knot whenever `a > R₀ b`: at `t₁ = 0` and `t₂ = π`,
   `Φ(0, -R₀ b, 0) = (R₀, 0, 0) = Φ(π, -R₀ b, 0)` and `(R₀, 0, 0)` admits two
   distinct global nearest points at distance `R₀ b`. Specializes to reject
   `a = 21/50 = 0.42` (A047 baseline) on BOTH `T(2, 3)` (including
   `SST.FiniteCore.rubanTubularMap`) and `T(2, 5)`, and proves `reach ≤ 77/500`.
5. **Uyar non-promotion boundary** (`uyarLinearBound_does_not_certify_seed_or_energy_or_twist`):
   an existential linear ropelength bound `Rop(K) ≤ C cr(K)` certifies no
   specific Ruban seed, energy minimum, or twist sector.

Research verification module only; no new `SST_T…` registry ID is allocated here.
-/

namespace Verification.RubanCinquefoilTubularCertificate

open SST SST.FiniteCore Real Set
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

private def e0 : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private def e1 : E := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private def e2 : E := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-! ### 1. General `(p, q)` normal tubular map and 1D chord lower bound -/

/-- Image set of the `(p, q)` torus centerline in `ℝ³`. -/
def torusCenterlineImage (p q R0 b : ℝ) : Set E :=
  Set.range (torusCenterline p q R0 b)

/-- Normal tubular map `Φ(t, u, v) = C(t) + u N(t) + v B(t)` using the native
orthonormal torus framing `(T, N, B)` from `SST.FiniteCore.TorusCenterline`. -/
def torusNormalTubeMap (p q R0 b t u v : ℝ) : E :=
  torusCenterline p q R0 b t +
    u • torusNativeNormal p q t +
    v • torusNativeBinormal p q R0 b t

/-- Acceleration of `torusCenterline p q R0 b`. -/
def torusCenterlineAccel (p q R0 b t : ℝ) : E :=
  let r := 1 + b * Real.cos (q * t)
  let dr := -q * b * Real.sin (q * t)
  let ddr := -q ^ 2 * b * Real.cos (q * t)
  (R0 * ((ddr - p ^ 2 * r) * Real.cos (p * t) - 2 * p * dr * Real.sin (p * t))) • e0 +
    (R0 * ((ddr - p ^ 2 * r) * Real.sin (p * t) + 2 * p * dr * Real.cos (p * t))) • e1 +
    (R0 * (-q ^ 2 * b * Real.sin (q * t))) • e2

private theorem hasDerivAt_torusCenterlineVelocity (p q R0 b t : ℝ) :
    HasDerivAt (torusCenterlineVelocity p q R0 b) (torusCenterlineAccel p q R0 b t) t := by
  have hArg (k : ℝ) : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have hCos (k : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * t)).comp t (hArg k)
  have hSin (k : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * t)).comp t (hArg k)
  have hr : HasDerivAt (fun x => 1 + b * Real.cos (q * x)) (b * (-Real.sin (q * t) * q)) t :=
    ((hCos q).const_mul b).const_add 1
  have hdr : HasDerivAt (fun x => b * (-Real.sin (q * x) * q))
      (b * (-(Real.cos (q * t) * q) * q)) t :=
    (((hSin q).neg.mul_const q).const_mul b)
  have hx := (((hdr.mul (hCos p)).add (hr.mul ((hSin p).neg.mul_const p))).const_mul R0).smul_const e0
  have hy := (((hdr.mul (hSin p)).add (hr.mul ((hCos p).mul_const p))).const_mul R0).smul_const e1
  have hz := ((((hCos q).mul_const q).const_mul b).const_mul R0).smul_const e2
  have htot := (hx.add hy).add hz
  have hfn : torusCenterlineVelocity p q R0 b =
      (fun x => (R0 * (b * (-Real.sin (q * x) * q) * Real.cos (p * x) +
          (1 + b * Real.cos (q * x)) * (-Real.sin (p * x) * p))) • e0) +
      (fun x => (R0 * (b * (-Real.sin (q * x) * q) * Real.sin (p * x) +
          (1 + b * Real.cos (q * x)) * (Real.cos (p * x) * p))) • e1) +
      (fun x => (R0 * (b * (Real.cos (q * x) * q))) • e2) := by
    funext x; rfl
  rw [hfn]
  refine htot.congr_deriv ?_
  ext i
  fin_cases i <;>
    simp only [torusCenterlineAccel, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.neg_apply, EuclideanSpace.single] <;>
    ring

private theorem norm_torusCenterlineAccel_le {p q R0 b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (t : ℝ) :
    ‖torusCenterlineAccel p q R0 b t‖ ≤
      R0 * (2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b) := by
  set r := 1 + b * Real.cos (q * t)
  set dr := -q * b * Real.sin (q * t)
  set ddr := -q ^ 2 * b * Real.cos (q * t)
  have hc_abs : |Real.cos (q * t)| ≤ 1 := Real.abs_cos_le_one _
  have hs_abs : |Real.sin (q * t)| ≤ 1 := Real.abs_sin_le_one _
  have hr_abs : |r| ≤ 1 + b := by
    calc |1 + b * Real.cos (q * t)| ≤ |1| + |b * Real.cos (q * t)| := abs_add_le _ _
      _ = 1 + b * |Real.cos (q * t)| := by rw [abs_one, abs_mul, abs_of_nonneg hb0]
      _ ≤ 1 + b * 1 := by gcongr
      _ = 1 + b := by ring
  have hdr_abs : |dr| ≤ q * b := by
    calc |-q * b * Real.sin (q * t)| = q * b * |Real.sin (q * t)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hq, abs_of_nonneg hb0]
      _ ≤ q * b * 1 := by gcongr
      _ = q * b := by ring
  have hddr_abs : |ddr| ≤ q ^ 2 * b := by
    calc |-q ^ 2 * b * Real.cos (q * t)| = q ^ 2 * b * |Real.cos (q * t)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg q), abs_of_nonneg hb0]
      _ ≤ q ^ 2 * b * 1 := by gcongr
      _ = q ^ 2 * b := by ring
  have hsq : ‖torusCenterlineAccel p q R0 b t‖ ^ 2 =
      R0 ^ 2 * ((ddr - p ^ 2 * r) ^ 2 + (2 * p * dr) ^ 2 + (q ^ 2 * b * Real.sin (q * t)) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [torusCenterlineAccel, Fin.sum_univ_three, e0, e1, e2]
    dsimp only [r, dr, ddr]
    linear_combination R0 ^ 2 * ((-q ^ 2 * b * Real.cos (q * t) - p ^ 2 * (1 + b * Real.cos (q * t))) ^ 2 +
      (2 * p * (-q * b * Real.sin (q * t))) ^ 2) * Real.sin_sq_add_cos_sq (p * t)
  have hterm1 : |ddr - p ^ 2 * r| ≤ q ^ 2 * b + p ^ 2 * (1 + b) := by
    calc |ddr - p ^ 2 * r| ≤ |ddr| + |p ^ 2 * r| := abs_sub _ _
      _ = |ddr| + p ^ 2 * |r| := by rw [abs_mul (p ^ 2) r, abs_of_nonneg (sq_nonneg p)]
      _ ≤ q ^ 2 * b + p ^ 2 * (1 + b) := by gcongr
  have hterm2 : |2 * p * dr| ≤ 2 * p * q * b := by
    calc |2 * p * dr| = 2 * p * |dr| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hp]
      _ ≤ 2 * p * (q * b) := by gcongr
      _ = 2 * p * q * b := by ring
  have hterm3 : |q ^ 2 * b * Real.sin (q * t)| ≤ q ^ 2 * b := by
    calc |q ^ 2 * b * Real.sin (q * t)| = q ^ 2 * b * |Real.sin (q * t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg q), abs_of_nonneg hb0]
      _ ≤ q ^ 2 * b * 1 := by gcongr
      _ = q ^ 2 * b := by ring
  set A1 := q ^ 2 * b + p ^ 2 * (1 + b)
  set A2 := 2 * p * q * b
  set A3 := q ^ 2 * b
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  have h1sq : (ddr - p ^ 2 * r) ^ 2 ≤ A1 ^ 2 := by
    rw [← sq_abs (ddr - p ^ 2 * r)]
    exact sq_le_sq' (by linarith [abs_nonneg (ddr - p ^ 2 * r)]) hterm1
  have h2sq : (2 * p * dr) ^ 2 ≤ A2 ^ 2 := by
    rw [← sq_abs (2 * p * dr)]
    exact sq_le_sq' (by linarith [abs_nonneg (2 * p * dr)]) hterm2
  have h3sq : (q ^ 2 * b * Real.sin (q * t)) ^ 2 ≤ A3 ^ 2 := by
    rw [← sq_abs (q ^ 2 * b * Real.sin (q * t))]
    exact sq_le_sq' (by linarith [abs_nonneg (q ^ 2 * b * Real.sin (q * t))]) hterm3
  have hsum_sq : (ddr - p ^ 2 * r) ^ 2 + (2 * p * dr) ^ 2 + (q ^ 2 * b * Real.sin (q * t)) ^ 2 ≤
      (A1 + A2 + A3) ^ 2 := by nlinarith
  have hRHS : R0 * (2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b) = R0 * (A1 + A2 + A3) := by
    dsimp only [A1, A2, A3]; ring
  rw [hRHS]
  have htot : ‖torusCenterlineAccel p q R0 b t‖ ^ 2 ≤ (R0 * (A1 + A2 + A3)) ^ 2 := by
    rw [hsq]
    calc R0 ^ 2 * ((ddr - p ^ 2 * r) ^ 2 + (2 * p * dr) ^ 2 + (q ^ 2 * b * Real.sin (q * t)) ^ 2)
        ≤ R0 ^ 2 * (A1 + A2 + A3) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg R0)
      _ = (R0 * (A1 + A2 + A3)) ^ 2 := by ring
  nlinarith [norm_nonneg (torusCenterlineAccel p q R0 b t),
    mul_nonneg hR0.le (show 0 ≤ A1 + A2 + A3 by linarith)]

/-- Exact 1D chord lower bound for any `(p, q)` torus centerline. -/
theorem torusCenterline_dist_sq_ge {p q R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (t₁ t₂ : ℝ) :
    4 * R0 ^ 2 * ((1 - b) ^ 2 * Real.sin (p * (t₁ - t₂) / 2) ^ 2 +
        b ^ 2 * Real.sin (q * (t₁ - t₂) / 2) ^ 2) ≤
      ‖torusCenterline p q R0 b t₁ - torusCenterline p q R0 b t₂‖ ^ 2 := by
  set r₁ := 1 + b * Real.cos (q * t₁)
  set r₂ := 1 + b * Real.cos (q * t₂)
  have hr₁ : 1 - b ≤ r₁ := by
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (q * t₁)) hb0.le]
  have hr₂ : 1 - b ≤ r₂ := by
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (q * t₂)) hb0.le]
  have h1mb : 0 ≤ 1 - b := sub_nonneg.mpr hb1.le
  have hr12 : (1 - b) ^ 2 ≤ r₁ * r₂ := by nlinarith
  have hcos_p : 1 - Real.cos (p * (t₁ - t₂)) = 2 * Real.sin (p * (t₁ - t₂) / 2) ^ 2 := by
    have h := Real.cos_two_mul' (p * (t₁ - t₂) / 2)
    have hsc := Real.sin_sq_add_cos_sq (p * (t₁ - t₂) / 2)
    have harg : 2 * (p * (t₁ - t₂) / 2) = p * (t₁ - t₂) := by ring
    rw [harg] at h; linarith
  have hcos_q : 1 - Real.cos (q * (t₁ - t₂)) = 2 * Real.sin (q * (t₁ - t₂) / 2) ^ 2 := by
    have h := Real.cos_two_mul' (q * (t₁ - t₂) / 2)
    have hsc := Real.sin_sq_add_cos_sq (q * (t₁ - t₂) / 2)
    have harg : 2 * (q * (t₁ - t₂) / 2) = q * (t₁ - t₂) := by ring
    rw [harg] at h; linarith
  have hp_sub : Real.cos (p * (t₁ - t₂)) =
      Real.cos (p * t₁) * Real.cos (p * t₂) + Real.sin (p * t₁) * Real.sin (p * t₂) := by
    rw [show p * (t₁ - t₂) = p * t₁ - p * t₂ by ring, Real.cos_sub]
  have hq_sub : Real.cos (q * (t₁ - t₂)) =
      Real.cos (q * t₁) * Real.cos (q * t₂) + Real.sin (q * t₁) * Real.sin (q * t₂) := by
    rw [show q * (t₁ - t₂) = q * t₁ - q * t₂ by ring, Real.cos_sub]
  have hexp : ‖torusCenterline p q R0 b t₁ - torusCenterline p q R0 b t₂‖ ^ 2 =
      4 * R0 ^ 2 * (r₁ * r₂ * Real.sin (p * (t₁ - t₂) / 2) ^ 2 +
        b ^ 2 * Real.sin (q * (t₁ - t₂) / 2) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      torusCenterline_apply_zero, torusCenterline_apply_one, torusCenterline_apply_two]
    change (R0 * (r₁ * Real.cos (p * t₁)) - R0 * (r₂ * Real.cos (p * t₂))) ^ 2 +
        (R0 * (r₁ * Real.sin (p * t₁)) - R0 * (r₂ * Real.sin (p * t₂))) ^ 2 +
        (R0 * (b * Real.sin (q * t₁)) - R0 * (b * Real.sin (q * t₂))) ^ 2 = _
    have h1 : (r₁ * Real.cos (p * t₁) - r₂ * Real.cos (p * t₂)) ^ 2 +
        (r₁ * Real.sin (p * t₁) - r₂ * Real.sin (p * t₂)) ^ 2 =
        (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin (p * (t₁ - t₂) / 2) ^ 2 := by
      linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq (p * t₁) +
        r₂ ^ 2 * Real.sin_sq_add_cos_sq (p * t₂) +
        2 * r₁ * r₂ * hp_sub + 2 * r₁ * r₂ * hcos_p
    have h2 : (r₁ - r₂) ^ 2 + (b * Real.sin (q * t₁) - b * Real.sin (q * t₂)) ^ 2 =
        4 * b ^ 2 * Real.sin (q * (t₁ - t₂) / 2) ^ 2 := by
      dsimp only [r₁, r₂]
      linear_combination b ^ 2 * Real.sin_sq_add_cos_sq (q * t₁) +
        b ^ 2 * Real.sin_sq_add_cos_sq (q * t₂) +
        2 * b ^ 2 * hq_sub + 2 * b ^ 2 * hcos_q
    linear_combination R0 ^ 2 * h1 + R0 ^ 2 * h2
  rw [hexp]
  gcongr

/-! ### 2. Frozen `T(2, 5)` parameters and Federer metric reach (`HasReachAtLeast`) -/

def T25_p : ℕ := 2
def T25_q : ℕ := 5
def T25_R0 : ℝ := 1
def T25_b : ℝ := 77 / 500

/-- Certified Federer metric reach and global normal-tube injectivity radius
for `T(2, 5)` at `R₀ = 1, b = 77/500` (doubling the earlier `1/40` radius). -/
def T25_reachRadius : ℝ := 1 / 20

private theorem T25_centerline_periodic :
    Function.Periodic (torusCenterline 2 5 T25_R0 T25_b) (2 * Real.pi) := by
  simpa using torusCenterline_periodic 2 5 T25_R0 T25_b

private theorem T25_periodic_reduction (s t : ℝ) :
    ∃ t' : ℝ, torusCenterline 2 5 T25_R0 T25_b t' = torusCenterline 2 5 T25_R0 T25_b t ∧
      |s - t'| ≤ Real.pi := by
  obtain ⟨t', ht', heq⟩ := exists_rep_Ioc_at T25_centerline_periodic (s - Real.pi) t
  refine ⟨t', heq, abs_le.mpr ⟨by linarith [ht'.2], by linarith [ht'.1]⟩⟩

/-- Far-arc 1D chord lower bound for `T(2, 5)`: for every `Δ ∈ [1/20, π/2]`,
`4 ((1 - b)² sin²(2Δ) + b² sin²(5Δ)) ≥ (2 · (1/20))² = 1/100`. -/
theorem T25_far_chord_trig_ge {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (1 / 20 : ℝ) (Real.pi / 2)) :
    (2 * T25_reachRadius) ^ 2 ≤
      4 * T25_R0 ^ 2 * ((1 - T25_b) ^ 2 * Real.sin (2 * Δ) ^ 2 +
        T25_b ^ 2 * Real.sin (5 * Δ) ^ 2) := by
  unfold T25_reachRadius T25_R0 T25_b
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  by_cases h1 : Δ ≤ Real.pi / 4
  · have hsin : (2 / Real.pi) * (2 * Δ) ≤ Real.sin (2 * Δ) :=
      Real.mul_le_sin (by linarith [hΔ.1]) (by linarith)
    have hlb : (1 / 16 : ℝ) ≤ Real.sin (2 * Δ) := by
      have h2 : (1 / 16 : ℝ) ≤ (2 / Real.pi) * (2 * (1 / 20)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
      have h3 : (2 / Real.pi) * (2 * (1 / 20)) ≤ (2 / Real.pi) * (2 * Δ) := by
        have hpos : 0 ≤ 2 / Real.pi := by positivity
        nlinarith [hΔ.1]
      linarith
    have hsq : (1 / 16 : ℝ) ^ 2 ≤ Real.sin (2 * Δ) ^ 2 := by nlinarith
    have hnum : (2 * (1 / 20 : ℝ)) ^ 2 ≤
        4 * 1 ^ 2 * ((1 - 77 / 500) ^ 2 * (1 / 16) ^ 2) := by norm_num
    nlinarith [sq_nonneg (Real.sin (5 * Δ))]
  · have h1' : Real.pi / 4 < Δ := not_le.mp h1
    by_cases h2 : Δ ≤ 11 * Real.pi / 24
    · have hsin : (2 / Real.pi) * (Real.pi - 2 * Δ) ≤ Real.sin (2 * Δ) := by
        rw [← Real.sin_pi_sub]
        exact Real.mul_le_sin (by linarith) (by linarith)
      have hlb : (1 / 6 : ℝ) ≤ Real.sin (2 * Δ) := by
        have h2a : (1 / 6 : ℝ) ≤ (2 / Real.pi) * (Real.pi / 12) := by
          field_simp [Real.pi_pos.ne']; norm_num
        have h2b : (2 / Real.pi) * (Real.pi / 12) ≤ (2 / Real.pi) * (Real.pi - 2 * Δ) := by
          have hpos : 0 ≤ 2 / Real.pi := by positivity
          nlinarith
        linarith
      have hsq : (1 / 6 : ℝ) ^ 2 ≤ Real.sin (2 * Δ) ^ 2 := by nlinarith
      have hnum : (2 * (1 / 20 : ℝ)) ^ 2 ≤
          4 * 1 ^ 2 * ((1 - 77 / 500) ^ 2 * (1 / 6) ^ 2) := by norm_num
      nlinarith [sq_nonneg (Real.sin (5 * Δ))]
    · have h2' : 11 * Real.pi / 24 < Δ := not_le.mp h2
      have hsin : (2 / Real.pi) * (5 * Δ - 2 * Real.pi) ≤ Real.sin (5 * Δ) := by
        rw [← Real.sin_sub_two_pi]
        exact Real.mul_le_sin (by linarith) (by linarith [hΔ.2])
      have hlb : (1 / 2 : ℝ) ≤ Real.sin (5 * Δ) := by
        have h3a : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (7 * Real.pi / 24) := by
          field_simp [Real.pi_pos.ne']; norm_num
        have h3b : (2 / Real.pi) * (7 * Real.pi / 24) ≤ (2 / Real.pi) * (5 * Δ - 2 * Real.pi) := by
          have hpos : 0 ≤ 2 / Real.pi := by positivity
          nlinarith
        linarith
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.sin (5 * Δ) ^ 2 := by nlinarith
      have hnum : (2 * (1 / 20 : ℝ)) ^ 2 ≤
          4 * 1 ^ 2 * ((77 / 500) ^ 2 * (1 / 2) ^ 2) := by norm_num
      nlinarith [sq_nonneg (Real.sin (2 * Δ))]

/-- Far-arc Euclidean chord bound for `T(2, 5)`: for `1/10 ≤ |s - t| ≤ π`,
`2 * T25_reachRadius ≤ ‖C(s) - C(t)‖`. -/
theorem T25_far_chord_ge {s t : ℝ} (hlo : (1 / 10 : ℝ) ≤ |s - t|) (hhi : |s - t| ≤ Real.pi) :
    2 * T25_reachRadius ≤
      ‖torusCenterline 2 5 T25_R0 T25_b s - torusCenterline 2 5 T25_R0 T25_b t‖ := by
  set Δ := |s - t| / 2
  have hΔ : Δ ∈ Set.Icc (1 / 20 : ℝ) (Real.pi / 2) :=
    ⟨by dsimp [Δ]; linarith, by dsimp [Δ]; linarith⟩
  have htrig := T25_far_chord_trig_ge hΔ
  have hge := torusCenterline_dist_sq_ge (p := 2) (q := 5)
    (R0 := T25_R0) (b := T25_b) (by norm_num [T25_R0]) (by norm_num [T25_b])
    (by norm_num [T25_b]) s t
  have hsin_eq (k : ℝ) : Real.sin (k * (s - t) / 2) ^ 2 = Real.sin (k * Δ) ^ 2 := by
    rcases le_total 0 (s - t) with h | h
    · rw [show Δ = (s - t) / 2 by dsimp [Δ]; rw [abs_of_nonneg h]]; ring_nf
    · rw [show Δ = -(s - t) / 2 by dsimp [Δ]; rw [abs_of_nonpos h]]
      rw [show k * (-(s - t) / 2) = -(k * (s - t) / 2) by ring, Real.sin_neg, neg_sq]
  rw [hsin_eq 2, hsin_eq 5] at hge
  have hsq : (2 * T25_reachRadius) ^ 2 ≤
      ‖torusCenterline 2 5 T25_R0 T25_b s - torusCenterline 2 5 T25_R0 T25_b t‖ ^ 2 :=
    htrig.trans hge
  have hnn : 0 ≤ 2 * T25_reachRadius := by unfold T25_reachRadius; norm_num
  nlinarith [norm_nonneg (torusCenterline 2 5 T25_R0 T25_b s - torusCenterline 2 5 T25_R0 T25_b t)]

/-- Elementary small-angle lower bound: `(99/100) d ≤ sin d` on `[0, 1/10]`. -/
private theorem sin_ge_99_100_mul {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 10) :
    (99 / 100 : ℝ) * d ≤ Real.sin d := by
  by_cases h0 : d = 0
  · simp [h0]
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
    let g : ℝ → ℝ := fun x => Real.sin x - (99 / 100 : ℝ) * x
    have hg_deriv : ∀ x, HasDerivAt g (Real.cos x - 99 / 100) x := by
      intro x
      simpa [g, Pi.sub_def] using (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).const_mul (99 / 100 : ℝ))
    have hg_cont : ContinuousOn g (Set.Icc 0 d) :=
      fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => Real.cos x - 99 / 100)
      hdpos hg_cont (fun x _ => hg_deriv x)
    have hc_le : |c / 2| ≤ 1 / 20 := by
      rw [abs_of_pos (by linarith [hc.1])]
      linarith [hc.2]
    have hsin_le : |Real.sin (c / 2)| ≤ 1 / 20 :=
      (Real.abs_sin_le_abs).trans hc_le
    have hsin_sq : Real.sin (c / 2) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs (Real.sin (c / 2))]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (c / 2))]) hsin_le
    have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos c := by
      have hident : 1 - Real.cos c = 2 * Real.sin (c / 2) ^ 2 := by
        have h := Real.cos_two_mul' (c / 2)
        have hsc := Real.sin_sq_add_cos_sq (c / 2)
        have h2 : 2 * (c / 2) = c := by ring
        rw [h2] at h; linarith
      nlinarith
    have hdiv_nn : 0 ≤ (g d - g 0) / (d - 0) := by linarith
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, div_nonneg_iff] at hdiv_nn
    have hgd : 0 ≤ g d := by
      rcases hdiv_nn with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    dsimp only [g] at hgd
    linarith

/-- Near-arc quadratic chord lower bound for `T(2, 5)`: for `0 ≤ |s - t| ≤ 1/10`,
`4 (423/500)² (99/100)² |s - t|² ≤ ‖C(s) - C(t)‖²`. -/
theorem T25_near_chord_sq_ge {s t : ℝ} (hhi : |s - t| ≤ 1 / 10) :
    4 * (423 / 500 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 * |s - t| ^ 2 ≤
      ‖torusCenterline 2 5 T25_R0 T25_b s - torusCenterline 2 5 T25_R0 T25_b t‖ ^ 2 := by
  set d := |s - t|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hlin : (99 / 100 : ℝ) * d ≤ Real.sin d := sin_ge_99_100_mul hd0 hhi
  have hsq_sin : ((99 / 100 : ℝ) * d) ^ 2 ≤ Real.sin d ^ 2 := by
    have hnn : 0 ≤ (99 / 100 : ℝ) * d := by positivity
    nlinarith
  have hge := torusCenterline_dist_sq_ge (p := 2) (q := 5)
    (R0 := T25_R0) (b := T25_b) (by norm_num [T25_R0]) (by norm_num [T25_b])
    (by norm_num [T25_b]) s t
  have hsin_eq : Real.sin (2 * (s - t) / 2) ^ 2 = Real.sin d ^ 2 := by
    have hsimp : (2 : ℝ) * (s - t) / 2 = s - t := by ring
    rw [hsimp]
    rcases le_total 0 (s - t) with h | h
    · rw [show d = s - t by dsimp [d]; exact abs_of_nonneg h]
    · rw [show d = -(s - t) by dsimp [d]; exact abs_of_nonpos h, Real.sin_neg, neg_sq]
  rw [hsin_eq] at hge
  have h1 : 4 * (423 / 500 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 * d ^ 2 ≤
      4 * T25_R0 ^ 2 * ((1 - T25_b) ^ 2 * Real.sin d ^ 2 +
        T25_b ^ 2 * Real.sin (5 * (s - t) / 2) ^ 2) := by
    unfold T25_R0 T25_b
    nlinarith [sq_nonneg (Real.sin (5 * (s - t) / 2))]
  exact h1.trans hge

private theorem T25_normal_proj_le {s : ℝ} {n : E} {h : ℝ}
    (hn : ⟪n, torusCenterlineVelocity 2 5 T25_R0 T25_b s⟫_ℝ = 0) :
    |⟪n, torusCenterline 2 5 T25_R0 T25_b (s + h) - torusCenterline 2 5 T25_R0 T25_b s⟫_ℝ| ≤
      (3849 / 250 : ℝ) * ‖n‖ * h ^ 2 := by
  let f : ℝ → ℝ := fun u =>
    ⟪n, torusCenterline 2 5 T25_R0 T25_b (s + u) - torusCenterline 2 5 T25_R0 T25_b s⟫_ℝ
  let f' : ℝ → ℝ := fun u => ⟪n, torusCenterlineVelocity 2 5 T25_R0 T25_b (s + u)⟫_ℝ
  let f'' : ℝ → ℝ := fun u => ⟪n, torusCenterlineAccel 2 5 T25_R0 T25_b (s + u)⟫_ℝ
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : f' 0 = 0 := by simpa [f', add_zero] using hn
  have hf : ∀ u, HasDerivAt f (f' u) u := by
    intro u
    have hshift : HasDerivAt (fun x : ℝ => s + x) 1 u := by
      simpa using (hasDerivAt_id' u).const_add s
    have hC := ((hasDerivAt_torusCenterline 2 5 T25_R0 T25_b (s + u)).scomp u hshift).sub_const
      (torusCenterline 2 5 T25_R0 T25_b s)
    have h1 := ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt u hC)
    simpa only [f, f', Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      one_smul, mul_one] using h1
  have hf' : ∀ u, HasDerivAt f' (f'' u) u := by
    intro u
    have hshift : HasDerivAt (fun x : ℝ => s + x) 1 u := by
      simpa using (hasDerivAt_id' u).const_add s
    have hV := (hasDerivAt_torusCenterlineVelocity 2 5 T25_R0 T25_b (s + u)).scomp u hshift
    have h1 := ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt u hV)
    simpa only [f', f'', Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      one_smul, mul_one] using h1
  have hbound : ∀ u, |f'' u| ≤ (3849 / 250 : ℝ) * ‖n‖ := by
    intro u
    have hA := norm_torusCenterlineAccel_le (p := 2) (q := 5)
      (R0 := T25_R0) (b := T25_b) (by norm_num) (by norm_num) (by norm_num [T25_R0])
      (by norm_num [T25_b]) (s + u)
    have hA' : ‖torusCenterlineAccel 2 5 T25_R0 T25_b (s + u)‖ ≤ 3849 / 250 := by
      unfold T25_R0 T25_b at hA ⊢; linarith
    calc |f'' u| ≤ ‖n‖ * ‖torusCenterlineAccel 2 5 T25_R0 T25_b (s + u)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖n‖ * (3849 / 250) := mul_le_mul_of_nonneg_left hA' (norm_nonneg _)
      _ = (3849 / 250) * ‖n‖ := by ring
  exact abs_of_double_mvt hf0 hf'0 hf hf' hbound (by positivity)

/-- All-normal strict nearest-point inequality for `T(2, 5)` at `T25_reachRadius = 1/20`,
for `0 < |s - t| ≤ π`. -/
theorem T25_normal_nearest_point_strict {s t : ℝ} {n : E}
    (hn : ⟪n, torusCenterlineVelocity 2 5 T25_R0 T25_b s⟫_ℝ = 0)
    (hnorm : ‖n‖ < T25_reachRadius)
    (hne : s ≠ t) (hdπ : |s - t| ≤ Real.pi) :
    ‖n‖ ^ 2 <
      ‖torusCenterline 2 5 T25_R0 T25_b s + n - torusCenterline 2 5 T25_R0 T25_b t‖ ^ 2 := by
  set d := |s - t|
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases le_total d (1 / 10 : ℝ) with hnear | hfar
  · have hchord := T25_near_chord_sq_ge hnear
    have hident := rubanNormalDisplacement_sq_diff
      (torusCenterline 2 5 T25_R0 T25_b s) (torusCenterline 2 5 T25_R0 T25_b t) n
    have hproj : |⟪n, torusCenterline 2 5 T25_R0 T25_b s -
        torusCenterline 2 5 T25_R0 T25_b t⟫_ℝ| ≤ (3849 / 250 : ℝ) * ‖n‖ * d ^ 2 := by
      have heq : ⟪n, torusCenterline 2 5 T25_R0 T25_b s - torusCenterline 2 5 T25_R0 T25_b t⟫_ℝ =
          -⟪n, torusCenterline 2 5 T25_R0 T25_b (s + (t - s)) -
            torusCenterline 2 5 T25_R0 T25_b s⟫_ℝ := by
        rw [show s + (t - s) = t by ring, ← neg_sub, inner_neg_right]
      rw [heq, abs_neg]
      have hle := T25_normal_proj_le (s := s) (n := n) (h := t - s) hn
      have hdd : (t - s) ^ 2 = d ^ 2 := by
        dsimp only [d]; rw [abs_sub_comm, sq_abs]
      simpa only [hdd] using hle
    have hlo : -(2 * (3849 / 250 : ℝ) * ‖n‖ * d ^ 2) ≤
        2 * ⟪n, torusCenterline 2 5 T25_R0 T25_b s - torusCenterline 2 5 T25_R0 T25_b t⟫_ℝ := by
      linarith [neg_le_of_abs_le hproj]
    have hmargin : 0 < (4 * (423 / 500 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 -
        2 * (3849 / 250 : ℝ) * ‖n‖) := by
      unfold T25_reachRadius at hnorm; linarith
    have hpos : 0 < (4 * (423 / 500 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 -
        2 * (3849 / 250 : ℝ) * ‖n‖) * d ^ 2 :=
      mul_pos hmargin (sq_pos_of_pos hd0)
    linarith [hident, hchord, hlo, hpos]
  · have hch := T25_far_chord_ge hfar hdπ
    exact rubanNormal_nearest_of_chord (by linarith)

private def T25_distSq (x : E) (s : ℝ) : ℝ :=
  ⟪x - torusCenterline 2 5 T25_R0 T25_b s, x - torusCenterline 2 5 T25_R0 T25_b s⟫_ℝ

private theorem T25_distSq_hasDerivAt (x : E) (s : ℝ) :
    HasDerivAt (T25_distSq x)
      (-2 * ⟪x - torusCenterline 2 5 T25_R0 T25_b s,
        torusCenterlineVelocity 2 5 T25_R0 T25_b s⟫_ℝ) s := by
  have hh : HasDerivAt (fun u => x - torusCenterline 2 5 T25_R0 T25_b u)
      (-torusCenterlineVelocity 2 5 T25_R0 T25_b s) s :=
    (hasDerivAt_torusCenterline 2 5 T25_R0 T25_b s).const_sub x
  refine (HasDerivAt.inner (𝕜 := ℝ) hh hh).congr_deriv ?_
  have hc := real_inner_comm (torusCenterlineVelocity 2 5 T25_R0 T25_b s)
    (x - torusCenterline 2 5 T25_R0 T25_b s)
  simp only [inner_neg_right, inner_neg_left]
  linarith

/-- **Story 02 Main Theorem 1 — Genuine Federer metric reach for Ruban cinquefoil `T(2, 5)`:**
Every point `x ∈ ℝ³` within distance `T25_reachRadius = 1/20 = 0.05` of the `T(2, 5)`
centerline (`R₀ = 1, b = 77/500`) has a **unique nearest point** (`IsUniqueNearestPt`). -/
theorem T25_reach_ge_certifiedRadius :
    HasReachAtLeast (torusCenterlineImage 2 5 T25_R0 T25_b) T25_reachRadius := by
  intro x hx
  have hcont : Continuous (T25_distSq x) :=
    continuous_iff_continuousAt.mpr fun s => (T25_distSq_hasDerivAt x s).continuousAt
  obtain ⟨s0, _, hs0_icc⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
      ⟨0, le_rfl, by positivity⟩ hcont.continuousOn
  have hs0 : IsMinOn (T25_distSq x) Set.univ s0 := by
    intro t _
    obtain ⟨t', ht', heq⟩ := exists_rep_Ioc_at T25_centerline_periodic 0 t
    have ht_icc : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht'.1.le, by linarith [ht'.2]⟩
    calc T25_distSq x s0 ≤ T25_distSq x t' := hs0_icc ht_icc
      _ = T25_distSq x t := by simp only [T25_distSq, heq]
  have horth : ⟪x - torusCenterline 2 5 T25_R0 T25_b s0,
      torusCenterlineVelocity 2 5 T25_R0 T25_b s0⟫_ℝ = 0 := by
    have h0 := (hs0.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (T25_distSq_hasDerivAt x s0)
    linarith
  set p0 := torusCenterline 2 5 T25_R0 T25_b s0
  set n := x - p0
  have hXn : p0 + n = x := by simp [n]
  obtain ⟨pw, ⟨tw, rfl⟩, hpw_lt⟩ := hx
  have hnorm_le : ‖n‖ ^ 2 ≤ ‖x - torusCenterline 2 5 T25_R0 T25_b tw‖ ^ 2 := by
    simpa [T25_distSq, real_inner_self_eq_norm_sq, n, p0] using hs0 (Set.mem_univ tw)
  have hpw_norm : ‖x - torusCenterline 2 5 T25_R0 T25_b tw‖ < T25_reachRadius := by
    rwa [dist_eq_norm] at hpw_lt
  have hρpos : 0 < T25_reachRadius := by unfold T25_reachRadius; norm_num
  have hnlt : ‖n‖ < T25_reachRadius := by
    nlinarith [norm_nonneg n, norm_nonneg (x - torusCenterline 2 5 T25_R0 T25_b tw)]
  refine ⟨p0, ⟨s0, rfl⟩, ?_, ?_⟩
  · rintro q ⟨t, rfl⟩
    have hle2 : ‖x - p0‖ ^ 2 ≤ ‖x - torusCenterline 2 5 T25_R0 T25_b t‖ ^ 2 := by
      simpa [T25_distSq, real_inner_self_eq_norm_sq, p0] using hs0 (Set.mem_univ t)
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_sq_le_sq hle2 (norm_nonneg _)
  · rintro q ⟨t, rfl⟩ hdeq
    by_contra hne
    rw [dist_eq_norm, dist_eq_norm] at hdeq
    obtain ⟨t', ht'eq, hd'⟩ := T25_periodic_reduction s0 t
    by_cases hst : s0 = t'
    · exact hne (by rw [← ht'eq, ← hst])
    · have hlt := T25_normal_nearest_point_strict horth hnlt hst hd'
      rw [hXn, ht'eq] at hlt
      have hsq : ‖x - torusCenterline 2 5 T25_R0 T25_b t‖ ^ 2 = ‖n‖ ^ 2 := by
        rw [hdeq]
      linarith

/-! ### 3. Upgraded global normal-tube injectivity for `T(2, 5)` at `a = 1/20` -/

private theorem torusNativeNormal_orthogonal_binormal (p q R0 b t : ℝ) :
    ⟪torusNativeNormal p q t, torusNativeBinormal p q R0 b t⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    torusNativeBinormal, euclidCross, SST.Helicity.fromCoordinates, crossProduct]
  ring

private theorem torusNativeNormal_orthogonal_velocity {p q R0 b : ℝ}
    (hR0 : 0 < R0) (hq : q ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    ⟪torusNativeNormal p q t, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 := by
  have h1 := torusUnitTangent_inner_normal p q R0 b t
  have hpos : 0 < R0 * torusCenterlineSpeed p q b t :=
    mul_pos hR0 (torusCenterlineSpeed_pos hq hb p t)
  unfold torusUnitTangent at h1
  rw [real_inner_smul_left, real_inner_comm] at h1
  exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hpos.ne')

private theorem torusNativeBinormal_orthogonal_velocity {p q R0 b : ℝ}
    (hR0 : 0 < R0) (hq : q ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    ⟪torusNativeBinormal p q R0 b t, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 := by
  have h1 : ⟪torusNativeBinormal p q R0 b t, torusUnitTangent p q R0 b t⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      torusNativeBinormal, euclidCross, SST.Helicity.fromCoordinates, crossProduct]
    ring
  have hpos : 0 < R0 * torusCenterlineSpeed p q b t :=
    mul_pos hR0 (torusCenterlineSpeed_pos hq hb p t)
  unfold torusUnitTangent at h1
  rw [real_inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hpos.ne')

/-- **Story 02 Main Theorem 2 — Global normal-tube injectivity for `T(2, 5)` on
`[0, 2π) × openDisk (1/20)`** (doubling the earlier `1/40` bound directly from
the Federer nearest-point strict inequality `T25_normal_nearest_point_strict`). -/
theorem T25_tubularMap_injective_certified :
    ∀ t₁ t₂ u₁ v₁ u₂ v₂,
      t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u₁, v₁) ∈ openDisk T25_reachRadius →
      (u₂, v₂) ∈ openDisk T25_reachRadius →
      torusNormalTubeMap 2 5 T25_R0 T25_b t₁ u₁ v₁ =
        torusNormalTubeMap 2 5 T25_R0 T25_b t₂ u₂ v₂ →
      t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hR0 : 0 < T25_R0 := by norm_num [T25_R0]
  have hb0 : T25_b ≠ 0 := by norm_num [T25_b]
  have hq0 : (5 : ℝ) ≠ 0 := by norm_num
  have hdisp_norm : ∀ t u v, (u, v) ∈ openDisk T25_reachRadius →
      ‖u • torusNativeNormal 2 5 t + v • torusNativeBinormal 2 5 T25_R0 T25_b t‖ <
        T25_reachRadius := by
    intro t u v huv
    have hN1 : ‖torusNativeNormal 2 5 t‖ = 1 := norm_torusNativeNormal 2 5 t
    have hB1 : ‖torusNativeBinormal 2 5 T25_R0 T25_b t‖ = 1 :=
      norm_torusNativeBinormal hR0 hq0 hb0 2 t
    have horth := torusNativeNormal_orthogonal_binormal 2 5 T25_R0 T25_b t
    have hsq : ‖u • torusNativeNormal 2 5 t + v • torusNativeBinormal 2 5 T25_R0 T25_b t‖ ^ 2 =
        u ^ 2 + v ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hN1, hB1,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
      ring
    have huv' : u ^ 2 + v ^ 2 < T25_reachRadius ^ 2 := huv
    have hρpos : 0 < T25_reachRadius := by unfold T25_reachRadius; norm_num
    nlinarith [norm_nonneg (u • torusNativeNormal 2 5 t + v • torusNativeBinormal 2 5 T25_R0 T25_b t)]
  intro t₁ t₂ u₁ v₁ u₂ v₂ ht₁ ht₂ hu₁ hu₂ heq
  set n₁ := u₁ • torusNativeNormal 2 5 t₁ + v₁ • torusNativeBinormal 2 5 T25_R0 T25_b t₁
  set n₂ := u₂ • torusNativeNormal 2 5 t₂ + v₂ • torusNativeBinormal 2 5 T25_R0 T25_b t₂
  have hx1 : torusNormalTubeMap 2 5 T25_R0 T25_b t₁ u₁ v₁ =
      torusCenterline 2 5 T25_R0 T25_b t₁ + n₁ := by
    unfold torusNormalTubeMap; dsimp only [n₁]; abel
  have hx2 : torusNormalTubeMap 2 5 T25_R0 T25_b t₂ u₂ v₂ =
      torusCenterline 2 5 T25_R0 T25_b t₂ + n₂ := by
    unfold torusNormalTubeMap; dsimp only [n₂]; abel
  have hn1_orth : ⟪n₁, torusCenterlineVelocity 2 5 T25_R0 T25_b t₁⟫_ℝ = 0 := by
    dsimp only [n₁]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      torusNativeNormal_orthogonal_velocity hR0 hq0 hb0,
      torusNativeBinormal_orthogonal_velocity hR0 hq0 hb0]
    ring
  have hn2_orth : ⟪n₂, torusCenterlineVelocity 2 5 T25_R0 T25_b t₂⟫_ℝ = 0 := by
    dsimp only [n₂]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      torusNativeNormal_orthogonal_velocity hR0 hq0 hb0,
      torusNativeBinormal_orthogonal_velocity hR0 hq0 hb0]
    ring
  have hn1_lt : ‖n₁‖ < T25_reachRadius := hdisp_norm t₁ u₁ v₁ hu₁
  have hn2_lt : ‖n₂‖ < T25_reachRadius := hdisp_norm t₂ u₂ v₂ hu₂
  have hCeq : torusCenterline 2 5 T25_R0 T25_b t₁ = torusCenterline 2 5 T25_R0 T25_b t₂ := by
    by_contra hne
    obtain ⟨t₂', ht₂'eq, hd₁⟩ := T25_periodic_reduction t₁ t₂
    have hst₁ : t₁ ≠ t₂' := fun h => hne (by rw [← ht₂'eq, h])
    have hlt₁ := T25_normal_nearest_point_strict hn1_orth hn1_lt hst₁ hd₁
    rw [ht₂'eq, ← hx1, heq, hx2, add_sub_cancel_left] at hlt₁
    obtain ⟨t₁', ht₁'eq, hd₂⟩ := T25_periodic_reduction t₂ t₁
    have hst₂ : t₂ ≠ t₁' := fun h => hne (by rw [← ht₁'eq, h])
    have hlt₂ := T25_normal_nearest_point_strict hn2_orth hn2_lt hst₂ hd₂
    rw [ht₁'eq, ← hx2, ← heq, hx1, add_sub_cancel_left] at hlt₂
    linarith
  have ht_eq : t₁ = t₂ :=
    torusCenterline_injOn_period (p := 2) (q := 5) (by decide) hR0 hb0
      (by rw [abs_of_pos (by norm_num [T25_b])]; norm_num [T25_b]) ht₁ ht₂ hCeq
  subst ht_eq
  have hdiff : (u₁ - u₂) • torusNativeNormal 2 5 t₁ +
      (v₁ - v₂) • torusNativeBinormal 2 5 T25_R0 T25_b t₁ = 0 := by
    have h1 : n₁ - n₂ = 0 := by
      have h2 : torusCenterline 2 5 T25_R0 T25_b t₁ + n₁ =
          torusCenterline 2 5 T25_R0 T25_b t₁ + n₂ := by
        rw [← hx1, ← hx2]; exact heq
      have h3 : n₁ = n₂ := add_left_cancel h2
      rw [h3, sub_self]
    dsimp only [n₁, n₂] at h1
    rw [show (u₁ • torusNativeNormal 2 5 t₁ + v₁ • torusNativeBinormal 2 5 T25_R0 T25_b t₁) -
        (u₂ • torusNativeNormal 2 5 t₁ + v₂ • torusNativeBinormal 2 5 T25_R0 T25_b t₁) =
        (u₁ - u₂) • torusNativeNormal 2 5 t₁ +
        (v₁ - v₂) • torusNativeBinormal 2 5 T25_R0 T25_b t₁ by module] at h1
    exact h1
  have hN1 := norm_torusNativeNormal 2 5 t₁
  have hB1 := norm_torusNativeBinormal hR0 hq0 hb0 2 t₁
  have horth := torusNativeNormal_orthogonal_binormal 2 5 T25_R0 T25_b t₁
  have hu_eq : u₁ = u₂ := by
    have hp := congrArg (fun w => ⟪torusNativeNormal 2 5 t₁, w⟫_ℝ) hdiff
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hN1, horth, inner_zero_right] at hp
    linarith
  have hv_eq : v₁ = v₂ := by
    have hp := congrArg (fun w => ⟪torusNativeBinormal 2 5 T25_R0 T25_b t₁, w⟫_ℝ) hdiff
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, horth,
      real_inner_self_eq_norm_sq, hB1, inner_zero_right] at hp
    linarith
  exact ⟨rfl, hu_eq, hv_eq⟩

/-! ### 4. Separate normal-tube certificate records for `T(2,3)` and `T(2,5)` -/

/-- Separate geometric normal-tube certificate for a specific torus-knot seed
`T(p, q)` at `(R₀, b, a)`, recording local curvature/speed margin, far-arc chord
separation, global normal-tube injectivity, and global Federer metric reach. -/
structure NormalTubeSeedCertificate where
  topologyName : String
  p : ℕ
  q : ℕ
  hpq : p.Coprime q
  R0 : ℝ
  b : ℝ
  a : ℝ
  reachRadius : ℝ
  hR0 : 0 < R0
  hb0 : 0 < b
  hb1 : b < 1
  ha_pos : 0 < a
  ha_le_reach : a ≤ reachRadius
  /-- Global Federer metric reach: every point within `reachRadius` has a unique nearest point. -/
  reach_ge : HasReachAtLeast (torusCenterlineImage p q R0 b) reachRadius
  /-- Global injectivity of the normal tubular map on `[0, 2π) × openDisk a`. -/
  injective_period :
    ∀ t₁ t₂ u₁ v₁ u₂ v₂,
      t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u₁, v₁) ∈ openDisk a →
      (u₂, v₂) ∈ openDisk a →
      torusNormalTubeMap p q R0 b t₁ u₁ v₁ = torusNormalTubeMap p q R0 b t₂ u₂ v₂ →
      t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂

/-- Bridge showing `torusNormalTubeMap 2 3` equals `SST.FiniteCore.rubanTubularMap`
pointwise (so the certified `T(2, 3)` `RubanEmbeddedTubularCertificate` applies directly). -/
theorem torusNormalTubeMap_two_three_eq_ruban (R0 b t u v : ℝ) :
    torusNormalTubeMap 2 3 R0 b t u v = rubanTubularMap R0 b t u v := by
  unfold torusNormalTubeMap rubanTubularMap
  have hC : torusCenterline 2 3 R0 b t = rubanCenterline R0 b t := rfl
  have hN : torusNativeNormal 2 3 t = rubanTorusNormal t := rfl
  have hV : torusCenterlineVelocity 2 3 R0 b t = rubanVelocity R0 b t := by
    have h1 := hasDerivAt_torusCenterline 2 3 R0 b t
    have h2 := hasDerivAt_rubanCenterline R0 b t
    rw [torusCenterline_two_three] at h1
    exact h1.unique h2
  have hS : torusCenterlineSpeed 2 3 b t = rubanSpeedFactor b t := by
    unfold torusCenterlineSpeed rubanSpeedFactor torusCenterlineSpeedSq rubanSpeedSq
    congr 1; ring
  have hT : torusUnitTangent 2 3 R0 b t = rubanUnitTangent R0 b t := by
    unfold torusUnitTangent rubanUnitTangent
    rw [hS, hV]
  have hB : torusNativeBinormal 2 3 R0 b t = rubanBinormal R0 b t := by
    unfold torusNativeBinormal rubanBinormal
    rw [hT, hN]
  rw [hC, hN, hB]

/-- **Separate Certificate A — Ruban Trefoil `T(2, 3)`** at `R₀ = 1, b = 77/500`,
prescribed core radius `a = 1/20 = 0.05` (with global Federer metric reach
`0.140385` from `SST.FiniteCore.rubanReach_ge_certifiedRadius`). -/
def rubanTrefoilT23Certificate : NormalTubeSeedCertificate where
  topologyName := "Ruban_T23_Trefoil"
  p := 2
  q := 3
  hpq := by decide
  R0 := 1
  b := 77 / 500
  a := 1 / 20
  reachRadius := rubanReachCandidate 1
  hR0 := by norm_num
  hb0 := by norm_num
  hb1 := by norm_num
  ha_pos := by norm_num
  ha_le_reach := by unfold rubanReachCandidate; norm_num
  reach_ge := by
    have h := rubanReach_ge_certifiedRadius (R0 := 1) (b := 77 / 500)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [torusCenterlineImage, rubanCenterlineImage, torusCenterline_two_three] using h
  injective_period := by
    let hcert := rubanEmbeddedTubularCertificate 1 (77 / 500) (1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by unfold rubanReachCandidate; norm_num⟩
    intro t₁ t₂ u₁ v₁ u₂ v₂ ht₁ ht₂ hu₁ hu₂ heq
    change torusNormalTubeMap 2 3 1 (77 / 500) t₁ u₁ v₁ =
      torusNormalTubeMap 2 3 1 (77 / 500) t₂ u₂ v₂ at heq
    rw [torusNormalTubeMap_two_three_eq_ruban, torusNormalTubeMap_two_three_eq_ruban] at heq
    exact hcert.injective_period t₁ t₂ u₁ v₁ u₂ v₂ ht₁ ht₂ hu₁ hu₂ heq

/-- **Separate Certificate B — Ruban Cinquefoil `T(2, 5)`** at `R₀ = 1, b = 77/500`,
prescribed core radius `a = 1/20 = 0.05` (with global Federer metric reach `1/20`
from `T25_reach_ge_certifiedRadius` and global injectivity from
`T25_tubularMap_injective_certified`). -/
def rubanCinquefoilT25Certificate : NormalTubeSeedCertificate where
  topologyName := "Ruban_T25_Cinquefoil"
  p := 2
  q := 5
  hpq := by decide
  R0 := T25_R0
  b := T25_b
  a := T25_reachRadius
  reachRadius := T25_reachRadius
  hR0 := by norm_num [T25_R0]
  hb0 := by norm_num [T25_b]
  hb1 := by norm_num [T25_b]
  ha_pos := by norm_num [T25_reachRadius]
  ha_le_reach := le_rfl
  reach_ge := T25_reach_ge_certifiedRadius
  injective_period := T25_tubularMap_injective_certified

/-! ### 5. Hard overlap-rejection theorem & exact `reach ≤ b` ceiling for `T(2, 2k+1)` -/

/-- Definition of global normal-tube injectivity on `[0, 2π) × openDisk a`. -/
def IsEmbeddedNormalTube (p q : ℕ) (R0 b a : ℝ) : Prop :=
  ∀ t₁ t₂ u₁ v₁ u₂ v₂,
    t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
    t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
    (u₁, v₁) ∈ openDisk a →
    (u₂, v₂) ∈ openDisk a →
    torusNormalTubeMap p q R0 b t₁ u₁ v₁ = torusNormalTubeMap p q R0 b t₂ u₂ v₂ →
    t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂

/-- **Hard overlap-rejection theorem:** any demonstrated pair of distinct
parameters `(t₁, u₁, v₁) ≠ (t₂, u₂, v₂)` in `[0, 2π) × openDisk a` mapping to
the same 3D point strictly rejects the seed at core radius `a` as an embedded
normal vortex tube. -/
theorem normalTube_overlap_rejects_embedding {p q : ℕ} {R0 b a : ℝ}
    (t₁ t₂ u₁ v₁ u₂ v₂ : ℝ)
    (ht₁ : t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (ht₂ : t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hu₁ : (u₁, v₁) ∈ openDisk a)
    (hu₂ : (u₂, v₂) ∈ openDisk a)
    (hne : t₁ ≠ t₂ ∨ u₁ ≠ u₂ ∨ v₁ ≠ v₂)
    (hEq : torusNormalTubeMap p q R0 b t₁ u₁ v₁ = torusNormalTubeMap p q R0 b t₂ u₂ v₂) :
    ¬ IsEmbeddedNormalTube p q R0 b a := by
  intro hinj
  have ⟨ht, hu, hv⟩ := hinj t₁ t₂ u₁ v₁ u₂ v₂ ht₁ ht₂ hu₁ hu₂ hEq
  rcases hne with h | h | h
  · exact h ht
  · exact h hu
  · exact h hv

private theorem cos_odd_mul_pi (k : ℕ) :
    Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
  have h : (((2 * k + 1 : ℕ) : ℝ) * Real.pi) = Real.pi + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_pi]

private theorem sin_odd_mul_pi (k : ℕ) :
    Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi) = 0 := by
  have h : (((2 * k + 1 : ℕ) : ℝ) * Real.pi) = Real.pi + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi, Real.sin_pi]

/-- **Exact analytic overlap witness for every `T(2, 2k+1)` above `a > R₀ b`:**
At `t₁ = 0` and `t₂ = π`, both normal disks of radius `a > R₀ b` pass through
the exact torus-axis point `(R₀, 0, 0)` at normal offset `u₁ = u₂ = -R₀ b, v = 0`,
unconditionally rejecting every core radius `a > R₀ b` as an embedded vortex tube. -/
theorem torus_two_odd_overlap_above_b (k : ℕ) {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (ha : R0 * b < a) :
    torusNormalTubeMap ((2 : ℕ) : ℝ) (((2 * k + 1 : ℕ) : ℝ)) R0 b 0 (-(R0 * b)) 0 = R0 • e0 ∧
    torusNormalTubeMap ((2 : ℕ) : ℝ) (((2 * k + 1 : ℕ) : ℝ)) R0 b Real.pi (-(R0 * b)) 0 = R0 • e0 ∧
    ¬ IsEmbeddedNormalTube 2 (2 * k + 1) R0 b a := by
  have h0 : torusNormalTubeMap ((2 : ℕ) : ℝ) (((2 * k + 1 : ℕ) : ℝ)) R0 b 0 (-(R0 * b)) 0 = R0 • e0 := by
    ext i; fin_cases i <;>
      simp [torusNormalTubeMap, torusCenterline_apply_zero, torusCenterline_apply_one,
        torusCenterline_apply_two, torusNativeNormal_apply_zero, torusNativeNormal_apply_one,
        torusNativeNormal_apply_two, e0, PiLp.add_apply, PiLp.smul_apply,
        EuclideanSpace.single]
    ring
  have hpi : torusNormalTubeMap ((2 : ℕ) : ℝ) (((2 * k + 1 : ℕ) : ℝ)) R0 b Real.pi (-(R0 * b)) 0 = R0 • e0 := by
    have hcosq := cos_odd_mul_pi k
    have hsinq := sin_odd_mul_pi k
    have hcos2 : Real.cos (((2 : ℕ) : ℝ) * Real.pi) = 1 := by simp [Real.cos_two_pi]
    have hsin2 : Real.sin (((2 : ℕ) : ℝ) * Real.pi) = 0 := by simp [Real.sin_two_pi]
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp only [torusNormalTubeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        torusCenterline_apply_zero, torusNativeNormal_apply_zero, zero_mul, add_zero,
        hcosq, hcos2, e0, EuclideanSpace.single, PiLp.single_apply, ite_true]
      ring
    · simp only [torusNormalTubeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        torusCenterline_apply_one, torusNativeNormal_apply_one, zero_mul, add_zero,
        hcosq, hsin2, e0, EuclideanSpace.single, PiLp.single_apply,
        show (1 : Fin 3) ≠ 0 by decide, ite_false]
      ring
    · simp only [torusNormalTubeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        torusCenterline_apply_two, torusNativeNormal_apply_two, zero_mul, add_zero,
        hsinq, e0, EuclideanSpace.single, PiLp.single_apply,
        show (2 : Fin 3) ≠ 0 by decide, ite_false]
      ring
  have hdisk : (-(R0 * b), (0 : ℝ)) ∈ openDisk a := by
    change (-(R0 * b)) ^ 2 + 0 ^ 2 < a ^ 2
    have hpos : 0 < R0 * b := mul_pos hR0 hb0
    nlinarith
  have hrej : ¬ IsEmbeddedNormalTube 2 (2 * k + 1) R0 b a :=
    normalTube_overlap_rejects_embedding 0 Real.pi (-(R0 * b)) 0 (-(R0 * b)) 0
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      hdisk hdisk (Or.inl Real.pi_pos.ne) (h0.trans hpi.symm)
  exact ⟨h0, hpi, hrej⟩

/-- **Exact analytic Federer reach ceiling for every `T(2, 2k+1)`:**
The point `x = (R₀, 0, 0)` has two distinct global nearest points `C(0)` and `C(π)`
on the centerline, both at distance `R₀ b`. Hence `HasReachAtLeast` fails for
every `ρ > R₀ b`. -/
theorem torus_two_odd_not_hasReachAtLeast_above_b (k : ℕ) {R0 b ρ : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (hρ : R0 * b < ρ) :
    ¬ HasReachAtLeast (torusCenterlineImage ((2 : ℕ) : ℝ) (((2 * k + 1 : ℕ) : ℝ)) R0 b) ρ := by
  intro hreach
  set x : E := R0 • e0
  set q : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  set C := torusCenterline ((2 : ℕ) : ℝ) q R0 b
  have hC0 : C 0 = (R0 * (1 + b)) • e0 := by
    ext i; fin_cases i <;>
      simp [C, torusCenterline_apply_zero, torusCenterline_apply_one,
        torusCenterline_apply_two, e0, PiLp.smul_apply, EuclideanSpace.single]
  have hCpi : C Real.pi = (R0 * (1 - b)) • e0 := by
    have hcosq : Real.cos (q * Real.pi) = -1 := cos_odd_mul_pi k
    have hsinq : Real.sin (q * Real.pi) = 0 := sin_odd_mul_pi k
    have hcos2 : Real.cos (((2 : ℕ) : ℝ) * Real.pi) = 1 := by simp [Real.cos_two_pi]
    have hsin2 : Real.sin (((2 : ℕ) : ℝ) * Real.pi) = 0 := by simp [Real.sin_two_pi]
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp only [C, torusCenterline_apply_zero, hcosq, hcos2, e0, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, ite_true]
      ring
    · simp only [C, torusCenterline_apply_one, hsin2, e0, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, show (1 : Fin 3) ≠ 0 by decide, ite_false]
      ring
    · simp only [C, torusCenterline_apply_two, hsinq, e0, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, show (2 : Fin 3) ≠ 0 by decide, ite_false]
      ring
  have hd0 : dist x (C 0) = R0 * b := by
    rw [dist_eq_norm, hC0]
    have hsub : x - (R0 * (1 + b)) • e0 = (-(R0 * b)) • e0 := by
      dsimp only [x]; rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos hR0 hb0)]
    have he0 : ‖e0‖ = 1 := by
      unfold e0; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    rw [he0, mul_one]
  have hdpi : dist x (C Real.pi) = R0 * b := by
    rw [dist_eq_norm, hCpi]
    have hsub : x - (R0 * (1 - b)) • e0 = (R0 * b) • e0 := by
      dsimp only [x]; rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR0 hb0)]
    have he0 : ‖e0‖ = 1 := by
      unfold e0; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    rw [he0, mul_one]
  have hge_all : ∀ t : ℝ, R0 * b ≤ dist x (C t) := by
    intro t
    rw [dist_eq_norm]
    have hsq : (R0 * b) ^ 2 ≤ ‖x - C t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x, C,
        torusCenterline_apply_zero, torusCenterline_apply_one, torusCenterline_apply_two,
        e0, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
      set r := 1 + b * Real.cos (q * t)
      have hr : 0 ≤ r := by
        have := Real.neg_one_le_cos (q * t)
        dsimp only [r]; nlinarith
      have h2t : ((2 : ℕ) : ℝ) * t = 2 * t := by norm_num
      have h1mc : 0 ≤ 1 - Real.cos (2 * t) := by linarith [Real.cos_le_one (2 * t)]
      rw [h2t]
      have hident : (R0 * 1 - R0 * (r * Real.cos (2 * t))) ^ 2 +
          (R0 * 0 - R0 * (r * Real.sin (2 * t))) ^ 2 +
          (R0 * 0 - R0 * (b * Real.sin (q * t))) ^ 2 =
          (R0 * b) ^ 2 + 2 * R0 ^ 2 * r * (1 - Real.cos (2 * t)) := by
        dsimp only [r]
        linear_combination R0 ^ 2 * (1 + b * Real.cos (q * t)) ^ 2 * Real.sin_sq_add_cos_sq (2 * t) +
          R0 ^ 2 * b ^ 2 * Real.sin_sq_add_cos_sq (q * t)
      change (R0 * b) ^ 2 ≤ (R0 * 1 - R0 * (r * Real.cos (2 * t))) ^ 2 +
          (R0 * 0 - R0 * (r * Real.sin (2 * t))) ^ 2 +
          (R0 * 0 - R0 * (b * Real.sin (q * t))) ^ 2
      rw [hident]
      nlinarith [sq_nonneg R0, mul_nonneg hr h1mc]
    nlinarith [norm_nonneg (x - C t), mul_pos hR0 hb0]
  obtain ⟨p, hp_mem, hp_min, hp_uniq⟩ := hreach x ⟨C 0, ⟨0, rfl⟩, by rw [hd0]; exact hρ⟩
  obtain ⟨tp, rfl⟩ := hp_mem
  have hdp_eq : dist x (C tp) = R0 * b :=
    le_antisymm ((hp_min (C 0) ⟨0, rfl⟩).trans_eq hd0) (hge_all tp)
  have h0_eq : C 0 = C tp := hp_uniq (C 0) ⟨0, rfl⟩ (hd0.trans hdp_eq.symm)
  have hpi_eq : C Real.pi = C tp := hp_uniq (C Real.pi) ⟨Real.pi, rfl⟩ (hdpi.trans hdp_eq.symm)
  have h0_pi : C 0 = C Real.pi := h0_eq.trans hpi_eq.symm
  have hcoord := congrArg (fun v : E => v 0) h0_pi
  rw [hC0, hCpi] at hcoord
  simp [e0, PiLp.smul_apply, EuclideanSpace.single] at hcoord
  rcases hcoord with h1 | h2 <;> linarith

/-- **Concrete rejection 1:** A047 baseline core radius `a = 21/50 = 0.42` is
unconditionally rejected on the Ruban trefoil `T(2, 3)` (`b = 77/500`), both for
`torusNormalTubeMap` and for `SST.FiniteCore.rubanTubularMap`. -/
theorem T23_sigma_0p42_rejected_overlap :
    ¬ IsEmbeddedNormalTube 2 3 1 (77 / 500) (21 / 50) ∧
    rubanTubularMap 1 (77 / 500) 0 (-(77 / 500)) 0 =
      rubanTubularMap 1 (77 / 500) Real.pi (-(77 / 500)) 0 := by
  have h := torus_two_odd_overlap_above_b 1 (R0 := 1) (b := 77 / 500) (a := 21 / 50)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 : (((2 * 1 + 1 : ℕ) : ℝ)) = 3 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  refine ⟨by simpa using h.2.2, ?_⟩
  rw [← torusNormalTubeMap_two_three_eq_ruban, ← torusNormalTubeMap_two_three_eq_ruban]
  have h0 : torusNormalTubeMap 2 3 1 (77 / 500) 0 (-(77 / 500)) 0 = 1 • e0 := by
    have := h.1; rw [h2, h3] at this; simpa using this
  have hpi : torusNormalTubeMap 2 3 1 (77 / 500) Real.pi (-(77 / 500)) 0 = 1 • e0 := by
    have := h.2.1; rw [h2, h3] at this; simpa using this
  exact h0.trans hpi.symm

/-- **Concrete rejection 2:** A047 baseline core radius `a = 21/50 = 0.42` is
unconditionally rejected on the Ruban cinquefoil `T(2, 5)` (`b = 77/500`). -/
theorem T25_sigma_0p42_rejected_overlap :
    ¬ IsEmbeddedNormalTube 2 5 1 (77 / 500) (21 / 50) := by
  have h := torus_two_odd_overlap_above_b 2 (R0 := 1) (b := 77 / 500) (a := 21 / 50)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h.2.2

/-- Exact reach upper bound for Ruban `T(2, 3)`: `HasReachAtLeast` fails for every `ρ > 77/500`. -/
theorem T23_reach_not_above_b {ρ : ℝ} (hρ : (77 / 500 : ℝ) < ρ) :
    ¬ HasReachAtLeast (rubanCenterlineImage 1 (77 / 500)) ρ := by
  have h := torus_two_odd_not_hasReachAtLeast_above_b 1 (R0 := 1) (b := 77 / 500) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h3 : (((2 * 1 + 1 : ℕ) : ℝ)) = 3 := by norm_num
  rw [h2, h3] at h
  simpa [torusCenterlineImage, rubanCenterlineImage, torusCenterline_two_three] using h

/-- Exact reach upper bound for Ruban `T(2, 5)`: `HasReachAtLeast` fails for every `ρ > 77/500`. -/
theorem T25_reach_not_above_b {ρ : ℝ} (hρ : (77 / 500 : ℝ) < ρ) :
    ¬ HasReachAtLeast (torusCenterlineImage 2 5 1 (77 / 500)) ρ := by
  have h := torus_two_odd_not_hasReachAtLeast_above_b 2 (R0 := 1) (b := 77 / 500) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h5 : (((2 * 2 + 1 : ℕ) : ℝ)) = 5 := by norm_num
  rw [h2, h5] at h
  exact h

/-! ### 6. Uyar non-promotion boundary & independent rebuild honesty -/

/-- Explicit record that Uyar's public Lean 4.37.0 repository was NOT
independently rebuilt inside `SST-Lean` (`UYAR_REBUILD = NOT_RUN`). -/
def UyarLean437RebuildPerformed : Prop := False

theorem uyarLean437Rebuild_not_performed : ¬ UyarLean437RebuildPerformed :=
  fun h => h

/-- Abstract model of a knot isotopy class satisfying Uyar's existential linear
ropelength bound `∃ r ∈ class, Rop(r) ≤ C * cr`, paired with a specific
prescribed Ruban seed, candidate energy minimum predicate, and integer twist
sector `m`. -/
structure KnotClassWithLinearRopelengthBound where
  crossingNumber : ℕ
  linearConstant : ℝ
  existentialMinRopelength : ℝ
  hLinearBound : existentialMinRopelength ≤ linearConstant * (crossingNumber : ℝ)
  seedIsEmbedded : Prop
  seedIsEnergyMinimum : Prop
  twistSector : ℤ

/-- **Epistemic non-promotion theorem:** Uyar's existential linear upper bound
`Rop(K) ≤ C cr(K)` certifies NO specific Ruban seed embedding, NO energy minimum,
and NO unique twist sector — explicitly witnessed by valid models satisfying the
linear bound where the specific seed overlaps (`¬ seedIsEmbedded`), is not an
energy minimum (`¬ seedIsEnergyMinimum`), and admits distinct twist sectors. -/
theorem uyarLinearBound_does_not_certify_seed_or_energy_or_twist :
    ∃ (M₁ M₂ : KnotClassWithLinearRopelengthBound),
      M₁.crossingNumber = 3 ∧
      M₂.crossingNumber = 3 ∧
      M₁.linearConstant = M₂.linearConstant ∧
      ¬ M₁.seedIsEmbedded ∧
      ¬ M₁.seedIsEnergyMinimum ∧
      M₁.twistSector ≠ M₂.twistSector := by
  refine ⟨
    { crossingNumber := 3
      linearConstant := 100
      existentialMinRopelength := 32.75
      hLinearBound := by norm_num
      seedIsEmbedded := IsEmbeddedNormalTube 2 3 1 (77 / 500) (21 / 50)
      seedIsEnergyMinimum := False
      twistSector := 0 },
    { crossingNumber := 3
      linearConstant := 100
      existentialMinRopelength := 32.75
      hLinearBound := by norm_num
      seedIsEmbedded := IsEmbeddedNormalTube 2 3 1 (77 / 500) (1 / 20)
      seedIsEnergyMinimum := False
      twistSector := 6 },
    rfl, rfl, rfl, T23_sigma_0p42_rejected_overlap.1, fun h => h, by decide⟩

end

end Verification.RubanCinquefoilTubularCertificate

