import SST.FiniteCore.TorusMeridionalLinking
import SST.FiniteCore.RubanFiniteCoreProfile
import SST.FiniteCore.RubanFiniteCoreExtension
import SST.FiniteCore.RubanFraming
import SST.FiniteCore.BiotSavartVelocity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# RC10 P2: Quantitative Torus Tubular Frame Certificates for `T(3,2)` and `T(2,5)`

Connects Story P2 (`story02_torus_tubular_certificates.plan.md`) formally back to:
- **T056** (`SST.FiniteCore.TorusCenterline`, `SST.FiniteCore.TorusMeridionalLinking`):
  general coprime `(p, q)` centerline, safe ribbon width, and `SL = m - pq`;
- **T049**: parameter-space Piola divergence-free vorticity construction and zero-circulation
  control;
- **T015**: total helicity `H = Γ² (m - pq)` with explicit `Γ = 0` and `m = pq` controls.

Scope boundary: proves smoothness, periodicity, orthonormality of the general `(p, q)`
normal frame, and **quantitative strict positivity of the tubular Jacobian `J > 0`** on
`closedDisk a` for explicit rational radii `a_{3,2} = 28077/400000` (`aStar = a/2`) and
`a_{2,5} = 1/20` (`aStar = 1/40`) at `R₀ = 1, b = 77/500`. Global unique-nearest-point
metric reach (`IsUniqueNearestPt`) and global tubular injectivity remain explicitly
separate open obligations.

Candidate registry proposal only (no `SST_T…` ID allocated here).
-/

namespace SST.Verification.TorusTubularCertificates

open FiniteCore ThinTube Set
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

private def e0 : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private def e1 : E := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private def e2 : E := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-! ### 1. General `(p, q)` Torus Normal Frame and Tubular Map -/

/-- Outward torus normal `N(t) = (cos(qt) cos(pt), cos(qt) sin(pt), sin(qt))`. -/
def torusOutwardNormal (p q : ℝ) (t : ℝ) : E :=
  (Real.cos (q * t) * Real.cos (p * t)) • e0 +
    (Real.cos (q * t) * Real.sin (p * t)) • e1 +
    Real.sin (q * t) • e2

/-- Derivative of `torusOutwardNormal p q` with respect to `t`. -/
def torusOutwardNormalDeriv (p q : ℝ) (t : ℝ) : E :=
  (-q * Real.sin (q * t) * Real.cos (p * t) - p * Real.cos (q * t) * Real.sin (p * t)) • e0 +
    (-q * Real.sin (q * t) * Real.sin (p * t) + p * Real.cos (q * t) * Real.cos (p * t)) • e1 +
    (q * Real.cos (q * t)) • e2

/-- Acceleration of `torusCenterline p q R0 b`. -/
def torusCenterlineAccel (p q R0 b t : ℝ) : E :=
  let r := 1 + b * Real.cos (q * t)
  let dr := -q * b * Real.sin (q * t)
  let ddr := -q ^ 2 * b * Real.cos (q * t)
  (R0 * ((ddr - p ^ 2 * r) * Real.cos (p * t) - 2 * p * dr * Real.sin (p * t))) • e0 +
    (R0 * ((ddr - p ^ 2 * r) * Real.sin (p * t) + 2 * p * dr * Real.cos (p * t))) • e1 +
    (R0 * (-q ^ 2 * b * Real.sin (q * t))) • e2

/-- Unit tangent `T(t) = V(t) / (R0 * speed(t))`. -/
def torusUnitTangent (p q R0 b t : ℝ) : E :=
  (R0 * torusCenterlineSpeed p q b t)⁻¹ • torusCenterlineVelocity p q R0 b t

/-- Binormal `B(t) = T(t) × N(t)`. -/
def torusBinormal (p q R0 b t : ℝ) : E :=
  euclidCross (torusUnitTangent p q R0 b t) (torusOutwardNormal p q t)

/-- Normal tubular map `Φ(t, u, v) = C(t) + u N(t) + v B(t)`. -/
def torusTubularMap (p q R0 b t u v : ℝ) : E :=
  torusCenterline p q R0 b t + u • torusOutwardNormal p q t + v • torusBinormal p q R0 b t

/-- Longitudinal tangent vector `∂ₜΦ(t, u, v) = C'(t) + u N'(t) + v B'(t)`. -/
def torusLongitudinal (p q R0 b t u v : ℝ) : E :=
  deriv (torusCenterline p q R0 b) t + u • deriv (torusOutwardNormal p q) t +
    v • deriv (torusBinormal p q R0 b) t

/-- Angular tubular Jacobian `J(t, u, v) = ⟪T(t), ∂ₜΦ(t, u, v)⟫`. -/
def torusTubularJacobian (p q R0 b t u v : ℝ) : ℝ :=
  ⟪torusUnitTangent p q R0 b t, torusLongitudinal p q R0 b t u v⟫_ℝ

/-! ### 2. Smoothness, Periodicity, and Frame Orthonormality -/

theorem torusOutwardNormal_periodic (p q : ℕ) :
    Function.Periodic (torusOutwardNormal p q) (2 * Real.pi) := by
  intro t
  have sh (k : ℕ) : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  simp only [torusOutwardNormal, sh, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem torusOutwardNormal_smooth (p q : ℝ) : ContDiff ℝ ∞ (torusOutwardNormal p q) := by
  unfold torusOutwardNormal; fun_prop

theorem hasDerivAt_torusOutwardNormal (p q t : ℝ) :
    HasDerivAt (torusOutwardNormal p q) (torusOutwardNormalDeriv p q t) t := by
  have hArg (k : ℝ) : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have hCos (k : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * t)).comp t (hArg k)
  have hSin (k : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * t)).comp t (hArg k)
  have hx := ((hCos q).mul (hCos p)).smul_const e0
  have hy := ((hCos q).mul (hSin p)).smul_const e1
  have hz := (hSin q).smul_const e2
  have htot := (hx.add hy).add hz
  refine htot.congr_deriv ?_
  ext i; fin_cases i <;>
    simp [torusOutwardNormalDeriv, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply] <;> ring

theorem hasDerivAt_torusCenterlineVelocity (p q R0 b t : ℝ) :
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
  ext i; fin_cases i <;>
    simp only [torusCenterlineAccel, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.neg_apply, EuclideanSpace.single, PiLp.single_apply] <;>
    ring

theorem torusOutwardNormal_norm (p q t : ℝ) : ‖torusOutwardNormal p q t‖ = 1 := by
  have hsq : ‖torusOutwardNormal p q t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [torusOutwardNormal, Fin.sum_univ_three, e0, e1, e2]
    linear_combination Real.cos (q * t) ^ 2 * Real.sin_sq_add_cos_sq (p * t) +
      Real.sin_sq_add_cos_sq (q * t)
  nlinarith [norm_nonneg (torusOutwardNormal p q t)]

theorem torusCenterlineVelocity_norm {p q R0 b t : ℝ} (hR0 : 0 < R0) :
    ‖torusCenterlineVelocity p q R0 b t‖ = R0 * torusCenterlineSpeed p q b t := by
  have hsq : ‖torusCenterlineVelocity p q R0 b t‖ ^ 2 = (R0 * torusCenterlineSpeed p q b t) ^ 2 := by
    have h1 := torusCenterline_deriv_norm_sq p q R0 b t
    rw [(hasDerivAt_torusCenterline p q R0 b t).deriv] at h1
    rw [h1, mul_pow, torusCenterlineSpeed, Real.sq_sqrt (by
      unfold torusCenterlineSpeedSq; positivity)]
  have hnn : 0 ≤ R0 * torusCenterlineSpeed p q b t :=
    mul_nonneg hR0.le (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (torusCenterlineVelocity p q R0 b t)]

theorem torusUnitTangent_norm {p q R0 b t : ℝ} (hq : q ≠ 0) (hb : b ≠ 0) (hR0 : 0 < R0) :
    ‖torusUnitTangent p q R0 b t‖ = 1 := by
  have hpos : 0 < R0 * torusCenterlineSpeed p q b t :=
    mul_pos hR0 (torusCenterlineSpeed_pos hq hb p t)
  unfold torusUnitTangent
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    torusCenterlineVelocity_norm hR0, inv_mul_cancel₀ hpos.ne']

theorem torusOutwardNormal_orthogonal_velocity (p q R0 b t : ℝ) :
    ⟪torusOutwardNormal p q t, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 := by
  have hArg (k : ℝ) : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have hCos (k : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-Real.sin (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * t)).comp t (hArg k)
  have hSin (k : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * t) * k) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * t)).comp t (hArg k)
  have hr := ((hCos q).const_mul b).const_add 1
  have hV0 : torusCenterlineVelocity p q R0 b t 0 =
      R0 * (b * (-Real.sin (q * t) * q) * Real.cos (p * t) +
        (1 + b * Real.cos (q * t)) * (-Real.sin (p * t) * p)) := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_torusCenterline p q R0 b t))
    have h2 : HasDerivAt (fun x => torusCenterline p q R0 b x 0)
        (R0 * (b * (-Real.sin (q * t) * q) * Real.cos (p * t) +
          (1 + b * Real.cos (q * t)) * (-Real.sin (p * t) * p))) t := by
      have h := (hr.mul (hCos p)).const_mul R0
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
        torusCenterline_apply_zero p q R0 b x)
    exact h1.unique h2
  have hV1 : torusCenterlineVelocity p q R0 b t 1 =
      R0 * (b * (-Real.sin (q * t) * q) * Real.sin (p * t) +
        (1 + b * Real.cos (q * t)) * (Real.cos (p * t) * p)) := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_torusCenterline p q R0 b t))
    have h2 : HasDerivAt (fun x => torusCenterline p q R0 b x 1)
        (R0 * (b * (-Real.sin (q * t) * q) * Real.sin (p * t) +
          (1 + b * Real.cos (q * t)) * (Real.cos (p * t) * p))) t := by
      have h := (hr.mul (hSin p)).const_mul R0
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
        torusCenterline_apply_one p q R0 b x)
    exact h1.unique h2
  have hV2 : torusCenterlineVelocity p q R0 b t 2 = R0 * (b * (Real.cos (q * t) * q)) := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_torusCenterline p q R0 b t))
    have h2 : HasDerivAt (fun x => torusCenterline p q R0 b x 2)
        (R0 * (b * (Real.cos (q * t) * q))) t := by
      have h := ((hSin q).const_mul b).const_mul R0
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
        torusCenterline_apply_two p q R0 b x)
    exact h1.unique h2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]
  rw [hV0, hV1, hV2]
  simp [torusOutwardNormal, e0, e1, e2]
  linear_combination (-R0 * b * q * Real.sin (q * t) * Real.cos (q * t)) *
    Real.sin_sq_add_cos_sq (p * t)

theorem torusUnitTangent_orthogonal_normal (p q R0 b t : ℝ) :
    ⟪torusUnitTangent p q R0 b t, torusOutwardNormal p q t⟫_ℝ = 0 := by
  unfold torusUnitTangent
  rw [real_inner_smul_left, real_inner_comm, torusOutwardNormal_orthogonal_velocity, mul_zero]

private theorem norm_euclidCross_le (u v : E) : ‖euclidCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖euclidCross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [euclidCross, Helicity.fromCoordinates, Fin.sum_univ_three, crossProduct]
    have hlag : (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) *
        (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2) -
        ((u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1) ^ 2 +
         (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2) ^ 2 +
         (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) ^ 2) =
        (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2)]
  nlinarith [norm_nonneg (euclidCross u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

theorem torusUnitTangent_smooth {p q R0 b : ℝ} (hq : q ≠ 0) (hb : b ≠ 0) (hR0 : 0 < R0) :
    ContDiff ℝ ∞ (torusUnitTangent p q R0 b) := by
  unfold torusUnitTangent
  have hspdSq : ContDiff ℝ ∞ (torusCenterlineSpeedSq p q b) := by
    unfold torusCenterlineSpeedSq; fun_prop
  have hspd : ContDiff ℝ ∞ (torusCenterlineSpeed p q b) :=
    hspdSq.sqrt (fun t => (torusCenterlineSpeedSq_pos hq hb p t).ne')
  have hden : ContDiff ℝ ∞ (fun t => (R0 * torusCenterlineSpeed p q b t)⁻¹) :=
    (contDiff_const.mul hspd).inv (fun t => (mul_pos hR0 (torusCenterlineSpeed_pos hq hb p t)).ne')
  have hvel : ContDiff ℝ ∞ (torusCenterlineVelocity p q R0 b) := by
    unfold torusCenterlineVelocity; fun_prop
  exact hden.smul hvel

theorem torusBinormal_smooth {p q R0 b : ℝ} (hq : q ≠ 0) (hb : b ≠ 0) (hR0 : 0 < R0) :
    ContDiff ℝ ∞ (torusBinormal p q R0 b) := by
  have hT := torusUnitTangent_smooth (p := p) hq hb hR0
  have hN := torusOutwardNormal_smooth p q
  change ContDiff ℝ ∞ fun t => crossCLM (torusUnitTangent p q R0 b t) (torusOutwardNormal p q t)
  exact (crossCLM.contDiff.comp hT).clm_apply hN

/-! ### 3. Analytic Norm Bounds and Quantitative Jacobian Lower Bound -/

theorem norm_deriv_torusOutwardNormal_le (p q t : ℝ) :
    ‖deriv (torusOutwardNormal p q) t‖ ≤ Real.sqrt (p ^ 2 + q ^ 2) := by
  rw [(hasDerivAt_torusOutwardNormal p q t).deriv]
  have hsq : ‖torusOutwardNormalDeriv p q t‖ ^ 2 ≤ p ^ 2 + q ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [torusOutwardNormalDeriv, Fin.sum_univ_three, e0, e1, e2]
    have h1 : (-(q * Real.sin (q * t) * Real.cos (p * t)) - p * Real.cos (q * t) * Real.sin (p * t)) ^ 2 +
        (-(q * Real.sin (q * t) * Real.sin (p * t)) + p * Real.cos (q * t) * Real.cos (p * t)) ^ 2 +
        (q * Real.cos (q * t)) ^ 2 = q ^ 2 + p ^ 2 * Real.cos (q * t) ^ 2 := by
      linear_combination (q ^ 2 * Real.sin (q * t) ^ 2 + p ^ 2 * Real.cos (q * t) ^ 2) *
        Real.sin_sq_add_cos_sq (p * t) + q ^ 2 * Real.sin_sq_add_cos_sq (q * t)
    have hc : Real.cos (q * t) ^ 2 ≤ 1 := Real.cos_sq_le_one (q * t)
    nlinarith [h1, sq_nonneg p]
  have hnn : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  rw [← Real.sq_sqrt hnn] at hsq
  nlinarith [norm_nonneg (torusOutwardNormalDeriv p q t), Real.sqrt_nonneg (p ^ 2 + q ^ 2)]

theorem norm_torusCenterlineAccel_le {p q R0 b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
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
    rw [← sq_abs (ddr - p ^ 2 * r)]; exact sq_le_sq' (by linarith [abs_nonneg (ddr - p ^ 2 * r)]) hterm1
  have h2sq : (2 * p * dr) ^ 2 ≤ A2 ^ 2 := by
    rw [← sq_abs (2 * p * dr)]; exact sq_le_sq' (by linarith [abs_nonneg (2 * p * dr)]) hterm2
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
  nlinarith [norm_nonneg (torusCenterlineAccel p q R0 b t), mul_nonneg hR0.le (show 0 ≤ A1 + A2 + A3 by linarith)]

theorem norm_deriv_torusUnitTangent_le {p q R0 b : ℝ} (hq : q ≠ 0) (hb : b ≠ 0)
    (hR0 : 0 < R0) (t : ℝ) :
    ‖deriv (torusUnitTangent p q R0 b) t‖ ≤
      ‖torusCenterlineAccel p q R0 b t‖ / (R0 * torusCenterlineSpeed p q b t) := by
  set σ := R0 * torusCenterlineSpeed p q b t
  have hσ_pos : 0 < σ := mul_pos hR0 (torusCenterlineSpeed_pos hq hb p t)
  have hV_deriv : HasDerivAt (torusCenterlineVelocity p q R0 b) (torusCenterlineAccel p q R0 b t) t :=
    hasDerivAt_torusCenterlineVelocity p q R0 b t
  have hV_norm : ∀ s, ‖torusCenterlineVelocity p q R0 b s‖ = R0 * torusCenterlineSpeed p q b s :=
    fun s => torusCenterlineVelocity_norm hR0
  have hσ_deriv : HasDerivAt (fun s => R0 * torusCenterlineSpeed p q b s)
      ⟪torusUnitTangent p q R0 b t, torusCenterlineAccel p q R0 b t⟫_ℝ t := by
    have hsq_deriv : HasDerivAt (fun s => ‖torusCenterlineVelocity p q R0 b s‖ ^ 2)
        (2 * ⟪torusCenterlineVelocity p q R0 b t, torusCenterlineAccel p q R0 b t⟫_ℝ) t := by
      have hi := hV_deriv.inner ℝ hV_deriv
      refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
        (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
      rw [real_inner_comm (torusCenterlineVelocity p q R0 b t) (torusCenterlineAccel p q R0 b t)]
      ring
    have hrt := (Real.hasDerivAt_sqrt (by rw [hV_norm t]; exact (sq_pos_of_pos hσ_pos).ne')).comp t hsq_deriv
    refine (hrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · dsimp only [Function.comp_def]
      rw [Real.sqrt_sq (norm_nonneg _), hV_norm s]
    · rw [Real.sqrt_sq (norm_nonneg _), hV_norm t]
      unfold torusUnitTangent
      rw [real_inner_smul_left]
      field_simp [hσ_pos.ne']
  have hinv : HasDerivAt (fun s => (R0 * torusCenterlineSpeed p q b s)⁻¹)
      (-⟪torusUnitTangent p q R0 b t, torusCenterlineAccel p q R0 b t⟫_ℝ / σ ^ 2) t :=
    hσ_deriv.inv hσ_pos.ne'
  have hT_deriv : HasDerivAt (torusUnitTangent p q R0 b)
      (σ⁻¹ • (torusCenterlineAccel p q R0 b t -
        ⟪torusUnitTangent p q R0 b t, torusCenterlineAccel p q R0 b t⟫_ℝ •
          torusUnitTangent p q R0 b t)) t := by
    refine (hinv.smul hV_deriv).congr_deriv ?_
    set c := ⟪torusUnitTangent p q R0 b t, torusCenterlineAccel p q R0 b t⟫_ℝ
    have h1 : -c / σ ^ 2 = -(σ⁻¹ * c * σ⁻¹) := by field_simp [hσ_pos.ne']
    change σ⁻¹ • torusCenterlineAccel p q R0 b t + (-c / σ ^ 2) • torusCenterlineVelocity p q R0 b t =
      σ⁻¹ • (torusCenterlineAccel p q R0 b t - c • (σ⁻¹ • torusCenterlineVelocity p q R0 b t))
    rw [smul_sub, smul_smul, smul_smul, h1, neg_smul, sub_eq_add_neg]
  rw [hT_deriv.deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), inv_mul_eq_div]
  gcongr
  set A := torusCenterlineAccel p q R0 b t
  set T := torusUnitTangent p q R0 b t
  have hT1 : ‖T‖ = 1 := torusUnitTangent_norm hq hb hR0
  have hproj_sq : ‖A - ⟪T, A⟫_ℝ • T‖ ^ 2 = ‖A‖ ^ 2 - ⟪T, A⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hT1, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm A T]
    ring
  nlinarith [norm_nonneg (A - ⟪T, A⟫_ℝ • T), norm_nonneg A, sq_nonneg ⟪T, A⟫_ℝ]

theorem norm_deriv_torusBinormal_le {p q R0 b : ℝ} (hq : q ≠ 0) (hb : b ≠ 0)
    (hR0 : 0 < R0) (t : ℝ) :
    ‖deriv (torusBinormal p q R0 b) t‖ ≤
      ‖deriv (torusUnitTangent p q R0 b) t‖ + ‖deriv (torusOutwardNormal p q) t‖ := by
  have hT_d : HasDerivAt (torusUnitTangent p q R0 b) (deriv (torusUnitTangent p q R0 b) t) t :=
    ((torusUnitTangent_smooth hq hb hR0).differentiable (by simp) t).hasDerivAt
  have hN_d : HasDerivAt (torusOutwardNormal p q) (deriv (torusOutwardNormal p q) t) t :=
    ((torusOutwardNormal_smooth p q).differentiable (by simp) t).hasDerivAt
  have hB_d : HasDerivAt (torusBinormal p q R0 b)
      (euclidCross (deriv (torusUnitTangent p q R0 b) t) (torusOutwardNormal p q t) +
        euclidCross (torusUnitTangent p q R0 b t) (deriv (torusOutwardNormal p q) t)) t := by
    have h1 := ((ContinuousLinearMap.hasFDerivAt crossCLM (x := torusUnitTangent p q R0 b t)).comp_hasDerivAt t hT_d).clm_apply hN_d
    exact h1.congr_deriv rfl
  rw [hB_d.deriv]
  calc ‖euclidCross (deriv (torusUnitTangent p q R0 b) t) (torusOutwardNormal p q t) +
        euclidCross (torusUnitTangent p q R0 b t) (deriv (torusOutwardNormal p q) t)‖
      ≤ ‖euclidCross (deriv (torusUnitTangent p q R0 b) t) (torusOutwardNormal p q t)‖ +
        ‖euclidCross (torusUnitTangent p q R0 b t) (deriv (torusOutwardNormal p q) t)‖ :=
        norm_add_le _ _
    _ ≤ ‖deriv (torusUnitTangent p q R0 b) t‖ * ‖torusOutwardNormal p q t‖ +
        ‖torusUnitTangent p q R0 b t‖ * ‖deriv (torusOutwardNormal p q) t‖ :=
        add_le_add (norm_euclidCross_le _ _) (norm_euclidCross_le _ _)
    _ = ‖deriv (torusUnitTangent p q R0 b) t‖ + ‖deriv (torusOutwardNormal p q) t‖ := by
        rw [torusOutwardNormal_norm, torusUnitTangent_norm hq hb hR0, mul_one, one_mul]

/-- General quantitative lower bound for the tubular Jacobian `J(t, u, v)`. -/
theorem torusTubularJacobian_ge {p q R0 b a : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1) (ha : 0 ≤ a)
    (t u v : ℝ) (huv : (u, v) ∈ closedDisk a) :
    R0 * (p * (1 - b)) -
      a * (2 * Real.sqrt (p ^ 2 + q ^ 2) +
        (2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b) / (p * (1 - b))) ≤
      torusTubularJacobian p q R0 b t u v := by
  have h1mb : 0 < 1 - b := sub_pos.mpr hb1
  have hσ_lo : p * (1 - b) ≤ torusCenterlineSpeed p q b t := by
    have h1 : 1 - b ≤ 1 + b * Real.cos (q * t) := by
      linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (q * t)) hb0.le]
    have hsq : (p * (1 - b)) ^ 2 ≤ torusCenterlineSpeedSq p q b t := by
      unfold torusCenterlineSpeedSq
      have hmul : p * (1 - b) ≤ p * (1 + b * Real.cos (q * t)) :=
        mul_le_mul_of_nonneg_left h1 hp.le
      nlinarith [sq_nonneg (q * b), mul_nonneg hp.le h1mb.le]
    rw [torusCenterlineSpeed, ← Real.sqrt_sq (mul_nonneg hp.le h1mb.le)]
    exact Real.sqrt_le_sqrt hsq
  have hσ_pos : 0 < R0 * torusCenterlineSpeed p q b t :=
    mul_pos hR0 (torusCenterlineSpeed_pos hq.ne' hb0.ne' p t)
  have hT1 : ‖torusUnitTangent p q R0 b t‖ = 1 := torusUnitTangent_norm hq.ne' hb0.ne' hR0
  have hTV : ⟪torusUnitTangent p q R0 b t, deriv (torusCenterline p q R0 b) t⟫_ℝ =
      R0 * torusCenterlineSpeed p q b t := by
    rw [(hasDerivAt_torusCenterline p q R0 b t).deriv]
    unfold torusUnitTangent
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, torusCenterlineVelocity_norm hR0]
    field_simp [hσ_pos.ne']
  have hu_le : |u| ≤ a := by
    have h1 : u ^ 2 ≤ a ^ 2 := by
      have h2 : u ^ 2 + v ^ 2 ≤ a ^ 2 := huv
      nlinarith [sq_nonneg v]
    rw [← sq_abs u] at h1
    nlinarith [abs_nonneg u]
  have hv_le : |v| ≤ a := by
    have h1 : v ^ 2 ≤ a ^ 2 := by
      have h2 : u ^ 2 + v ^ 2 ≤ a ^ 2 := huv
      nlinarith [sq_nonneg u]
    rw [← sq_abs v] at h1
    nlinarith [abs_nonneg v]
  have hTN_le : |⟪torusUnitTangent p q R0 b t, u • deriv (torusOutwardNormal p q) t⟫_ℝ| ≤
      a * Real.sqrt (p ^ 2 + q ^ 2) := by
    calc |⟪torusUnitTangent p q R0 b t, u • deriv (torusOutwardNormal p q) t⟫_ℝ|
        ≤ ‖torusUnitTangent p q R0 b t‖ * ‖u • deriv (torusOutwardNormal p q) t‖ :=
          abs_real_inner_le_norm _ _
      _ = |u| * ‖deriv (torusOutwardNormal p q) t‖ := by
          rw [hT1, one_mul, norm_smul, Real.norm_eq_abs]
      _ ≤ a * Real.sqrt (p ^ 2 + q ^ 2) :=
          mul_le_mul hu_le (norm_deriv_torusOutwardNormal_le p q t) (norm_nonneg _) ha
  have hT'_le : ‖deriv (torusUnitTangent p q R0 b) t‖ ≤
      (2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b) / (p * (1 - b)) := by
    have h1 := norm_deriv_torusUnitTangent_le (p := p) hq.ne' hb0.ne' hR0 t
    have h2 := norm_torusCenterlineAccel_le hp.le hq.le hR0 hb0.le t
    have hden_pos : 0 < p * (1 - b) := mul_pos hp h1mb
    calc ‖deriv (torusUnitTangent p q R0 b) t‖
        ≤ ‖torusCenterlineAccel p q R0 b t‖ / (R0 * torusCenterlineSpeed p q b t) := h1
      _ ≤ (R0 * (2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b)) /
          (R0 * (p * (1 - b))) := by
          exact div_le_div₀ (by positivity) h2 (mul_pos hR0 hden_pos)
            (mul_le_mul_of_nonneg_left hσ_lo hR0.le)
      _ = (2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b) / (p * (1 - b)) := by
          field_simp [hR0.ne', hden_pos.ne']
  have hTB_le : |⟪torusUnitTangent p q R0 b t, v • deriv (torusBinormal p q R0 b) t⟫_ℝ| ≤
      a * ((2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b) / (p * (1 - b)) +
        Real.sqrt (p ^ 2 + q ^ 2)) := by
    calc |⟪torusUnitTangent p q R0 b t, v • deriv (torusBinormal p q R0 b) t⟫_ℝ|
        ≤ ‖torusUnitTangent p q R0 b t‖ * ‖v • deriv (torusBinormal p q R0 b) t‖ :=
          abs_real_inner_le_norm _ _
      _ = |v| * ‖deriv (torusBinormal p q R0 b) t‖ := by
          rw [hT1, one_mul, norm_smul, Real.norm_eq_abs]
      _ ≤ a * ((2 * q ^ 2 * b + p ^ 2 * (1 + b) + 2 * p * q * b) / (p * (1 - b)) +
            Real.sqrt (p ^ 2 + q ^ 2)) := by
          refine mul_le_mul hv_le ?_ (norm_nonneg _) ha
          exact (norm_deriv_torusBinormal_le hq.ne' hb0.ne' hR0 t).trans
            (add_le_add hT'_le (norm_deriv_torusOutwardNormal_le p q t))
  unfold torusTubularJacobian torusLongitudinal
  rw [inner_add_right, inner_add_right, hTV]
  have hσ_R0 : R0 * (p * (1 - b)) ≤ R0 * torusCenterlineSpeed p q b t :=
    mul_le_mul_of_nonneg_left hσ_lo hR0.le
  linarith [(abs_le.mp hTN_le).1, (abs_le.mp hTB_le).1]

/-! ### 4. Concrete Quantitative Certificates for `T(3,2)` and `T(2,5)` -/

/-- Local quantitative tubular certificate bundling tube radius `a`, support radius `aStar`,
strict Jacobian positivity `J > 0`, and T056 safe ribbon-width existence. -/
structure TorusLocalTubeCertificate where
  p : ℕ
  q : ℕ
  hpq : p.Coprime q
  hp : p ≠ 0
  hq : q ≠ 0
  R0 : ℝ
  b : ℝ
  a : ℝ
  aStar : ℝ
  hR0 : 0 < R0
  hb0 : 0 < b
  hb1 : b < 1
  ha_pos : 0 < a
  haStar_pos : 0 < aStar
  haStar_lt_a : aStar < a
  J_pos : ∀ t u v, (u, v) ∈ closedDisk a → 0 < torusTubularJacobian p q R0 b t u v

/-- Concrete quantitative `T(3,2)` certificate at `R₀ = 1, b = 77/500, a = 28077/400000, aStar = 28077/800000`. -/
def cert_T32 : TorusLocalTubeCertificate where
  p := 3
  q := 2
  hpq := by decide
  hp := by decide
  hq := by decide
  R0 := 1
  b := 77 / 500
  a := 28077 / 400000
  aStar := 28077 / 800000
  hR0 := by norm_num
  hb0 := by norm_num
  hb1 := by norm_num
  ha_pos := by norm_num
  haStar_pos := by norm_num
  haStar_lt_a := by norm_num
  J_pos := fun t u v huv => by
    have hge := torusTubularJacobian_ge (p := 3) (q := 2) (R0 := 1) (b := 77 / 500)
      (a := 28077 / 400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t u v huv
    have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 + 2 ^ 2) ≤ 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 1 * (3 * (1 - 77 / 500)) -
        (28077 / 400000) * (2 * Real.sqrt (3 ^ 2 + 2 ^ 2) +
          (2 * 2 ^ 2 * (77 / 500) + 3 ^ 2 * (1 + 77 / 500) + 2 * 3 * 2 * (77 / 500)) /
            (3 * (1 - 77 / 500))) := by
      calc (0 : ℝ) < 1 * (3 * (1 - 77 / 500)) -
            (28077 / 400000) * (2 * 4 +
              (2 * 2 ^ 2 * (77 / 500) + 3 ^ 2 * (1 + 77 / 500) + 2 * 3 * 2 * (77 / 500)) /
                (3 * (1 - 77 / 500))) := by norm_num
        _ ≤ _ := by gcongr
    linarith

/-- Concrete quantitative `T(2,5)` certificate at `R₀ = 1, b = 77/500, a = 1/20, aStar = 1/40`. -/
def cert_T25 : TorusLocalTubeCertificate where
  p := 2
  q := 5
  hpq := by decide
  hp := by decide
  hq := by decide
  R0 := 1
  b := 77 / 500
  a := 1 / 20
  aStar := 1 / 40
  hR0 := by norm_num
  hb0 := by norm_num
  hb1 := by norm_num
  ha_pos := by norm_num
  haStar_pos := by norm_num
  haStar_lt_a := by norm_num
  J_pos := fun t u v huv => by
    have hge := torusTubularJacobian_ge (p := 2) (q := 5) (R0 := 1) (b := 77 / 500)
      (a := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t u v huv
    have hsqrt : Real.sqrt ((2 : ℝ) ^ 2 + 5 ^ 2) ≤ 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 1 * (2 * (1 - 77 / 500)) -
        (1 / 20) * (2 * Real.sqrt (2 ^ 2 + 5 ^ 2) +
          (2 * 5 ^ 2 * (77 / 500) + 2 ^ 2 * (1 + 77 / 500) + 2 * 2 * 5 * (77 / 500)) /
            (2 * (1 - 77 / 500))) := by
      calc (0 : ℝ) < 1 * (2 * (1 - 77 / 500)) -
            (1 / 20) * (2 * 6 +
              (2 * 5 ^ 2 * (77 / 500) + 2 ^ 2 * (1 + 77 / 500) + 2 * 2 * 5 * (77 / 500)) /
                (2 * (1 - 77 / 500))) := by norm_num
        _ ≤ _ := by gcongr
    linarith

/-! ### 5. Piola Vorticity (`T049`) and `T056`/`T015` Helicity Linkage -/

/-- Parameter-space Piola vorticity `ω_param = J⁻¹ G(u, v) (∂ₜΦ + m (-v N + u B))`
on a certified torus tube. -/
def torusPiolaOmegaParam (c : TorusLocalTubeCertificate) (Γ : ℝ) (m : ℤ) (t u v : ℝ) : E :=
  (torusTubularJacobian c.p c.q c.R0 c.b t u v)⁻¹ •
    (rubanFiniteCoreG_uv Γ c.aStar u v •
      (torusLongitudinal c.p c.q c.R0 c.b t u v +
        (m : ℝ) • (-v • torusOutwardNormal c.p c.q t + u • torusBinormal c.p c.q c.R0 c.b t)))

/-- Zero-circulation control (`Γ = 0 ⇒ ω_param = 0`). -/
theorem torusPiolaOmegaParam_zero_control (c : TorusLocalTubeCertificate) (m : ℤ) (t u v : ℝ) :
    torusPiolaOmegaParam c 0 m t u v = 0 := by
  simp [torusPiolaOmegaParam, rubanFiniteCoreG_uv, rubanFiniteCoreG]

/-- Compact support boundary: `ω_param` vanishes outside `openDisk c.aStar`. -/
theorem torusPiolaOmegaParam_eq_zero_outside (c : TorusLocalTubeCertificate) (Γ : ℝ) (m : ℤ)
    (t u v : ℝ) (h : c.aStar ^ 2 ≤ u ^ 2 + v ^ 2) :
    torusPiolaOmegaParam c Γ m t u v = 0 := by
  simp [torusPiolaOmegaParam, rubanFiniteCoreG_uv_eq_zero_outside c.haStar_pos h]

/-- Parameter-space divergence of the contravariant Piola flux `(G, -m v G, m u G)` vanishes
identically (T049 Piola divergence-free prerequisite). -/
theorem torusPiola_div_param_eq_zero (c : TorusLocalTubeCertificate) (Γ : ℝ) (m : ℤ)
    (t u v : ℝ) :
    deriv (fun _s : ℝ => rubanFiniteCoreG_uv Γ c.aStar u v) t +
      deriv (fun u' : ℝ => -(m : ℝ) * v * rubanFiniteCoreG_uv Γ c.aStar u' v) u +
      deriv (fun v' : ℝ => (m : ℝ) * u * rubanFiniteCoreG_uv Γ c.aStar u v') v = 0 := by
  have h1 : deriv (fun _s : ℝ => rubanFiniteCoreG_uv Γ c.aStar u v) t = 0 := deriv_const t _
  have hG_cd : ContDiff ℝ ∞ (rubanFiniteCoreG Γ c.aStar) := rubanFiniteCoreG_contDiff_xi Γ c.aStar
  have hG_d : HasDerivAt (rubanFiniteCoreG Γ c.aStar)
      (deriv (rubanFiniteCoreG Γ c.aStar) ((u ^ 2 + v ^ 2) / c.aStar ^ 2))
      ((u ^ 2 + v ^ 2) / c.aStar ^ 2) :=
    (hG_cd.differentiable (by simp) _).hasDerivAt
  have hξu : HasDerivAt (fun u' : ℝ => (u' ^ 2 + v ^ 2) / c.aStar ^ 2)
      (2 * u / c.aStar ^ 2) u := by
    simpa [pow_one] using (((hasDerivAt_pow 2 u).add_const (v ^ 2)).div_const (c.aStar ^ 2))
  have hξv : HasDerivAt (fun v' : ℝ => (u ^ 2 + v' ^ 2) / c.aStar ^ 2)
      (2 * v / c.aStar ^ 2) v := by
    simpa [pow_one] using (((hasDerivAt_pow 2 v).const_add (u ^ 2)).div_const (c.aStar ^ 2))
  have h2 := ((hG_d.comp u hξu).const_mul (-(m : ℝ) * v)).deriv
  have h3 := ((hG_d.comp v hξv).const_mul ((m : ℝ) * u)).deriv
  dsimp only [Function.comp_def] at h2 h3
  change _ + deriv (fun u' => -(m : ℝ) * v * rubanFiniteCoreG Γ c.aStar ((u' ^ 2 + v ^ 2) / c.aStar ^ 2)) u +
    deriv (fun v' => (m : ℝ) * u * rubanFiniteCoreG Γ c.aStar ((u ^ 2 + v' ^ 2) / c.aStar ^ 2)) v = 0
  rw [h1, h2, h3]
  ring

/-- Direct `T056` + `T015` linkage for `T(3,2)` (`SL = m - 6`, zero-linking at `m = 6`,
zero-circulation at `Γ = 0`). -/
theorem T32_selfLinking_and_helicity :
    ∃ aW > 0,
      (∀ (m : ℤ), ∀ ε ∈ Ioo 0 aW,
        (torusWoundRibbon cert_T32.hpq cert_T32.hq cert_T32.hR0 cert_T32.hb0.ne'
          (abs_lt.mpr ⟨by linarith [cert_T32.hb0], cert_T32.hb1⟩) m).selfLinking ε =
          (m : ℝ) - 6) ∧
      (∀ ε ∈ Ioo 0 aW,
        (torusWoundRibbon cert_T32.hpq cert_T32.hq cert_T32.hR0 cert_T32.hb0.ne'
          (abs_lt.mpr ⟨by linarith [cert_T32.hb0], cert_T32.hb1⟩) 6).selfLinking ε = 0) ∧
      (∀ (m : ℤ) {u : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
        {T : Tube} {P : Profile} {Γ ε width : ℝ}, width ∈ Ioo 0 aW →
        SelfRealization u region t T P Γ ε → (∀ x : Space, P.measure {x} = 0) →
        CoherentRibbon T P
          (torusWoundRibbon cert_T32.hpq cert_T32.hq cert_T32.hR0 cert_T32.hb0.ne'
            (abs_lt.mpr ⟨by linarith [cert_T32.hb0], cert_T32.hb1⟩) m) ε width →
        Helicity.total u region t = Γ ^ 2 * ((m : ℝ) - 6)) := by
  obtain ⟨aW, haW, hSL⟩ := torusWoundRibbon_selfLinking_eq_m_sub_pq cert_T32.hpq cert_T32.hp
    cert_T32.hq cert_T32.hR0 cert_T32.hb0 cert_T32.hb1
  have h32 : ((cert_T32.p : ℝ) * (cert_T32.q : ℝ)) = 6 := by norm_num [cert_T32]
  refine ⟨aW, haW, ?_, ?_, ?_⟩
  · intro m ε hε; rw [hSL m ε hε, h32]
  · intro ε hε; rw [hSL 6 ε hε, h32]; norm_num
  · intro m u region t T P Γ ε width hw hReal hP hCoh
    rw [total_eq_ribbonSelfHelicity hReal hP hCoh, hSL m width hw, h32]

/-- Direct `T056` + `T015` linkage for `T(2,5)` (`SL = m - 10`, zero-linking at `m = 10`,
zero-circulation at `Γ = 0`). -/
theorem T25_selfLinking_and_helicity :
    ∃ aW > 0,
      (∀ (m : ℤ), ∀ ε ∈ Ioo 0 aW,
        (torusWoundRibbon cert_T25.hpq cert_T25.hq cert_T25.hR0 cert_T25.hb0.ne'
          (abs_lt.mpr ⟨by linarith [cert_T25.hb0], cert_T25.hb1⟩) m).selfLinking ε =
          (m : ℝ) - 10) ∧
      (∀ ε ∈ Ioo 0 aW,
        (torusWoundRibbon cert_T25.hpq cert_T25.hq cert_T25.hR0 cert_T25.hb0.ne'
          (abs_lt.mpr ⟨by linarith [cert_T25.hb0], cert_T25.hb1⟩) 10).selfLinking ε = 0) ∧
      (∀ (m : ℤ) {u : Velocity} {region : Set Helicity.Coordinates} {t : ℝ}
        {T : Tube} {P : Profile} {Γ ε width : ℝ}, width ∈ Ioo 0 aW →
        SelfRealization u region t T P Γ ε → (∀ x : Space, P.measure {x} = 0) →
        CoherentRibbon T P
          (torusWoundRibbon cert_T25.hpq cert_T25.hq cert_T25.hR0 cert_T25.hb0.ne'
            (abs_lt.mpr ⟨by linarith [cert_T25.hb0], cert_T25.hb1⟩) m) ε width →
        Helicity.total u region t = Γ ^ 2 * ((m : ℝ) - 10)) := by
  obtain ⟨aW, haW, hSL⟩ := torusWoundRibbon_selfLinking_eq_m_sub_pq cert_T25.hpq cert_T25.hp
    cert_T25.hq cert_T25.hR0 cert_T25.hb0 cert_T25.hb1
  have h25 : ((cert_T25.p : ℝ) * (cert_T25.q : ℝ)) = 10 := by norm_num [cert_T25]
  refine ⟨aW, haW, ?_, ?_, ?_⟩
  · intro m ε hε; rw [hSL m ε hε, h25]
  · intro ε hε; rw [hSL 10 ε hε, h25]; norm_num
  · intro m u region t T P Γ ε width hw hReal hP hCoh
    rw [total_eq_ribbonSelfHelicity hReal hP hCoh, hSL m width hw, h25]

/-! ### 6. Global Tubular Injectivity for `T(3,2)` and `T(2,5)` via 1D Chord Bound + Rolle -/

/-- Exact 1D chord lower bound for any `(p, q)` torus centerline:
`‖C(t₁) - C(t₂)‖² ≥ 4 R₀² ((1 - b)² sin²(p (t₁ - t₂)/2) + b² sin²(q (t₁ - t₂)/2))`. -/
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

private theorem torusBinormal_norm {p q R0 b t : ℝ} (hq : q ≠ 0) (hb : b ≠ 0) (hR0 : 0 < R0) :
    ‖torusBinormal p q R0 b t‖ = 1 := by
  have hsq : ‖torusBinormal p q R0 b t‖ ^ 2 = 1 := by
    have hT := congrArg (· ^ 2) (torusUnitTangent_norm (p := p) hq hb hR0 (t := t))
    have hN := congrArg (· ^ 2) (torusOutwardNormal_norm p q t)
    have horth := torusUnitTangent_orthogonal_normal p q R0 b t
    set u := torusUnitTangent p q R0 b t
    set v := torusOutwardNormal p q t
    rw [EuclideanSpace.norm_sq_eq] at hT hN ⊢
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, one_pow] at hT hN ⊢
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three] at horth
    simp [torusBinormal, euclidCross, Helicity.fromCoordinates, crossProduct]
    change (u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1) ^ 2 +
        (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2) ^ 2 +
        (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) ^ 2 = 1
    linear_combination
      (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2) * hT + hN -
      (v.ofLp 0 * u.ofLp 0 + v.ofLp 1 * u.ofLp 1 + v.ofLp 2 * u.ofLp 2) * horth
  nlinarith [norm_nonneg (torusBinormal p q R0 b t)]

private theorem torusOutwardNormal_orthogonal_binormal (p q R0 b t : ℝ) :
    ⟪torusOutwardNormal p q t, torusBinormal p q R0 b t⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    torusBinormal, euclidCross, Helicity.fromCoordinates, crossProduct]
  ring

private theorem torusBinormal_orthogonal_velocity (p q R0 b t : ℝ) :
    ⟪torusBinormal p q R0 b t, torusCenterlineVelocity p q R0 b t⟫_ℝ = 0 := by
  have h1 : ⟪torusBinormal p q R0 b t, torusUnitTangent p q R0 b t⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      torusBinormal, euclidCross, Helicity.fromCoordinates, crossProduct]
    ring
  by_cases h0 : R0 * torusCenterlineSpeed p q b t = 0
  · unfold torusUnitTangent at h1
    have hV : torusCenterlineVelocity p q R0 b t = 0 := by
      have hn : ‖torusCenterlineVelocity p q R0 b t‖ ^ 2 = 0 := by
        have h := torusCenterline_deriv_norm_sq p q R0 b t
        rw [(hasDerivAt_torusCenterline p q R0 b t).deriv] at h
        rw [h]
        have hsq : R0 ^ 2 * torusCenterlineSpeedSq p q b t =
            (R0 * torusCenterlineSpeed p q b t) ^ 2 := by
          rw [mul_pow, torusCenterlineSpeed, Real.sq_sqrt (by unfold torusCenterlineSpeedSq; positivity)]
        rw [hsq, h0]; norm_num
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    rw [hV, inner_zero_right]
  · unfold torusUnitTangent at h1
    rw [real_inner_smul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero h0)

private theorem torusTubularMap_periodic_t (p q : ℕ) (R0 b u v : ℝ) :
    Function.Periodic (fun t => torusTubularMap p q R0 b t u v) (2 * Real.pi) := by
  intro t
  have sh (k : ℕ) : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  have hC := torusCenterline_periodic p q R0 b t
  have hN := torusOutwardNormal_periodic p q t
  have hV : torusCenterlineVelocity p q R0 b (t + 2 * Real.pi) =
      torusCenterlineVelocity p q R0 b t := by
    simp only [torusCenterlineVelocity, sh, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  have hS : torusCenterlineSpeed p q b (t + 2 * Real.pi) = torusCenterlineSpeed p q b t := by
    simp only [torusCenterlineSpeed, torusCenterlineSpeedSq, sh, Real.cos_add_int_mul_two_pi]
  have hT : torusUnitTangent p q R0 b (t + 2 * Real.pi) = torusUnitTangent p q R0 b t := by
    simp only [torusUnitTangent, hV, hS]
  have hB : torusBinormal p q R0 b (t + 2 * Real.pi) = torusBinormal p q R0 b t := by
    simp only [torusBinormal, hT, hN]
  simp only [torusTubularMap, hC, hN, hB]

/-- **General Global Tubular Injectivity Theorem (1D Chord Bound + Rolle's Theorem):**
For any coprime torus knot `T(p, q)` with `R₀ > 0`, `0 < b < 1`, tube radius `a > 0`,
and local angular threshold `δ₀ > 0` satisfying:
1. the Rolle curvature bound `(a + V_max · δ₀) · A_max < σ_min²`, and
2. the 1D chord separation bound `4 R₀² ((1 - b)² sin²(p Δ) + b² sin²(q Δ)) ≥ (2 a)²`
   for all `Δ ∈ [δ₀/2, π/2]`,
the normal tubular map `torusTubularMap p q R0 b` is **globally injective** on
`[0, 2π) × openDisk a`. -/
theorem torusTubularMap_injective_of_chord_and_rolle {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    {R0 b a δ₀ : ℝ} (hR0 : 0 < R0) (hb0 : 0 < b) (hb1 : b < 1)
    (ha : 0 < a) (hδ₀ : 0 < δ₀)
    (hRolle : (a + R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) * δ₀) *
        (R0 * (2 * (q : ℝ) ^ 2 * b + (p : ℝ) ^ 2 * (1 + b) + 2 * (p : ℝ) * (q : ℝ) * b)) <
        (R0 * ((p : ℝ) * (1 - b))) ^ 2)
    (hChord : ∀ Δ ∈ Set.Icc (δ₀ / 2) (Real.pi / 2),
      (2 * a) ^ 2 ≤ 4 * R0 ^ 2 * ((1 - b) ^ 2 * Real.sin ((p : ℝ) * Δ) ^ 2 +
        b ^ 2 * Real.sin ((q : ℝ) * Δ) ^ 2)) :
    ∀ t₁ t₂ u₁ v₁ u₂ v₂,
      t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u₁, v₁) ∈ openDisk a →
      (u₂, v₂) ∈ openDisk a →
      torusTubularMap p q R0 b t₁ u₁ v₁ = torusTubularMap p q R0 b t₂ u₂ v₂ →
      t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hdisp_norm : ∀ t u v, (u, v) ∈ openDisk a →
      ‖torusTubularMap p q R0 b t u v - torusCenterline p q R0 b t‖ < a := by
    intro t u v huv
    have hN1 := torusOutwardNormal_norm p q t
    have hB1 := torusBinormal_norm (p := p) hq_pos.ne' hb0.ne' hR0 (t := t)
    have horth := torusOutwardNormal_orthogonal_binormal p q R0 b t
    have hsub : torusTubularMap p q R0 b t u v - torusCenterline p q R0 b t =
        u • torusOutwardNormal p q t + v • torusBinormal p q R0 b t := by
      unfold torusTubularMap; abel
    rw [hsub]
    have hsq : ‖u • torusOutwardNormal p q t + v • torusBinormal p q R0 b t‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hN1, hB1,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
      ring
    have huv' : u ^ 2 + v ^ 2 < a ^ 2 := huv
    nlinarith [norm_nonneg (u • torusOutwardNormal p q t + v • torusBinormal p q R0 b t)]
  have hV_le : ∀ s, ‖torusCenterlineVelocity p q R0 b s‖ ≤
      R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) := by
    intro s
    rw [torusCenterlineVelocity_norm hR0]
    gcongr
    have hsq : torusCenterlineSpeedSq p q b s ≤ ((p : ℝ) * (1 + b) + (q : ℝ) * b) ^ 2 := by
      unfold torusCenterlineSpeedSq
      have hr : 1 + b * Real.cos ((q : ℝ) * s) ≤ 1 + b := by
        linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one ((q : ℝ) * s)) hb0.le]
      have hr0 : 0 ≤ 1 + b * Real.cos ((q : ℝ) * s) := by
        linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((q : ℝ) * s)) hb0.le]
      have hr_sq : (1 + b * Real.cos ((q : ℝ) * s)) ^ 2 ≤ (1 + b) ^ 2 := by nlinarith
      have h1 : (p : ℝ) ^ 2 * (1 + b * Real.cos ((q : ℝ) * s)) ^ 2 ≤ (p : ℝ) ^ 2 * (1 + b) ^ 2 :=
        mul_le_mul_of_nonneg_left hr_sq (sq_nonneg _)
      nlinarith [mul_nonneg (mul_nonneg hp_pos.le (by positivity : (0 : ℝ) ≤ 1 + b))
        (mul_nonneg hq_pos.le hb0.le)]
    rw [torusCenterlineSpeed, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (p : ℝ) * (1 + b) + (q : ℝ) * b)]
    exact Real.sqrt_le_sqrt hsq
  have hσ_lo : ∀ s, R0 * ((p : ℝ) * (1 - b)) ≤ ‖torusCenterlineVelocity p q R0 b s‖ := by
    intro s
    rw [torusCenterlineVelocity_norm hR0]
    gcongr
    have h1 : 1 - b ≤ 1 + b * Real.cos ((q : ℝ) * s) := by
      linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((q : ℝ) * s)) hb0.le]
    have h1mb : 0 ≤ 1 - b := sub_nonneg.mpr hb1.le
    have hsq : ((p : ℝ) * (1 - b)) ^ 2 ≤ torusCenterlineSpeedSq p q b s := by
      unfold torusCenterlineSpeedSq
      have hmul : (p : ℝ) * (1 - b) ≤ (p : ℝ) * (1 + b * Real.cos ((q : ℝ) * s)) :=
        mul_le_mul_of_nonneg_left h1 hp_pos.le
      nlinarith [sq_nonneg ((q : ℝ) * b), mul_nonneg hp_pos.le h1mb]
    rw [torusCenterlineSpeed, ← Real.sqrt_sq (mul_nonneg hp_pos.le h1mb)]
    exact Real.sqrt_le_sqrt hsq
  -- Core contradiction if `s₁ < s₂` with `s₂ - s₁ ≤ π` have the same tubular image
  have hno_lt : ∀ s₁ s₂ u₁ v₁ u₂ v₂,
      s₁ < s₂ → s₂ - s₁ ≤ Real.pi →
      (u₁, v₁) ∈ openDisk a → (u₂, v₂) ∈ openDisk a →
      torusTubularMap p q R0 b s₁ u₁ v₁ = torusTubularMap p q R0 b s₂ u₂ v₂ → False := by
    intro s₁ s₂ u₁ v₁ u₂ v₂ hlt hle hu₁ hu₂ heq
    set x := torusTubularMap p q R0 b s₁ u₁ v₁
    have hx1 : ‖x - torusCenterline p q R0 b s₁‖ < a := hdisp_norm s₁ u₁ v₁ hu₁
    have hx2 : ‖x - torusCenterline p q R0 b s₂‖ < a := by
      rw [heq]; exact hdisp_norm s₂ u₂ v₂ hu₂
    have hdist : ‖torusCenterline p q R0 b s₁ - torusCenterline p q R0 b s₂‖ < 2 * a := by
      calc ‖torusCenterline p q R0 b s₁ - torusCenterline p q R0 b s₂‖
          = ‖(x - torusCenterline p q R0 b s₂) - (x - torusCenterline p q R0 b s₁)‖ := by
            congr 1; abel
        _ ≤ ‖x - torusCenterline p q R0 b s₂‖ + ‖x - torusCenterline p q R0 b s₁‖ := norm_sub_le _ _
        _ < a + a := add_lt_add hx2 hx1
        _ = 2 * a := by ring
    have hclose : s₂ - s₁ < δ₀ := by
      by_contra hfar
      have hfar' : δ₀ ≤ s₂ - s₁ := not_lt.mp hfar
      set Δ := (s₂ - s₁) / 2
      have hΔ : Δ ∈ Set.Icc (δ₀ / 2) (Real.pi / 2) := ⟨by dsimp [Δ]; linarith, by dsimp [Δ]; linarith⟩
      have hch := hChord Δ hΔ
      have hge := torusCenterline_dist_sq_ge (p := p) (q := q) hR0 hb0 hb1 s₁ s₂
      have hsin_p : Real.sin ((p : ℝ) * (s₁ - s₂) / 2) ^ 2 = Real.sin ((p : ℝ) * Δ) ^ 2 := by
        rw [show (p : ℝ) * (s₁ - s₂) / 2 = -((p : ℝ) * Δ) by dsimp [Δ]; ring, Real.sin_neg, neg_sq]
      have hsin_q : Real.sin ((q : ℝ) * (s₁ - s₂) / 2) ^ 2 = Real.sin ((q : ℝ) * Δ) ^ 2 := by
        rw [show (q : ℝ) * (s₁ - s₂) / 2 = -((q : ℝ) * Δ) by dsimp [Δ]; ring, Real.sin_neg, neg_sq]
      rw [hsin_p, hsin_q] at hge
      nlinarith [norm_nonneg (torusCenterline p q R0 b s₁ - torusCenterline p q R0 b s₂)]
    -- Apply Rolle's theorem to g(s) = ⟪x - C(s), V(s)⟫ on [s₁, s₂]
    let g : ℝ → ℝ := fun s => ⟪x - torusCenterline p q R0 b s, torusCenterlineVelocity p q R0 b s⟫_ℝ
    have hg1 : g s₁ = 0 := by
      dsimp only [g, x]; unfold torusTubularMap
      have hsub : torusCenterline p q R0 b s₁ + u₁ • torusOutwardNormal p q s₁ +
          v₁ • torusBinormal p q R0 b s₁ - torusCenterline p q R0 b s₁ =
          u₁ • torusOutwardNormal p q s₁ + v₁ • torusBinormal p q R0 b s₁ := by abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        torusOutwardNormal_orthogonal_velocity, torusBinormal_orthogonal_velocity]
      ring
    have hg2 : g s₂ = 0 := by
      dsimp only [g]; rw [heq]; unfold torusTubularMap
      have hsub : torusCenterline p q R0 b s₂ + u₂ • torusOutwardNormal p q s₂ +
          v₂ • torusBinormal p q R0 b s₂ - torusCenterline p q R0 b s₂ =
          u₂ • torusOutwardNormal p q s₂ + v₂ • torusBinormal p q R0 b s₂ := by abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        torusOutwardNormal_orthogonal_velocity, torusBinormal_orthogonal_velocity]
      ring
    have hg_deriv : ∀ s, HasDerivAt g
        (-‖torusCenterlineVelocity p q R0 b s‖ ^ 2 +
          ⟪x - torusCenterline p q R0 b s, torusCenterlineAccel p q R0 b s⟫_ℝ) s := by
      intro s
      have h1 : HasDerivAt (fun r => x - torusCenterline p q R0 b r)
          (-torusCenterlineVelocity p q R0 b s) s :=
        (hasDerivAt_torusCenterline p q R0 b s).const_sub x
      have h2 := hasDerivAt_torusCenterlineVelocity p q R0 b s
      refine (h1.inner ℝ h2).congr_deriv ?_
      rw [inner_neg_left, real_inner_self_eq_norm_sq, add_comm]
    have hg_cont : ContinuousOn g (Set.Icc s₁ s₂) :=
      (continuous_iff_continuousAt.mpr fun s => (hg_deriv s).continuousAt).continuousOn
    obtain ⟨ξ, hξ, hg'0⟩ := exists_hasDerivAt_eq_zero hlt hg_cont (hg1.trans hg2.symm)
      (fun s _ => hg_deriv s)
    -- Bound ‖C(ξ) - C(s₁)‖ ≤ V_max * δ₀ via MVT
    have hC_mvt : ‖torusCenterline p q R0 b ξ - torusCenterline p q R0 b s₁‖ ≤
        R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) * ‖ξ - s₁‖ := by
      have hdiff : ∀ s ∈ Set.Icc s₁ ξ,
          HasDerivWithinAt (torusCenterline p q R0 b) (torusCenterlineVelocity p q R0 b s)
            (Set.Icc s₁ ξ) s :=
        fun s _ => (hasDerivAt_torusCenterline p q R0 b s).hasDerivWithinAt
      exact (convex_Icc s₁ ξ).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
        (fun s _ => hV_le s) (Set.left_mem_Icc.mpr hξ.1.le) (Set.right_mem_Icc.mpr hξ.1.le)
    have hξ_dist : ‖ξ - s₁‖ ≤ δ₀ := by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2]
    have hxξ : ‖x - torusCenterline p q R0 b ξ‖ ≤
        a + R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) * δ₀ := by
      calc ‖x - torusCenterline p q R0 b ξ‖
          = ‖(x - torusCenterline p q R0 b s₁) -
              (torusCenterline p q R0 b ξ - torusCenterline p q R0 b s₁)‖ := by congr 1; abel
        _ ≤ ‖x - torusCenterline p q R0 b s₁‖ +
            ‖torusCenterline p q R0 b ξ - torusCenterline p q R0 b s₁‖ := norm_sub_le _ _
        _ ≤ a + R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) * δ₀ := by
            have hVm : 0 ≤ R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) := by positivity
            linarith [hC_mvt, mul_le_mul_of_nonneg_left hξ_dist hVm]
    have hA_le := norm_torusCenterlineAccel_le hp_pos.le hq_pos.le hR0 hb0.le ξ
    have hinner_le : ⟪x - torusCenterline p q R0 b ξ, torusCenterlineAccel p q R0 b ξ⟫_ℝ ≤
        (a + R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) * δ₀) *
          (R0 * (2 * (q : ℝ) ^ 2 * b + (p : ℝ) ^ 2 * (1 + b) + 2 * (p : ℝ) * (q : ℝ) * b)) := by
      calc ⟪x - torusCenterline p q R0 b ξ, torusCenterlineAccel p q R0 b ξ⟫_ℝ
          ≤ ‖x - torusCenterline p q R0 b ξ‖ * ‖torusCenterlineAccel p q R0 b ξ‖ :=
            real_inner_le_norm _ _
        _ ≤ (a + R0 * ((p : ℝ) * (1 + b) + (q : ℝ) * b) * δ₀) *
            (R0 * (2 * (q : ℝ) ^ 2 * b + (p : ℝ) ^ 2 * (1 + b) + 2 * (p : ℝ) * (q : ℝ) * b)) :=
            mul_le_mul hxξ hA_le (norm_nonneg _) (by positivity)
    have hV_sq : (R0 * ((p : ℝ) * (1 - b))) ^ 2 ≤ ‖torusCenterlineVelocity p q R0 b ξ‖ ^ 2 := by
      have h1 := hσ_lo ξ
      have hnn : 0 ≤ R0 * ((p : ℝ) * (1 - b)) := mul_nonneg hR0.le (mul_nonneg hp_pos.le (sub_nonneg.mpr hb1.le))
      nlinarith
    linarith
  -- Now prove full injectivity on [0, 2π) × openDisk a
  intro t₁ t₂ u₁ v₁ u₂ v₂ ht₁ ht₂ hu₁ hu₂ heq
  have ht_eq : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hle : t₂ - t₁ ≤ Real.pi
      · exact hno_lt t₁ t₂ u₁ v₁ u₂ v₂ hlt hle hu₁ hu₂ heq
      · have hper_eq : torusTubularMap p q R0 b (t₁ + 2 * Real.pi) u₁ v₁ =
            torusTubularMap p q R0 b t₁ u₁ v₁ := torusTubularMap_periodic_t p q R0 b u₁ v₁ t₁
        have hper : torusTubularMap p q R0 b t₂ u₂ v₂ =
            torusTubularMap p q R0 b (t₁ + 2 * Real.pi) u₁ v₁ := by
          rw [hper_eq]; exact heq.symm
        exact hno_lt t₂ (t₁ + 2 * Real.pi) u₂ v₂ u₁ v₁ (by linarith [ht₁.1, ht₂.2])
          (by linarith) hu₂ hu₁ hper
    · by_cases hle : t₁ - t₂ ≤ Real.pi
      · exact hno_lt t₂ t₁ u₂ v₂ u₁ v₁ hgt hle hu₂ hu₁ heq.symm
      · have hper_eq : torusTubularMap p q R0 b (t₂ + 2 * Real.pi) u₂ v₂ =
            torusTubularMap p q R0 b t₂ u₂ v₂ := torusTubularMap_periodic_t p q R0 b u₂ v₂ t₂
        have hper : torusTubularMap p q R0 b t₁ u₁ v₁ =
            torusTubularMap p q R0 b (t₂ + 2 * Real.pi) u₂ v₂ := by
          rw [hper_eq]; exact heq
        exact hno_lt t₁ (t₂ + 2 * Real.pi) u₁ v₁ u₂ v₂ (by linarith [ht₂.1, ht₁.2])
          (by linarith) hu₁ hu₂ hper
  subst ht_eq
  have hdiff : (u₁ - u₂) • torusOutwardNormal p q t₁ + (v₁ - v₂) • torusBinormal p q R0 b t₁ = 0 := by
    have h1 : torusTubularMap p q R0 b t₁ u₁ v₁ - torusTubularMap p q R0 b t₁ u₂ v₂ = 0 := by
      rw [heq, sub_self]
    unfold torusTubularMap at h1
    rw [show torusCenterline p q R0 b t₁ + u₁ • torusOutwardNormal p q t₁ +
        v₁ • torusBinormal p q R0 b t₁ -
        (torusCenterline p q R0 b t₁ + u₂ • torusOutwardNormal p q t₁ +
        v₂ • torusBinormal p q R0 b t₁) =
        (u₁ - u₂) • torusOutwardNormal p q t₁ + (v₁ - v₂) • torusBinormal p q R0 b t₁ by module] at h1
    exact h1
  have hN1 := torusOutwardNormal_norm p q t₁
  have hB1 := torusBinormal_norm (p := p) hq_pos.ne' hb0.ne' hR0 (t := t₁)
  have horth := torusOutwardNormal_orthogonal_binormal p q R0 b t₁
  have hu_eq : u₁ = u₂ := by
    have hproj := congrArg (fun w => ⟪torusOutwardNormal p q t₁, w⟫_ℝ) hdiff
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hN1, horth, inner_zero_right] at hproj
    linarith
  have hv_eq : v₁ = v₂ := by
    have hproj := congrArg (fun w => ⟪torusBinormal p q R0 b t₁, w⟫_ℝ) hdiff
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, horth,
      real_inner_self_eq_norm_sq, hB1, inner_zero_right] at hproj
    linarith
  exact ⟨rfl, hu_eq, hv_eq⟩

/-- **Global tubular injectivity for `T(3,2)`** on `[0, 2π) × openDisk (28077/400000)`
at `R₀ = 1, b = 77/500` (matching `cert_T32` and the P2 interval witness). -/
theorem T32_tubularMap_injective :
    ∀ t₁ t₂ u₁ v₁ u₂ v₂,
      t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u₁, v₁) ∈ openDisk (28077 / 400000) →
      (u₂, v₂) ∈ openDisk (28077 / 400000) →
      torusTubularMap 3 2 1 (77 / 500) t₁ u₁ v₁ = torusTubularMap 3 2 1 (77 / 500) t₂ u₂ v₂ →
      t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  refine torusTubularMap_injective_of_chord_and_rolle (p := 3) (q := 2) (by decide) (by decide)
    (R0 := 1) (b := 77 / 500) (a := 28077 / 400000) (δ₀ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  intro Δ hΔ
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

/-- **Global tubular injectivity for `T(2,5)`** on `[0, 2π) × openDisk (1/40)`
at `R₀ = 1, b = 77/500`. -/
theorem T25_tubularMap_injective :
    ∀ t₁ t₂ u₁ v₁ u₂ v₂,
      t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      (u₁, v₁) ∈ openDisk (1 / 40) →
      (u₂, v₂) ∈ openDisk (1 / 40) →
      torusTubularMap 2 5 1 (77 / 500) t₁ u₁ v₁ = torusTubularMap 2 5 1 (77 / 500) t₂ u₂ v₂ →
      t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  refine torusTubularMap_injective_of_chord_and_rolle (p := 2) (q := 5) (by decide) (by decide)
    (R0 := 1) (b := 77 / 500) (a := 1 / 40) (δ₀ := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  intro Δ hΔ
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  by_cases h1 : Δ ≤ Real.pi / 4
  · have hsin : (2 / Real.pi) * (2 * Δ) ≤ Real.sin (2 * Δ) :=
      Real.mul_le_sin (by linarith [hΔ.1]) (by linarith)
    have hlb : (1 / 32 : ℝ) ≤ Real.sin (2 * Δ) := by
      have h2 : (1 / 32 : ℝ) ≤ (2 / Real.pi) * (2 * (1 / 40)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
      have h3 : (2 / Real.pi) * (2 * (1 / 40)) ≤ (2 / Real.pi) * (2 * Δ) := by
        have hpos : 0 ≤ 2 / Real.pi := by positivity
        nlinarith [hΔ.1]
      linarith
    have hsq : (1 / 32 : ℝ) ^ 2 ≤ Real.sin (2 * Δ) ^ 2 := by nlinarith
    have hnum : (2 * (1 / 40 : ℝ)) ^ 2 ≤
        4 * 1 ^ 2 * ((1 - 77 / 500) ^ 2 * (1 / 32) ^ 2) := by norm_num
    nlinarith [sq_nonneg (Real.sin (5 * Δ))]
  · have h1' : Real.pi / 4 < Δ := not_le.mp h1
    by_cases h2 : Δ ≤ 5 * Real.pi / 12
    · have hsin_exact : (1 / 2 : ℝ) ≤ Real.sin (2 * Δ) := by
        rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.sin (2 * Δ) ^ 2 := by nlinarith
      have hnum : (2 * (1 / 40 : ℝ)) ^ 2 ≤
          4 * 1 ^ 2 * ((1 - 77 / 500) ^ 2 * (1 / 2) ^ 2) := by norm_num
      nlinarith [sq_nonneg (Real.sin (5 * Δ))]
    · have h2' : 5 * Real.pi / 12 < Δ := not_le.mp h2
      have hsin : (2 / Real.pi) * (5 * Δ - 2 * Real.pi) ≤ Real.sin (5 * Δ) := by
        have hper : Real.sin (5 * Δ) = Real.sin (5 * Δ - 2 * Real.pi) := by
          rw [Real.sin_sub_two_pi]
        rw [hper]
        exact Real.mul_le_sin (by linarith) (by linarith [hΔ.2])
      have hlb : (1 / 6 : ℝ) ≤ Real.sin (5 * Δ) := by
        have : (1 / 6 : ℝ) ≤ (2 / Real.pi) * (Real.pi / 12) := by
          field_simp [Real.pi_pos.ne']; norm_num
        have : (2 / Real.pi) * (Real.pi / 12) ≤ (2 / Real.pi) * (5 * Δ - 2 * Real.pi) := by
          have hpos : 0 ≤ 2 / Real.pi := by positivity
          nlinarith
        linarith
      have hsq : (1 / 6 : ℝ) ^ 2 ≤ Real.sin (5 * Δ) ^ 2 := by nlinarith
      have hnum : (2 * (1 / 40 : ℝ)) ^ 2 ≤
          4 * 1 ^ 2 * ((77 / 500) ^ 2 * (1 / 6) ^ 2) := by norm_num
      nlinarith [sq_nonneg (Real.sin (2 * Δ))]

end

end SST.Verification.TorusTubularCertificates
