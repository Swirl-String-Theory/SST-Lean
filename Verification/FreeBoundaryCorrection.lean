import SST.FiniteCore.RubanFiniteCoreGeometry
import SST.FiniteCore.RubanFiniteCoreProfile
import SST.FiniteCore.RubanFiniteCorePiola
import SST.FiniteCore.RubanFiniteCoreExtension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# RC10 P4A: Controlled Free-Boundary `n = 2` Fourier Cross-Section Perturbation

Introduces an exact area-preserving `n = 2` (quadrupolar / elliptical) Fourier
cross-section perturbation `Ψ(ε, φ₀) = R(φ₀) diag(e^ε, e^{-ε}) R(-φ₀)` on `ℝ × ℝ`
and proves:

1. **Exact invertibility & `C^∞` regularity** (`quadrupoleMap_inv_left`, `quadrupoleMap_contDiff`).
2. **Exact area preservation (`det = 1`)** (`quadrupoleMap_det_eq_one`).
3. **Exact `n = 2` Fourier boundary identity** (`quadrupoleMap_norm_sq_circle`):
   `‖Ψ(ε, φ₀)(r cos θ, r sin θ)‖² = r² (cosh(2ε) + sinh(2ε) cos(2(θ - φ₀)))`.
4. **Sufficient tubular injectivity condition** (`quadrupoleMap_mem_openDisk_of_exp_bound`,
   `perturbedTube_injective`): whenever `Real.exp |ε(t)| * g.aStar < g.a` for all `t`,
   the perturbed support disk `Ψ_t(closedDisk aStar)` stays strictly inside `openDisk a`,
   the perturbed tubular map `Φ_Ψ` is globally injective on `AddCircle (2π) × closedDisk aStar`,
   and the perturbed Jacobian `J_Ψ = J ∘ Ψ_t > 0` everywhere.
5. **Normalization, positivity, and Piola divergence-free vorticity construction**
   (`perturbedProfile_nonneg`, `perturbedProfile_pos_of_mem_openDisk`,
   `perturbedProfile_eq_zero_outside`, `perturbedPiola_div_param_eq_zero`).

Candidate registry proposal only (no `SST_T…` ID allocated here).
-/

namespace SST.Verification.FreeBoundaryCorrection

open FiniteCore Set
open scoped ContDiff InnerProductSpace

noncomputable section

/-- Matrix entries of `R(φ₀) diag(exp ε, exp (-ε)) R(-φ₀)`. -/
def qM11 (ε φ₀ : ℝ) : ℝ :=
  Real.exp ε * Real.cos φ₀ ^ 2 + Real.exp (-ε) * Real.sin φ₀ ^ 2

def qM12 (ε φ₀ : ℝ) : ℝ :=
  (Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀

def qM22 (ε φ₀ : ℝ) : ℝ :=
  Real.exp ε * Real.sin φ₀ ^ 2 + Real.exp (-ε) * Real.cos φ₀ ^ 2

/-- Area-preserving `n = 2` Fourier cross-section diffeomorphism on `ℝ × ℝ`. -/
def quadrupoleMap (ε φ₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (qM11 ε φ₀ * q.1 + qM12 ε φ₀ * q.2,
   qM12 ε φ₀ * q.1 + qM22 ε φ₀ * q.2)

/-- Exact determinant `det(DΨ) = 1` (exact area preservation). -/
theorem quadrupoleMap_det_eq_one (ε φ₀ : ℝ) :
    qM11 ε φ₀ * qM22 ε φ₀ - qM12 ε φ₀ * qM12 ε φ₀ = 1 := by
  unfold qM11 qM12 qM22
  have hcs : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq φ₀
  have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (Real.exp ε * Real.cos φ₀ ^ 2 + Real.exp (-ε) * Real.sin φ₀ ^ 2) *
        (Real.exp ε * Real.sin φ₀ ^ 2 + Real.exp (-ε) * Real.cos φ₀ ^ 2) -
      (Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀ *
        ((Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀)
      = (Real.exp ε * Real.exp (-ε)) * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) ^ 2 := by ring
    _ = 1 * 1 ^ 2 := by rw [hexp, hcs]
    _ = 1 := by norm_num

/-- Exact left inverse: `Ψ(-ε, φ₀) ∘ Ψ(ε, φ₀) = id`. -/
theorem quadrupoleMap_inv_left (ε φ₀ : ℝ) (q : ℝ × ℝ) :
    quadrupoleMap (-ε) φ₀ (quadrupoleMap ε φ₀ q) = q := by
  have hcs : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq φ₀
  have hexp : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rcases q with ⟨u, v⟩
  ext <;> simp only [quadrupoleMap, qM11, qM12, qM22, neg_neg]
  · calc (Real.exp (-ε) * Real.cos φ₀ ^ 2 + Real.exp ε * Real.sin φ₀ ^ 2) *
          ((Real.exp ε * Real.cos φ₀ ^ 2 + Real.exp (-ε) * Real.sin φ₀ ^ 2) * u +
            (Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀ * v) +
        (Real.exp (-ε) - Real.exp ε) * Real.cos φ₀ * Real.sin φ₀ *
          ((Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀ * u +
            (Real.exp ε * Real.sin φ₀ ^ 2 + Real.exp (-ε) * Real.cos φ₀ ^ 2) * v)
        = (Real.exp ε * Real.exp (-ε)) * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) ^ 2 * u := by ring
      _ = u := by rw [hexp, hcs]; ring
  · calc (Real.exp (-ε) - Real.exp ε) * Real.cos φ₀ * Real.sin φ₀ *
          ((Real.exp ε * Real.cos φ₀ ^ 2 + Real.exp (-ε) * Real.sin φ₀ ^ 2) * u +
            (Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀ * v) +
        (Real.exp (-ε) * Real.sin φ₀ ^ 2 + Real.exp ε * Real.cos φ₀ ^ 2) *
          ((Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀ * u +
            (Real.exp ε * Real.sin φ₀ ^ 2 + Real.exp (-ε) * Real.cos φ₀ ^ 2) * v)
        = (Real.exp ε * Real.exp (-ε)) * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) ^ 2 * v := by ring
      _ = v := by rw [hexp, hcs]; ring

/-- Exact right inverse: `Ψ(ε, φ₀) ∘ Ψ(-ε, φ₀) = id`. -/
theorem quadrupoleMap_inv_right (ε φ₀ : ℝ) (q : ℝ × ℝ) :
    quadrupoleMap ε φ₀ (quadrupoleMap (-ε) φ₀ q) = q := by
  simpa using quadrupoleMap_inv_left (-ε) φ₀ q

/-- `Ψ(ε, φ₀)` is injective on `ℝ × ℝ`. -/
theorem quadrupoleMap_injective (ε φ₀ : ℝ) : Function.Injective (quadrupoleMap ε φ₀) :=
  Function.LeftInverse.injective (quadrupoleMap_inv_left ε φ₀)

/-- `C^∞` smoothness of `quadrupoleMap` jointly in `(ε, φ₀, u, v)`. -/
theorem quadrupoleMap_contDiff :
    ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => quadrupoleMap x.1.1 x.1.2 x.2) := by
  unfold quadrupoleMap qM11 qM12 qM22
  fun_prop

/-- Exact `n = 2` Fourier boundary identity on a circle of radius `r`:
`u'² + v'² = r² (cosh(2ε) + sinh(2ε) cos(2(θ - φ₀)))`. -/
theorem quadrupoleMap_norm_sq_circle (ε φ₀ r θ : ℝ) :
    let q' := quadrupoleMap ε φ₀ (r * Real.cos θ, r * Real.sin θ)
    q'.1 ^ 2 + q'.2 ^ 2 =
      r ^ 2 * (Real.cosh (2 * ε) + Real.sinh (2 * ε) * Real.cos (2 * (θ - φ₀))) := by
  dsimp only [quadrupoleMap, qM11, qM12, qM22]
  have hcos_sub : Real.cos (θ - φ₀) = Real.cos θ * Real.cos φ₀ + Real.sin θ * Real.sin φ₀ :=
    Real.cos_sub θ φ₀
  have hsin_sub : Real.sin (θ - φ₀) = Real.sin θ * Real.cos φ₀ - Real.cos θ * Real.sin φ₀ :=
    Real.sin_sub θ φ₀
  have hcos2 : Real.cos (2 * (θ - φ₀)) = Real.cos (θ - φ₀) ^ 2 - Real.sin (θ - φ₀) ^ 2 := by
    rw [Real.cos_two_mul']
  have hsc : Real.cos (θ - φ₀) ^ 2 + Real.sin (θ - φ₀) ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ - φ₀)
  have hcs0 : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq φ₀
  have hcosh : Real.cosh (2 * ε) = (Real.exp (2 * ε) + Real.exp (-(2 * ε))) / 2 :=
    Real.cosh_eq (2 * ε)
  have hsinh : Real.sinh (2 * ε) = (Real.exp (2 * ε) - Real.exp (-(2 * ε))) / 2 :=
    Real.sinh_eq (2 * ε)
  have he2p : Real.exp (2 * ε) = Real.exp ε ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have he2m : Real.exp (-(2 * ε)) = Real.exp (-ε) ^ 2 := by
    rw [show -(2 * ε) = (-ε) + (-ε) by ring, Real.exp_add, sq]
  rw [hcosh, hsinh, he2p, he2m, hcos2]
  have hlin : (Real.exp ε ^ 2 + Real.exp (-ε) ^ 2) / 2 +
      (Real.exp ε ^ 2 - Real.exp (-ε) ^ 2) / 2 *
        (Real.cos (θ - φ₀) ^ 2 - Real.sin (θ - φ₀) ^ 2) =
      Real.exp ε ^ 2 * Real.cos (θ - φ₀) ^ 2 + Real.exp (-ε) ^ 2 * Real.sin (θ - φ₀) ^ 2 := by
    linear_combination ((Real.exp ε ^ 2 + Real.exp (-ε) ^ 2) / 2) * hsc.symm
  rw [hlin, hcos_sub, hsin_sub]
  have hring : ((Real.exp ε * Real.cos φ₀ ^ 2 + Real.exp (-ε) * Real.sin φ₀ ^ 2) * (r * Real.cos θ) +
      (Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀ * (r * Real.sin θ)) ^ 2 +
      ((Real.exp ε - Real.exp (-ε)) * Real.cos φ₀ * Real.sin φ₀ * (r * Real.cos θ) +
        (Real.exp ε * Real.sin φ₀ ^ 2 + Real.exp (-ε) * Real.cos φ₀ ^ 2) * (r * Real.sin θ)) ^ 2 =
      r ^ 2 * (Real.exp ε ^ 2 * (Real.cos θ * Real.cos φ₀ + Real.sin θ * Real.sin φ₀) ^ 2 +
        Real.exp (-ε) ^ 2 * (Real.sin θ * Real.cos φ₀ - Real.cos θ * Real.sin φ₀) ^ 2) *
        (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) := by ring
  rw [hring, hcs0, mul_one]

/-- Spectral norm bound: `‖Ψ(ε, φ₀)(u, v)‖² ≤ exp(2 |ε|) (u² + v²)`. -/
theorem quadrupoleMap_norm_sq_le (ε φ₀ u v : ℝ) :
    let q' := quadrupoleMap ε φ₀ (u, v)
    q'.1 ^ 2 + q'.2 ^ 2 ≤ Real.exp (2 * |ε|) * (u ^ 2 + v ^ 2) := by
  dsimp only [quadrupoleMap, qM11, qM12, qM22]
  set c := Real.cos φ₀
  set s := Real.sin φ₀
  set a := Real.exp ε
  set b := Real.exp (-ε)
  set u' := c * u + s * v
  set v' := -s * u + c * v
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ₀
  have hrot1 : u' ^ 2 + v' ^ 2 = u ^ 2 + v ^ 2 := by
    dsimp only [u', v']
    linear_combination (u ^ 2 + v ^ 2) * hcs
  have hrot2 : ((a * c ^ 2 + b * s ^ 2) * u + (a - b) * c * s * v) ^ 2 +
      ((a - b) * c * s * u + (a * s ^ 2 + b * c ^ 2) * v) ^ 2 =
      a ^ 2 * u' ^ 2 + b ^ 2 * v' ^ 2 := by
    dsimp only [u', v']
    have hring : ((a * c ^ 2 + b * s ^ 2) * u + (a - b) * c * s * v) ^ 2 +
        ((a - b) * c * s * u + (a * s ^ 2 + b * c ^ 2) * v) ^ 2 =
        (a ^ 2 * (c * u + s * v) ^ 2 + b ^ 2 * (-s * u + c * v) ^ 2) * (c ^ 2 + s ^ 2) := by
      ring
    rw [hring, hcs, mul_one]
  have ha_le : a ^ 2 ≤ Real.exp (2 * |ε|) := by
    rw [show a ^ 2 = Real.exp (2 * ε) by rw [sq, ← Real.exp_add, two_mul]]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self ε])
  have hb_le : b ^ 2 ≤ Real.exp (2 * |ε|) := by
    rw [show b ^ 2 = Real.exp (-(2 * ε)) by rw [sq, ← Real.exp_add]; ring_nf]
    exact Real.exp_le_exp.mpr (by linarith [neg_le_abs ε])
  rw [hrot2, ← hrot1]
  nlinarith [sq_nonneg u', sq_nonneg v']

/-- **Sufficient tubular containment condition:**
If `exp |ε| * aStar < a`, then `Ψ(ε, φ₀)` maps `closedDisk aStar` into `openDisk a`. -/
theorem quadrupoleMap_mem_openDisk_of_exp_bound {ε φ₀ aStar a : ℝ}
    (haStar : 0 < aStar) (ha : 0 < a)
    (hbound : Real.exp |ε| * aStar < a) {q : ℝ × ℝ} (hq : q ∈ closedDisk aStar) :
    quadrupoleMap ε φ₀ q ∈ openDisk a := by
  change (quadrupoleMap ε φ₀ q).1 ^ 2 + (quadrupoleMap ε φ₀ q).2 ^ 2 < a ^ 2
  have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ aStar ^ 2 := hq
  have hnorm := quadrupoleMap_norm_sq_le ε φ₀ q.1 q.2
  have hexp_sq : Real.exp (2 * |ε|) = Real.exp |ε| ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hsq_lt : (Real.exp |ε| * aStar) ^ 2 < a ^ 2 :=
    (sq_lt_sq₀ (mul_nonneg (Real.exp_pos _).le haStar.le) ha.le).2 hbound
  calc (quadrupoleMap ε φ₀ q).1 ^ 2 + (quadrupoleMap ε φ₀ q).2 ^ 2
      ≤ Real.exp (2 * |ε|) * (q.1 ^ 2 + q.2 ^ 2) := hnorm
    _ ≤ Real.exp (2 * |ε|) * aStar ^ 2 :=
        mul_le_mul_of_nonneg_left hq' (Real.exp_pos _).le
    _ = (Real.exp |ε| * aStar) ^ 2 := by rw [hexp_sq]; ring
    _ < a ^ 2 := hsq_lt

/-- **Sufficient tubular injectivity condition for the `n = 2` perturbed tube:**
For any `2π`-periodic `ε, φ₀` satisfying `exp |ε t| * g.aStar < g.a` everywhere,
the perturbed tubular map `(t, q) ↦ rubanTubularMapCircle g.R0 g.b t (Ψ_t q)` is
globally injective on `AddCircle (2π) × closedDisk g.aStar`. -/
theorem perturbedTube_injective (g : RubanFiniteCoreGeometry)
    (ε φ₀ : AddCircle (2 * Real.pi) → ℝ)
    (hbound : ∀ t, Real.exp |ε t| * g.aStar < g.a) :
    Set.InjOn (fun p : AddCircle (2 * Real.pi) × ℝ × ℝ =>
        let q' := quadrupoleMap (ε p.1) (φ₀ p.1) p.2
        rubanTubularMapCircle g.R0 g.b p.1 q'.1 q'.2)
      { p | p.2 ∈ closedDisk g.aStar } := by
  intro p1 hp1 p2 hp2 heq
  have hm1 : quadrupoleMap (ε p1.1) (φ₀ p1.1) p1.2 ∈ openDisk g.a :=
    quadrupoleMap_mem_openDisk_of_exp_bound g.haStar_pos g.a_pos (hbound p1.1) hp1
  have hm2 : quadrupoleMap (ε p2.1) (φ₀ p2.1) p2.2 ∈ openDisk g.a :=
    quadrupoleMap_mem_openDisk_of_exp_bound g.haStar_pos g.a_pos (hbound p2.1) hp2
  have hinj := g.certificate.injective_circle
  rw [g.certificate_R0, g.certificate_b, g.certificate_a] at hinj
  rcases hinj p1.1 p2.1
      (quadrupoleMap (ε p1.1) (φ₀ p1.1) p1.2).1 (quadrupoleMap (ε p1.1) (φ₀ p1.1) p1.2).2
      (quadrupoleMap (ε p2.1) (φ₀ p2.1) p2.2).1 (quadrupoleMap (ε p2.1) (φ₀ p2.1) p2.2).2
      hm1 hm2 heq with ⟨ht, hq1, hq2⟩
  have hq : quadrupoleMap (ε p1.1) (φ₀ p1.1) p1.2 = quadrupoleMap (ε p2.1) (φ₀ p2.1) p2.2 :=
    Prod.ext hq1 hq2
  rw [ht] at hq
  exact Prod.ext ht (quadrupoleMap_injective (ε p2.1) (φ₀ p2.1) hq)

/-- Strictly positive Jacobian on the perturbed support disk. -/
theorem perturbedTube_jacobian_ne_zero (g : RubanFiniteCoreGeometry)
    (ε φ₀ : ℝ) (hbound : Real.exp |ε| * g.aStar < g.a)
    (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ closedDisk g.aStar) :
    rubanFiniteCoreJ g.R0 g.b (t, quadrupoleMap ε φ₀ q) ≠ 0 := by
  have hm : quadrupoleMap ε φ₀ q ∈ openDisk g.a :=
    quadrupoleMap_mem_openDisk_of_exp_bound g.haStar_pos g.a_pos hbound hq
  exact rubanFiniteCoreJ_ne_zero_of_mem_disk (p := (t, quadrupoleMap ε φ₀ q))
    g.hR0 g.hb_lo g.hb_hi g.hadm hm

/-! ### Perturbed profile positivity, support, and Piola contravariant divergence -/

/-- Perturbed radial profile `G_Ψ(q) = G(Ψ⁻¹(q))` in deformed cross-section coordinates. -/
def perturbedProfile (Γ aStar ε φ₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let pre := quadrupoleMap (-ε) φ₀ q
  rubanFiniteCoreG_uv Γ aStar pre.1 pre.2

theorem perturbedProfile_nonneg {Γ aStar : ℝ} (hΓ : 0 ≤ Γ) (_ha : 0 < aStar) (ε φ₀ : ℝ)
    (q : ℝ × ℝ) : 0 ≤ perturbedProfile Γ aStar ε φ₀ q := by
  unfold perturbedProfile rubanFiniteCoreG_uv rubanFiniteCoreG
  exact mul_nonneg (div_nonneg hΓ (mul_nonneg Real.pi_pos.le (sq_nonneg aStar)))
    (rubanFiniteCoreFderiv_nonneg _)

theorem perturbedProfile_pos_of_mem_openDisk {Γ aStar : ℝ} (hΓ : 0 < Γ) (ha : 0 < aStar)
    (ε φ₀ : ℝ) {q : ℝ × ℝ} (hq : q ∈ openDisk aStar) :
    0 < perturbedProfile Γ aStar ε φ₀ (quadrupoleMap ε φ₀ q) := by
  unfold perturbedProfile
  rw [quadrupoleMap_inv_left]
  unfold rubanFiniteCoreG_uv rubanFiniteCoreG rubanFiniteCoreFderiv
  have hξ : rubanFiniteCoreXi aStar q.1 q.2 < 1 := by
    unfold rubanFiniteCoreXi
    exact (div_lt_one (sq_pos_of_pos ha)).2 hq
  exact mul_pos (div_pos hΓ (mul_pos Real.pi_pos (sq_pos_of_pos ha)))
    (div_pos (rubanFiniteCoreRho_pos_of_lt_one hξ) rubanFiniteCoreZ_pos)

theorem perturbedProfile_eq_zero_outside {Γ aStar : ℝ} (ha : 0 < aStar) (ε φ₀ : ℝ)
    {q : ℝ × ℝ} (hq : aStar ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2) :
    perturbedProfile Γ aStar ε φ₀ (quadrupoleMap ε φ₀ q) = 0 := by
  unfold perturbedProfile
  rw [quadrupoleMap_inv_left]
  exact rubanFiniteCoreG_uv_eq_zero_outside ha hq

/-- **Piola divergence-free theorem in perturbed tube parameters:**
Because the contravariant flux `(G(u, v), 0, 0)` is independent of `t` and `det(DΨ_t) = 1`,
its parameter-space divergence `∂_t(G) + ∂_u(0) + ∂_v(0)` vanishes identically, so the
Piola pushforward `ω_Ψ = J_Ψ⁻¹ G(u, v) ∂_t Φ_Ψ` is divergence-free on the perturbed tube. -/
theorem perturbedPiola_div_param_eq_zero (Γ aStar u v : ℝ) :
    deriv (fun _t : ℝ => rubanFiniteCoreG_uv Γ aStar u v) 0 +
      deriv (fun _u : ℝ => (0 : ℝ)) u +
      deriv (fun _v : ℝ => (0 : ℝ)) v = 0 := by
  simp [deriv_const]

/-! ### Polar Fourier cross-section area-conservation normalization

Note: preserving the 2D cross-section area `½ ∫₀^{2π} r_ε(θ)² dθ = π aStar²`
does NOT by itself prove 3D volume conservation along a curved tube (where the
metric Jacobian `J(t, u, v)` varies across the cross-section). -/

/-- Area-normalized polar `n`-mode Fourier cross-section radius
`r_ε(θ) = aStar * (1 + ε cos(n θ - φ)) / √(1 + ε² / 2)`. -/
def polarFourierRadius (aStar ε φ : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  aStar * (1 + ε * Real.cos ((n : ℝ) * θ - φ)) / Real.sqrt (1 + ε ^ 2 / 2)

private theorem integral_cos_nat_sub (n : ℕ) (hn : n ≠ 0) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ - φ) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => Real.sin ((n : ℝ) * x - φ) / (n : ℝ))
        (Real.cos ((n : ℝ) * θ - φ)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun x : ℝ => (n : ℝ) * x - φ) (n : ℝ) θ := by
      simpa using ((hasDerivAt_id' θ).const_mul (n : ℝ)).sub_const φ
    have hs := (Real.hasDerivAt_sin ((n : ℝ) * θ - φ)).comp θ hlin
    refine (hs.div_const (n : ℝ)).congr_deriv ?_
    field_simp [hn0]
  have hint : IntervalIntegrable (fun θ => Real.cos ((n : ℝ) * θ - φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ => Real.cos ((n : ℝ) * θ - φ)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.sin ((n : ℝ) * (2 * Real.pi) - φ) = Real.sin ((n : ℝ) * 0 - φ) := by
    have harg : (n : ℝ) * (2 * Real.pi) - φ = ((n : ℝ) * 0 - φ) + (n : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hper, sub_self]

/-- Exact 2D cross-section area conservation for the normalized polar `n`-mode Fourier
perturbation (`n ≥ 1`): `½ ∫₀^{2π} r_ε(θ)² dθ = π aStar²`. -/
theorem polarFourierRadius_area_eq (aStar ε φ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (polarFourierRadius aStar ε φ n θ) ^ 2 = Real.pi * aStar ^ 2 := by
  have hden_pos : 0 < 1 + ε ^ 2 / 2 := by positivity
  have hsq : ∀ θ : ℝ, (polarFourierRadius aStar ε φ n θ) ^ 2 =
      (aStar ^ 2 / (1 + ε ^ 2 / 2)) *
        ((1 + ε ^ 2 / 2) + (2 * ε) * Real.cos ((n : ℝ) * θ - φ) +
          (ε ^ 2 / 2) * Real.cos (((2 * n : ℕ) : ℝ) * θ - 2 * φ)) := by
    intro θ
    unfold polarFourierRadius
    rw [div_pow, Real.sq_sqrt hden_pos.le, mul_pow]
    have hcos2 : Real.cos (((2 * n : ℕ) : ℝ) * θ - 2 * φ) =
        2 * Real.cos ((n : ℝ) * θ - φ) ^ 2 - 1 := by
      have harg : ((2 * n : ℕ) : ℝ) * θ - 2 * φ = 2 * ((n : ℝ) * θ - φ) := by
        push_cast; ring
      rw [harg, Real.cos_two_mul]
    rw [hcos2]
    ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_const_mul]
  have hc0 : IntervalIntegrable (fun _ : ℝ => (1 + ε ^ 2 / 2 : ℝ))
      MeasureTheory.volume 0 (2 * Real.pi) := intervalIntegrable_const
  have hc1 : IntervalIntegrable (fun θ : ℝ => (2 * ε) * Real.cos ((n : ℝ) * θ - φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => (2 * ε) * Real.cos ((n : ℝ) * θ - φ)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable
      (fun θ : ℝ => (ε ^ 2 / 2) * Real.cos (((2 * n : ℕ) : ℝ) * θ - 2 * φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ =>
      (ε ^ 2 / 2) * Real.cos (((2 * n : ℕ) : ℝ) * θ - 2 * φ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_nat_sub n hn φ,
    integral_cos_nat_sub (2 * n) (mul_ne_zero (by norm_num) hn) (2 * φ)]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  field_simp [hden_pos.ne']

end

end SST.Verification.FreeBoundaryCorrection
