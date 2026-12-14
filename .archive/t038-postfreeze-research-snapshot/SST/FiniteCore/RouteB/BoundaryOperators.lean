import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# T038 — Concrete boundary operators (finite / planar models)

Defines Laplace and Yukawa single-layer kernels and Fourier multipliers, and
distinguishes operator *kinds* so that the inverse single-layer operator is not
silently identified with a one-sided DtN. Finite SPD BEM diagonals and spherical
DtN eigenvalues supply non-vacuous witnesses.

No continuum ΨDO calculus and no Route-B `N_RT` promotion.
-/

namespace SST.FiniteCore.RouteB

open Matrix Real
open scoped Interval

/-- Tagged boundary-operator classes. Distinct constructors prevent silent
identification of `singleLayerInverse` with either one-sided DtN. -/
inductive BoundaryOperatorKind
  | singleLayer
  | singleLayerInverse
  | interiorDtN
  | exteriorDtN
  | interface
  | bemMatrix
deriving DecidableEq, Repr

theorem singleLayerInverse_ne_interiorDtN :
    BoundaryOperatorKind.singleLayerInverse ≠ BoundaryOperatorKind.interiorDtN := by
  decide

theorem singleLayerInverse_ne_exteriorDtN :
    BoundaryOperatorKind.singleLayerInverse ≠ BoundaryOperatorKind.exteriorDtN := by
  decide

theorem singleLayerInverse_ne_interface :
    BoundaryOperatorKind.singleLayerInverse ≠ BoundaryOperatorKind.interface := by
  decide

theorem interiorDtN_ne_exteriorDtN :
    BoundaryOperatorKind.interiorDtN ≠ BoundaryOperatorKind.exteriorDtN := by
  decide

/-- Planar free-space Laplace single-layer kernel `S₀(r) = 1/(2r)` (r > 0). -/
noncomputable def planarLaplaceKernel (r : ℝ) : ℝ := (2 * r)⁻¹

/-- Planar free-space Yukawa single-layer kernel `S_μ(r) = 1/(2 √(r²+μ²))`. -/
noncomputable def planarYukawaKernel (μ r : ℝ) : ℝ := (2 * Real.sqrt (r ^ 2 + μ ^ 2))⁻¹

/-- 3D Laplace fundamental solution `(4π r)⁻¹`. -/
noncomputable def laplaceKernel3D (r : ℝ) : ℝ := (4 * Real.pi * r)⁻¹

/-- 3D Yukawa fundamental solution `e^{-μ r}/(4π r)`. -/
noncomputable def yukawaKernel3D (μ r : ℝ) : ℝ := Real.exp (-μ * r) / (4 * Real.pi * r)

private noncomputable def spherePolarPoint (R u φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![R * Real.sin (2 * u) * Real.cos φ,
    R * Real.sin (2 * u) * Real.sin φ, R * Real.cos (2 * u)]

/-- Constant-density spherical Laplace single-layer trace at the north pole,
with the polar cap of half-angle `a` excluded. Here `u` is half the polar angle,
so the surface weight is `2 R² sin(2u)`. A fixed azimuth `φ` represents the
latitude profile, with azimuthal mass `2π`. -/
noncomputable def sphericalLaplaceConstantTrace (R a φ : ℝ) : ℝ :=
  (2 * Real.pi) * ∫ u in a..(Real.pi / 2),
    (2 * R ^ 2 * Real.sin (2 * u)) *
      laplaceKernel3D ‖spherePolarPoint R 0 0 - spherePolarPoint R u φ‖

/-- Exact constant-mode spherical single-layer integral, including the full
trace `R` at zero cutoff and the explicit omitted-cap contribution `R sin a`. -/
theorem sphericalLaplaceConstantTrace_eq {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    (haπ : a ≤ Real.pi / 2) (φ : ℝ) :
    sphericalLaplaceConstantTrace R a φ = R * (1 - Real.sin a) := by
  have hLatitude : ∀ u ∈ Set.Ioc a (Real.pi / 2),
      (2 * R ^ 2 * Real.sin (2 * u)) *
        laplaceKernel3D ‖spherePolarPoint R 0 0 - spherePolarPoint R u φ‖ =
        R / (2 * Real.pi) * Real.cos u := by
    intro u hu
    have hu0 : 0 < u := ha.trans_lt hu.1
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0
      (hu.2.trans_lt (by linarith [Real.pi_pos]))
    let d := spherePolarPoint R 0 0 - spherePolarPoint R u φ
    have hsquare : ‖d‖ ^ 2 = (2 * R * Real.sin u) ^ 2 := by
      calc
        ‖d‖ ^ 2 = R ^ 2 * (2 - 2 * Real.cos (2 * u)) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          simp [d, spherePolarPoint, PiLp.sub_apply]
          linear_combination R ^ 2 * Real.sin (2 * u) ^ 2 * Real.sin_sq_add_cos_sq φ +
            R ^ 2 * Real.sin_sq_add_cos_sq (2 * u)
        _ = _ := by
          rw [Real.cos_two_mul_eq_one_sub]
          ring
    have hDistance : ‖d‖ = 2 * R * Real.sin u :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsquare
    change (2 * R ^ 2 * Real.sin (2 * u)) * laplaceKernel3D ‖d‖ = _
    rw [hDistance, Real.sin_two_mul, laplaceKernel3D]
    field_simp [hR.ne', hsin.ne', Real.pi_ne_zero]
    ring
  unfold sphericalLaplaceConstantTrace
  rw [intervalIntegral.integral_of_le haπ,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hLatitude,
    ← intervalIntegral.integral_of_le haπ, intervalIntegral.integral_const_mul,
    integral_cos, Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]

theorem planarLaplaceKernel_pos {r : ℝ} (hr : 0 < r) : 0 < planarLaplaceKernel r := by
  unfold planarLaplaceKernel
  positivity

theorem planarYukawaKernel_pos {μ r : ℝ} (hr : 0 < r) : 0 < planarYukawaKernel μ r := by
  unfold planarYukawaKernel
  have hsq : 0 < r ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg μ, mul_self_pos.mpr hr.ne']
  have hsqrt : 0 < Real.sqrt (r ^ 2 + μ ^ 2) := Real.sqrt_pos.mpr hsq
  positivity

theorem planarLaplaceKernel_scale {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    planarLaplaceKernel (lam * r) = lam⁻¹ * planarLaplaceKernel r := by
  unfold planarLaplaceKernel
  field_simp [hlam.ne', hr.ne', (mul_pos hlam hr).ne']

/-- Planar Fourier multiplier for the Laplace single-layer: `(2|ξ|)⁻¹`. -/
noncomputable def planarLaplaceSL_multiplier (ξ : ℝ) : ℝ := (2 * |ξ|)⁻¹

/-- Planar Fourier multiplier for the Yukawa single-layer: `(2 √(ξ²+μ²))⁻¹`. -/
noncomputable def planarYukawaSL_multiplier (μ ξ : ℝ) : ℝ :=
  (2 * Real.sqrt (ξ ^ 2 + μ ^ 2))⁻¹

/-- Inverse of the planar Laplace single-layer multiplier: `2|ξ|`. -/
noncomputable def planarLaplaceSLInverse_multiplier (ξ : ℝ) : ℝ := 2 * |ξ|

/-- Planar half-space Laplace exterior (and interior) DtN multiplier: `|ξ|`. -/
noncomputable def planarLaplaceDtN_multiplier (ξ : ℝ) : ℝ := |ξ|

/-- Two-sided interface multiplier as int + ext on the planar half-space model. -/
noncomputable def planarLaplaceInterface_multiplier (ξ : ℝ) : ℝ :=
  planarLaplaceDtN_multiplier ξ + planarLaplaceDtN_multiplier ξ

theorem planar_SLInverse_ne_DtN_at_unit :
    planarLaplaceSLInverse_multiplier 1 ≠ planarLaplaceDtN_multiplier 1 := by
  unfold planarLaplaceSLInverse_multiplier planarLaplaceDtN_multiplier
  norm_num

/-- On the planar half-space model the SL inverse multiplier coincides numerically
with the interface sum; operator *kinds* remain distinct (`singleLayerInverse_ne_interface`). -/
theorem planar_halfSpace_SLInverse_eq_interface_multiplier (ξ : ℝ) :
    planarLaplaceSLInverse_multiplier ξ = planarLaplaceInterface_multiplier ξ := by
  unfold planarLaplaceSLInverse_multiplier planarLaplaceInterface_multiplier
    planarLaplaceDtN_multiplier
  ring

theorem planarLaplaceSL_multiplier_pos {ξ : ℝ} (hξ : ξ ≠ 0) :
    0 < planarLaplaceSL_multiplier ξ := by
  unfold planarLaplaceSL_multiplier
  have : 0 < |ξ| := abs_pos.mpr hξ
  positivity

/-- Positivity of the Yukawa planar SL multiplier when `ξ² + μ² > 0`. -/
theorem planarYukawaSL_multiplier_pos_of_sq {μ ξ : ℝ} (h : 0 < ξ ^ 2 + μ ^ 2) :
    0 < planarYukawaSL_multiplier μ ξ := by
  unfold planarYukawaSL_multiplier
  have hsqrt : 0 < Real.sqrt (ξ ^ 2 + μ ^ 2) := Real.sqrt_pos.mpr h
  positivity

/-- Finite BEM diagonal matrix (SPD witness when entries are positive). -/
def bemDiagonal {n : Type*} [DecidableEq n] (d : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal d

theorem bemDiagonal_isSymm {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (bemDiagonal d).IsSymm :=
  Matrix.isSymm_diagonal d

theorem bemDiagonal_posDef {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (bemDiagonal d).PosDef :=
  (Matrix.posDef_diagonal_iff (d := d)).2 hd

/-- Spherical exterior DtN eigenvalue for Laplace harmonics: `(ℓ+1)/R`. -/
noncomputable def sphericalExteriorDtN_eigenvalue (R : ℝ) (ell : ℕ) : ℝ := (ell + 1) / R

/-- Spherical interior DtN eigenvalue for Laplace harmonics: `ℓ/R`. -/
noncomputable def sphericalInteriorDtN_eigenvalue (R : ℝ) (ell : ℕ) : ℝ := (ell : ℝ) / R

theorem spherical_interior_ne_exterior {R : ℝ} (hR : 0 < R) :
    sphericalInteriorDtN_eigenvalue R 1 ≠ sphericalExteriorDtN_eigenvalue R 1 := by
  unfold sphericalInteriorDtN_eigenvalue sphericalExteriorDtN_eigenvalue
  intro hEq
  have hmul := congrArg (fun x : ℝ => x * R) hEq
  have hRne : (R : ℝ) ≠ 0 := hR.ne'
  field_simp [hRne] at hmul
  exact absurd hmul (by norm_num)

theorem sphericalExteriorDtN_pos {R : ℝ} (hR : 0 < R) (ell : ℕ) :
    0 < sphericalExteriorDtN_eigenvalue R ell := by
  unfold sphericalExteriorDtN_eigenvalue
  positivity

/-- Scaling covariance of spherical exterior eigenvalues under radius dilation. -/
theorem sphericalExteriorDtN_scale (R lam : ℝ) (ell : ℕ) (hlam : lam ≠ 0) :
    sphericalExteriorDtN_eigenvalue (lam * R) ell =
      lam⁻¹ * sphericalExteriorDtN_eigenvalue R ell := by
  unfold sphericalExteriorDtN_eigenvalue
  field_simp [hlam]

/-- Multiplier realization: SL inverse is the reciprocal of the SL multiplier. -/
theorem planarLaplaceSLInverse_mul_SL (ξ : ℝ) (hξ : ξ ≠ 0) :
    planarLaplaceSLInverse_multiplier ξ * planarLaplaceSL_multiplier ξ = 1 := by
  unfold planarLaplaceSLInverse_multiplier planarLaplaceSL_multiplier
  field_simp [(abs_pos.mpr hξ).ne']

/-- Pointwise Yukawa→Laplace recovery: at `μ = 0` the multipliers coincide. -/
theorem planarYukawaSL_multiplier_at_zero (ξ : ℝ) :
    planarYukawaSL_multiplier 0 ξ = planarLaplaceSL_multiplier ξ := by
  unfold planarYukawaSL_multiplier planarLaplaceSL_multiplier
  simp [Real.sqrt_sq_eq_abs]

/-- Kernel scale identity: for `r > 0`, the radial Laplace kernel coincides with
the planar SL multiplier evaluated at frequency `r`. -/
theorem planarLaplace_kernel_eq_multiplier {r : ℝ} (hr : 0 < r) :
    planarLaplaceKernel r = planarLaplaceSL_multiplier r := by
  unfold planarLaplaceKernel planarLaplaceSL_multiplier
  rw [abs_of_pos hr]

/-- Explicit unresolved obligation: curved-boundary kernel→multiplier map. -/
def curvedBoundaryKernelMultiplierObligation : String :=
  "UNRESOLVED_CURVED_BOUNDARY_KERNEL_TO_MULTIPLIER"

theorem curved_boundary_kernel_multiplier_obligation_recorded :
    curvedBoundaryKernelMultiplierObligation =
      "UNRESOLVED_CURVED_BOUNDARY_KERNEL_TO_MULTIPLIER" :=
  rfl

end SST.FiniteCore.RouteB
