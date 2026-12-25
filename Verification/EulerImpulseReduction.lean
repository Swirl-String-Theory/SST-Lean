import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Verification.MaterialEnergyPressure
import Verification.IsovorticalImpulse

/-!
# Story 04 · Whole-Space Euler Impulse Conservation, KKS Symplectic Reduction, and Readiness Contract

Closes the three Story 04 obligations built on the P5 impulse identities and Story 02
material energy–pressure framework:

1. **Whole-space Euler impulse conservation (`impulse-conservation`).**
   - Proves exact `E(3)` invariance of Biot–Savart kinetic energy (translations and
     explicit `SO(3)` coordinate-axis rotations `rotAxis k s`), and combines this with
     Story 02's `kineticEnergy_hasDerivAt_of_uniformTangent` and P4/P5's
     `IsovorticalEnergyPairing` (Noether route) to prove the two whole-space Biot–Savart
     Lamb cancellation identities:
       `∫ (biotSavartVelocity ω x × ω x) dx = 0`
       `∫ x × (biotSavartVelocity ω x × ω x) dx = 0`
     for every `ω ∈ C^∞_c(ℝ³)` with `div ω = 0`.
   - Defines an explicit whole-space classical Euler vorticity class
     `WholeSpaceEulerVorticityClass` (`IncompressibleEulerOn u p univ univ`, `C²`
     regularity, uniform compact support in `closedBall 0 R` eliminating all spatial
     boundary terms, and `u(t, x) = biotSavartVelocity (ω t) x`).
   - Derives the Helmholtz vorticity transport equation `∂_t ω = curl(u × ω)` directly
     from `IncompressibleEulerOn`, differentiates `P_hd(ω(t))` and `J_hd(ω(t))` in time,
     and proves exact conservation:
       `hydrodynamicImpulse (ω t) = hydrodynamicImpulse (ω 0)`
       `hydrodynamicAngularImpulse (ω t) = hydrodynamicAngularImpulse (ω 0)`.
   - Explicitly separates compactly supported vorticity moments from absolute velocity
     moments (`∫ v`, `∫ x × v`), proving `¬ Integrable (fun x : E => ((1 + ‖x‖) ^ 3)⁻¹)`
     so `O(‖x‖⁻³)` decay (`norm_biotSavartVelocity_le_cube`) is strictly insufficient
     without the stronger `(1 + ‖x‖)⁻⁴` / `(1 + ‖x‖)⁻⁵` decay of `BiotSavartMoments`.

2. **KKS symplectic reduction (`kks-reduction`).**
   - Equips `SolenoidalVariation` with its real vector-space structure and closed Lie
     bracket `kksBracket η₁ η₂ = curl(η₁ × η₂) = isovorticalVariation η₁ η₂`, proving
     the pointwise Jacobi identity `kksBracket_jacobi`.
   - Characterizes the **full kernel** `tangentKernel ω = ker(η ↦ isovorticalVariation ω η)`
     via Story 02's weak-pressure converse:
       `η ∈ tangentKernel ω ↔ curl(η × ω) = 0 ↔ (∃ Φ ∈ C^∞, ∇Φ = η × ω) ↔ ∀ ζ, kksForm ω η ζ = 0`.
   - Proves that the P5 vortex-line relabeling class `{η = f • ω}` is **strictly smaller**
     than `tangentKernel ω` (`lineRelabeling_strictly_contained_in_tangentKernel`).
   - Descends `kksForm ω` to the reduced quotient tangent space
     `ReducedIsovorticalTangent ω := SolenoidalVariation ⧸ tangentKernel ω`, proving
     skew-symmetry (`kksQuotientForm_skew`), exact **non-degeneracy**
     (`kksQuotientForm_nondegenerate`), and exact **Cartan closedness**
     (`kksForm_closed_cartan`, `dΩ_ω(η₁, η₂, η₃) = 0`).

3. **Dynamic application to Story 02's class & action/inertia readiness (`physical-action-readiness`).**
   - Proves the exact parallel-axis shift law for `J_hd` on compact solenoidal `ω`:
     `hydroAngularImpulse (fun y => ω (y - x₀)) = hydroAngularImpulse ω + x₀ × P_hd(ω)`.
   - Connects Story 02's `EulerRigidMotion` relative equilibria to KKS Hamiltonian
     stationarity (`relativeEquilibrium_iff_kks_hamiltonian`) and derives the exact
     dynamical collinearity laws for translating (`d × P_hd(ω₀) = 0`) and axis-rotating
     (`(ω_rot • e3 k) × P_hd(ω₀) = 0`) whole-space Euler equilibria.
   - Proves the group-velocity variational relation `dE/ds = ⟨d, dP_hd/ds⟩ + ⟨Ω, dJ_hd/ds⟩`
     along smooth families at any Story 02 stationary state and records explicit
     origin, symmetry, density, and independent-normalization preconditions before any
     physical mass (`m_e`) or quantum action (`ħ`, spin-½) comparison (all kept `OPEN`).

Research verification module only; no new `SST_T…` registry ID is allocated here.
-/

namespace SST.Verification.EulerImpulseReduction

open FiniteCore MeasureTheory Set Filter Metric
open VariationalEulerBridge WindingEnergyBridge ImpulseActionSpin MaterialEnergyPressure
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "E" => EulerSpace3
local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem spatialCurl_coords (q : E → E) (x : E) :
    spatialCurl q x 0 = fderiv ℝ q x (e3 1) 2 - fderiv ℝ q x (e3 2) 1 ∧
    spatialCurl q x 1 = fderiv ℝ q x (e3 2) 0 - fderiv ℝ q x (e3 0) 2 ∧
    spatialCurl q x 2 = fderiv ℝ q x (e3 0) 1 - fderiv ℝ q x (e3 1) 0 := by
  simp only [EuclideanSpace.basisFun_apply]
  exact ⟨rfl, rfl, rfl⟩

private theorem inner_cross_cycle (a b c : E) :
    ⟪a, ThinTube.cross b c⟫_ℝ = ⟪b, ThinTube.cross c a⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

private theorem cross_anticomm (a b : E) : ThinTube.cross a b = -ThinTube.cross b a := by
  ext i; rcases finThree i with rfl | rfl | rfl <;>
    simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring

private theorem fderiv_expand (q : E → E) (x v : E) (i : Fin 3) :
    fderiv ℝ q x v i =
      v 0 * fderiv ℝ q x (e3 0) i + v 1 * fderiv ℝ q x (e3 1) i +
        v 2 * fderiv ℝ q x (e3 2) i := by
  have hv : v 0 • e3 0 + v 1 • e3 1 + v 2 • e3 2 = v := by
    simpa only [Fin.sum_univ_three, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  conv_lhs => rw [← hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem spatialCurl_contDiff {q : E → E} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (spatialCurl q) := by
  have hpart (j i : Fin 3) : ContDiff ℝ ∞ (fun y : E => fderiv ℝ q y (e3 j) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((hq.fderiv_right (by simp)).clm_apply contDiff_const)
  have hcoord (k : Fin 3) : ContDiff ℝ ∞ (fun y : E => spatialCurl q y k) := by
    rcases finThree k with rfl | rfl | rfl
    · simp_rw [(spatialCurl_coords q _).1]; exact (hpart 1 2).sub (hpart 2 1)
    · simp_rw [(spatialCurl_coords q _).2.1]; exact (hpart 2 0).sub (hpart 0 2)
    · simp_rw [(spatialCurl_coords q _).2.2]; exact (hpart 0 1).sub (hpart 1 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

private theorem spatialCurl_hasCompactSupport {q : E → E} (hc : HasCompactSupport q) :
    HasCompactSupport (spatialCurl q) := by
  refine HasCompactSupport.of_support_subset_isCompact hc fun y hy => ?_
  by_contra hnot
  have hzero : q =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hnot] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hfd : fderiv ℝ q y = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : E)
  apply hy
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp [(spatialCurl_coords q y).1, (spatialCurl_coords q y).2.1, (spatialCurl_coords q y).2.2, hfd]

private theorem div_spatialCurl_eq_zero {q : E → E} (hq : ContDiff ℝ ∞ q) (y : E) :
    rubanFiniteCore_div_x (spatialCurl q) y = 0 := by
  have hcur : ContDiff ℝ ∞ (spatialCurl q) := spatialCurl_contDiff hq
  have hcomm (i j k : Fin 3) :
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 j) i) y (e3 k) =
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 k) i) y (e3 j) := by
    have hq2 : ContDiffAt ℝ 2 q y := (hq.of_le (by norm_num)).contDiffAt
    have hsym := hq2.isSymmSndFDerivAt (by simp) (e3 j) (e3 k)
    have hq_fd : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (m := 1) (by simp)
    have hp (v : E) : HasFDerivAt (fun z : E => fderiv ℝ q z v i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ (fderiv ℝ q) y).flip v)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
        (((hq_fd.differentiable one_ne_zero y).hasFDerivAt.clm_apply
          (hasFDerivAt_const v y)).congr_fderiv (by simp))
    rw [(hp (e3 j)).fderiv, (hp (e3 k)).fderiv]
    change fderiv ℝ (fderiv ℝ q) y (e3 k) (e3 j) i = fderiv ℝ (fderiv ℝ q) y (e3 j) (e3 k) i
    rw [hsym]
  have hfd_coord (a b : Fin 3) :
      fderiv ℝ (spatialCurl q) y (e3 b) a =
      fderiv ℝ (fun z : E => spatialCurl q z a) y (e3 b) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp y
      (hcur.differentiable (by simp) y).hasFDerivAt
    change _ = fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) a) ∘ spatialCurl q) y (e3 b)
    rw [h.fderiv]; rfl
  have hsub (i j k m : Fin 3) :
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 j) i - fderiv ℝ q z (e3 k) m) y =
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 j) i) y -
      fderiv ℝ (fun z : E => fderiv ℝ q z (e3 k) m) y := by
    have hd (a b : Fin 3) : DifferentiableAt ℝ (fun z : E => fderiv ℝ q z (e3 b) a) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp
        ((hq.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)).differentiable
        one_ne_zero y
    exact fderiv_sub (hd i j) (hd m k)
  have hsum : fderiv ℝ (spatialCurl q) y (e3 0) 0 + fderiv ℝ (spatialCurl q) y (e3 1) 1 +
      fderiv ℝ (spatialCurl q) y (e3 2) 2 = 0 := by
    rw [hfd_coord 0 0, hfd_coord 1 1, hfd_coord 2 2]
    have c0 : (fun z : E => spatialCurl q z 0) =
        fun z => fderiv ℝ q z (e3 1) 2 - fderiv ℝ q z (e3 2) 1 :=
      funext fun z => (spatialCurl_coords q z).1
    have c1 : (fun z : E => spatialCurl q z 1) =
        fun z => fderiv ℝ q z (e3 2) 0 - fderiv ℝ q z (e3 0) 2 :=
      funext fun z => (spatialCurl_coords q z).2.1
    have c2 : (fun z : E => spatialCurl q z 2) =
        fun z => fderiv ℝ q z (e3 0) 1 - fderiv ℝ q z (e3 1) 0 :=
      funext fun z => (spatialCurl_coords q z).2.2
    rw [c0, c1, c2, hsub, hsub, hsub]
    simp only [sub_apply]
    linarith [hcomm 2 1 0, hcomm 1 2 0, hcomm 0 2 1]
  unfold rubanFiniteCore_div_x
  have htr' := LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fderiv ℝ (spatialCurl q) y).toLinearMap
  rw [htr', Matrix.trace_fin_three]
  simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using hsum

private theorem spatialCurl_eq_of_eventuallyEq {q₁ q₂ : E → E} {y : E} (h : q₁ =ᶠ[𝓝 y] q₂) :
    spatialCurl q₁ y = spatialCurl q₂ y := by
  have hfd : fderiv ℝ q₁ y = fderiv ℝ q₂ y := h.fderiv_eq
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp [(spatialCurl_coords q₁ y).1, (spatialCurl_coords q₁ y).2.1, (spatialCurl_coords q₁ y).2.2,
      (spatialCurl_coords q₂ y).1, (spatialCurl_coords q₂ y).2.1, (spatialCurl_coords q₂ y).2.2, hfd]

/-- Reusable constructor turning any `C¹` family `G : ℝ × E → E` uniformly supported in
`closedBall 0 R` with pointwise time-derivative `δ` at `s = 0` into a `UniformTangentPath`. -/
private def uniformTangentPath_of_contDiff {G : ℝ × E → E} {δ : E → E} {R : ℝ}
    (hG : ContDiff ℝ 1 G) (hR : 0 < R) (hsupp : ∀ s x, R < ‖x‖ → G (s, x) = 0)
    (hδ_cont : Continuous δ) (hδ_eq : ∀ x, HasDerivAt (fun s => G (s, x)) (δ x) 0) :
    UniformTangentPath where
  path := fun s x => G (s, x)
  δ := δ
  R := R
  hR := hR
  continuous_path := fun s => hG.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_δ := hδ_cont
  support_path := hsupp
  support_δ := fun x hx => by
    have h2 : HasDerivAt (fun s => G (s, x)) 0 0 := by
      simp_rw [hsupp _ x hx]; exact hasDerivAt_const 0 (0 : E)
    exact (hδ_eq x).unique h2
  uniform_o := by
    intro ε hε
    let dG : ℝ × E → E := fun q => fderiv ℝ G q (1, 0)
    have hdG_cont : Continuous dG :=
      (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
    let K : Set (ℝ × E) := closedBall (0 : ℝ) 1 ×ˢ closedBall (0 : E) R
    have hK : IsCompact K := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 R)
    have huc := hK.uniformContinuousOn_of_continuous hdG_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨ρ₀, hρ₀, hclose⟩ := huc ε hε
    let ρ : ℝ := min ρ₀ 1
    have hρ : 0 < ρ := lt_min hρ₀ zero_lt_one
    refine ⟨ρ, hρ, fun s hs x => ?_⟩
    by_cases hx : R < ‖x‖
    · have hδ0 : δ x = 0 := by
        have h2 : HasDerivAt (fun t => G (t, x)) 0 0 := by
          simp_rw [hsupp _ x hx]; exact hasDerivAt_const 0 (0 : E)
        exact (hδ_eq x).unique h2
      rw [hsupp s x hx, hsupp 0 x hx, hδ0]
      simp [mul_nonneg hε.le (abs_nonneg s)]
    · replace hx := not_lt.mp hx
      have hδx : dG (0, x) = δ x := by
        have h1 : HasDerivAt (fun t : ℝ => G (t, x)) (dG (0, x)) 0 := by
          simpa only [Function.comp_def, dG] using
            (hG.differentiable one_ne_zero ((0 : ℝ), x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
        exact h1.unique (hδ_eq x)
      let f : ℝ → E := fun t => G (t, x) - G (0, x) - t • dG (0, x)
      have hf0 : f 0 = 0 := by simp [f]
      have hf_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivWithinAt f (dG (t, x) - dG (0, x)) (Set.uIcc (0 : ℝ) s) t := by
        intro t _
        have hGt : HasDerivAt (fun r : ℝ => G (r, x)) (dG (t, x)) t := by
          simpa only [Function.comp_def, dG] using
            (hG.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
        have hlin : HasDerivAt (fun r : ℝ => r • dG (0, x)) (dG (0, x)) t := by
          simpa using (hasDerivAt_id' t).smul_const (dG (0, x))
        exact ((hGt.sub_const (G (0, x))).sub hlin).hasDerivWithinAt
      have hf_bound : ∀ t ∈ Set.uIcc (0 : ℝ) s, ‖dG (t, x) - dG (0, x)‖ ≤ ε := by
        intro t ht
        have ht_abs : |t| ≤ |s| := by
          rcases le_total 0 s with h0s | hs0
          · rw [Set.uIcc_of_le h0s] at ht
            rw [abs_of_nonneg ht.1, abs_of_nonneg h0s]; exact ht.2
          · rw [Set.uIcc_of_ge hs0] at ht
            rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]; linarith [ht.1]
        have ht_ρ : |t| < ρ := lt_of_le_of_lt ht_abs hs
        have ht_K : (t, x) ∈ K := ⟨by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
          exact (ht_ρ.trans_le (min_le_right _ _)).le,
          mem_closedBall_zero_iff.mpr hx⟩
        have h0_K : (0, x) ∈ K := ⟨mem_closedBall_self zero_le_one, mem_closedBall_zero_iff.mpr hx⟩
        have hdist : dist (t, x) (0, x) < ρ₀ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right, Real.norm_eq_abs]
          exact ht_ρ.trans_le (min_le_left _ _)
        exact (hclose (t, x) ht_K (0, x) h0_K hdist).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hf_bound
        (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      simpa only [f, hδx] using hmvt

private theorem integral_add3 {f g h : E → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ x, f x + g x + h x) = (∫ x, f x) + (∫ x, g x) + (∫ x, h x) := by
  have hfg : Integrable (fun x => f x + g x) := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

private theorem integral_sub_pair {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, f x - g x) = (∫ x, f x) - (∫ x, g x) :=
  integral_sub hf hg

/-- Whole-space symmetric curl integration by parts: for `v ∈ C¹(ℝ³, ℝ³)` and
`B ∈ C¹_c(ℝ³, ℝ³)`, `∫ ⟨curl v, B⟩ = ∫ ⟨v, curl B⟩`. -/
theorem integral_inner_spatialCurl_eq {v B : E → E} (hv : ContDiff ℝ 1 v)
    (hB : ContDiff ℝ 1 B) (hcB : HasCompactSupport B) :
    (∫ x, ⟪spatialCurl v x, B x⟫_ℝ) = ∫ x, ⟪v x, spatialCurl B x⟫_ℝ := by
  have hpair (a b c : Fin 3) :
      (∫ x, fderiv ℝ v x (e3 b) a * B x c) = -(∫ x, v x a * fderiv ℝ B x (e3 b) c) := by
    let f (x : E) := v x a
    let g (x : E) := B x c
    have hf : ContDiff ℝ 1 f := (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hv
    have hg : ContDiff ℝ 1 g := (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp hB
    have hgc : HasCompactSupport g := hcB.comp_left (g := fun z : E => z c) (by simp)
    have hfc (x : E) : fderiv ℝ f x (e3 b) = fderiv ℝ v x (e3 b) a := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x
        (hv.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) a) ∘ v) x (e3 b) = _
      rw [h.fderiv]; rfl
    have hgd (x : E) : fderiv ℝ g x (e3 b) = fderiv ℝ B x (e3 b) c := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp x
        (hB.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) c) ∘ B) x (e3 b) = _
      rw [h.fderiv]; rfl
    have h1 : Integrable (fun x => fderiv ℝ f x (e3 b) * g x) :=
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous)
        |>.integrable_of_hasCompactSupport hgc.mul_left
    have h2 : Integrable (fun x => f x * fderiv ℝ g x (e3 b)) :=
      (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport
          ((hgc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (e3 b)) (by simp)).mul_left
    have h3 : Integrable (fun x => f x * g x) :=
      (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      h1 h2 h3 (fun x _ => hf.differentiable one_ne_zero x)
      (fun x _ => hg.differentiable one_ne_zero x)
    simp only [f, g, hfc, hgd] at hibp
    linarith
  have hiL (a b c : Fin 3) : Integrable (fun x => fderiv ℝ v x (e3 b) a * B x c) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp hB.continuous))
      |>.integrable_of_hasCompactSupport (hcB.comp_left (g := fun z : E => z c) (by simp)).mul_left
  have hiR (a b c : Fin 3) : Integrable (fun x => v x a * fderiv ℝ B x (e3 b) c) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hv.continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp
        ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
      |>.integrable_of_hasCompactSupport
        (((hcB.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E => L (e3 b) c) (by simp)).mul_left)
  have hL : (fun x => ⟪spatialCurl v x, B x⟫_ℝ) =
      fun x => (fderiv ℝ v x (e3 1) 2 * B x 0 - fderiv ℝ v x (e3 2) 1 * B x 0) +
        (fderiv ℝ v x (e3 2) 0 * B x 1 - fderiv ℝ v x (e3 0) 2 * B x 1) +
        (fderiv ℝ v x (e3 0) 1 * B x 2 - fderiv ℝ v x (e3 1) 0 * B x 2) := by
    funext x
    obtain ⟨c0, c1, c2⟩ := spatialCurl_coords v x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, c0, c1, c2]
    ring
  have hR : (fun x => ⟪v x, spatialCurl B x⟫_ℝ) =
      fun x => (v x 0 * fderiv ℝ B x (e3 1) 2 - v x 0 * fderiv ℝ B x (e3 2) 1) +
        (v x 1 * fderiv ℝ B x (e3 2) 0 - v x 1 * fderiv ℝ B x (e3 0) 2) +
        (v x 2 * fderiv ℝ B x (e3 0) 1 - v x 2 * fderiv ℝ B x (e3 1) 0) := by
    funext x
    obtain ⟨c0, c1, c2⟩ := spatialCurl_coords B x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, c0, c1, c2]
    ring
  have hL0 : Integrable (fun x => fderiv ℝ v x (e3 1) 2 * B x 0 - fderiv ℝ v x (e3 2) 1 * B x 0) :=
    (hiL 2 1 0).sub (hiL 1 2 0)
  have hL1 : Integrable (fun x => fderiv ℝ v x (e3 2) 0 * B x 1 - fderiv ℝ v x (e3 0) 2 * B x 1) :=
    (hiL 0 2 1).sub (hiL 2 0 1)
  have hL2 : Integrable (fun x => fderiv ℝ v x (e3 0) 1 * B x 2 - fderiv ℝ v x (e3 1) 0 * B x 2) :=
    (hiL 1 0 2).sub (hiL 0 1 2)
  have hR0 : Integrable (fun x => v x 0 * fderiv ℝ B x (e3 1) 2 - v x 0 * fderiv ℝ B x (e3 2) 1) :=
    (hiR 0 1 2).sub (hiR 0 2 1)
  have hR1 : Integrable (fun x => v x 1 * fderiv ℝ B x (e3 2) 0 - v x 1 * fderiv ℝ B x (e3 0) 2) :=
    (hiR 1 2 0).sub (hiR 1 0 2)
  have hR2 : Integrable (fun x => v x 2 * fderiv ℝ B x (e3 0) 1 - v x 2 * fderiv ℝ B x (e3 1) 0) :=
    (hiR 2 0 1).sub (hiR 2 1 0)
  rw [hL, hR, integral_add3 hL0 hL1 hL2, integral_add3 hR0 hR1 hR2,
    integral_sub_pair (hiL 2 1 0) (hiL 1 2 0), integral_sub_pair (hiL 0 2 1) (hiL 2 0 1),
    integral_sub_pair (hiL 1 0 2) (hiL 0 1 2),
    integral_sub_pair (hiR 0 1 2) (hiR 0 2 1), integral_sub_pair (hiR 1 2 0) (hiR 1 0 2),
    integral_sub_pair (hiR 2 0 1) (hiR 2 1 0),
    hpair 2 1 0, hpair 1 2 0, hpair 0 2 1, hpair 2 0 1, hpair 1 0 2, hpair 0 1 2]
  ring

/-! ### 1. `E(3)` invariance of Biot–Savart kinetic energy and Lamb cancellation identities -/

/-- Explicit `SO(3)` rotation around coordinate axis `e3 k` by angle `s`. -/
def rotAxisMap (k : Fin 3) (s : ℝ) (v : E) : E :=
  match k with
  | 0 => WithLp.toLp 2 ![v 0, Real.cos s * v 1 - Real.sin s * v 2,
      Real.sin s * v 1 + Real.cos s * v 2]
  | 1 => WithLp.toLp 2 ![Real.cos s * v 0 + Real.sin s * v 2, v 1,
      -Real.sin s * v 0 + Real.cos s * v 2]
  | 2 => WithLp.toLp 2 ![Real.cos s * v 0 - Real.sin s * v 1,
      Real.sin s * v 0 + Real.cos s * v 1, v 2]

private theorem rotAxisMap_norm (k : Fin 3) (s : ℝ) (v : E) :
    ‖rotAxisMap k s v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rcases finThree k with rfl | rfl | rfl
  · change v 0 ^ 2 + (Real.cos s * v 1 - Real.sin s * v 2) ^ 2 +
        (Real.sin s * v 1 + Real.cos s * v 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 1 ^ 2 + v 2 ^ 2) * Real.cos_sq_add_sin_sq s
  · change (Real.cos s * v 0 + Real.sin s * v 2) ^ 2 + v 1 ^ 2 +
        (-Real.sin s * v 0 + Real.cos s * v 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0 ^ 2 + v 2 ^ 2) * Real.cos_sq_add_sin_sq s
  · change (Real.cos s * v 0 - Real.sin s * v 1) ^ 2 +
        (Real.sin s * v 0 + Real.cos s * v 1) ^ 2 + v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq s

private theorem rotAxisMap_comp_neg (k : Fin 3) (s : ℝ) (v : E) :
    rotAxisMap k s (rotAxisMap k (-s) v) = v := by
  apply WithLp.ofLp_injective 2
  funext i
  rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
    simp [rotAxisMap, Real.cos_neg, Real.sin_neg] <;>
    first
    | linear_combination v 0 * Real.cos_sq_add_sin_sq s
    | linear_combination v 1 * Real.cos_sq_add_sin_sq s
    | linear_combination v 2 * Real.cos_sq_add_sin_sq s

/-- Explicit `SO(3)` linear isometry equivalence rotating around coordinate axis `e3 k`. -/
def rotAxis (k : Fin 3) (s : ℝ) : E ≃ₗᵢ[ℝ] E where
  toFun := rotAxisMap k s
  map_add' x y := by
    apply WithLp.ofLp_injective 2; funext i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
      simp [rotAxisMap] <;> ring
  map_smul' c x := by
    apply WithLp.ofLp_injective 2; funext i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
      simp [rotAxisMap] <;> ring
  invFun := rotAxisMap k (-s)
  left_inv x := by simpa only [neg_neg] using rotAxisMap_comp_neg k (-s) x
  right_inv x := rotAxisMap_comp_neg k s x
  norm_map' := rotAxisMap_norm k s

theorem rotAxis_zero (k : Fin 3) (v : E) : rotAxis k 0 v = v := by
  apply WithLp.ofLp_injective 2; funext i
  rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
    simp [rotAxis, rotAxisMap]

theorem rotAxis_cross (k : Fin 3) (s : ℝ) (a b : E) :
    rotAxis k s (ThinTube.cross a b) = ThinTube.cross (rotAxis k s a) (rotAxis k s b) := by
  apply WithLp.ofLp_injective 2; funext i
  rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
    simp [rotAxis, rotAxisMap, cross_apply_zero, cross_apply_one, cross_apply_two]
  · linear_combination -(a.ofLp 1 * b.ofLp 2 - a.ofLp 2 * b.ofLp 1) * Real.cos_sq_add_sin_sq s
  · ring
  · ring
  · ring
  · linear_combination -(a.ofLp 2 * b.ofLp 0 - a.ofLp 0 * b.ofLp 2) * Real.cos_sq_add_sin_sq s
  · ring
  · ring
  · ring
  · linear_combination -(a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) * Real.cos_sq_add_sin_sq s

private theorem rotAxis_newtonKernel (k : Fin 3) (s : ℝ) (w : E) :
    newtonKernel (rotAxis k s w) = rotAxis k s (newtonKernel w) := by
  unfold newtonKernel
  rw [(rotAxis k s).norm_map w, map_smul]

private theorem rotAxis_contDiff (k : Fin 3) :
    ContDiff ℝ ∞ (fun q : ℝ × E => rotAxis k q.1 q.2) := by
  have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × E => (q.2 : E) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hpi : ContDiff ℝ ∞ (fun q : ℝ × E => (rotAxis k q.1 q.2).ofLp) := by
    apply contDiff_pi.mpr
    intro i
    rcases finThree k with rfl | rfl | rfl <;> fin_cases i
    · exact hcoord 0
    · exact (Real.contDiff_cos.comp contDiff_fst |>.mul (hcoord 1)).sub
        (Real.contDiff_sin.comp contDiff_fst |>.mul (hcoord 2))
    · exact (Real.contDiff_sin.comp contDiff_fst |>.mul (hcoord 1)).add
        (Real.contDiff_cos.comp contDiff_fst |>.mul (hcoord 2))
    · exact (Real.contDiff_cos.comp contDiff_fst |>.mul (hcoord 0)).add
        (Real.contDiff_sin.comp contDiff_fst |>.mul (hcoord 2))
    · exact hcoord 1
    · exact ((Real.contDiff_sin.comp contDiff_fst).neg.mul (hcoord 0)).add
        (Real.contDiff_cos.comp contDiff_fst |>.mul (hcoord 2))
    · exact (Real.contDiff_cos.comp contDiff_fst |>.mul (hcoord 0)).sub
        (Real.contDiff_sin.comp contDiff_fst |>.mul (hcoord 1))
    · exact (Real.contDiff_sin.comp contDiff_fst |>.mul (hcoord 0)).add
        (Real.contDiff_cos.comp contDiff_fst |>.mul (hcoord 1))
    · exact hcoord 2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hpi

private theorem rotAxis_hasDerivAt_zero (k : Fin 3) (v : E) :
    HasDerivAt (fun s : ℝ => rotAxis k s v) (ThinTube.cross (e3 k) v) 0 := by
  have hpi : HasDerivAt (fun s : ℝ => (rotAxis k s v).ofLp) (ThinTube.cross (e3 k) v).ofLp 0 := by
    rw [hasDerivAt_pi]
    intro i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl
    · simpa [rotAxis, rotAxisMap, cross_apply_zero, EuclideanSpace.basisFun_apply] using
        hasDerivAt_const (0 : ℝ) (v 0)
    · simpa [rotAxis, rotAxisMap, cross_apply_one, EuclideanSpace.basisFun_apply, Pi.sub_def] using
        ((Real.hasDerivAt_cos 0).mul_const (v 1)).sub ((Real.hasDerivAt_sin 0).mul_const (v 2))
    · simpa [rotAxis, rotAxisMap, cross_apply_two, EuclideanSpace.basisFun_apply, Pi.add_def] using
        ((Real.hasDerivAt_sin 0).mul_const (v 1)).add ((Real.hasDerivAt_cos 0).mul_const (v 2))
    · simpa [rotAxis, rotAxisMap, cross_apply_zero, EuclideanSpace.basisFun_apply, Pi.add_def] using
        ((Real.hasDerivAt_cos 0).mul_const (v 0)).add ((Real.hasDerivAt_sin 0).mul_const (v 2))
    · simpa [rotAxis, rotAxisMap, cross_apply_one, EuclideanSpace.basisFun_apply] using
        hasDerivAt_const (0 : ℝ) (v 1)
    · simpa [rotAxis, rotAxisMap, cross_apply_two, EuclideanSpace.basisFun_apply, Pi.add_def] using
        (((Real.hasDerivAt_sin 0).neg).mul_const (v 0)).add ((Real.hasDerivAt_cos 0).mul_const (v 2))
    · simpa [rotAxis, rotAxisMap, cross_apply_zero, EuclideanSpace.basisFun_apply, Pi.sub_def] using
        ((Real.hasDerivAt_cos 0).mul_const (v 0)).sub ((Real.hasDerivAt_sin 0).mul_const (v 1))
    · simpa [rotAxis, rotAxisMap, cross_apply_one, EuclideanSpace.basisFun_apply, Pi.add_def] using
        ((Real.hasDerivAt_sin 0).mul_const (v 0)).add ((Real.hasDerivAt_cos 0).mul_const (v 1))
    · simpa [rotAxis, rotAxisMap, cross_apply_two, EuclideanSpace.basisFun_apply] using
        hasDerivAt_const (0 : ℝ) (v 2)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 hpi

/-- Exact translation equivariance of whole-space Biot–Savart velocity. -/
theorem biotSavartVelocity_translate (omega : E → E) (a x : E) :
    biotSavartVelocity (fun y => omega (y - a)) x = biotSavartVelocity omega (x - a) := by
  rw [biotSavartVelocity_eq_convolution, biotSavartVelocity_eq_convolution,
    convolution_def, convolution_def]
  congr 1; funext t; rw [sub_right_comm]

/-- Exact translation invariance of whole-space Biot–Savart kinetic energy. -/
theorem kineticEnergy_translate (omega : E → E) (a : E) :
    kineticEnergy (fun y => omega (y - a)) = kineticEnergy omega := by
  unfold kineticEnergy
  simp_rw [biotSavartVelocity_translate]
  rw [MeasureTheory.integral_sub_right_eq_self (fun x => ‖biotSavartVelocity omega x‖ ^ 2) a]

/-- Exact `SO(3)` equivariance of whole-space Biot–Savart velocity under `rotAxis k s`. -/
theorem biotSavartVelocity_rotAxis {omega : E → E} (hωc : Continuous omega)
    (hωs : HasCompactSupport omega) (k : Fin 3) (s : ℝ) (x : E) :
    biotSavartVelocity (fun y => rotAxis k s (omega (rotAxis k (-s) y))) x =
      rotAxis k s (biotSavartVelocity omega (rotAxis k (-s) x)) := by
  let R := rotAxis k s
  change biotSavartVelocity (fun y => R (omega (R.symm y))) x =
    R (biotSavartVelocity omega (R.symm x))
  rw [biotSavartVelocity_eq_integral_biotSavartKernel (fun y => R (omega (R.symm y))) x,
    biotSavartVelocity_eq_integral_biotSavartKernel omega (R.symm x)]
  simp_rw [biotSavartKernel_eq_cross_newtonKernel]
  have hint : Integrable (fun z => ThinTube.cross (omega z) (newtonKernel (R.symm x - z))) :=
    integrable_cross_newtonKernel hωc hωs (R.symm x)
  have hchg := R.measurePreserving.integral_comp' (f := R.toHomeomorph.toMeasurableEquiv)
    (g := fun y => ThinTube.cross (R (omega (R.symm y))) (newtonKernel (x - y)))
  change (∫ z, ThinTube.cross (R (omega (R.symm (R z)))) (newtonKernel (x - R z))) =
    ∫ y, ThinTube.cross (R (omega (R.symm y))) (newtonKernel (x - y)) at hchg
  rw [← hchg]
  have hpt : (fun z => ThinTube.cross (R (omega (R.symm (R z)))) (newtonKernel (x - R z))) =
      fun z => R (ThinTube.cross (omega z) (newtonKernel (R.symm x - z))) := by
    funext z
    rw [R.symm_apply_apply, show x - R z = R (R.symm x - z) by rw [map_sub, R.apply_symm_apply],
      rotAxis_newtonKernel, ← rotAxis_cross]
  rw [hpt]
  exact R.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint

/-- Exact `SO(3)` invariance of whole-space Biot–Savart kinetic energy under `rotAxis k s`. -/
theorem kineticEnergy_rotAxis {omega : E → E} (hωc : Continuous omega)
    (hωs : HasCompactSupport omega) (k : Fin 3) (s : ℝ) :
    kineticEnergy (fun y => rotAxis k s (omega (rotAxis k (-s) y))) = kineticEnergy omega := by
  unfold kineticEnergy
  simp_rw [biotSavartVelocity_rotAxis hωc hωs k s, (rotAxis k s).norm_map]
  have hchg := (rotAxis k (-s)).measurePreserving.integral_comp'
    (f := (rotAxis k (-s)).toHomeomorph.toMeasurableEquiv)
    (g := fun z => ‖biotSavartVelocity omega z‖ ^ 2)
  change (∫ x, ‖biotSavartVelocity omega (rotAxis k (-s) x)‖ ^ 2) =
    ∫ z, ‖biotSavartVelocity omega z‖ ^ 2 at hchg
  rw [hchg]

/-- Compactly supported solenoidal cutoff equal to constant translation `d` on `ball 0 (R + 1)`. -/
private def translationCutoffVariation (d : E) {R : ℝ} (hR : 0 < R) : SolenoidalVariation :=
  let φ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let q : E → E := fun x => (φ : E → ℝ) x • ((1 / 2 : ℝ) • ThinTube.cross d x)
  have hq : ContDiff ℝ ∞ q :=
    φ.contDiff.smul ((crossCLM d).contDiff.const_smul (1 / 2 : ℝ))
  have hcq : HasCompactSupport q := φ.hasCompactSupport.smul_right
  { eta := spatialCurl q
    smooth := spatialCurl_contDiff hq
    compactSupport := spatialCurl_hasCompactSupport hcq
    div_free := div_spatialCurl_eq_zero hq }

private theorem translationCutoffVariation_eq_const (d : E) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : ‖x‖ < R + 1) :
    (translationCutoffVariation d hR).eta x = d ∧
      fderiv ℝ (translationCutoffVariation d hR).eta x = 0 := by
  let φ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let A : E → E := fun y => (1 / 2 : ℝ) • ThinTube.cross d y
  have hball : Metric.ball (0 : E) (R + 1) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hA_curl : ∀ y, spatialCurl A y = d := by
    intro y
    have hfd (v : E) : fderiv ℝ A y v = (1 / 2 : ℝ) • ThinTube.cross d v := by
      have h : HasFDerivAt A ((1 / 2 : ℝ) • crossCLM d) y :=
        ((1 / 2 : ℝ) • crossCLM d).hasFDerivAt
      rw [h.fderiv]; rfl
    ext i
    rcases finThree i with rfl | rfl | rfl <;>
      simp only [(spatialCurl_coords A y).1, (spatialCurl_coords A y).2.1,
        (spatialCurl_coords A y).2.2, hfd, PiLp.smul_apply, smul_eq_mul,
        cross_apply_zero, cross_apply_one, cross_apply_two, EuclideanSpace.basisFun_apply] <;>
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> ring
  have hev : (translationCutoffVariation d hR).eta =ᶠ[𝓝 x] fun _ => d := by
    filter_upwards [hball] with y hy
    have hq_ev : (fun z => (φ : E → ℝ) z • A z) =ᶠ[𝓝 y] A := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      have h1 : (φ : E → ℝ) z = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      simp [h1]
    exact (spatialCurl_eq_of_eventuallyEq hq_ev).trans (hA_curl y)
  exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; exact fderiv_const_apply d⟩

/-- Compactly supported solenoidal cutoff equal to `e3 k × x` on `ball 0 (R + 1)`. -/
private def rotationCutoffVariation (k : Fin 3) {R : ℝ} (hR : 0 < R) : SolenoidalVariation :=
  let φ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let A : E → E := fun x => (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • e3 k
  let q : E → E := fun x => (φ : E → ℝ) x • A x
  have hnorm_cd : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := by
    rw [show (fun x : E => ‖x‖ ^ 2) = fun x => ⟪x, x⟫_ℝ from
      funext fun x => (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hq : ContDiff ℝ ∞ q :=
    φ.contDiff.smul ((contDiff_const.mul hnorm_cd).smul contDiff_const)
  have hcq : HasCompactSupport q := φ.hasCompactSupport.smul_right
  { eta := spatialCurl q
    smooth := spatialCurl_contDiff hq
    compactSupport := spatialCurl_hasCompactSupport hcq
    div_free := div_spatialCurl_eq_zero hq }

private theorem rotationCutoffVariation_eq_cross (k : Fin 3) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : ‖x‖ < R + 1) :
    (rotationCutoffVariation k hR).eta x = ThinTube.cross (e3 k) x ∧
      fderiv ℝ (rotationCutoffVariation k hR).eta x = crossCLM (e3 k) := by
  let φ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let A : E → E := fun y => (-(1 / 2 : ℝ) * ‖y‖ ^ 2) • e3 k
  have hball : Metric.ball (0 : E) (R + 1) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hA_curl : ∀ y, spatialCurl A y = ThinTube.cross (e3 k) y := by
    intro y
    have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
      have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
      rw [show (fun z : E => ‖z‖ ^ 2) = fun z => ⟪z, z⟫_ℝ from
        funext fun z => (real_inner_self_eq_norm_sq z).symm]
      refine h.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
        smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm v y]
      ring
    have hfd (v : E) : fderiv ℝ A y v = (-⟪y, v⟫_ℝ) • e3 k := by
      have h := (hn.const_mul (-(1 / 2 : ℝ))).smul_const (e3 k)
      rw [h.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      congr 1; ring
    ext i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
      simp only [(spatialCurl_coords A y).1, (spatialCurl_coords A y).2.1,
        (spatialCurl_coords A y).2.2, hfd, PiLp.smul_apply, smul_eq_mul,
        cross_apply_zero, cross_apply_one, cross_apply_two, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right] <;>
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hev : (rotationCutoffVariation k hR).eta =ᶠ[𝓝 x] fun y => ThinTube.cross (e3 k) y := by
    filter_upwards [hball] with y hy
    have hq_ev : (fun z => (φ : E → ℝ) z • A z) =ᶠ[𝓝 y] A := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      have h1 : (φ : E → ℝ) z = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      simp [h1]
    exact (spatialCurl_eq_of_eventuallyEq hq_ev).trans (hA_curl y)
  exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; exact (crossCLM (e3 k)).hasFDerivAt.fderiv⟩

private theorem biotSavartCrossEnergy_isovortical_eq {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (η : SolenoidalVariation) :
    biotSavartCrossEnergy omega (isovorticalVariation omega η.eta) =
      ∫ x, ⟪biotSavartVelocity omega x, ThinTube.cross (η.eta x) (omega x)⟫_ℝ := by
  have h1 := constrainedEnergyImpulse_isovortical_hasDerivAt_zero hω hc η 0 0
  have h2 := constrainedEnergyImpulse_hasDerivAt_zero_relative_pairing hω hc hdiv η 0 0
  have heq := h1.unique h2
  simp only [inner_zero_left, sub_zero, show ThinTube.cross (0 : E) = fun _ => 0 from
    funext fun y => by change crossCLM 0 y = 0; simp] at heq
  exact heq

/-- **Noether linear-impulse cancellation (whole-space Biot–Savart Lamb integral):**
For every `ω ∈ C^∞_c(ℝ³)` with `div ω = 0`, `∫ (biotSavartVelocity ω x × ω x) dx = 0`. -/
theorem biotSavart_integral_cross_eq_zero {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) :
    ∫ x, ThinTube.cross (biotSavartVelocity omega x) (omega x) = 0 := by
  obtain ⟨R, hR, hsupp⟩ : ∃ R > 0, ∀ x, R < ‖x‖ → omega x = 0 := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E)
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun x hx => ?_⟩
    by_contra hnz
    have hmem : x ∈ Metric.closedBall (0 : E) R := hR (subset_tsupport omega hnz)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R 1]
  have hv_int : Integrable (fun x => ThinTube.cross (biotSavartVelocity omega x) (omega x)) :=
    ((crossCLM.continuous.comp (biotSavartVelocity_continuous hω.continuous hc)).clm_apply
      hω.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hc fun x hx => subset_tsupport omega fun h0 =>
          hx (by change crossCLM _ _ = 0; rw [h0, map_zero]))
  have hinner_zero (d : E) :
      ⟪d, ∫ x, ThinTube.cross (biotSavartVelocity omega x) (omega x)⟫_ℝ = 0 := by
    let η := translationCutoffVariation d hR
    let G : ℝ × E → E := fun q => omega (q.2 - Real.sin q.1 • d)
    have hG : ContDiff ℝ 1 G :=
      (hω.of_le (by simp)).comp (contDiff_snd.sub ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const))
    have hR' : 0 < R + ‖d‖ + 1 := by positivity
    have hsuppG : ∀ s x, R + ‖d‖ + 1 < ‖x‖ → G (s, x) = 0 := by
      intro s x hx
      apply hsupp
      have htri : ‖x‖ ≤ ‖x - Real.sin s • d‖ + ‖Real.sin s • d‖ := by
        calc ‖x‖ = ‖(x - Real.sin s • d) + Real.sin s • d‖ := by congr 1; abel
          _ ≤ ‖x - Real.sin s • d‖ + ‖Real.sin s • d‖ := norm_add_le _ _
      have hsd : ‖Real.sin s • d‖ ≤ ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg d) (Real.abs_sin_le_one s)
      linarith
    have hδ_eq : ∀ x, HasDerivAt (fun s => G (s, x)) (isovorticalVariation omega η.eta x) 0 := by
      intro x
      have hsub : HasDerivAt (fun s : ℝ => x - Real.sin s • d) (-d) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => Real.sin s • d) d 0 := by
          simpa using (Real.hasDerivAt_sin 0).smul_const d
        exact h1.const_sub x
      have h1 : HasDerivAt (fun s => G (s, x)) (-(fderiv ℝ omega x d)) 0 := by
        have hcomp := (hω.differentiable (by simp) (x - Real.sin 0 • d)).hasFDerivAt.comp_hasDerivAt 0 hsub
        simpa only [G, Function.comp_def, Real.sin_zero, zero_smul, sub_zero, map_neg] using hcomp
      refine h1.congr_deriv ?_
      by_cases hx : ‖x‖ < R + 1
      · obtain ⟨hηx, hDηx⟩ := translationCutoffVariation_eq_const d hR hx
        simp [isovorticalVariation, η, hηx, hDηx]
      · have hball : (Metric.closedBall (0 : E) R)ᶜ ∈ 𝓝 x :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds
            (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith [not_lt.mp hx] : R < ‖x‖))
        have hωev : omega =ᶠ[𝓝 x] 0 := by
          filter_upwards [hball] with y hy
          exact hsupp y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        have hω0 : omega x = 0 := hωev.eq_of_nhds
        have hDω0 : fderiv ℝ omega x = 0 := by rw [hωev.fderiv_eq]; exact fderiv_const_apply (0 : E)
        simp [isovorticalVariation, hω0, hDω0]
    let P := uniformTangentPath_of_contDiff hG hR' hsuppG (isovorticalVariation_contDiff hω η).continuous hδ_eq
    have hconst : (fun s => kineticEnergy (P.path s)) = fun _ => kineticEnergy omega :=
      funext fun s => kineticEnergy_translate omega (Real.sin s • d)
    have hderiv0 : HasDerivAt (fun s => kineticEnergy (P.path s)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 _
    have hderiv1 := kineticEnergy_hasDerivAt_of_uniformTangent P
    have hP0 : P.path 0 = omega := funext fun x => by simp [P, uniformTangentPath_of_contDiff, G]
    rw [hP0] at hderiv1
    have hcross0 : biotSavartCrossEnergy omega (isovorticalVariation omega η.eta) = 0 :=
      hderiv1.unique hderiv0
    rw [biotSavartCrossEnergy_isovortical_eq hω hc hdiv η] at hcross0
    have hpt : (fun x => ⟪biotSavartVelocity omega x, ThinTube.cross (η.eta x) (omega x)⟫_ℝ) =
        fun x => -⟪d, ThinTube.cross (biotSavartVelocity omega x) (omega x)⟫_ℝ := by
      funext x
      by_cases hx : ‖x‖ < R + 1
      · obtain ⟨hηx, _⟩ := translationCutoffVariation_eq_const d hR hx
        rw [hηx, inner_cross_cycle, cross_anticomm (omega x), inner_neg_right]
      · have hω0 : omega x = 0 := hsupp x (by linarith [not_lt.mp hx])
        simp [hω0, show ThinTube.cross (η.eta x) (0 : E) = 0 from (crossCLM (η.eta x)).map_zero,
          show ThinTube.cross (biotSavartVelocity omega x) (0 : E) = 0 from
            (crossCLM (biotSavartVelocity omega x)).map_zero]
    rw [hpt, integral_neg] at hcross0
    have hcomm := (innerSL ℝ d).integral_comp_comm hv_int
    change (∫ x, ⟪d, ThinTube.cross (biotSavartVelocity omega x) (omega x)⟫_ℝ) =
      ⟪d, ∫ x, ThinTube.cross (biotSavartVelocity omega x) (omega x)⟫_ℝ at hcomm
    linarith
  have hself := hinner_zero (∫ x, ThinTube.cross (biotSavartVelocity omega x) (omega x))
  exact inner_self_eq_zero.mp hself

/-- **Noether angular-impulse cancellation (whole-space Biot–Savart Lamb torque integral):**
For every `ω ∈ C^∞_c(ℝ³)` with `div ω = 0`, `∫ x × (biotSavartVelocity ω x × ω x) dx = 0`. -/
theorem biotSavart_integral_cross_moment_eq_zero {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) :
    ∫ x, ThinTube.cross x (ThinTube.cross (biotSavartVelocity omega x) (omega x)) = 0 := by
  obtain ⟨R, hR, hsupp⟩ : ∃ R > 0, ∀ x, R < ‖x‖ → omega x = 0 := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E)
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun x hx => ?_⟩
    by_contra hnz
    have hmem : x ∈ Metric.closedBall (0 : E) R := hR (subset_tsupport omega hnz)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R 1]
  have hq_cont : Continuous (fun x => ThinTube.cross (biotSavartVelocity omega x) (omega x)) :=
    (crossCLM.continuous.comp (biotSavartVelocity_continuous hω.continuous hc)).clm_apply hω.continuous
  have hq_supp : HasCompactSupport (fun x => ThinTube.cross (biotSavartVelocity omega x) (omega x)) :=
    HasCompactSupport.of_support_subset_isCompact hc fun x hx => subset_tsupport omega fun h0 =>
      hx (by change crossCLM _ _ = 0; rw [h0, map_zero])
  have hmom_int : Integrable (fun x =>
      ThinTube.cross x (ThinTube.cross (biotSavartVelocity omega x) (omega x))) :=
    integrable_hydrodynamicImpulseDensity hq_cont hq_supp
  have hcoord_zero (k : Fin 3) :
      ⟪e3 k, ∫ x, ThinTube.cross x (ThinTube.cross (biotSavartVelocity omega x) (omega x))⟫_ℝ = 0 := by
    let η := rotationCutoffVariation k hR
    let G : ℝ × E → E := fun q => rotAxis k q.1 (omega (rotAxis k (-q.1) q.2))
    have hG : ContDiff ℝ 1 G :=
      ((rotAxis_contDiff k).of_le (by simp)).comp
        (contDiff_fst.prodMk ((hω.of_le (by simp)).comp
          (((rotAxis_contDiff k).of_le (by simp)).comp (contDiff_fst.neg.prodMk contDiff_snd))))
    have hsuppG : ∀ s x, R < ‖x‖ → G (s, x) = 0 := by
      intro s x hx
      have hnorm : R < ‖rotAxis k (-s) x‖ := by rwa [(rotAxis k (-s)).norm_map]
      simp [G, hsupp _ hnorm]
    have hδ_eq : ∀ x, HasDerivAt (fun s => G (s, x)) (isovorticalVariation omega η.eta x) 0 := by
      intro x
      have harg : HasDerivAt (fun s : ℝ => rotAxis k (-s) x) (-ThinTube.cross (e3 k) x) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => rotAxis k s x) (ThinTube.cross (e3 k) x) (-0) := by
          simpa using rotAxis_hasDerivAt_zero k x
        have h := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        simpa only [Function.comp_def, neg_smul, one_smul] using h
      have hω_arg : HasDerivAt (fun s : ℝ => omega (rotAxis k (-s) x))
          (-(fderiv ℝ omega x (ThinTube.cross (e3 k) x))) 0 := by
        have h := (hω.differentiable (by simp) (rotAxis k (-0) x)).hasFDerivAt.comp_hasDerivAt 0 harg
        simpa only [Function.comp_def, neg_zero, rotAxis_zero, map_neg] using h
      have hF : HasFDerivAt (fun q : ℝ × E => rotAxis k q.1 q.2)
          (fderiv ℝ (fun q : ℝ × E => rotAxis k q.1 q.2) (0, omega x)) (0, omega x) :=
        ((rotAxis_contDiff k).differentiable (by simp) (0, omega x)).hasFDerivAt
      have hF' : HasFDerivAt (fun q : ℝ × E => rotAxis k q.1 q.2)
          (fderiv ℝ (fun q : ℝ × E => rotAxis k q.1 q.2) (0, omega x)) (0, omega (rotAxis k (-0) x)) := by
        simpa only [neg_zero, rotAxis_zero] using hF
      have hpair : HasDerivAt (fun s : ℝ => (s, omega (rotAxis k (-s) x)))
          (1, -(fderiv ℝ omega x (ThinTube.cross (e3 k) x))) 0 :=
        (hasDerivAt_id' 0).prodMk hω_arg
      have hcomp : HasDerivAt (fun s : ℝ => G (s, x))
          (fderiv ℝ (fun q : ℝ × E => rotAxis k q.1 q.2) (0, omega x)
            (1, -(fderiv ℝ omega x (ThinTube.cross (e3 k) x)))) 0 := by
        simpa only [G, Function.comp_def] using hF'.comp_hasDerivAt 0 hpair
      have hdt : fderiv ℝ (fun q : ℝ × E => rotAxis k q.1 q.2) (0, omega x) (1, 0) =
          ThinTube.cross (e3 k) (omega x) := by
        have h1 : HasDerivAt (fun s : ℝ => rotAxis k s (omega x))
            (fderiv ℝ (fun q : ℝ × E => rotAxis k q.1 q.2) (0, omega x) (1, 0)) 0 := by
          simpa only [Function.comp_def] using
            hF.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (omega x)))
        exact h1.unique (rotAxis_hasDerivAt_zero k (omega x))
      have hdx : fderiv ℝ (fun q : ℝ × E => rotAxis k q.1 q.2) (0, omega x)
          (0, -(fderiv ℝ omega x (ThinTube.cross (e3 k) x))) =
          -(fderiv ℝ omega x (ThinTube.cross (e3 k) x)) := by
        have h1 : HasFDerivAt (fun v : E => rotAxis k 0 v)
            ((fderiv ℝ (fun q : ℝ × E => rotAxis k q.1 q.2) (0, omega x)).comp
              (ContinuousLinearMap.inr ℝ ℝ E)) (omega x) :=
          hF.comp (omega x) ((hasFDerivAt_const (0 : ℝ) (omega x)).prodMk (hasFDerivAt_id (omega x)))
        have h2 : HasFDerivAt (fun v : E => rotAxis k 0 v) (ContinuousLinearMap.id ℝ E) (omega x) := by
          simpa only [show (fun v : E => rotAxis k 0 v) = id from funext (rotAxis_zero k)] using
            hasFDerivAt_id (omega x)
        exact congrArg (fun L : E →L[ℝ] E => L (-(fderiv ℝ omega x (ThinTube.cross (e3 k) x))))
          (h1.unique h2)
      refine hcomp.congr_deriv ?_
      rw [show ((1 : ℝ), -(fderiv ℝ omega x (ThinTube.cross (e3 k) x))) =
            ((1 : ℝ), (0 : E)) + ((0 : ℝ), -(fderiv ℝ omega x (ThinTube.cross (e3 k) x))) by
          ext <;> simp, map_add, hdt, hdx]
      by_cases hx : ‖x‖ < R + 1
      · obtain ⟨hηx, hDηx⟩ := rotationCutoffVariation_eq_cross k hR hx
        simp [isovorticalVariation, η, hηx, hDηx, crossCLM_apply, sub_eq_add_neg]
      · have hball : (Metric.closedBall (0 : E) R)ᶜ ∈ 𝓝 x :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds
            (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith [not_lt.mp hx] : R < ‖x‖))
        have hωev : omega =ᶠ[𝓝 x] 0 := by
          filter_upwards [hball] with y hy
          exact hsupp y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        have hω0 : omega x = 0 := hωev.eq_of_nhds
        have hDω0 : fderiv ℝ omega x = 0 := by rw [hωev.fderiv_eq]; exact fderiv_const_apply (0 : E)
        simp only [isovorticalVariation, hω0, hDω0, zero_apply, map_zero,
          neg_zero, add_zero, sub_self]
        exact (crossCLM (e3 k)).map_zero
    let P := uniformTangentPath_of_contDiff hG hR hsuppG (isovorticalVariation_contDiff hω η).continuous hδ_eq
    have hconst : (fun s => kineticEnergy (P.path s)) = fun _ => kineticEnergy omega :=
      funext fun s => kineticEnergy_rotAxis hω.continuous hc k s
    have hderiv0 : HasDerivAt (fun s => kineticEnergy (P.path s)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 _
    have hderiv1 := kineticEnergy_hasDerivAt_of_uniformTangent P
    have hP0 : P.path 0 = omega := funext fun x => by
      simp [P, uniformTangentPath_of_contDiff, G, rotAxis_zero]
    rw [hP0] at hderiv1
    have hcross0 : biotSavartCrossEnergy omega (isovorticalVariation omega η.eta) = 0 :=
      hderiv1.unique hderiv0
    rw [biotSavartCrossEnergy_isovortical_eq hω hc hdiv η] at hcross0
    have hpt : (fun x => ⟪biotSavartVelocity omega x, ThinTube.cross (η.eta x) (omega x)⟫_ℝ) =
        fun x => -⟪e3 k, ThinTube.cross x (ThinTube.cross (biotSavartVelocity omega x) (omega x))⟫_ℝ := by
      funext x
      by_cases hx : ‖x‖ < R + 1
      · obtain ⟨hηx, _⟩ := rotationCutoffVariation_eq_cross k hR hx
        rw [hηx]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
        ring
      · have hω0 : omega x = 0 := hsupp x (by linarith [not_lt.mp hx])
        simp [hω0, show ThinTube.cross (η.eta x) (0 : E) = 0 from (crossCLM (η.eta x)).map_zero,
          show ThinTube.cross (biotSavartVelocity omega x) (0 : E) = 0 from
            (crossCLM (biotSavartVelocity omega x)).map_zero,
          show ThinTube.cross x (0 : E) = 0 from (crossCLM x).map_zero]
    rw [hpt, integral_neg] at hcross0
    have hcomm := (innerSL ℝ (e3 k)).integral_comp_comm hmom_int
    change (∫ x, ⟪e3 k, ThinTube.cross x (ThinTube.cross (biotSavartVelocity omega x) (omega x))⟫_ℝ) =
      ⟪e3 k, ∫ x, ThinTube.cross x (ThinTube.cross (biotSavartVelocity omega x) (omega x))⟫_ℝ at hcomm
    linarith
  ext k
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hcoord_zero k

/-! ### 2. Whole-space Euler vorticity class and exact conservation of `P_hd` and `J_hd` -/

/-- Explicit whole-space classical incompressible Euler vorticity class:
- `(u, p)` solves `IncompressibleEulerOn u p univ univ` with `C²` regularity;
- `omega : ℝ → E → E` is `C^∞` in space at each time, `C²` jointly in `(t, x)`,
  divergence-free, and **uniformly compactly supported in `closedBall 0 R`**
  (eliminating all spatial boundary terms at `‖x‖ = R`);
- `u(t, x) = biotSavartVelocity (omega t) x` everywhere on `ℝ × ℝ³`. -/
structure WholeSpaceEulerVorticityClass where
  u : ℝ × E → E
  p : ℝ × E → ℝ
  omega : ℝ → E → E
  R : ℝ
  hR : 0 < R
  euler : IncompressibleEulerOn u p univ univ
  u_smooth : ContDiff ℝ 2 u
  p_smooth : ContDiff ℝ 2 p
  omega_joint_smooth : ContDiff ℝ 2 (fun q : ℝ × E => omega q.1 q.2)
  omega_space_smooth : ∀ t, ContDiff ℝ ∞ (omega t)
  omega_support : ∀ t x, R < ‖x‖ → omega t x = 0
  omega_div_free : ∀ t x, rubanFiniteCore_div_x (omega t) x = 0
  u_eq_biotSavart : ∀ t x, u (t, x) = biotSavartVelocity (omega t) x

private theorem hasCompactSupport_of_ball {f : E → E} {R : ℝ}
    (hsupp : ∀ x, R < ‖x‖ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun x hx => by
    rw [mem_closedBall_zero_iff]; by_contra h; exact hx (hsupp x (lt_of_not_ge h))

theorem WholeSpaceEulerVorticityClass.omega_hasCompactSupport
    (S : WholeSpaceEulerVorticityClass) (t : ℝ) : HasCompactSupport (S.omega t) :=
  hasCompactSupport_of_ball (S.omega_support t)

theorem WholeSpaceEulerVorticityClass.spatialCurl_u_eq_omega
    (S : WholeSpaceEulerVorticityClass) (t : ℝ) (x : E) :
    spatialCurl (fun y => S.u (t, y)) x = S.omega t x := by
  have hu : (fun y => S.u (t, y)) = biotSavartVelocity (S.omega t) :=
    funext (S.u_eq_biotSavart t)
  rw [hu]
  obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords ((S.omega_space_smooth t).of_le (by simp))
    (S.omega_hasCompactSupport t)
    (fun y => fderiv_trace_coords_of_div_x ((S.omega_space_smooth t).differentiable (by simp) y)
      (S.omega_div_free t y)) x
  ext i
  rcases finThree i with rfl | rfl | rfl
  · rw [(spatialCurl_coords (biotSavartVelocity (S.omega t)) x).1]; exact h0
  · rw [(spatialCurl_coords (biotSavartVelocity (S.omega t)) x).2.1]; exact h1
  · rw [(spatialCurl_coords (biotSavartVelocity (S.omega t)) x).2.2]; exact h2

/-- **Helmholtz vorticity transport equation derived directly from `IncompressibleEulerOn`:**
At every `(t, x) ∈ ℝ × ℝ³`, `∂_t ω(t, x) = curl(u(t, ·) × ω(t, ·))(x)`. -/
theorem WholeSpaceEulerVorticityClass.helmholtz_vorticity_eq
    (S : WholeSpaceEulerVorticityClass) (t : ℝ) (x : E) :
    HasDerivAt (fun s => S.omega s x)
      (spatialCurl (fun y => ThinTube.cross (S.u (t, y)) (S.omega t y)) x) t := by
  -- Express `∂_t u + ∇(½‖u‖² + p) + ω × u = 0` at time `t`, then apply `spatialCurl`
  have hu_t : ContDiff ℝ ∞ (fun y => S.u (t, y)) := by
    rw [show (fun y => S.u (t, y)) = biotSavartVelocity (S.omega t) from funext (S.u_eq_biotSavart t)]
    exact biotSavartVelocity_contDiff (S.omega_space_smooth t) (S.omega_hasCompactSupport t)
  -- Pointwise Lamb + momentum identity: for every y and w,
  -- ⟪∂_t u(t, y) + ω(t, y) × u(t, y), w⟫ = -fderiv_y (p(t, ·) + ½‖u(t, ·)‖²) y w
  let ut : E → E := fun y => fderiv ℝ S.u (t, y) (1, 0)
  have hut_cd : ContDiff ℝ 1 ut :=
    ((S.u_smooth.fderiv_right (m := 1) (by norm_num)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  let F : E → E := fun y => ut y + ThinTube.cross (S.omega t y) (S.u (t, y))
  have hF_cd : ContDiff ℝ 1 F :=
    hut_cd.add ((crossCLM.contDiff.comp ((S.omega_space_smooth t).of_le (by simp))).clm_apply
      (hu_t.of_le (by simp)))
  let Φ : E → ℝ := fun y => -(S.p (t, y) + (1 / 2 : ℝ) * ‖S.u (t, y)‖ ^ 2)
  have hΦ_cd : ContDiff ℝ 2 Φ := by
    have hp_t : ContDiff ℝ 2 (fun y => S.p (t, y)) :=
      S.p_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hn_t : ContDiff ℝ 2 (fun y => ‖S.u (t, y)‖ ^ 2) := by
      rw [show (fun y => ‖S.u (t, y)‖ ^ 2) = fun y => ⟪S.u (t, y), S.u (t, y)⟫_ℝ from
        funext fun y => (real_inner_self_eq_norm_sq _).symm]
      exact (hu_t.of_le (by simp)).inner ℝ (hu_t.of_le (by simp))
    exact (hp_t.add (contDiff_const.mul hn_t)).neg
  have hF_grad : ∀ y w, fderiv ℝ Φ y w = ⟪F y, w⟫_ℝ := by
    intro y w
    have hmom := S.euler.momentum t (mem_univ t) y (mem_univ y) w
    -- Split fderiv u (t, y) (1, u(t,y)) = ut y + D_x u(t, y) (u(t, y))
    have hsplit : fderiv ℝ S.u (t, y) (1, S.u (t, y)) =
        ut y + fderiv ℝ (fun z => S.u (t, z)) y (S.u (t, y)) := by
      have hlin : ((1 : ℝ), S.u (t, y)) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), S.u (t, y)) := by
        ext <;> simp
      have hsp : HasFDerivAt (fun z => S.u (t, z))
          ((fderiv ℝ S.u (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
        (S.u_smooth.differentiable (by norm_num) (t, y)).hasFDerivAt.comp y
          ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
      rw [hlin, map_add, hsp.fderiv]; rfl
    have hD_pt : HasFDerivAt (fun z => S.p (t, z))
        ((fderiv ℝ S.p (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      (S.p_smooth.differentiable (by norm_num) (t, y)).hasFDerivAt.comp y
        ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    have hD_ke : HasFDerivAt (fun z => (1 / 2 : ℝ) * ‖S.u (t, z)‖ ^ 2)
        ((innerSL ℝ (S.u (t, y))).comp (fderiv ℝ (fun z => S.u (t, z)) y)) y := by
      have hdu := (hu_t.differentiable (by simp) y).hasFDerivAt
      have hsq : HasFDerivAt (fun z => ‖S.u (t, z)‖ ^ 2)
          ((2 : ℝ) • ((innerSL ℝ (S.u (t, y))).comp (fderiv ℝ (fun z => S.u (t, z)) y))) y := by
        rw [show (fun z => ‖S.u (t, z)‖ ^ 2) = fun z => ⟪S.u (t, z), S.u (t, z)⟫_ℝ from
          funext fun z => (real_inner_self_eq_norm_sq _).symm]
        refine (hdu.inner ℝ hdu).congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
          ContinuousLinearMap.prod_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul, real_inner_comm (fderiv ℝ (fun z => S.u (t, z)) y v)]
        ring
      refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [smul_smul]
    have hΦ_der : HasFDerivAt Φ
        (-(fderiv ℝ S.p (t, y) ∘SL ContinuousLinearMap.inr ℝ ℝ E +
          (innerSL ℝ (S.u (t, y))) ∘SL fderiv ℝ (fun z => S.u (t, z)) y)) y :=
      (hD_pt.add hD_ke).neg
    have hLamb : ⟪fderiv ℝ (fun z => S.u (t, z)) y (S.u (t, y)), w⟫_ℝ -
        ⟪fderiv ℝ (fun z => S.u (t, z)) y w, S.u (t, y)⟫_ℝ =
        ⟪ThinTube.cross (S.omega t y) (S.u (t, y)), w⟫_ℝ := by
      have h0 := (spatialCurl_coords (fun z => S.u (t, z)) y).1
      have h1 := (spatialCurl_coords (fun z => S.u (t, z)) y).2.1
      have h2 := (spatialCurl_coords (fun z => S.u (t, z)) y).2.2
      rw [S.spatialCurl_u_eq_omega t y] at h0 h1 h2
      have hfd (v : E) (i : Fin 3) := fderiv_expand (fun z => S.u (t, z)) y v i
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three,
        cross_apply_zero, cross_apply_one, cross_apply_two, h0, h1, h2]
      rw [hfd (S.u (t, y)) 0, hfd (S.u (t, y)) 1, hfd (S.u (t, y)) 2,
        hfd w 0, hfd w 1, hfd w 2]
      ring
    rw [hsplit, inner_add_left] at hmom
    rw [hΦ_der.fderiv]
    simp only [neg_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, innerSL_apply_apply]
    change -(fderiv ℝ S.p (t, y) (0, w) + ⟪S.u (t, y), fderiv ℝ (fun z => S.u (t, z)) y w⟫_ℝ) =
      ⟪ut y + ThinTube.cross (S.omega t y) (S.u (t, y)), w⟫_ℝ
    rw [inner_add_left, real_inner_comm (fderiv ℝ (fun z => S.u (t, z)) y w) (S.u (t, y))]
    linarith
  -- Since `F = ∇Φ` with `Φ ∈ C²`, `spatialCurl F x = 0`
  have hcurlF : spatialCurl F x = 0 := by
    have hDF (a b : Fin 3) : fderiv ℝ F x (e3 a) b = fderiv ℝ F x (e3 b) a := by
      have hΦ_eq : fderiv ℝ Φ = fun y => innerSL ℝ (F y) :=
        funext fun y => ContinuousLinearMap.ext fun w => hF_grad y w
      have hsym := (hΦ_cd.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (e3 a) (e3 b)
      have hD_α : fderiv ℝ (fun y => innerSL ℝ (F y)) x =
          (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (fderiv ℝ F x) :=
        ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x
          (hF_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [hΦ_eq, hD_α] at hsym
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hsym
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right] using hsym
    ext i
    rcases finThree i with rfl | rfl | rfl
    · rw [(spatialCurl_coords F x).1, hDF 1 2, sub_self]; rfl
    · rw [(spatialCurl_coords F x).2.1, hDF 2 0, sub_self]; rfl
    · rw [(spatialCurl_coords F x).2.2, hDF 0 1, sub_self]; rfl
  -- Commute `∂_t` and `spatialCurl` on `u` using `u ∈ C²`
  have hdt_curl : HasDerivAt (fun s => spatialCurl (fun y => S.u (s, y)) x) (spatialCurl ut x) t := by
    have hmix (j : Fin 3) : HasDerivAt (fun s => fderiv ℝ (fun y => S.u (s, y)) x (e3 j))
        (fderiv ℝ ut x (e3 j)) t := by
      have hsp (s : ℝ) : fderiv ℝ (fun y => S.u (s, y)) x (e3 j) = fderiv ℝ S.u (s, x) (0, e3 j) := by
        have h : HasFDerivAt (fun y => S.u (s, y))
            ((fderiv ℝ S.u (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
          (S.u_smooth.differentiable (by norm_num) (s, x)).hasFDerivAt.comp x
            ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
        rw [h.fderiv]; rfl
      simp_rw [hsp]
      have hDu_cd : ContDiff ℝ 1 (fderiv ℝ S.u) := S.u_smooth.fderiv_right (m := 1) (by norm_num)
      have h1 : HasDerivAt (fun s => fderiv ℝ S.u (s, x) (0, e3 j))
          (fderiv ℝ (fderiv ℝ S.u) (t, x) (1, 0) (0, e3 j)) t := by
        have h := ((hDu_cd.differentiable one_ne_zero (t, x)).hasFDerivAt.clm_apply
          (hasFDerivAt_const ((0 : ℝ), e3 j) (t, x))).comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
        simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
          zero_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add] using h
      have h2 : fderiv ℝ ut x (e3 j) = fderiv ℝ (fderiv ℝ S.u) (t, x) (0, e3 j) (1, 0) := by
        have h := (((hDu_cd.differentiable one_ne_zero (t, x)).hasFDerivAt.clm_apply
          (hasFDerivAt_const ((1 : ℝ), (0 : E)) (t, x))).comp x
          ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
        change fderiv ℝ ut x = _ at h
        rw [h]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          zero_apply, ContinuousLinearMap.id_apply, add_apply,
          ContinuousLinearMap.flip_apply, map_zero, zero_add]
      have hsym := (S.u_smooth.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp)
        ((1 : ℝ), (0 : E)) ((0 : ℝ), e3 j)
      rwa [h2, ← hsym]
    have hpi : HasDerivAt (fun s => (spatialCurl (fun y => S.u (s, y)) x).ofLp)
        (spatialCurl ut x).ofLp t := by
      rw [hasDerivAt_pi]
      intro i
      rcases finThree i with rfl | rfl | rfl
      · simp_rw [(spatialCurl_coords _ x).1]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivAt t (hmix 1)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivAt t (hmix 2))
      · simp_rw [(spatialCurl_coords _ x).2.1]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hmix 2)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivAt t (hmix 0))
      · simp_rw [(spatialCurl_coords _ x).2.2]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivAt t (hmix 0)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hmix 1))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hfun_eq : (fun s => spatialCurl (fun y => S.u (s, y)) x) = fun s => S.omega s x :=
    funext fun s => S.spatialCurl_u_eq_omega s x
  rw [hfun_eq] at hdt_curl
  refine hdt_curl.congr_deriv ?_
  -- `spatialCurl ut x + spatialCurl (ω × u) x = spatialCurl F x = 0`, so `spatialCurl ut x = spatialCurl (u × ω) x`
  have hadd : spatialCurl F x = spatialCurl ut x +
      spatialCurl (fun y => ThinTube.cross (S.omega t y) (S.u (t, y))) x := by
    have hfd : fderiv ℝ F x = fderiv ℝ ut x +
        fderiv ℝ (fun y => ThinTube.cross (S.omega t y) (S.u (t, y))) x :=
      fderiv_add (hut_cd.differentiable one_ne_zero x)
        (((crossCLM.contDiff.comp ((S.omega_space_smooth t).of_le (by simp))).clm_apply
          (hu_t.of_le (by simp))).differentiable one_ne_zero x)
    ext i
    rcases finThree i with rfl | rfl | rfl <;>
      simp [(spatialCurl_coords _ x).1, (spatialCurl_coords _ x).2.1, (spatialCurl_coords _ x).2.2,
        hfd] <;> ring
  have hneg : spatialCurl (fun y => ThinTube.cross (S.u (t, y)) (S.omega t y)) x =
      -spatialCurl (fun y => ThinTube.cross (S.omega t y) (S.u (t, y))) x := by
    have hfun : (fun y => ThinTube.cross (S.u (t, y)) (S.omega t y)) =
        -(fun y => ThinTube.cross (S.omega t y) (S.u (t, y))) :=
      funext fun y => cross_anticomm _ _
    rw [hfun]
    ext i
    rcases finThree i with rfl | rfl | rfl <;>
      simp [(spatialCurl_coords _ x).1, (spatialCurl_coords _ x).2.1, (spatialCurl_coords _ x).2.2,
        fderiv_neg] <;> ring
  rw [hneg]
  exact eq_neg_of_add_eq_zero_left (hadd.symm.trans hcurlF)

private theorem linearImpulse_of_curl_compact {q : E → E}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    hydrodynamicImpulse (spatialCurl q) = ∫ x, q x := by
  have hcq : Integrable q := hq.continuous.integrable_of_hasCompactSupport hc
  have hmom := integrable_hydrodynamicImpulseDensity (spatialCurl_contDiff hq).continuous
    (spatialCurl_hasCompactSupport hc)
  ext k
  -- Use `integral_inner_spatialCurl_eq` against `v(x) = (1/2) (e3 k × x)` whose curl is `e3 k`!
  let v : E → E := fun x => (1 / 2 : ℝ) • ThinTube.cross (e3 k) x
  have hv : ContDiff ℝ 1 v := (crossCLM (e3 k)).contDiff.const_smul (1 / 2 : ℝ)
  have hcurl_v : ∀ x, spatialCurl v x = e3 k := by
    intro x
    have hfd (w : E) : fderiv ℝ v x w = (1 / 2 : ℝ) • ThinTube.cross (e3 k) w := by
      have h : HasFDerivAt v ((1 / 2 : ℝ) • crossCLM (e3 k)) x :=
        ((1 / 2 : ℝ) • crossCLM (e3 k)).hasFDerivAt
      rw [h.fderiv]; rfl
    ext i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
      simp only [(spatialCurl_coords v x).1, (spatialCurl_coords v x).2.1,
        (spatialCurl_coords v x).2.2, hfd, PiLp.smul_apply, smul_eq_mul,
        cross_apply_zero, cross_apply_one, cross_apply_two, EuclideanSpace.basisFun_apply] <;>
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hibp := integral_inner_spatialCurl_eq hv (hq.of_le (by simp)) hc
  simp_rw [hcurl_v] at hibp
  have hL : (∫ x, ⟪e3 k, q x⟫_ℝ) = (∫ x, q x) k := by
    change (∫ x, (innerSL ℝ (e3 k)) (q x)) = _
    rw [(innerSL ℝ (e3 k)).integral_comp_comm hcq]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hR : (∫ x, ⟪v x, spatialCurl q x⟫_ℝ) = hydrodynamicImpulse (spatialCurl q) k := by
    have hpt : (fun x => ⟪v x, spatialCurl q x⟫_ℝ) =
        fun x => (1 / 2 : ℝ) * ⟪e3 k, ThinTube.cross x (spatialCurl q x)⟫_ℝ := by
      funext x
      change ⟪(1 / 2 : ℝ) • ThinTube.cross (e3 k) x, spatialCurl q x⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_comm, inner_cross_cycle]
    rw [hpt, integral_const_mul]
    change (1 / 2 : ℝ) * (∫ x, (innerSL ℝ (e3 k)) (ThinTube.cross x (spatialCurl q x))) = _
    rw [(innerSL ℝ (e3 k)).integral_comp_comm hmom]
    simp [hydrodynamicImpulse, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  linarith

private theorem angularImpulse_of_curl_compact {q : E → E}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    VariationalEulerBridge.hydrodynamicAngularImpulse (spatialCurl q) =
      ∫ x, ThinTube.cross x (q x) := by
  have hη_c : Continuous (spatialCurl q) := (spatialCurl_contDiff hq).continuous
  have hη_s : HasCompactSupport (spatialCurl q) := spatialCurl_hasCompactSupport hc
  have hqmom := integrable_hydrodynamicImpulseDensity hq.continuous hc
  have hδmom := integrable_hydrodynamicAngularImpulseDensity hη_c hη_s
  ext k
  -- Use `integral_inner_spatialCurl_eq` against `v(x) = -(1/2) ‖x‖² • e3 k` whose curl is `e3 k × x`!
  let v : E → E := fun x => (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • e3 k
  have hv : ContDiff ℝ 1 v := by
    have hn : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := by
      rw [show (fun x : E => ‖x‖ ^ 2) = fun x => ⟪x, x⟫_ℝ from
        funext fun x => (real_inner_self_eq_norm_sq x).symm]
      exact contDiff_id.inner ℝ contDiff_id
    exact (contDiff_const.mul hn).smul contDiff_const
  have hcurl_v : ∀ x, spatialCurl v x = ThinTube.cross (e3 k) x := by
    intro x
    have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      rw [show (fun z : E => ‖z‖ ^ 2) = fun z => ⟪z, z⟫_ℝ from
        funext fun z => (real_inner_self_eq_norm_sq z).symm]
      refine h.congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
        smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm w x]
      ring
    have hfd (w : E) : fderiv ℝ v x w = (-⟪x, w⟫_ℝ) • e3 k := by
      rw [((hn.const_mul (-(1 / 2 : ℝ))).smul_const (e3 k)).fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      congr 1; ring
    ext i
    rcases finThree k with rfl | rfl | rfl <;> rcases finThree i with rfl | rfl | rfl <;>
      simp only [(spatialCurl_coords v x).1, (spatialCurl_coords v x).2.1,
        (spatialCurl_coords v x).2.2, hfd, PiLp.smul_apply, smul_eq_mul,
        cross_apply_zero, cross_apply_one, cross_apply_two, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right] <;>
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hibp := integral_inner_spatialCurl_eq hv (hq.of_le (by simp)) hc
  simp_rw [hcurl_v] at hibp
  have hL : (∫ x, ⟪ThinTube.cross (e3 k) x, q x⟫_ℝ) = (∫ x, ThinTube.cross x (q x)) k := by
    have hpt : (fun x => ⟪ThinTube.cross (e3 k) x, q x⟫_ℝ) =
        fun x => ⟪e3 k, ThinTube.cross x (q x)⟫_ℝ := funext fun x => by
      rw [real_inner_comm, inner_cross_cycle]
    rw [hpt]
    change (∫ x, (innerSL ℝ (e3 k)) (ThinTube.cross x (q x))) = _
    rw [(innerSL ℝ (e3 k)).integral_comp_comm hqmom]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hR : (∫ x, ⟪v x, spatialCurl q x⟫_ℝ) =
      VariationalEulerBridge.hydrodynamicAngularImpulse (spatialCurl q) k := by
    have hpt : (fun x => ⟪v x, spatialCurl q x⟫_ℝ) =
        fun x => (-(1 / 2 : ℝ)) * ⟪e3 k, ‖x‖ ^ 2 • spatialCurl q x⟫_ℝ := by
      funext x
      change ⟪(-(1 / 2 : ℝ) * ‖x‖ ^ 2) • e3 k, spatialCurl q x⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hpt, integral_const_mul]
    change (-(1 / 2 : ℝ)) * (∫ x, (innerSL ℝ (e3 k)) (‖x‖ ^ 2 • spatialCurl q x)) = _
    rw [(innerSL ℝ (e3 k)).integral_comp_comm hδmom]
    simp [VariationalEulerBridge.hydrodynamicAngularImpulse, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  linarith

/-- **Story 04 Part 1a — Exact conservation of hydrodynamic linear impulse `P_hd`:**
For every whole-space classical Euler vorticity flow `S : WholeSpaceEulerVorticityClass`,
`d/dt P_hd(ω(t)) = 0` everywhere and `P_hd(ω(t)) = P_hd(ω(0))` for all `t ∈ ℝ`. -/
theorem WholeSpaceEulerVorticityClass.hydrodynamicImpulse_hasDerivAt_zero
    (S : WholeSpaceEulerVorticityClass) (t : ℝ) :
    HasDerivAt (fun s => hydrodynamicImpulse (S.omega s)) 0 t := by
  let q : E → E := fun y => ThinTube.cross (biotSavartVelocity (S.omega t) y) (S.omega t y)
  have hq_cd : ContDiff ℝ ∞ q :=
    (crossCLM.contDiff.comp (biotSavartVelocity_contDiff (S.omega_space_smooth t)
      (S.omega_hasCompactSupport t))).clm_apply (S.omega_space_smooth t)
  have hq_cs : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact (S.omega_hasCompactSupport t) fun y hy =>
      subset_tsupport (S.omega t) fun h0 => hy (by change crossCLM _ _ = 0; rw [h0, map_zero])
  let G : ℝ × E → E := fun r => S.omega (t + r.1) r.2
  have hG : ContDiff ℝ 1 G :=
    (S.omega_joint_smooth.of_le (by norm_num)).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have hδ_eq : ∀ x, HasDerivAt (fun s => G (s, x)) (spatialCurl q x) 0 := by
    intro x
    have ht0 : HasDerivAt (fun s => S.omega s x) (spatialCurl q x) (t + 0) := by
      have hqu : (fun y => ThinTube.cross (S.u (t, y)) (S.omega t y)) = q :=
        funext fun y => by simp [q, S.u_eq_biotSavart t y]
      simpa only [add_zero, hqu] using S.helmholtz_vorticity_eq t x
    have h := ht0.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add t)
    simpa only [G, Function.comp_def, one_smul] using h
  let P := uniformTangentPath_of_contDiff hG S.hR (fun s x hx => S.omega_support (t + s) x hx)
    (spatialCurl_contDiff hq_cd).continuous hδ_eq
  have hd0 := hydrodynamicImpulse_hasDerivAt_of_uniformTangent P
  have hval : hydrodynamicImpulse (spatialCurl q) = 0 := by
    rw [linearImpulse_of_curl_compact hq_cd hq_cs]
    exact biotSavart_integral_cross_eq_zero (S.omega_space_smooth t)
      (S.omega_hasCompactSupport t) (S.omega_div_free t)
  rw [show P.δ = spatialCurl q from rfl, hval] at hd0
  let shift (x : ℝ) : ℝ := x - t
  have hsub : HasDerivAt shift 1 t := (hasDerivAt_id' t).sub_const t
  have hd0' : HasDerivAt (fun s => hydrodynamicImpulse (P.path s)) 0 (shift t) := by
    simpa only [shift, sub_self] using hd0
  have hshift := hd0'.scomp t hsub
  simpa only [P, uniformTangentPath_of_contDiff, G, shift, Function.comp_def,
    add_sub_cancel, smul_zero] using hshift

theorem WholeSpaceEulerVorticityClass.hydrodynamicImpulse_conserved
    (S : WholeSpaceEulerVorticityClass) (t : ℝ) :
    hydrodynamicImpulse (S.omega t) = hydrodynamicImpulse (S.omega 0) :=
  is_const_of_deriv_eq_zero (fun s => (S.hydrodynamicImpulse_hasDerivAt_zero s).differentiableAt)
    (fun s => (S.hydrodynamicImpulse_hasDerivAt_zero s).deriv) t 0

/-- **Story 04 Part 1b — Exact conservation of hydrodynamic angular impulse `J_hd`:**
For every whole-space classical Euler vorticity flow `S : WholeSpaceEulerVorticityClass`,
`d/dt J_hd(ω(t)) = 0` everywhere and `J_hd(ω(t)) = J_hd(ω(0))` for all `t ∈ ℝ`. -/
theorem WholeSpaceEulerVorticityClass.hydrodynamicAngularImpulse_hasDerivAt_zero
    (S : WholeSpaceEulerVorticityClass) (t : ℝ) :
    HasDerivAt (fun s => VariationalEulerBridge.hydrodynamicAngularImpulse (S.omega s)) 0 t := by
  let q : E → E := fun y => ThinTube.cross (biotSavartVelocity (S.omega t) y) (S.omega t y)
  have hq_cd : ContDiff ℝ ∞ q :=
    (crossCLM.contDiff.comp (biotSavartVelocity_contDiff (S.omega_space_smooth t)
      (S.omega_hasCompactSupport t))).clm_apply (S.omega_space_smooth t)
  have hq_cs : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact (S.omega_hasCompactSupport t) fun y hy =>
      subset_tsupport (S.omega t) fun h0 => hy (by change crossCLM _ _ = 0; rw [h0, map_zero])
  let G : ℝ × E → E := fun r => S.omega (t + r.1) r.2
  have hG : ContDiff ℝ 1 G :=
    (S.omega_joint_smooth.of_le (by norm_num)).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have hδ_eq : ∀ x, HasDerivAt (fun s => G (s, x)) (spatialCurl q x) 0 := by
    intro x
    have ht0 : HasDerivAt (fun s => S.omega s x) (spatialCurl q x) (t + 0) := by
      have hqu : (fun y => ThinTube.cross (S.u (t, y)) (S.omega t y)) = q :=
        funext fun y => by simp [q, S.u_eq_biotSavart t y]
      simpa only [add_zero, hqu] using S.helmholtz_vorticity_eq t x
    have h := ht0.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add t)
    simpa only [G, Function.comp_def, one_smul] using h
  let P := uniformTangentPath_of_contDiff hG S.hR (fun s x hx => S.omega_support (t + s) x hx)
    (spatialCurl_contDiff hq_cd).continuous hδ_eq
  have hd0 := hydrodynamicAngularImpulse_hasDerivAt_of_uniformTangent P
  have hval : VariationalEulerBridge.hydrodynamicAngularImpulse (spatialCurl q) = 0 := by
    rw [angularImpulse_of_curl_compact hq_cd hq_cs]
    exact biotSavart_integral_cross_moment_eq_zero (S.omega_space_smooth t)
      (S.omega_hasCompactSupport t) (S.omega_div_free t)
  rw [show P.δ = spatialCurl q from rfl, hval] at hd0
  let shift (x : ℝ) : ℝ := x - t
  have hsub : HasDerivAt shift 1 t := (hasDerivAt_id' t).sub_const t
  have hd0' : HasDerivAt (fun s => VariationalEulerBridge.hydrodynamicAngularImpulse (P.path s)) 0
      (shift t) := by
    simpa only [shift, sub_self] using hd0
  have hshift := hd0'.scomp t hsub
  simpa only [P, uniformTangentPath_of_contDiff, G, shift, Function.comp_def,
    add_sub_cancel, smul_zero] using hshift

theorem WholeSpaceEulerVorticityClass.hydrodynamicAngularImpulse_conserved
    (S : WholeSpaceEulerVorticityClass) (t : ℝ) :
    VariationalEulerBridge.hydrodynamicAngularImpulse (S.omega t) =
      VariationalEulerBridge.hydrodynamicAngularImpulse (S.omega 0) :=
  is_const_of_deriv_eq_zero
    (fun s => (S.hydrodynamicAngularImpulse_hasDerivAt_zero s).differentiableAt)
    (fun s => (S.hydrodynamicAngularImpulse_hasDerivAt_zero s).deriv) t 0

/-- **Story 04 Part 1c — Decay barrier separating vorticity moments from absolute velocity moments:**
Although compactly supported solenoidal vorticity yields `O(‖x‖⁻³)` velocity decay
(`norm_biotSavartVelocity_le_cube`) and finite, conserved `P_hd` and `J_hd`, the
inverse-cube envelope `((1 + ‖x‖) ^ 3)⁻¹` is **not** integrable on `ℝ³`, proving that
strictly stronger decay (`(1 + ‖x‖)⁻⁴` for `∫ v`, `(1 + ‖x‖)⁻⁵` for `∫ x × v`) is
required before using absolute velocity moments. -/
theorem not_integrable_inv_one_add_norm_cube :
    ¬ Integrable (fun x : E => ((1 + ‖x‖) ^ 3)⁻¹) volume := by
  intro hint
  -- Compare with pairwise disjoint dyadic cubes Q_n = [2^n, 2^(n+1)) × [0, 2^n) × [0, 2^n)
  let Q (n : ℕ) : Set E :=
    WithLp.ofLp ⁻¹'
      Set.pi Set.univ ![Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), Ico 0 ((2 : ℝ) ^ n), Ico 0 ((2 : ℝ) ^ n)]
  have hmp : MeasurePreserving (WithLp.ofLp : E → Fin 3 → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hQ_meas (n : ℕ) : MeasurableSet (Q n) :=
    (MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ico).preimage
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable
  have hQ_vol (n : ℕ) : volume (Q n) = ENNReal.ofReal (((2 : ℝ) ^ n) ^ 3) := by
    rw [show volume (Q n) = volume (Set.pi Set.univ
        ![Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), Ico 0 ((2 : ℝ) ^ n), Ico 0 ((2 : ℝ) ^ n)]) from
      hmp.measure_preimage (MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ico).nullMeasurableSet]
    rw [MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.volume_Ico, sub_zero]
    have h2 : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by ring
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hQ_disj : Pairwise (fun m n => Disjoint (Q m) (Q n)) := by
    intro m n hne
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hm0 : x 0 ∈ Ico ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) := hxm 0 (mem_univ 0)
    have hn0 : x 0 ∈ Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := hxn 0 (mem_univ 0)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [hm0.2, hn0.1]
    · have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith [hn0.2, hm0.1]
  have hQ_int (n : ℕ) : (1 / 125 : ℝ) ≤ ∫ x in Q n, ((1 + ‖x‖) ^ 3)⁻¹ := by
    have hpt : ∀ x ∈ Q n, ((5 * (2 : ℝ) ^ n) ^ 3)⁻¹ ≤ ((1 + ‖x‖) ^ 3)⁻¹ := by
      intro x hx
      have h0 : x 0 ∈ Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := hx 0 (mem_univ 0)
      have h1 : x 1 ∈ Ico (0 : ℝ) ((2 : ℝ) ^ n) := hx 1 (mem_univ 1)
      have h2 : x 2 ∈ Ico (0 : ℝ) ((2 : ℝ) ^ n) := hx 2 (mem_univ 2)
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hnorm : ‖x‖ ≤ 4 * (2 : ℝ) ^ n := by
        have hsq : ‖x‖ ^ 2 ≤ (4 * (2 : ℝ) ^ n) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          have h0_sq : x 0 ^ 2 ≤ (2 * (2 : ℝ) ^ n) ^ 2 := by
            have : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
            nlinarith [h0.1, h0.2]
          have h1_sq : x 1 ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by nlinarith [h1.1, h1.2]
          have h2_sq : x 2 ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by nlinarith [h2.1, h2.2]
          nlinarith
        nlinarith [norm_nonneg x]
      have hle : 1 + ‖x‖ ≤ 5 * (2 : ℝ) ^ n := by linarith
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 3)
    have hconst_int : IntegrableOn (fun _ : E => ((5 * (2 : ℝ) ^ n) ^ 3)⁻¹) (Q n) volume :=
      integrableOn_const (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on hconst_int hint.integrableOn (hQ_meas n) hpt
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hQ_vol,
      ENNReal.toReal_ofReal (by positivity)] at hmono
    have heq : ((2 : ℝ) ^ n) ^ 3 * ((5 * (2 : ℝ) ^ n) ^ 3)⁻¹ = 1 / 125 := by
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  -- Sum over N disjoint cubes to contradict finiteness of `∫ x, ((1 + ‖x‖) ^ 3)⁻¹`
  have hsum_le (N : ℕ) : (N : ℝ) * (1 / 125) ≤ ∫ x : E, ((1 + ‖x‖) ^ 3)⁻¹ := by
    have hU : (∑ n ∈ Finset.range N, ∫ x in Q n, ((1 + ‖x‖) ^ 3)⁻¹) =
        ∫ x in ⋃ n ∈ Finset.range N, Q n, ((1 + ‖x‖) ^ 3)⁻¹ :=
      (integral_biUnion_finset (Finset.range N) (fun n _ => hQ_meas n)
        (fun m _ n _ hne => hQ_disj hne) (fun n _ => hint.integrableOn)).symm
    have hle_all : (∫ x in ⋃ n ∈ Finset.range N, Q n, ((1 + ‖x‖) ^ 3)⁻¹) ≤
        ∫ x : E, ((1 + ‖x‖) ^ 3)⁻¹ :=
      setIntegral_le_integral hint (ae_of_all _ fun _ => by positivity)
    have hlb : (N : ℝ) * (1 / 125) ≤ ∑ n ∈ Finset.range N, ∫ x in Q n, ((1 + ‖x‖) ^ 3)⁻¹ := by
      calc (N : ℝ) * (1 / 125) = ∑ _n ∈ Finset.range N, (1 / 125 : ℝ) := by simp
        _ ≤ ∑ n ∈ Finset.range N, ∫ x in Q n, ((1 + ‖x‖) ^ 3)⁻¹ :=
          Finset.sum_le_sum fun n _ => hQ_int n
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (125 * ∫ x : E, ((1 + ‖x‖) ^ 3)⁻¹)
  linarith [hsum_le N]

/-! ### 3. KKS Symplectic Reduction: Full Kernel, Quotient Descent, Non-Degeneracy & Closedness -/

@[ext]
theorem SolenoidalVariation.ext {η₁ η₂ : SolenoidalVariation} (h : η₁.eta = η₂.eta) :
    η₁ = η₂ := by
  cases η₁; cases η₂; congr

private theorem div_x_zero (y : E) : rubanFiniteCore_div_x (0 : E → E) y = 0 := by
  unfold rubanFiniteCore_div_x
  rw [show fderiv ℝ (0 : E → E) y = 0 from fderiv_const_apply (0 : E)]
  simp

private theorem div_x_add {f g : E → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : E) :
    rubanFiniteCore_div_x (f + g) y = rubanFiniteCore_div_x f y + rubanFiniteCore_div_x g y := by
  unfold rubanFiniteCore_div_x
  rw [fderiv_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  simp [map_add]

private theorem div_x_neg {f : E → E} (y : E) :
    rubanFiniteCore_div_x (-f) y = -rubanFiniteCore_div_x f y := by
  unfold rubanFiniteCore_div_x
  rw [fderiv_neg]
  simp [map_neg]

private theorem div_x_smul {f : E → E} (hf : ContDiff ℝ ∞ f) (c : ℝ) (y : E) :
    rubanFiniteCore_div_x (c • f) y = c * rubanFiniteCore_div_x f y := by
  unfold rubanFiniteCore_div_x
  rw [fderiv_const_smul (hf.differentiable (by simp) y)]
  simp [map_smul]

instance : Zero SolenoidalVariation where
  zero := ⟨0, contDiff_const, HasCompactSupport.zero, div_x_zero⟩

instance : Add SolenoidalVariation where
  add η₁ η₂ :=
    ⟨η₁.eta + η₂.eta, η₁.smooth.add η₂.smooth, η₁.compactSupport.add η₂.compactSupport,
      fun y => by rw [div_x_add η₁.smooth η₂.smooth y, η₁.div_free y, η₂.div_free y, add_zero]⟩

instance : Neg SolenoidalVariation where
  neg η :=
    ⟨-η.eta, η.smooth.neg, η.compactSupport.neg,
      fun y => by rw [div_x_neg y, η.div_free y, neg_zero]⟩

instance : Sub SolenoidalVariation where
  sub η₁ η₂ := η₁ + -η₂

instance : SMul ℝ SolenoidalVariation where
  smul c η :=
    ⟨c • η.eta, η.smooth.const_smul c, η.compactSupport.smul_left,
      fun y => by rw [div_x_smul η.smooth c y, η.div_free y, mul_zero]⟩

instance : AddCommGroup SolenoidalVariation where
  add_assoc a b c := SolenoidalVariation.ext (add_assoc a.eta b.eta c.eta)
  zero_add a := SolenoidalVariation.ext (zero_add a.eta)
  add_zero a := SolenoidalVariation.ext (add_zero a.eta)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := SolenoidalVariation.ext (neg_add_cancel a.eta)
  add_comm a b := SolenoidalVariation.ext (add_comm a.eta b.eta)
  sub_eq_add_neg _ _ := rfl

instance : Module ℝ SolenoidalVariation where
  one_smul a := SolenoidalVariation.ext (one_smul ℝ a.eta)
  mul_smul c d a := SolenoidalVariation.ext (mul_smul c d a.eta)
  smul_zero c := SolenoidalVariation.ext (smul_zero c)
  smul_add c a b := SolenoidalVariation.ext (smul_add c a.eta b.eta)
  add_smul c d a := SolenoidalVariation.ext (add_smul c d a.eta)
  zero_smul a := SolenoidalVariation.ext (zero_smul ℝ a.eta)

/-- Closed Lie bracket on `SolenoidalVariation`: `kksBracket η₁ η₂ = curl(η₁ × η₂) = Dη₁·η₂ - Dη₂·η₁`. -/
def kksBracket (η₁ η₂ : SolenoidalVariation) : SolenoidalVariation :=
  let q : E → E := fun x => ThinTube.cross (η₁.eta x) (η₂.eta x)
  have hq : ContDiff ℝ ∞ q := (crossCLM.contDiff.comp η₁.smooth).clm_apply η₂.smooth
  have hcq : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact η₂.compactSupport fun x hx =>
      subset_tsupport η₂.eta fun h0 => hx (by change crossCLM _ _ = 0; rw [h0, map_zero])
  { eta := spatialCurl q
    smooth := spatialCurl_contDiff hq
    compactSupport := spatialCurl_hasCompactSupport hcq
    div_free := div_spatialCurl_eq_zero hq }

theorem kksBracket_eta_eq_isovortical (η₁ η₂ : SolenoidalVariation) :
    (kksBracket η₁ η₂).eta = isovorticalVariation η₂.eta η₁.eta :=
  (isovorticalVariation_eq_curl_cross η₂.smooth η₂.div_free η₁).symm

/-- **Pointwise Jacobi identity for `kksBracket` on `SolenoidalVariation`:**
`[[η₁, η₂], η₃] + [[η₂, η₃], η₁] + [[η₃, η₁], η₂] = 0` everywhere on `ℝ³`. -/
theorem kksBracket_jacobi (η₁ η₂ η₃ : SolenoidalVariation) :
    kksBracket (kksBracket η₁ η₂) η₃ + kksBracket (kksBracket η₂ η₃) η₁ +
      kksBracket (kksBracket η₃ η₁) η₂ = 0 := by
  apply SolenoidalVariation.ext
  funext x
  -- Expand `fderiv (fderiv f · (g ·)) x v = D²f(x)(v, g x) + Df(x)(Dg(x) v)`
  have hD_apply (f g : E → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
      fderiv ℝ (fun y => fderiv ℝ f y (g y)) x v =
        fderiv ℝ (fderiv ℝ f) x v (g x) + fderiv ℝ f x (fderiv ℝ g x v) := by
    have hfd := ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
    have h := hfd.clm_apply (hg.differentiable (by simp) x).hasFDerivAt
    rw [h.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, add_comm]
  have hsym (f : E → E) (hf : ContDiff ℝ ∞ f) (u v : E) :
      fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp) u v
  have hbr (a b c : SolenoidalVariation) :
      (kksBracket (kksBracket a b) c).eta x =
        fderiv ℝ (fderiv ℝ a.eta) x (c.eta x) (b.eta x) +
          fderiv ℝ a.eta x (fderiv ℝ b.eta x (c.eta x)) -
        (fderiv ℝ (fderiv ℝ b.eta) x (c.eta x) (a.eta x) +
          fderiv ℝ b.eta x (fderiv ℝ a.eta x (c.eta x))) -
        (fderiv ℝ c.eta x (fderiv ℝ a.eta x (b.eta x)) -
          fderiv ℝ c.eta x (fderiv ℝ b.eta x (a.eta x))) := by
    rw [kksBracket_eta_eq_isovortical, isovorticalVariation, kksBracket_eta_eq_isovortical]
    have hsub : fderiv ℝ (isovorticalVariation b.eta a.eta) x (c.eta x) =
        fderiv ℝ (fun y => fderiv ℝ a.eta y (b.eta y)) x (c.eta x) -
          fderiv ℝ (fun y => fderiv ℝ b.eta y (a.eta y)) x (c.eta x) := by
      have ha_d : DifferentiableAt ℝ (fun y => fderiv ℝ a.eta y (b.eta y)) x :=
        ((a.smooth.fderiv_right (m := 1) (by simp)).clm_apply
          (b.smooth.of_le (by simp))).differentiable one_ne_zero x
      have hb_d : DifferentiableAt ℝ (fun y => fderiv ℝ b.eta y (a.eta y)) x :=
        ((b.smooth.fderiv_right (m := 1) (by simp)).clm_apply
          (a.smooth.of_le (by simp))).differentiable one_ne_zero x
      change fderiv ℝ ((fun y => fderiv ℝ a.eta y (b.eta y)) -
        (fun y => fderiv ℝ b.eta y (a.eta y))) x (c.eta x) = _
      rw [fderiv_sub ha_d hb_d, sub_apply]
    rw [hsub, hD_apply a.eta b.eta a.smooth b.smooth, hD_apply b.eta a.eta b.smooth a.smooth,
      isovorticalVariation, map_sub]
  change (kksBracket (kksBracket η₁ η₂) η₃).eta x + (kksBracket (kksBracket η₂ η₃) η₁).eta x +
      (kksBracket (kksBracket η₃ η₁) η₂).eta x = 0
  rw [hbr η₁ η₂ η₃, hbr η₂ η₃ η₁, hbr η₃ η₁ η₂,
    hsym η₁.eta η₁.smooth (η₃.eta x) (η₂.eta x),
    hsym η₂.eta η₂.smooth (η₁.eta x) (η₃.eta x),
    hsym η₃.eta η₃.smooth (η₂.eta x) (η₁.eta x)]
  abel

/-- The linear infinitesimal tangent action `T_ω : SolenoidalVariation →ₗ[ℝ] (E → E)`. -/
def tangentAction (omega : E → E) : SolenoidalVariation →ₗ[ℝ] (E → E) where
  toFun η := isovorticalVariation omega η.eta
  map_add' η₁ η₂ := by
    funext x
    change fderiv ℝ (η₁.eta + η₂.eta) x (omega x) - fderiv ℝ omega x (η₁.eta x + η₂.eta x) = _
    rw [fderiv_add (η₁.smooth.differentiable (by simp) x) (η₂.smooth.differentiable (by simp) x),
      add_apply, map_add]
    simp only [isovorticalVariation, Pi.add_apply]
    abel
  map_smul' c η := by
    funext x
    change fderiv ℝ (c • η.eta) x (omega x) - fderiv ℝ omega x (c • η.eta x) = _
    rw [fderiv_const_smul (η.smooth.differentiable (by simp) x), smul_apply, map_smul]
    simp only [isovorticalVariation, Pi.smul_apply, RingHom.id_apply, smul_sub]

/-- The **full kernel** of the infinitesimal isovortical tangent action at `ω`:
`tangentKernel ω = {η : SolenoidalVariation | isovorticalVariation ω η.eta = 0}`. -/
def tangentKernel (omega : E → E) : Submodule ℝ SolenoidalVariation :=
  LinearMap.ker (tangentAction omega)

private theorem integral_inner_grad_eq_zero_of_div_free {Φ : E → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {F : E → E} (hgrad : ∀ x w, fderiv ℝ Φ x w = ⟪F x, w⟫_ℝ) (ζ : SolenoidalVariation) :
    (∫ x, ⟪F x, ζ.eta x⟫_ℝ) = 0 := by
  have hpair (i : Fin 3) :
      (∫ x, fderiv ℝ Φ x (e3 i) * ζ.eta x i) = -(∫ x, Φ x * fderiv ℝ ζ.eta x (e3 i) i) := by
    let g (x : E) := ζ.eta x i
    have hg : ContDiff ℝ 1 g := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (ζ.smooth.of_le (by simp))
    have hgc : HasCompactSupport g := ζ.compactSupport.comp_left (g := fun z : E => z i) (by simp)
    have hgd (x : E) : fderiv ℝ g x (e3 i) = fderiv ℝ ζ.eta x (e3 i) i := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (ζ.smooth.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ ζ.eta) x (e3 i) = _
      rw [h.fderiv]; rfl
    have h1 : Integrable (fun x => fderiv ℝ Φ x (e3 i) * g x) :=
      (((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous)
        |>.integrable_of_hasCompactSupport hgc.mul_left
    have h2 : Integrable (fun x => Φ x * fderiv ℝ g x (e3 i)) :=
      (hΦ.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport
          ((hgc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (e3 i)) (by simp)).mul_left
    have h3 : Integrable (fun x => Φ x * g x) :=
      (hΦ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      h1 h2 h3 (fun x _ => hΦ.differentiable one_ne_zero x)
      (fun x _ => hg.differentiable one_ne_zero x)
    simp only [g, hgd] at hibp
    linarith
  have hiL (i : Fin 3) : Integrable (fun x => fderiv ℝ Φ x (e3 i) * ζ.eta x i) :=
    (((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ζ.smooth.continuous))
      |>.integrable_of_hasCompactSupport
        (ζ.compactSupport.comp_left (g := fun z : E => z i) (by simp)).mul_left
  have hiR (i : Fin 3) : Integrable (fun x => Φ x * fderiv ℝ ζ.eta x (e3 i) i) :=
    (hΦ.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (((ζ.smooth.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const)))
      |>.integrable_of_hasCompactSupport
        ((ζ.compactSupport.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E => L (e3 i) i) (by simp)).mul_left
  have hpt : (fun x => ⟪F x, ζ.eta x⟫_ℝ) =
      fun x => fderiv ℝ Φ x (e3 0) * ζ.eta x 0 + fderiv ℝ Φ x (e3 1) * ζ.eta x 1 +
        fderiv ℝ Φ x (e3 2) * ζ.eta x 2 := by
    funext x
    have hc (i : Fin 3) : fderiv ℝ Φ x (e3 i) = F x i := by
      rw [hgrad x (e3 i)]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, hc]
    ring
  have hdiv0 : (fun x => Φ x * fderiv ℝ ζ.eta x (e3 0) 0 + Φ x * fderiv ℝ ζ.eta x (e3 1) 1 +
      Φ x * fderiv ℝ ζ.eta x (e3 2) 2) = fun _ => 0 := by
    funext x
    have htr := fderiv_trace_coords_of_div_x (ζ.smooth.differentiable (by simp) x) (ζ.div_free x)
    linarith [mul_eq_zero_of_right (Φ x) htr]
  rw [hpt, integral_add3 (hiL 0) (hiL 1) (hiL 2), hpair 0, hpair 1, hpair 2]
  have hsum := integral_add3 (hiR 0) (hiR 1) (hiR 2)
  have hzero : (∫ x, Φ x * fderiv ℝ ζ.eta x (e3 0) 0 + Φ x * fderiv ℝ ζ.eta x (e3 1) 1 +
      Φ x * fderiv ℝ ζ.eta x (e3 2) 2) = 0 :=
    (congrArg (fun f : E → ℝ => ∫ x, f x) hdiv0).trans (integral_zero E ℝ)
  linarith

/-- **Story 04 Part 2a — Exact four-way characterization of the full tangent kernel `tangentKernel ω`:**
For every `ω ∈ C^∞_c(ℝ³)` with `div ω = 0`, the kernel of `η ↦ isovorticalVariation ω η`
equals the exact radical (left kernel) of `kksForm ω` on `SolenoidalVariation`, and equals
the set of `η` for which `η × ω` is a global smooth gradient (`curl(η × ω) = 0`). -/
theorem mem_tangentKernel_iff {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (η : SolenoidalVariation) :
    η ∈ tangentKernel omega ↔
      (∀ x, spatialCurl (fun y => ThinTube.cross (η.eta y) (omega y)) x = 0) ∧
      (∃ Φ : E → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ y w, fderiv ℝ Φ y w = ⟪ThinTube.cross (η.eta y) (omega y), w⟫_ℝ) ∧
      (∀ ζ : SolenoidalVariation, kksForm omega η.eta ζ.eta = 0) := by
  have hq_cd : ContDiff ℝ ∞ (fun y => ThinTube.cross (η.eta y) (omega y)) :=
    (crossCLM.contDiff.comp η.smooth).clm_apply hω
  have hkks_eq (ζ : SolenoidalVariation) :
      kksForm omega η.eta ζ.eta = -(∫ x, ⟪ThinTube.cross (η.eta x) (omega x), ζ.eta x⟫_ℝ) := by
    unfold kksForm
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  constructor
  · intro hmem
    have hcurl : ∀ x, spatialCurl (fun y => ThinTube.cross (η.eta y) (omega y)) x = 0 := by
      intro x
      have h0 : isovorticalVariation omega η.eta x = 0 := congrFun hmem x
      rwa [isovorticalVariation_eq_curl_cross hω hdiv η] at h0
    obtain ⟨Φ, hΦ_cd, hΦ_grad⟩ := exists_smooth_potential_of_spatialCurl_eq_zero hq_cd hcurl
    refine ⟨hcurl, ⟨Φ, hΦ_cd, hΦ_grad⟩, fun ζ => ?_⟩
    rw [hkks_eq ζ, integral_inner_grad_eq_zero_of_div_free (hΦ_cd.of_le (by simp)) hΦ_grad ζ, neg_zero]
  · rintro ⟨_, _, hrad⟩
    change isovorticalVariation omega η.eta = 0
    rw [isovorticalVariation_eq_curl_cross hω hdiv η]
    funext x
    refine spatialCurl_eq_zero_of_weak_solenoidal (hq_cd.of_le (by simp)) (fun ζ => ?_) x
    have h := hrad ζ
    rw [hkks_eq ζ, neg_eq_zero] at h
    exact h

/-- **Strict inclusion of P5 vortex-line relabelings inside the full kernel `tangentKernel ω`:**
1. Every vortex-line relabeling `η = f • ω` belongs to `tangentKernel ω`.
2. For any compactly supported solenoidal `ω`, there exists a nonzero `η : SolenoidalVariation`
   (explicitly constructed as a `curlBumpVariation` supported outside `supp(ω)`) that lies in
   `tangentKernel ω` yet cannot be written as `f • ω` for any `f : E → ℝ`. -/
theorem lineRelabeling_strictly_contained_in_tangentKernel {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) :
    (∀ (η : SolenoidalVariation) (f : E → ℝ), η.eta = (fun x => f x • omega x) →
      η ∈ tangentKernel omega) ∧
    (∃ η : SolenoidalVariation, η ∈ tangentKernel omega ∧ η ≠ 0 ∧
      ¬ ∃ f : E → ℝ, η.eta = fun x => f x • omega x) := by
  constructor
  · intro η f hf
    exact (isovortical_tangent_and_kks_zero_of_line_relabeling hω hdiv η f hf 0).1
  · obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E)
    let R₀ : ℝ := max R 1
    have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let x₀ : E := (R₀ + 3) • e3 0
    let η : SolenoidalVariation := curlBumpVariation x₀ zero_lt_one 0
    have hsupp_disj : ∀ y, η.eta y ≠ 0 → omega y = 0 := by
      intro y hy
      -- `η = spatialCurl (φ • e3 0)` where `φ` is supported in `closedBall x₀ 1`
      have hφ_in : y ∈ Metric.closedBall x₀ 1 := by
        let φ : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
        by_contra hnot
        have hopen : (Metric.closedBall x₀ 1)ᶜ ∈ 𝓝 y :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot
        have hq0 : (fun z => (φ : E → ℝ) z • e3 0) =ᶠ[𝓝 y] 0 := by
          filter_upwards [hopen] with z hz
          have hφ0 : (φ : E → ℝ) z = 0 := by
            by_contra hnz
            have hmem : z ∈ Function.support (φ : E → ℝ) := hnz
            rw [φ.support_eq] at hmem
            exact hz (Metric.ball_subset_closedBall hmem)
          simp [hφ0]
        apply hy
        change spatialCurl (fun z => (φ : E → ℝ) z • e3 0) y = 0
        rw [spatialCurl_eq_of_eventuallyEq hq0]
        ext i; rcases finThree i with rfl | rfl | rfl <;>
          simp [(spatialCurl_coords (0 : E → E) y).1, (spatialCurl_coords (0 : E → E) y).2.1,
            (spatialCurl_coords (0 : E → E) y).2.2]
      rw [Metric.mem_closedBall, dist_eq_norm] at hφ_in
      have hx₀ : ‖x₀‖ = R₀ + 3 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      have hy_gt : R < ‖y‖ := by
        have htri : ‖x₀‖ ≤ ‖y‖ + ‖y - x₀‖ := by
          calc ‖x₀‖ = ‖y - (y - x₀)‖ := by congr 1; abel
            _ ≤ ‖y‖ + ‖y - x₀‖ := norm_sub_le _ _
        linarith [le_max_left R 1]
      by_contra hωnz
      have hmem : y ∈ Metric.closedBall (0 : E) R := hR (subset_tsupport omega hωnz)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      linarith
    have hmem_ker : η ∈ tangentKernel omega := by
      refine (mem_tangentKernel_iff hω hdiv η).mpr ⟨?_, ?_, ?_⟩
      · have hq0 : (fun y => ThinTube.cross (η.eta y) (omega y)) = 0 := by
          funext y
          by_cases hηy : η.eta y = 0
          · simp [hηy, show ThinTube.cross (0 : E) (omega y) = 0 from by
              change crossCLM 0 (omega y) = 0; simp]
          · simp [hsupp_disj y hηy, show ThinTube.cross (η.eta y) (0 : E) = 0 from
              (crossCLM (η.eta y)).map_zero]
        intro x; rw [hq0]
        ext i; rcases finThree i with rfl | rfl | rfl <;>
          simp [(spatialCurl_coords (0 : E → E) x).1, (spatialCurl_coords (0 : E → E) x).2.1,
            (spatialCurl_coords (0 : E → E) x).2.2]
      · refine ⟨0, contDiff_const, fun y w => ?_⟩
        change fderiv ℝ (fun _ : E => (0 : ℝ)) y w = _
        rw [fderiv_const_apply (0 : ℝ)]
        by_cases hηy : η.eta y = 0
        · simp [hηy, show ThinTube.cross (0 : E) (omega y) = 0 from by
            change crossCLM 0 (omega y) = 0; simp]
        · simp [hsupp_disj y hηy, show ThinTube.cross (η.eta y) (0 : E) = 0 from
            (crossCLM (η.eta y)).map_zero]
      · intro ζ
        unfold kksForm
        have hpt : (fun y => ⟪omega y, ThinTube.cross (η.eta y) (ζ.eta y)⟫_ℝ) = fun _ => 0 := by
          funext y
          by_cases hηy : η.eta y = 0
          · simp [hηy, show ThinTube.cross (0 : E) (ζ.eta y) = 0 from by
              change crossCLM 0 (ζ.eta y) = 0; simp]
          · simp [hsupp_disj y hηy]
        rw [hpt, integral_zero]
    have hη_ne : η ≠ 0 := by
      intro h0
      -- Pair `η = curl(φ e3 0)` against `F(y) = (0, 0, y 1)` whose curl is `e3 0`!
      let F : E → E := fun y => y 1 • e3 2
      have hF : ContDiff ℝ 1 F :=
        ContDiff.smul (f := fun y : E => y 1) (g := fun _ : E => e3 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff contDiff_const
      have hcurlF : ∀ y, spatialCurl F y 0 = 1 := by
        intro y
        have hfd (w : E) : fderiv ℝ F y w = w 1 • e3 2 := by
          have h : HasFDerivAt F ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (e3 2)) y :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := y)).smul_const (e3 2)
          rw [h.fderiv]; rfl
        rw [(spatialCurl_coords F y).1, hfd, hfd]
        simp [EuclideanSpace.basisFun_apply]
      let φ : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
      have hint_zero : (∫ x, ⟪F x, η.eta x⟫_ℝ) = 0 := by
        have hη0 : η.eta = 0 := congrArg SolenoidalVariation.eta h0
        simp [hη0]
      change (∫ x, ⟪F x, spatialCurl (fun y => (φ : E → ℝ) y • e3 0) x⟫_ℝ) = 0 at hint_zero
      rw [integral_inner_spatialCurl_smul_axis hF (φ.contDiff (n := 1)) φ.hasCompactSupport 0] at hint_zero
      simp_rw [hcurlF, mul_one] at hint_zero
      have hpos : 0 < ∫ x, (φ : E → ℝ) x := by
        refine integral_pos_of_integrable_nonneg_nonzero (x := x₀) φ.continuous
          (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
          (fun x => φ.nonneg) ?_
        rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]
        exact one_ne_zero
      linarith
    refine ⟨η, hmem_ker, hη_ne, ?_⟩
    rintro ⟨f, hf⟩
    apply hη_ne
    apply SolenoidalVariation.ext
    funext y
    by_cases hy : η.eta y = 0
    · exact hy
    · have hω0 := hsupp_disj y hy
      have := congrFun hf y
      simp [hω0] at this
      exact this

/-- **Reduced isovortical tangent space at `ω`:** the quotient of `SolenoidalVariation`
by the full kernel `tangentKernel ω = ker(η ↦ isovorticalVariation ω η)`. -/
abbrev ReducedIsovorticalTangent (omega : E → E) :=
  SolenoidalVariation ⧸ tangentKernel omega

/-- Bilinear KKS 2-form on `SolenoidalVariation`. -/
def kksBilinear (omega : E → E) (hω : ContDiff ℝ ∞ omega) :
    SolenoidalVariation →ₗ[ℝ] SolenoidalVariation →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun η₁ η₂ => kksForm omega η₁.eta η₂.eta)
    (fun η₁ η₂ ζ => by
      have hi (a : SolenoidalVariation) : Integrable (fun x => ⟪omega x, ThinTube.cross (a.eta x) (ζ.eta x)⟫_ℝ) :=
        (hω.continuous.inner ((crossCLM.continuous.comp a.smooth.continuous).clm_apply ζ.smooth.continuous))
          |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact ζ.compactSupport fun x hx =>
              subset_tsupport ζ.eta fun h0 => hx (by
                change ⟪omega x, ThinTube.cross (a.eta x) (ζ.eta x)⟫_ℝ = 0
                rw [h0, show ThinTube.cross (a.eta x) (0 : E) = 0 from (crossCLM (a.eta x)).map_zero,
                  inner_zero_right]))
      unfold kksForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (η₁.eta x + η₂.eta x) (ζ.eta x)⟫_ℝ) =
          fun x => ⟪omega x, ThinTube.cross (η₁.eta x) (ζ.eta x)⟫_ℝ +
            ⟪omega x, ThinTube.cross (η₂.eta x) (ζ.eta x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (η₁.eta x + η₂.eta x) (ζ.eta x) =
            ThinTube.cross (η₁.eta x) (ζ.eta x) + ThinTube.cross (η₂.eta x) (ζ.eta x) from by
          change crossCLM (η₁.eta x + η₂.eta x) (ζ.eta x) = _; rw [map_add, add_apply]; rfl,
          inner_add_right]
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_add (hi η₁) (hi η₂)))
    (fun c η ζ => by
      unfold kksForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (c • η.eta x) (ζ.eta x)⟫_ℝ) =
          fun x => c * ⟪omega x, ThinTube.cross (η.eta x) (ζ.eta x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (c • η.eta x) (ζ.eta x) = c • ThinTube.cross (η.eta x) (ζ.eta x) from by
          change crossCLM (c • η.eta x) (ζ.eta x) = _; rw [map_smul, smul_apply]; rfl,
          real_inner_smul_right]
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_const_mul c _))
    (fun η ζ₁ ζ₂ => by
      have hi (b : SolenoidalVariation) : Integrable (fun x => ⟪omega x, ThinTube.cross (η.eta x) (b.eta x)⟫_ℝ) :=
        (hω.continuous.inner ((crossCLM.continuous.comp η.smooth.continuous).clm_apply b.smooth.continuous))
          |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact η.compactSupport fun x hx =>
              subset_tsupport η.eta fun h0 => hx (by
                simp [h0, show ThinTube.cross (0 : E) (b.eta x) = 0 from by
                  change crossCLM 0 (b.eta x) = 0; simp]))
      unfold kksForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (η.eta x) (ζ₁.eta x + ζ₂.eta x)⟫_ℝ) =
          fun x => ⟪omega x, ThinTube.cross (η.eta x) (ζ₁.eta x)⟫_ℝ +
            ⟪omega x, ThinTube.cross (η.eta x) (ζ₂.eta x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (η.eta x) (ζ₁.eta x + ζ₂.eta x) =
            ThinTube.cross (η.eta x) (ζ₁.eta x) + ThinTube.cross (η.eta x) (ζ₂.eta x) from
          (crossCLM (η.eta x)).map_add _ _, inner_add_right]
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_add (hi ζ₁) (hi ζ₂)))
    (fun c η ζ => by
      unfold kksForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (η.eta x) (c • ζ.eta x)⟫_ℝ) =
          fun x => c * ⟪omega x, ThinTube.cross (η.eta x) (ζ.eta x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (η.eta x) (c • ζ.eta x) = c • ThinTube.cross (η.eta x) (ζ.eta x) from
          (crossCLM (η.eta x)).map_smul _ _, real_inner_smul_right]
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_const_mul c _))

/-- **Story 04 Part 2b — Descent of the KKS 2-form to `ReducedIsovorticalTangent ω`:**
Because `tangentKernel ω = rad(kksForm ω)`, `kksForm ω` descends uniquely to a bilinear
2-form on the reduced quotient tangent space `SolenoidalVariation ⧸ tangentKernel ω`. -/
def kksQuotientForm {omega : E → E} (hω : ContDiff ℝ ∞ omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) :
    ReducedIsovorticalTangent omega →ₗ[ℝ] ReducedIsovorticalTangent omega →ₗ[ℝ] ℝ :=
  Submodule.liftQ (tangentKernel omega)
    (LinearMap.comp (Submodule.liftQ (tangentKernel omega) (kksBilinear omega hω).flip (by
      intro ζ hζ
      ext η
      have hrad := ((mem_tangentKernel_iff hω hdiv ζ).mp hζ).2.2 η
      change kksForm omega η.eta ζ.eta = 0
      rw [kksForm_skew, hrad, neg_zero])).flip (LinearMap.id)) (by
      intro η hη
      apply Submodule.linearMap_qext (tangentKernel omega)
      ext ζ
      exact ((mem_tangentKernel_iff hω hdiv η).mp hη).2.2 ζ)

@[simp]
theorem kksQuotientForm_mk {omega : E → E} (hω : ContDiff ℝ ∞ omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (η₁ η₂ : SolenoidalVariation) :
    kksQuotientForm hω hdiv (Submodule.Quotient.mk η₁) (Submodule.Quotient.mk η₂) =
      kksForm omega η₁.eta η₂.eta := rfl

/-- Skew-symmetry of the descended KKS 2-form on `ReducedIsovorticalTangent ω`. -/
theorem kksQuotientForm_skew {omega : E → E} (hω : ContDiff ℝ ∞ omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (u v : ReducedIsovorticalTangent omega) :
    kksQuotientForm hω hdiv u v = -kksQuotientForm hω hdiv v u := by
  induction u using Submodule.Quotient.induction_on with | H η₁ =>
  induction v using Submodule.Quotient.induction_on with | H η₂ =>
  exact kksForm_skew omega η₁.eta η₂.eta

/-- **Story 04 Part 2c — Exact non-degeneracy of the KKS 2-form on `ReducedIsovorticalTangent ω`:**
`v = 0` in the quotient `SolenoidalVariation ⧸ tangentKernel ω` iff `Ω̄_ω(v, w) = 0` for all `w`. -/
theorem kksQuotientForm_nondegenerate {omega : E → E} (hω : ContDiff ℝ ∞ omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (v : ReducedIsovorticalTangent omega) :
    (∀ w : ReducedIsovorticalTangent omega, kksQuotientForm hω hdiv v w = 0) ↔ v = 0 := by
  constructor
  · intro hall
    induction v using Submodule.Quotient.induction_on with | H η =>
    rw [Submodule.Quotient.mk_eq_zero]
    refine (mem_tangentKernel_iff hω hdiv η).mpr ?_
    have hrad : ∀ ζ : SolenoidalVariation, kksForm omega η.eta ζ.eta = 0 :=
      fun ζ => hall (Submodule.Quotient.mk ζ)
    have hq_cd : ContDiff ℝ ∞ (fun y => ThinTube.cross (η.eta y) (omega y)) :=
      (crossCLM.contDiff.comp η.smooth).clm_apply hω
    have hcurl : ∀ x, spatialCurl (fun y => ThinTube.cross (η.eta y) (omega y)) x = 0 := by
      intro x
      refine spatialCurl_eq_zero_of_weak_solenoidal (hq_cd.of_le (by simp)) (fun ζ => ?_) x
      have h := hrad ζ
      unfold kksForm at h
      have hpt : (fun y => ⟪omega y, ThinTube.cross (η.eta y) (ζ.eta y)⟫_ℝ) =
          fun y => -⟪ThinTube.cross (η.eta y) (omega y), ζ.eta y⟫_ℝ := by
        funext y
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
        ring
      rw [hpt, integral_neg, neg_eq_zero] at h
      exact h
    exact ⟨hcurl, exists_smooth_potential_of_spatialCurl_eq_zero hq_cd hcurl, hrad⟩
  · rintro rfl w
    simp

/-- Directional derivative of `ω ↦ Ω_ω(η₂, η₃)` along `δ_{η₁} ω = isovorticalVariation ω η₁`. -/
theorem kksForm_directional_deriv {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (η₁ η₂ η₃ : SolenoidalVariation) :
    kksForm (isovorticalVariation omega η₁.eta) η₂.eta η₃.eta =
      kksForm omega (kksBracket η₂ η₃).eta η₁.eta := by
  have hA : ContDiff ℝ 1 (fun x => ThinTube.cross (η₁.eta x) (omega x)) :=
    ((crossCLM.contDiff.comp η₁.smooth).clm_apply hω).of_le (by simp)
  have hB : ContDiff ℝ 1 (fun x => ThinTube.cross (η₂.eta x) (η₃.eta x)) :=
    ((crossCLM.contDiff.comp η₂.smooth).clm_apply η₃.smooth).of_le (by simp)
  have hcB : HasCompactSupport (fun x => ThinTube.cross (η₂.eta x) (η₃.eta x)) :=
    HasCompactSupport.of_support_subset_isCompact η₃.compactSupport fun x hx =>
      subset_tsupport η₃.eta fun h0 => hx (by change crossCLM _ _ = 0; rw [h0, map_zero])
  unfold kksForm
  rw [isovorticalVariation_eq_curl_cross hω hdiv η₁, integral_inner_spatialCurl_eq hA hB hcB]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪ThinTube.cross (η₁.eta x) (omega x), (kksBracket η₂ η₃).eta x⟫_ℝ =
    ⟪omega x, ThinTube.cross ((kksBracket η₂ η₃).eta x) (η₁.eta x)⟫_ℝ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- **Story 04 Part 2d — Exact Cartan closedness (`dΩ_ω = 0`) of the KKS 2-form:**
For every `ω ∈ C^∞_c(ℝ³)` with `div ω = 0` and all `η₁, η₂, η₃ : SolenoidalVariation`,
both the cyclic Jacobi cocycle and the full Cartan exterior derivative
`dΩ_ω(η₁, η₂, η₃) = Σ_cyc δ_{η₁} Ω_ω(η₂, η₃) + Σ_cyc Ω_ω([η₁, η₂], η₃)` vanish identically. -/
theorem kksForm_closed_cartan {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0)
    (η₁ η₂ η₃ : SolenoidalVariation) :
    (kksForm omega (kksBracket η₁ η₂).eta η₃.eta +
      kksForm omega (kksBracket η₂ η₃).eta η₁.eta +
      kksForm omega (kksBracket η₃ η₁).eta η₂.eta = 0) ∧
    (kksForm (isovorticalVariation omega η₁.eta) η₂.eta η₃.eta +
      kksForm (isovorticalVariation omega η₂.eta) η₃.eta η₁.eta +
      kksForm (isovorticalVariation omega η₃.eta) η₁.eta η₂.eta +
      kksForm omega (kksBracket η₁ η₂).eta η₃.eta +
      kksForm omega (kksBracket η₂ η₃).eta η₁.eta +
      kksForm omega (kksBracket η₃ η₁).eta η₂.eta = 0) := by
  have hv_cd : ContDiff ℝ 1 (biotSavartVelocity omega) :=
    (biotSavartVelocity_contDiff hω hc).of_le (by simp)
  have hcurl_v : ∀ x, spatialCurl (biotSavartVelocity omega) x = omega x := by
    intro x
    obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords (hω.of_le (by simp)) hc
      (fun y => fderiv_trace_coords_of_div_x (hω.differentiable (by simp) y) (hdiv y)) x
    ext i
    rcases finThree i with rfl | rfl | rfl
    · rw [(spatialCurl_coords (biotSavartVelocity omega) x).1]; exact h0
    · rw [(spatialCurl_coords (biotSavartVelocity omega) x).2.1]; exact h1
    · rw [(spatialCurl_coords (biotSavartVelocity omega) x).2.2]; exact h2
  have hterm (a b c : SolenoidalVariation) :
      kksForm omega (kksBracket a b).eta c.eta =
        ∫ x, ⟪biotSavartVelocity omega x, (kksBracket (kksBracket a b) c).eta x⟫_ℝ := by
    have hB : ContDiff ℝ 1 (fun x => ThinTube.cross ((kksBracket a b).eta x) (c.eta x)) :=
      ((crossCLM.contDiff.comp (kksBracket a b).smooth).clm_apply c.smooth).of_le (by simp)
    have hcB : HasCompactSupport (fun x => ThinTube.cross ((kksBracket a b).eta x) (c.eta x)) :=
      HasCompactSupport.of_support_subset_isCompact c.compactSupport fun x hx =>
        subset_tsupport c.eta fun h0 => hx (by change crossCLM _ _ = 0; rw [h0, map_zero])
    unfold kksForm
    simp_rw [← hcurl_v]
    exact integral_inner_spatialCurl_eq hv_cd hB hcB
  have hint (a b c : SolenoidalVariation) :
      Integrable (fun x => ⟪biotSavartVelocity omega x, (kksBracket (kksBracket a b) c).eta x⟫_ℝ) :=
    ((biotSavartVelocity_continuous hω.continuous hc).inner (kksBracket (kksBracket a b) c).smooth.continuous)
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (kksBracket (kksBracket a b) c).compactSupport
          fun x hx => subset_tsupport _ fun h0 => hx (by simp [h0]))
  have hcyc : kksForm omega (kksBracket η₁ η₂).eta η₃.eta +
      kksForm omega (kksBracket η₂ η₃).eta η₁.eta +
      kksForm omega (kksBracket η₃ η₁).eta η₂.eta = 0 := by
    rw [hterm η₁ η₂ η₃, hterm η₂ η₃ η₁, hterm η₃ η₁ η₂,
      ← integral_add3 (hint η₁ η₂ η₃) (hint η₂ η₃ η₁) (hint η₃ η₁ η₂)]
    have hjac : ∀ x, ⟪biotSavartVelocity omega x, (kksBracket (kksBracket η₁ η₂) η₃).eta x⟫_ℝ +
        ⟪biotSavartVelocity omega x, (kksBracket (kksBracket η₂ η₃) η₁).eta x⟫_ℝ +
        ⟪biotSavartVelocity omega x, (kksBracket (kksBracket η₃ η₁) η₂).eta x⟫_ℝ = 0 := by
      intro x
      rw [← inner_add_right, ← inner_add_right]
      have hj := congrFun (congrArg SolenoidalVariation.eta (kksBracket_jacobi η₁ η₂ η₃)) x
      change ⟪biotSavartVelocity omega x,
        (kksBracket (kksBracket η₁ η₂) η₃ + kksBracket (kksBracket η₂ η₃) η₁ +
          kksBracket (kksBracket η₃ η₁) η₂).eta x⟫_ℝ = 0
      rw [hj]
      exact inner_zero_right _
    simp_rw [hjac]
    exact integral_zero E ℝ
  refine ⟨hcyc, ?_⟩
  rw [kksForm_directional_deriv hω hdiv η₁ η₂ η₃,
    kksForm_directional_deriv hω hdiv η₂ η₃ η₁,
    kksForm_directional_deriv hω hdiv η₃ η₁ η₂]
  linarith

/-! ### 4. Dynamic application to Story 02's class, parallel-axis laws, and readiness contract -/

/-- Exact antisymmetry of the first coordinate moment for compact solenoidal `ω`:
`∫ ⟨x, a⟩ ⟨b, ω(x)⟩ dx = -∫ ⟨x, b⟩ ⟨a, ω(x)⟩ dx`. -/
private theorem integral_moment_antisymm {omega : E → E}
    (hω : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (a b : E) :
    (∫ x, ⟪x, a⟫_ℝ * ⟪b, omega x⟫_ℝ) = -(∫ x, ⟪x, b⟫_ℝ * ⟪a, omega x⟫_ℝ) := by
  let Φ : E → ℝ := fun x => ⟪x, a⟫_ℝ * ⟪x, b⟫_ℝ
  have hΦ : ContDiff ℝ 1 Φ :=
    (contDiff_id.inner ℝ contDiff_const).mul (contDiff_id.inner ℝ contDiff_const)
  let F : E → E := fun x => ⟪x, b⟫_ℝ • a + ⟪x, a⟫_ℝ • b
  have hgrad : ∀ x w, fderiv ℝ Φ x w = ⟪F x, w⟫_ℝ := by
    intro x w
    have h1 : HasFDerivAt (fun y : E => ⟪y, a⟫_ℝ) (innerSL ℝ a) x := by
      rw [show (fun y : E => ⟪y, a⟫_ℝ) = ⇑(innerSL ℝ a) from funext fun y => (real_inner_comm y a).symm]
      exact (innerSL ℝ a).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => ⟪y, b⟫_ℝ) (innerSL ℝ b) x := by
      rw [show (fun y : E => ⟪y, b⟫_ℝ) = ⇑(innerSL ℝ b) from funext fun y => (real_inner_comm y b).symm]
      exact (innerSL ℝ b).hasFDerivAt
    have hΦ_der : HasFDerivAt Φ (⟪x, a⟫_ℝ • innerSL ℝ b + ⟪x, b⟫_ℝ • innerSL ℝ a) x := h1.mul h2
    rw [hΦ_der.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, F,
      inner_add_left, real_inner_smul_left]
    ring
  -- Apply `integral_inner_grad_eq_zero_of_div_free` via integration by parts directly on `omega`
  have hpair (i : Fin 3) :
      (∫ x, fderiv ℝ Φ x (e3 i) * omega x i) = -(∫ x, Φ x * fderiv ℝ omega x (e3 i) i) := by
    let g (x : E) := omega x i
    have hg : ContDiff ℝ 1 g := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hω
    have hgc : HasCompactSupport g := hc.comp_left (g := fun z : E => z i) (by simp)
    have hgd (x : E) : fderiv ℝ g x (e3 i) = fderiv ℝ omega x (e3 i) i := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hω.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ omega) x (e3 i) = _
      rw [h.fderiv]; rfl
    have h1 : Integrable (fun x => fderiv ℝ Φ x (e3 i) * g x) :=
      (((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous)
        |>.integrable_of_hasCompactSupport hgc.mul_left
    have h2 : Integrable (fun x => Φ x * fderiv ℝ g x (e3 i)) :=
      (hΦ.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport
          ((hgc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (e3 i)) (by simp)).mul_left
    have h3 : Integrable (fun x => Φ x * g x) :=
      (hΦ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      h1 h2 h3 (fun x _ => hΦ.differentiable one_ne_zero x)
      (fun x _ => hg.differentiable one_ne_zero x)
    simp only [g, hgd] at hibp
    linarith
  have hiL (i : Fin 3) : Integrable (fun x => fderiv ℝ Φ x (e3 i) * omega x i) :=
    (((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω.continuous))
      |>.integrable_of_hasCompactSupport (hc.comp_left (g := fun z : E => z i) (by simp)).mul_left
  have hiR (i : Fin 3) : Integrable (fun x => Φ x * fderiv ℝ omega x (e3 i) i) :=
    (hΦ.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hω.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
      |>.integrable_of_hasCompactSupport
        ((hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E => L (e3 i) i) (by simp)).mul_left
  have hF_zero : (∫ x, ⟪F x, omega x⟫_ℝ) = 0 := by
    have hpt : (fun x => ⟪F x, omega x⟫_ℝ) =
        fun x => fderiv ℝ Φ x (e3 0) * omega x 0 + fderiv ℝ Φ x (e3 1) * omega x 1 +
          fderiv ℝ Φ x (e3 2) * omega x 2 := by
      funext x
      have hc' (i : Fin 3) : fderiv ℝ Φ x (e3 i) = F x i := by
        rw [hgrad x (e3 i)]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, hc']
      ring
    have hdiv0 : (fun x => Φ x * fderiv ℝ omega x (e3 0) 0 + Φ x * fderiv ℝ omega x (e3 1) 1 +
        Φ x * fderiv ℝ omega x (e3 2) 2) = fun _ => 0 := by
      funext x
      have htr := fderiv_trace_coords_of_div_x (hω.differentiable one_ne_zero x) (hdiv x)
      linarith [mul_eq_zero_of_right (Φ x) htr]
    rw [hpt, integral_add3 (hiL 0) (hiL 1) (hiL 2), hpair 0, hpair 1, hpair 2]
    have hsum := integral_add3 (hiR 0) (hiR 1) (hiR 2)
    have hzero : (∫ x, Φ x * fderiv ℝ omega x (e3 0) 0 + Φ x * fderiv ℝ omega x (e3 1) 1 +
        Φ x * fderiv ℝ omega x (e3 2) 2) = 0 :=
      (congrArg (fun f : E → ℝ => ∫ x, f x) hdiv0).trans (integral_zero E ℝ)
    linarith
  have hia : Integrable (fun x => ⟪x, b⟫_ℝ * ⟪a, omega x⟫_ℝ) :=
    ((continuous_id.inner continuous_const).mul (continuous_const.inner hω.continuous))
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hc fun x hx =>
          subset_tsupport omega fun h0 => hx (by simp [h0]))
  have hib : Integrable (fun x => ⟪x, a⟫_ℝ * ⟪b, omega x⟫_ℝ) :=
    ((continuous_id.inner continuous_const).mul (continuous_const.inner hω.continuous))
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hc fun x hx =>
          subset_tsupport omega fun h0 => hx (by simp [h0]))
  have hF_split : (fun x => ⟪F x, omega x⟫_ℝ) =
      fun x => ⟪x, b⟫_ℝ * ⟪a, omega x⟫_ℝ + ⟪x, a⟫_ℝ * ⟪b, omega x⟫_ℝ := by
    funext x; simp [F, inner_add_left, real_inner_smul_left]
  rw [hF_split, integral_add hia hib] at hF_zero
  linarith

/-- **Exact parallel-axis shift law for `J_hd` on compact solenoidal `ω`:**
Shifting a compactly supported solenoidal vorticity by `x₀` leaves `P_hd` invariant and
shifts `J_hd` by `+x₀ × P_hd(ω)` (classical parallel-axis theorem). -/
theorem hydroAngularImpulse_translate_eq {omega : E → E}
    (hω : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega x = 0) (x₀ : E) :
    hydrodynamicImpulse (fun y => omega (y - x₀)) = hydrodynamicImpulse omega ∧
    VariationalEulerBridge.hydrodynamicAngularImpulse (fun y => omega (y - x₀)) =
      VariationalEulerBridge.hydrodynamicAngularImpulse omega +
        ThinTube.cross x₀ (hydrodynamicImpulse omega) := by
  have hmean : ∫ x, omega x = 0 := integral_eq_zero_of_div_x_eq_zero hω hc hdiv
  have hshift_P : hydrodynamicImpulse (fun y => omega (y - x₀)) = hydrodynamicImpulse omega := by
    unfold hydrodynamicImpulse
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun y => ThinTube.cross y (omega (y - x₀))) x₀]
    simp_rw [add_sub_cancel_right]
    have h := hydroLinearImpulse_origin_invariant_of_zero_mean hω.continuous hc hmean (-x₀)
    simpa only [sub_neg_eq_add, hydroLinearImpulse] using h
  refine ⟨hshift_P, ?_⟩
  have hshift_J : VariationalEulerBridge.hydrodynamicAngularImpulse (fun y => omega (y - x₀)) =
      VariationalEulerBridge.hydrodynamicAngularImpulse omega - ∫ x, ⟪x, x₀⟫_ℝ • omega x := by
    unfold VariationalEulerBridge.hydrodynamicAngularImpulse
    rw [← MeasureTheory.integral_add_right_eq_self (fun y => ‖y‖ ^ 2 • omega (y - x₀)) x₀]
    simp_rw [add_sub_cancel_right]
    have h := hydroAngularImpulse_origin_shift hω.continuous hc (-x₀)
    simp only [sub_neg_eq_add, inner_neg_right, neg_smul, integral_neg, norm_neg, hmean,
      smul_zero, sub_zero, hydroAngularImpulse] at h ⊢
    rw [h]; abel
  rw [hshift_J, sub_eq_add_neg]
  congr 1
  -- Show `-∫ ⟪x, x₀⟫ • ω(x) = x₀ × P_hd(ω)` by pairing against every `b : E`
  have hlin_int : Integrable (fun x => ⟪x, x₀⟫_ℝ • omega x) := by
    have hcont : Continuous (fun x : E => ⟪x, x₀⟫_ℝ • omega x) :=
      Continuous.smul (f := fun x : E => ⟪x, x₀⟫_ℝ) (continuous_id.inner continuous_const) hω.continuous
    exact hcont.integrable_of_hasCompactSupport (hc.smul_left (f := fun x : E => ⟪x, x₀⟫_ℝ))
  have hmom_int := integrable_hydrodynamicImpulseDensity hω.continuous hc
  have hinner (b : E) : ⟪b, -(∫ x, ⟪x, x₀⟫_ℝ • omega x)⟫_ℝ =
      ⟪b, ThinTube.cross x₀ (hydrodynamicImpulse omega)⟫_ℝ := by
    rw [inner_neg_right]
    change -(innerSL ℝ b (∫ x, ⟪x, x₀⟫_ℝ • omega x)) = _
    rw [← (innerSL ℝ b).integral_comp_comm hlin_int]
    change -(∫ x, ⟪b, ⟪x, x₀⟫_ℝ • omega x⟫_ℝ) = _
    simp_rw [real_inner_smul_right]
    have hRHS : ⟪b, ThinTube.cross x₀ (hydrodynamicImpulse omega)⟫_ℝ =
        (1 / 2 : ℝ) * ∫ x, (⟪x₀, omega x⟫_ℝ * ⟪b, x⟫_ℝ - ⟪x₀, x⟫_ℝ * ⟪b, omega x⟫_ℝ) := by
      unfold hydrodynamicImpulse
      rw [show ThinTube.cross x₀ ((1 / 2 : ℝ) • ∫ x, ThinTube.cross x (omega x)) =
          (1 / 2 : ℝ) • ThinTube.cross x₀ (∫ x, ThinTube.cross x (omega x)) from
        (crossCLM x₀).map_smul _ _, real_inner_smul_right]
      change (1 / 2 : ℝ) * (innerSL ℝ b) ((crossCLM x₀) (∫ x, ThinTube.cross x (omega x))) = _
      rw [← (crossCLM x₀).integral_comp_comm hmom_int,
        ← (innerSL ℝ b).integral_comp_comm ((crossCLM x₀).integrable_comp hmom_int)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change ⟪b, ThinTube.cross x₀ (ThinTube.cross x (omega x))⟫_ℝ = _
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
      ring
    rw [hRHS]
    have hi1 : Integrable (fun x => ⟪x, b⟫_ℝ * ⟪x₀, omega x⟫_ℝ) :=
      ((continuous_id.inner continuous_const).mul (continuous_const.inner hω.continuous))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hc fun x hx =>
            subset_tsupport omega fun h0 => hx (by simp [h0]))
    have hi2 : Integrable (fun x => ⟪x, x₀⟫_ℝ * ⟪b, omega x⟫_ℝ) :=
      ((continuous_id.inner continuous_const).mul (continuous_const.inner hω.continuous))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hc fun x hx =>
            subset_tsupport omega fun h0 => hx (by simp [h0]))
    have hrew : (fun x => ⟪x₀, omega x⟫_ℝ * ⟪b, x⟫_ℝ - ⟪x₀, x⟫_ℝ * ⟪b, omega x⟫_ℝ) =
        fun x => ⟪x, b⟫_ℝ * ⟪x₀, omega x⟫_ℝ - ⟪x, x₀⟫_ℝ * ⟪b, omega x⟫_ℝ := by
      funext x; rw [real_inner_comm b x, real_inner_comm x₀ x, mul_comm (⟪x₀, omega x⟫_ℝ)]
    rw [hrew, integral_sub hi1 hi2, integral_moment_antisymm hω hc hdiv x₀ b]
    ring
  have hdiff := hinner (-(∫ x, ⟪x, x₀⟫_ℝ • omega x) - ThinTube.cross x₀ (hydrodynamicImpulse omega))
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [inner_sub_right, hdiff, sub_self]))

/-- **Story 04 Part 3a — Dynamic KKS Hamiltonian characterization of Story 02's solution class:**
For smooth compactly supported solenoidal `ω₀` and any `M : EulerRigidMotion` with
`M.spin x = Ω × x`, existence of a global smooth Euler pressure (`IncompressibleEulerOn`)
is equivalent to the KKS Hamiltonian relative-equilibrium equation
`dE_{ω₀}(δ_η ω₀) = Ω_{ω₀}(d + Ω × ·, η)` for all `η : SolenoidalVariation`. -/
theorem relativeEquilibrium_iff_kks_hamiltonian
    {omega₀ : E → E} (hω : ContDiff ℝ ∞ omega₀) (hc : HasCompactSupport omega₀)
    (hdiv : ∀ x, rubanFiniteCore_div_x omega₀ x = 0)
    (M : EulerRigidMotion) (Ω : E) (hspin : ∀ x, M.spin x = ThinTube.cross Ω x) :
    (∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity (biotSavartVelocity omega₀)) p univ univ) ↔
    (∀ η : SolenoidalVariation,
      biotSavartCrossEnergy omega₀ (isovorticalVariation omega₀ η.eta) =
        kksForm omega₀ (fun x => M.drift + ThinTube.cross Ω x) η.eta) := by
  rw [eulerPressure_iff_variational_stationarity hω hc hdiv M Ω hspin]
  constructor
  · intro hstat η
    have h1 := constrainedEnergyImpulse_hasDerivAt_zero_kks hω hc hdiv η M.drift Ω
    have h0 := h1.unique (hstat η)
    linarith
  · intro hkks η
    have h1 := constrainedEnergyImpulse_hasDerivAt_zero_kks hω hc hdiv η M.drift Ω
    dsimp only at h1
    rwa [hkks η, sub_self] at h1

/-- **Story 04 Part 3b — Dynamical collinearity for translating whole-space Euler equilibria:**
If a pure translating profile `ω(t, y) = ω₀(y - t • d)` belongs to `WholeSpaceEulerVorticityClass`,
then conservation of `J_hd` forces `d × P_hd(ω₀) = 0`. -/
theorem translatingEquilibrium_drift_parallel_impulse
    (S : WholeSpaceEulerVorticityClass) (d : E)
    (htrans : ∀ t y, S.omega t y = S.omega 0 (y - t • d)) :
    ThinTube.cross d (hydrodynamicImpulse (S.omega 0)) = 0 := by
  have hJ1 := S.hydrodynamicAngularImpulse_conserved 1
  have h1 : S.omega 1 = fun y => S.omega 0 (y - d) := funext fun y => by
    simpa only [one_smul] using htrans 1 y
  rw [h1, (hydroAngularImpulse_translate_eq ((S.omega_space_smooth 0).of_le (by simp))
    (S.omega_hasCompactSupport 0) (S.omega_div_free 0) d).2] at hJ1
  simpa using hJ1

/-- **Story 04 Part 3c — Dynamical collinearity for axis-rotating whole-space Euler equilibria:**
If an axis-rotating profile `ω(t, y) = rotAxis k (ω_rot * t) (ω₀ (rotAxis k (-(ω_rot * t)) y))`
belongs to `WholeSpaceEulerVorticityClass`, then conservation of `P_hd` forces
`(ω_rot • e3 k) × P_hd(ω₀) = 0`. -/
theorem rotatingEquilibrium_spin_parallel_impulse
    (S : WholeSpaceEulerVorticityClass) (k : Fin 3) (ω_rot : ℝ)
    (hrot : ∀ t y, S.omega t y = rotAxis k (ω_rot * t) (S.omega 0 (rotAxis k (-(ω_rot * t)) y))) :
    ThinTube.cross (ω_rot • e3 k) (hydrodynamicImpulse (S.omega 0)) = 0 := by
  have hP_rot (t : ℝ) :
      hydrodynamicImpulse (S.omega t) = rotAxis k (ω_rot * t) (hydrodynamicImpulse (S.omega 0)) := by
    let R := rotAxis k (ω_rot * t)
    have hfun : S.omega t = fun y => R (S.omega 0 (R.symm y)) := funext (hrot t)
    unfold hydrodynamicImpulse
    rw [hfun, map_smul]
    congr 1
    have hmom := integrable_hydrodynamicImpulseDensity (S.omega_space_smooth 0).continuous
      (S.omega_hasCompactSupport 0)
    have hchg := R.measurePreserving.integral_comp' (f := R.toHomeomorph.toMeasurableEquiv)
      (g := fun y => ThinTube.cross y (R (S.omega 0 (R.symm y))))
    change (∫ z, ThinTube.cross (R z) (R (S.omega 0 (R.symm (R z))))) =
      ∫ y, ThinTube.cross y (R (S.omega 0 (R.symm y))) at hchg
    rw [← hchg]
    have hpt : (fun z => ThinTube.cross (R z) (R (S.omega 0 (R.symm (R z))))) =
        fun z => R (ThinTube.cross z (S.omega 0 z)) := by
      funext z; rw [R.symm_apply_apply, rotAxis_cross]
    rw [hpt]
    exact R.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hmom
  have hconst : (fun t => rotAxis k (ω_rot * t) (hydrodynamicImpulse (S.omega 0))) =
      fun _ => hydrodynamicImpulse (S.omega 0) :=
    funext fun t => (hP_rot t).symm.trans (S.hydrodynamicImpulse_conserved t)
  have hder0 : HasDerivAt (fun t => rotAxis k (ω_rot * t) (hydrodynamicImpulse (S.omega 0))) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  have hder1 : HasDerivAt (fun t => rotAxis k (ω_rot * t) (hydrodynamicImpulse (S.omega 0)))
      (ThinTube.cross (ω_rot • e3 k) (hydrodynamicImpulse (S.omega 0))) 0 := by
    have h0 : HasDerivAt (fun s => rotAxis k s (hydrodynamicImpulse (S.omega 0)))
        (ThinTube.cross (e3 k) (hydrodynamicImpulse (S.omega 0))) (ω_rot * 0) := by
      simpa only [mul_zero] using rotAxis_hasDerivAt_zero k (hydrodynamicImpulse (S.omega 0))
    have h := h0.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul ω_rot)
    have hsmul : ω_rot • ThinTube.cross (e3 k) (hydrodynamicImpulse (S.omega 0)) =
        ThinTube.cross (ω_rot • e3 k) (hydrodynamicImpulse (S.omega 0)) := by
      change ω_rot • crossCLM (e3 k) _ = crossCLM (ω_rot • e3 k) _
      rw [map_smul, smul_apply]
    simpa only [Function.comp_def, mul_one, hsmul] using h
  exact hder1.unique hder0

/-- **Story 04 Part 3d — Group-velocity energy–impulse relation at a Story 02 stationary state:**
Along any `UniformTangentPath` `P` whose tangent `P.δ = isovorticalVariation ω₀ η.eta`
starts at a Story 02 relative equilibrium `(ω₀, M, Ω)`, the energy variation satisfies the
exact Hamiltonian group-velocity law `dE/ds = ⟪M.drift, dP_hd/ds⟫ + ⟪Ω, dJ_hd/ds⟫`. -/
theorem groupVelocity_energy_impulse_identity
    (P : UniformTangentPath) (hω : ContDiff ℝ ∞ (P.path 0))
    (hc : HasCompactSupport (P.path 0)) (hdiv : ∀ x, rubanFiniteCore_div_x (P.path 0) x = 0)
    (η : SolenoidalVariation) (hδ : P.δ = isovorticalVariation (P.path 0) η.eta)
    (M : EulerRigidMotion) (Ω : E) (hspin : ∀ x, M.spin x = ThinTube.cross Ω x)
    (hEuler : ∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
      IncompressibleEulerOn (M.velocity (biotSavartVelocity (P.path 0))) p univ univ) :
    HasDerivAt (fun s => kineticEnergy (P.path s))
      (⟪M.drift, hydrodynamicImpulse P.δ⟫_ℝ +
        ⟪Ω, VariationalEulerBridge.hydrodynamicAngularImpulse P.δ⟫_ℝ) 0 := by
  have hstat := (eulerPressure_iff_variational_stationarity hω hc hdiv M Ω hspin).mp hEuler η
  have hlin := constrainedEnergyImpulse_isovortical_hasDerivAt_zero hω hc η M.drift Ω
  have h0 := hlin.unique hstat
  have hE := kineticEnergy_hasDerivAt_of_uniformTangent P
  refine hE.congr_deriv ?_
  rw [hδ]
  linarith

/-- **Explicit physical action and inertia readiness contract:**
Bundles the exact preconditions required before comparing classical hydrodynamic impulses
or effective hydrodynamic mass to physical electron mass `m_e` or action quantum `ħ`:
1. pinned spatial origin `x₀` (since `J_hd` shifts by `x₀ × P_hd`);
2. pinned rigid-motion actuation `(d, Ω)` with `d ≠ 0` and collinear impulse `d × P_hd = 0`;
3. independently sourced fluid mass density `ρ > 0` (distinct from target-calibrated `T007`);
4. unit-density effective inertial mass `m_hd = ⟪P_hd, d⟫ / ‖d‖²`, scaling linearly with `ρ`. -/
structure ActionInertiaReadiness where
  origin : E
  drift : E
  spin : E
  omega₀ : E → E
  rho : ℝ
  h_rho_pos : 0 < rho
  h_drift_ne : drift ≠ 0
  h_collinear : ThinTube.cross drift (hydrodynamicImpulse omega₀) = 0

/-- Physical linear impulse `P_phys = ρ · P_hd` and effective hydrodynamic inertial mass
`m_eff = ρ · ⟪P_hd, d⟫ / ‖d‖²` under the pinned `ActionInertiaReadiness` contract. -/
def ActionInertiaReadiness.effectiveMass (C : ActionInertiaReadiness) : ℝ :=
  C.rho * ⟪hydrodynamicImpulse C.omega₀, C.drift⟫_ℝ / ‖C.drift‖ ^ 2

/-- Under the collinearity condition `d × P_hd = 0`, the physical linear impulse equals
`m_eff • d` identically. -/
theorem ActionInertiaReadiness.physicalImpulse_eq_mass_smul_drift
    (C : ActionInertiaReadiness) :
    C.rho • hydrodynamicImpulse C.omega₀ = C.effectiveMass • C.drift := by
  have hd : ‖C.drift‖ ≠ 0 := norm_ne_zero_iff.mpr C.h_drift_ne
  -- BAC-CAB: `d × (d × P) = ⟨d, P⟩ d - ‖d‖² P = 0` ⇒ `‖d‖² P = ⟨P, d⟩ d`
  have hbac : ThinTube.cross C.drift (ThinTube.cross C.drift (hydrodynamicImpulse C.omega₀)) =
      ⟪hydrodynamicImpulse C.omega₀, C.drift⟫_ℝ • C.drift -
        ‖C.drift‖ ^ 2 • hydrodynamicImpulse C.omega₀ := by
    ext i
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    rcases finThree i with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_three, star_trivial, dotProduct, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring
  have hzero : ThinTube.cross C.drift (ThinTube.cross C.drift (hydrodynamicImpulse C.omega₀)) = 0 := by
    rw [C.h_collinear]; exact (crossCLM C.drift).map_zero
  have hP : ‖C.drift‖ ^ 2 • hydrodynamicImpulse C.omega₀ =
      ⟪hydrodynamicImpulse C.omega₀, C.drift⟫_ℝ • C.drift :=
    (sub_eq_zero.mp (hbac.symm.trans hzero)).symm
  unfold ActionInertiaReadiness.effectiveMass
  rw [div_eq_inv_mul, ← mul_assoc, mul_smul, ← hP, smul_smul]
  congr 1
  field_simp [hd]

/-- Explicit scope boundary: Story 04 closes classical whole-space impulse conservation and
KKS symplectic reduction, while concrete equilibrium existence, independent `ρ`/`m_e`, and
quantum spin-½ (`ħ`, `SU(2)`) remain explicitly `OPEN` / un-claimed. -/
theorem story04_preserves_spinHalf_boundary : ¬ ClassicalImpulseImpliesQuantumSpinHalf :=
  classicalImpulse_does_not_claim_spinHalf

end

end SST.Verification.EulerImpulseReduction
