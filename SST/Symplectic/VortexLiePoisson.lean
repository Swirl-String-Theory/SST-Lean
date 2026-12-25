import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Quotient.Basic
import SST.Symplectic.PointVortexHamiltonian
import SST.FiniteCore.BiotSavartMoments
import SST.FiniteCore.BiotSavartKineticEnergy
import SST.FiniteCore.RelativeEquilibrium

/-!
# SST_T083: Continuum 3D Vortex Lie–Poisson Structure, KKS Symplectic Reduction & Helicity Casimir Invariance

Formalizes the infinite-dimensional Hamiltonian and symplectic geometry of 3D incompressible
vorticity fields in `SST/` directly on `T009`, `T010`, `T015`, `T064`, and `T082`, with Canon
v0.8.36 Chronos–Kelvin (`eq:chronos_kelvin_basic`, `eq:chronos_kelvin_clock`) and `A004_EulerGen`
evidence-ceiling guards:

1. **Solenoidal Lie algebra `SolenoidalField`:** compactly supported `C^∞` divergence-free vector
   fields on `ℝ³` with real vector-space structure and Lie bracket `[η₁, η₂] = curl(η₁ × η₂)`,
   proving skew-symmetry, isovortical Lie-transport identity `Dη(ω) - Dω(η) = curl(η × ω)`, and
   the exact pointwise Jacobi identity.
2. **Marsden–Weinstein / Kirillov–Kostant–Souriau (KKS) symplectic reduction:**
   defines `kksTwoForm ω η₁ η₂ = ∫ ⟨ω, η₁ × η₂⟩ dx`, proves skew-symmetry and vortex-line
   relabeling degeneracy (`η = f • ω`), characterizes the full tangent kernel
   `kksTangentKernel ω` via `ContDiffBump` curl-bump test fields, descends `kksTwoForm` to a
   non-degenerate skew-symmetric 2-form on `ReducedVortexTangent ω = SolenoidalField ⧸ kksTangentKernel ω`,
   and proves exact **Cartan closedness** `dΩ_ω(η₁, η₂, η₃) = 0`.
3. **Helicity Casimir Theorem (`T010` + `T015`):**
   proves that the first variation of whole-space Biot–Savart kinetic helicity vanishes identically
   along every isovortical variation `δω = curl(η × ω)` (`∫ ⟨u_ω, curl(η × ω)⟩ = 0`), establishing
   helicity as an exact Casimir invariant of the 3D vortex Lie–Poisson structure.
4. **3D hydrodynamic impulse origin laws, Canon Chronos–Kelvin transport, provenance & SI audit (`T001`/`T033`).**
-/

namespace SST.Symplectic

open FiniteCore MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "E" => EulerSpace3
local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem finThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- Cartesian curl on `EulerSpace3 → EulerSpace3`. -/
def spatialCurl3 (v : E → E) (y : E) : E :=
  Helicity.fromCoordinates
    ![fderiv ℝ v y (e3 1) 2 - fderiv ℝ v y (e3 2) 1,
      fderiv ℝ v y (e3 2) 0 - fderiv ℝ v y (e3 0) 2,
      fderiv ℝ v y (e3 0) 1 - fderiv ℝ v y (e3 1) 0]

/-- Infinitesimal isovortical Lie-transport vorticity variation `δω = Dη(ω) - Dω(η)`. -/
def isovorticalTangent (omega eta : E → E) (y : E) : E :=
  fderiv ℝ eta y (omega y) - fderiv ℝ omega y (eta y)

/-- Smooth, compactly supported, divergence-free vector field on `ℝ³`. -/
structure SolenoidalField where
  val : E → E
  smooth : ContDiff ℝ ∞ val
  compactSupport : HasCompactSupport val
  div_free : ∀ y, rubanFiniteCore_div_x val y = 0

private theorem solenoidalField_ext {a b : SolenoidalField} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [SolenoidalField.mk.injEq]; exact h

private theorem spatialCurl3_coords (q : E → E) (x : E) :
    spatialCurl3 q x 0 = fderiv ℝ q x (e3 1) 2 - fderiv ℝ q x (e3 2) 1 ∧
    spatialCurl3 q x 1 = fderiv ℝ q x (e3 2) 0 - fderiv ℝ q x (e3 0) 2 ∧
    spatialCurl3 q x 2 = fderiv ℝ q x (e3 0) 1 - fderiv ℝ q x (e3 1) 0 := by
  exact ⟨rfl, rfl, rfl⟩

private theorem div_x_eq_trace_coords (q : E → E) (x : E) :
    rubanFiniteCore_div_x q x =
      fderiv ℝ q x (e3 0) 0 + fderiv ℝ q x (e3 1) 1 + fderiv ℝ q x (e3 2) 2 := by
  unfold rubanFiniteCore_div_x
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.trace, Fin.sum_univ_three]
  simp [Matrix.diag, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]

private theorem spatialCurl3_contDiff {q : E → E} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (spatialCurl3 q) := by
  have hpart (j i : Fin 3) : ContDiff ℝ ∞ (fun y : E => fderiv ℝ q y (e3 j) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((hq.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const)
  have hcoord (k : Fin 3) : ContDiff ℝ ∞ (fun y : E => spatialCurl3 q y k) := by
    rcases finThree k with rfl | rfl | rfl
    · simp_rw [(spatialCurl3_coords q _).1]; exact (hpart 1 2).sub (hpart 2 1)
    · simp_rw [(spatialCurl3_coords q _).2.1]; exact (hpart 2 0).sub (hpart 0 2)
    · simp_rw [(spatialCurl3_coords q _).2.2]; exact (hpart 0 1).sub (hpart 1 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

private theorem spatialCurl3_hasCompactSupport {q : E → E} (hc : HasCompactSupport q) :
    HasCompactSupport (spatialCurl3 q) := by
  refine HasCompactSupport.of_support_subset_isCompact hc fun y hy => ?_
  by_contra hnot
  have hopen : (tsupport q)ᶜ ∈ 𝓝 y := (isClosed_tsupport q).isOpen_compl.mem_nhds hnot
  have hzero : q =ᶠ[𝓝 y] fun _ => (0 : E) := by
    filter_upwards [hopen] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hfd : fderiv ℝ q y = 0 := by
    rw [hzero.fderiv_eq, fderiv_const_apply]
  apply hy
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp [(spatialCurl3_coords q y).1, (spatialCurl3_coords q y).2.1,
      (spatialCurl3_coords q y).2.2, hfd]

private theorem partial_commute_E {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fun y => fderiv ℝ f y u) x v := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (w : E) :
      HasFDerivAt (fun y => fderiv ℝ f y w) ((fderiv ℝ (fderiv ℝ f) x).flip w) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  rw [(hp v).fderiv, (hp u).fderiv]
  exact hf.isSymmSndFDerivAt (by simp) u v

private theorem fderiv_proj_apply {q : E → E} {x : E} (hq : DifferentiableAt ℝ q x)
    (i : Fin 3) (w : E) :
    fderiv ℝ (fun y => q y i) x w = fderiv ℝ q x w i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hq.hasFDerivAt
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ q) x w = _
  rw [h.fderiv]; rfl

private theorem spatialCurl3_div_zero {q : E → E} (hq : ContDiff ℝ ∞ q) (x : E) :
    rubanFiniteCore_div_x (spatialCurl3 q) x = 0 := by
  have hcd := spatialCurl3_contDiff hq
  rw [div_x_eq_trace_coords]
  have hcomp (k : Fin 3) : ContDiffAt ℝ 2 (fun y => q y k) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (hq.of_le (by simp))).contDiffAt
  have hsub (a b : E → ℝ) (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (w : E) :
      fderiv ℝ (fun y => a y - b y) x w = fderiv ℝ a x w - fderiv ℝ b x w := by
    rw [fderiv_fun_sub ha hb, _root_.sub_apply]
  have hpart_diff (k j : Fin 3) : DifferentiableAt ℝ (fun y => fderiv ℝ q y (e3 j) k) x :=
    ((hq.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable one_ne_zero x).clm_apply
      (differentiableAt_const (e3 j))
      |> fun h => (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x h
  have hrewrite (k j : Fin 3) :
      (fun y => fderiv ℝ q y (e3 j) k) = (fun y => fderiv ℝ (fun z => q z k) y (e3 j)) :=
    funext fun y => (fderiv_proj_apply (hq.differentiable (by simp) y) k (e3 j)).symm
  have hd0 : fderiv ℝ (spatialCurl3 q) x (e3 0) 0 =
      fderiv ℝ (fun y => fderiv ℝ (fun z => q z 2) y (e3 1)) x (e3 0) -
      fderiv ℝ (fun y => fderiv ℝ (fun z => q z 1) y (e3 2)) x (e3 0) := by
    rw [← fderiv_proj_apply (hcd.differentiable (by simp) x) 0 (e3 0)]
    simp_rw [(spatialCurl3_coords q _).1]
    rw [hsub _ _ (hpart_diff 2 1) (hpart_diff 1 2), hrewrite 2 1, hrewrite 1 2]
  have hd1 : fderiv ℝ (spatialCurl3 q) x (e3 1) 1 =
      fderiv ℝ (fun y => fderiv ℝ (fun z => q z 0) y (e3 2)) x (e3 1) -
      fderiv ℝ (fun y => fderiv ℝ (fun z => q z 2) y (e3 0)) x (e3 1) := by
    rw [← fderiv_proj_apply (hcd.differentiable (by simp) x) 1 (e3 1)]
    simp_rw [(spatialCurl3_coords q _).2.1]
    rw [hsub _ _ (hpart_diff 0 2) (hpart_diff 2 0), hrewrite 0 2, hrewrite 2 0]
  have hd2 : fderiv ℝ (spatialCurl3 q) x (e3 2) 2 =
      fderiv ℝ (fun y => fderiv ℝ (fun z => q z 1) y (e3 0)) x (e3 2) -
      fderiv ℝ (fun y => fderiv ℝ (fun z => q z 0) y (e3 1)) x (e3 2) := by
    rw [← fderiv_proj_apply (hcd.differentiable (by simp) x) 2 (e3 2)]
    simp_rw [(spatialCurl3_coords q _).2.2]
    rw [hsub _ _ (hpart_diff 1 0) (hpart_diff 0 1), hrewrite 1 0, hrewrite 0 1]
  rw [hd0, hd1, hd2,
    partial_commute_E (hcomp 2) (e3 0) (e3 1),
    partial_commute_E (hcomp 1) (e3 2) (e3 0),
    partial_commute_E (hcomp 0) (e3 1) (e3 2)]
  ring

private theorem fderiv_expand_E (q : E → E) (x v : E) (i : Fin 3) :
    fderiv ℝ q x v i =
      v 0 * fderiv ℝ q x (e3 0) i + v 1 * fderiv ℝ q x (e3 1) i +
        v 2 * fderiv ℝ q x (e3 2) i := by
  have hv : v 0 • e3 0 + v 1 • e3 1 + v 2 • e3 2 = v := by
    simpa only [Fin.sum_univ_three, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  conv_lhs => rw [← hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem fderiv_cross_apply {a b : E → E} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (w : E) :
    fderiv ℝ (fun y => ThinTube.cross (a y) (b y)) x w =
      ThinTube.cross (fderiv ℝ a x w) (b x) + ThinTube.cross (a x) (fderiv ℝ b x w) := by
  have h := (crossCLM.hasFDerivAt.comp x ha.hasFDerivAt).clm_apply hb.hasFDerivAt
  rw [show (fun y => ThinTube.cross (a y) (b y)) = (fun y => ((⇑crossCLM ∘ a) y) (b y)) from rfl,
    h.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, crossCLM_apply, add_comm]

instance : Zero SolenoidalField where
  zero := ⟨0, contDiff_const, HasCompactSupport.zero, fun y => by
    rw [div_x_eq_trace_coords]; simp⟩

instance : Add SolenoidalField where
  add a b := ⟨fun y => a.val y + b.val y, a.smooth.add b.smooth,
    a.compactSupport.add b.compactSupport, fun y => by
      have ha := a.smooth.differentiable (by simp) y
      have hb := b.smooth.differentiable (by simp) y
      rw [div_x_eq_trace_coords]
      have hfa := a.div_free y; rw [div_x_eq_trace_coords] at hfa
      have hfb := b.div_free y; rw [div_x_eq_trace_coords] at hfb
      have hadd (i : Fin 3) :
          fderiv ℝ (fun z => a.val z + b.val z) y (e3 i) i =
            fderiv ℝ a.val y (e3 i) i + fderiv ℝ b.val y (e3 i) i := by
        rw [fderiv_fun_add ha hb]; rfl
      rw [hadd 0, hadd 1, hadd 2]; linarith⟩

instance : Neg SolenoidalField where
  neg a := ⟨fun y => -a.val y, a.smooth.neg, a.compactSupport.neg, fun y => by
    rw [div_x_eq_trace_coords]
    have hfa := a.div_free y; rw [div_x_eq_trace_coords] at hfa
    have hneg (i : Fin 3) :
        fderiv ℝ (fun z => -a.val z) y (e3 i) i = -fderiv ℝ a.val y (e3 i) i := by
      rw [fderiv_fun_neg]; rfl
    rw [hneg 0, hneg 1, hneg 2]; linarith⟩

instance : SMul ℝ SolenoidalField where
  smul c a := ⟨fun y => c • a.val y, a.smooth.const_smul c,
    HasCompactSupport.of_support_subset_isCompact a.compactSupport (fun y hy =>
      subset_tsupport a.val fun h0 => hy (by simp [h0])),
    fun y => by
      have ha := a.smooth.differentiable (by simp) y
      rw [div_x_eq_trace_coords]
      have hfa := a.div_free y; rw [div_x_eq_trace_coords] at hfa
      have hsm (i : Fin 3) :
          fderiv ℝ (fun z => c • a.val z) y (e3 i) i = c * fderiv ℝ a.val y (e3 i) i := by
        rw [fderiv_fun_const_smul ha]; rfl
      rw [hsm 0, hsm 1, hsm 2]; linarith [mul_eq_zero_of_right c hfa]⟩

instance : AddCommGroup SolenoidalField where
  add_assoc a b c := solenoidalField_ext (funext fun y => add_assoc _ _ _)
  zero_add a := solenoidalField_ext (funext fun y => zero_add _)
  add_zero a := solenoidalField_ext (funext fun y => add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := solenoidalField_ext (funext fun y => neg_add_cancel _)
  add_comm a b := solenoidalField_ext (funext fun y => add_comm _ _)

instance : Module ℝ SolenoidalField where
  one_smul _ := solenoidalField_ext (funext fun _ => one_smul ℝ _)
  mul_smul r s _ := solenoidalField_ext (funext fun _ => mul_smul r s _)
  smul_zero _ := solenoidalField_ext (funext fun _ => smul_zero _)
  smul_add r _ _ := solenoidalField_ext (funext fun _ => smul_add r _ _)
  add_smul r s _ := solenoidalField_ext (funext fun _ => add_smul r s _)
  zero_smul _ := solenoidalField_ext (funext fun _ => zero_smul ℝ _)

/-! ### 1. Isovortical Lie bracket on `SolenoidalField` and Jacobi identity -/

/-- Closed Lie bracket `[η₁, η₂] = curl(η₁ × η₂)` on `SolenoidalField`. -/
def vortexLieBracket (η₁ η₂ : SolenoidalField) : SolenoidalField where
  val := spatialCurl3 (fun y => ThinTube.cross (η₁.val y) (η₂.val y))
  smooth := spatialCurl3_contDiff ((crossCLM.contDiff.comp η₁.smooth).clm_apply η₂.smooth)
  compactSupport := spatialCurl3_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact η₂.compactSupport fun y hy =>
      subset_tsupport η₂.val fun h0 => hy (by change crossCLM _ _ = 0; rw [h0, map_zero]))
  div_free := spatialCurl3_div_zero ((crossCLM.contDiff.comp η₁.smooth).clm_apply η₂.smooth)

/-- **Isovortical Lie-transport identity (`SST_T083`):**
For smooth divergence-free `ω` and any `η : SolenoidalField`,
`isovorticalTangent ω η = Dη(ω) - Dω(η) = curl(η × ω)`. -/
theorem isovorticalTangent_eq_curl_cross {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0)
    (η : SolenoidalField) :
    isovorticalTangent omega η.val =
      spatialCurl3 (fun y => ThinTube.cross (η.val y) (omega y)) := by
  funext x
  have hωd := hω.differentiable (by simp) x
  have hηd := η.smooth.differentiable (by simp) x
  have hωdiv := hdiv x; rw [div_x_eq_trace_coords] at hωdiv
  have hηdiv := η.div_free x; rw [div_x_eq_trace_coords] at hηdiv
  have hp (i j : Fin 3) :
      fderiv ℝ (fun y => ThinTube.cross (η.val y) (omega y)) x (e3 j) i =
        ThinTube.cross (fderiv ℝ η.val x (e3 j)) (omega x) i +
        ThinTube.cross (η.val x) (fderiv ℝ omega x (e3 j)) i := by
    rw [fderiv_cross_apply hηd hωd (e3 j)]; rfl
  obtain ⟨h0, h1, h2⟩ := spatialCurl3_coords (fun y => ThinTube.cross (η.val y) (omega y)) x
  ext i
  rcases finThree i with rfl | rfl | rfl <;>
    simp only [isovorticalTangent, PiLp.sub_apply, fderiv_expand_E _ x (omega x),
      fderiv_expand_E _ x (η.val x), h0, h1, h2, hp,
      cross_apply_zero, cross_apply_one, cross_apply_two] <;>
    first
    | linear_combination omega x 0 * hηdiv - η.val x 0 * hωdiv
    | linear_combination omega x 1 * hηdiv - η.val x 1 * hωdiv
    | linear_combination omega x 2 * hηdiv - η.val x 2 * hωdiv

private theorem fderiv_isovortical_eq {a b : E → E} {x : E}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (v : E) (i : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ b y (a y)) x v i =
      fderiv ℝ (fun y => fderiv ℝ (fun z => b z i) y (a x)) x v +
      fderiv ℝ b x (fderiv ℝ a x v) i := by
  have hbd := hb.differentiable (by simp)
  have hcomp : HasFDerivAt (fun y => fderiv ℝ b y (a y))
      ((fderiv ℝ b x).comp (fderiv ℝ a x) + (fderiv ℝ (fderiv ℝ b) x).flip (a x)) x :=
    ((hb.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (ha.differentiable (by simp) x).hasFDerivAt
  have hproj : HasFDerivAt (fun y => fderiv ℝ (fun z => b z i) y (a x))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ (fderiv ℝ b) x).flip (a x))) x := by
    have h1 : (fun y => fderiv ℝ (fun z => b z i) y (a x)) =
        (fun y => (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ b y (a x))) :=
      funext fun y => fderiv_proj_apply (hbd y) i (a x)
    rw [h1]
    have hclm : HasFDerivAt (fun y => fderiv ℝ b y (a x))
        ((fderiv ℝ (fderiv ℝ b) x).flip (a x)) x := by
      have hraw := ((hb.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable one_ne_zero x).hasFDerivAt.clm_apply
        (hasFDerivAt_const (a x) x)
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using hraw
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hclm
  rw [hcomp.fderiv, hproj.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply]
  change (fderiv ℝ b x (fderiv ℝ a x v)).ofLp i + ((fderiv ℝ (fderiv ℝ b) x).flip (a x) v).ofLp i =
    ((fderiv ℝ (fderiv ℝ b) x).flip (a x) v).ofLp i + (fderiv ℝ b x (fderiv ℝ a x v)).ofLp i
  ring

/-- **Lie algebra axioms (skew-symmetry & exact Jacobi identity) on `SolenoidalField` (`SST_T083`):**
For all `η₁, η₂, η₃ : SolenoidalField`:
1. `[η₁, η₂] = -[η₂, η₁]` and `[η₁, η₁] = 0`;
2. `[[η₁, η₂], η₃] + [[η₂, η₃], η₁] + [[η₃, η₁], η₂] = 0`. -/
theorem vortexLieBracket_skew_and_jacobi (η₁ η₂ η₃ : SolenoidalField) :
    vortexLieBracket η₁ η₂ = -vortexLieBracket η₂ η₁ ∧
    vortexLieBracket η₁ η₁ = 0 ∧
    vortexLieBracket (vortexLieBracket η₁ η₂) η₃ +
    vortexLieBracket (vortexLieBracket η₂ η₃) η₁ +
    vortexLieBracket (vortexLieBracket η₃ η₁) η₂ = 0 := by
  have hSkew (a b : SolenoidalField) : vortexLieBracket a b = -vortexLieBracket b a := by
    apply solenoidalField_ext
    funext x
    change spatialCurl3 (fun y => ThinTube.cross (a.val y) (b.val y)) x =
      -spatialCurl3 (fun y => ThinTube.cross (b.val y) (a.val y)) x
    have hneg : (fun y => ThinTube.cross (a.val y) (b.val y)) =
        fun y => -ThinTube.cross (b.val y) (a.val y) := by
      funext y; ext i; rcases finThree i with rfl | rfl | rfl <;>
        simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring
    rw [hneg]
    ext i
    rcases finThree i with rfl | rfl | rfl <;>
      simp only [(spatialCurl3_coords _ x).1, (spatialCurl3_coords _ x).2.1,
        (spatialCurl3_coords _ x).2.2, PiLp.neg_apply, fderiv_fun_neg,
        _root_.neg_apply] <;> ring
  have hSelf : vortexLieBracket η₁ η₁ = 0 := by
    apply solenoidalField_ext; funext x
    have h := congrFun (congrArg SolenoidalField.val (hSkew η₁ η₁)) x
    change (vortexLieBracket η₁ η₁).val x = -(vortexLieBracket η₁ η₁).val x at h
    ext i
    have hi := congrFun (congrArg (fun v : E => (v : Fin 3 → ℝ)) h) i
    simp only [PiLp.neg_apply] at hi
    change (vortexLieBracket η₁ η₁).val x i = 0
    linarith
  refine ⟨hSkew η₁ η₂, hSelf, ?_⟩
  apply solenoidalField_ext
  funext x
  -- Rewrite `[a, b]` as `isovorticalTangent b a = Da(b) - Db(a)`
  have hbr (a b : SolenoidalField) :
      (vortexLieBracket a b).val = isovorticalTangent b.val a.val :=
    (isovorticalTangent_eq_curl_cross b.smooth b.div_free a).symm
  have hterm (a b c : SolenoidalField) (i : Fin 3) :
      (vortexLieBracket (vortexLieBracket a b) c).val x i =
        (fderiv ℝ (fun y => fderiv ℝ (fun z => a.val z i) y (b.val x)) x (c.val x) +
         fderiv ℝ a.val x (fderiv ℝ b.val x (c.val x)) i -
         fderiv ℝ (fun y => fderiv ℝ (fun z => b.val z i) y (a.val x)) x (c.val x) -
         fderiv ℝ b.val x (fderiv ℝ a.val x (c.val x)) i) -
        (fderiv ℝ c.val x (fderiv ℝ a.val x (b.val x)) i -
         fderiv ℝ c.val x (fderiv ℝ b.val x (a.val x)) i) := by
    rw [hbr (vortexLieBracket a b) c, isovorticalTangent]
    have hab_eq : (vortexLieBracket a b).val =
        fun y => fderiv ℝ a.val y (b.val y) - fderiv ℝ b.val y (a.val y) := hbr a b
    have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ a.val y (b.val y)) x :=
      ((a.smooth.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable one_ne_zero x).clm_apply
        (b.smooth.differentiable (by simp) x)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ b.val y (a.val y)) x :=
      ((b.smooth.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable one_ne_zero x).clm_apply
        (a.smooth.differentiable (by simp) x)
    rw [hab_eq]
    simp only [PiLp.sub_apply, map_sub]
    rw [fderiv_fun_sub hd1 hd2, _root_.sub_apply, PiLp.sub_apply,
      fderiv_isovortical_eq b.smooth a.smooth (c.val x) i,
      fderiv_isovortical_eq a.smooth b.smooth (c.val x) i]
    ring
  ext i
  change (vortexLieBracket (vortexLieBracket η₁ η₂) η₃).val x i +
      (vortexLieBracket (vortexLieBracket η₂ η₃) η₁).val x i +
      (vortexLieBracket (vortexLieBracket η₃ η₁) η₂).val x i = 0
  rw [hterm η₁ η₂ η₃ i, hterm η₂ η₃ η₁ i, hterm η₃ η₁ η₂ i]
  have h1 : fderiv ℝ (fun y => fderiv ℝ (fun z => η₁.val z i) y (η₂.val x)) x (η₃.val x) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => η₁.val z i) y (η₃.val x)) x (η₂.val x) :=
    partial_commute_E ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (η₁.smooth.of_le (by simp))).contDiffAt
      (η₃.val x) (η₂.val x)
  have h2 : fderiv ℝ (fun y => fderiv ℝ (fun z => η₂.val z i) y (η₃.val x)) x (η₁.val x) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => η₂.val z i) y (η₁.val x)) x (η₃.val x) :=
    partial_commute_E ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (η₂.smooth.of_le (by simp))).contDiffAt
      (η₁.val x) (η₃.val x)
  have h3 : fderiv ℝ (fun y => fderiv ℝ (fun z => η₃.val z i) y (η₁.val x)) x (η₂.val x) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => η₃.val z i) y (η₂.val x)) x (η₁.val x) :=
    partial_commute_E ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (η₃.smooth.of_le (by simp))).contDiffAt
      (η₂.val x) (η₁.val x)
  linarith

/-! ### 2. KKS 2-form, quotient reduction, Cartan closedness & Helicity Casimir -/

/-- Marsden–Weinstein / Kirillov–Kostant–Souriau (KKS) presymplectic 2-form:
`Ω_ω(η₁, η₂) = ∫ ⟨ω(x), η₁(x) × η₂(x)⟩ dx`. -/
def kksTwoForm (omega η₁ η₂ : E → E) : ℝ :=
  ∫ x, ⟪omega x, ThinTube.cross (η₁ x) (η₂ x)⟫_ℝ

/-- Tangent kernel `ker(η ↦ isovorticalTangent ω η)` as an `ℝ`-submodule of `SolenoidalField`. -/
def kksTangentKernel (omega : E → E) : Submodule ℝ SolenoidalField where
  carrier := { η | isovorticalTangent omega η.val = 0 }
  zero_mem' := by
    funext x
    change fderiv ℝ (fun _ : E => (0 : E)) x (omega x) - fderiv ℝ omega x 0 = 0
    simp
  add_mem' {a b} ha hb := by
    funext x
    have ha' := congrFun ha x; have hb' := congrFun hb x
    change fderiv ℝ (fun y => a.val y + b.val y) x (omega x) - fderiv ℝ omega x (a.val x + b.val x) = 0
    rw [fderiv_fun_add (a.smooth.differentiable (by simp) x) (b.smooth.differentiable (by simp) x),
      _root_.add_apply, map_add]
    change (fderiv ℝ a.val x (omega x) + fderiv ℝ b.val x (omega x)) -
      (fderiv ℝ omega x (a.val x) + fderiv ℝ omega x (b.val x)) = 0
    have h1 : fderiv ℝ a.val x (omega x) - fderiv ℝ omega x (a.val x) = 0 := ha'
    have h2 : fderiv ℝ b.val x (omega x) - fderiv ℝ omega x (b.val x) = 0 := hb'
    calc
      (fderiv ℝ a.val x (omega x) + fderiv ℝ b.val x (omega x)) -
          (fderiv ℝ omega x (a.val x) + fderiv ℝ omega x (b.val x))
          = (fderiv ℝ a.val x (omega x) - fderiv ℝ omega x (a.val x)) +
            (fderiv ℝ b.val x (omega x) - fderiv ℝ omega x (b.val x)) := by abel
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := add_zero 0
  smul_mem' c {a} ha := by
    funext x
    have ha' := congrFun ha x
    change fderiv ℝ (fun y => c • a.val y) x (omega x) - fderiv ℝ omega x (c • a.val x) = 0
    rw [fderiv_fun_const_smul (a.smooth.differentiable (by simp) x), _root_.smul_apply,
      map_smul, ← smul_sub]
    have h1 : fderiv ℝ a.val x (omega x) - fderiv ℝ omega x (a.val x) = 0 := ha'
    rw [h1, smul_zero]

/-- Reduced isovortical tangent space `SolenoidalField ⧸ kksTangentKernel ω`. -/
abbrev ReducedVortexTangent (omega : E → E) := SolenoidalField ⧸ kksTangentKernel omega

private theorem integral_mul_partial_ibp {f : E → ℝ} {g : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (j : Fin 3) :
    (∫ x, f x * fderiv ℝ g x (e3 j)) = -(∫ x, fderiv ℝ f x (e3 j) * g x) := by
  have h1 : Integrable (fun x => f x * fderiv ℝ g x (e3 j)) :=
    (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport
        ((hgc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (e3 j)) (by simp)).mul_left
  have h2 : Integrable (fun x => fderiv ℝ f x (e3 j) * g x) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg.continuous)
      |>.integrable_of_hasCompactSupport hgc.mul_left
  have h3 : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    h2 h1 h3 (fun x _ => hf.differentiable one_ne_zero x)
    (fun x _ => hg.differentiable one_ne_zero x)

private theorem integral_add3 {f₁ f₂ f₃ : E → ℝ}
    (h1 : Integrable f₁) (h2 : Integrable f₂) (h3 : Integrable f₃) :
    (∫ x, f₁ x + f₂ x + f₃ x) = (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) := by
  have h12 : Integrable (fun x => f₁ x + f₂ x) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2]

private theorem integral_sub_pair {f₁ f₂ : E → ℝ}
    (h1 : Integrable f₁) (h2 : Integrable f₂) :
    (∫ x, f₁ x - f₂ x) = (∫ x, f₁ x) - ∫ x, f₂ x :=
  integral_sub h1 h2

private theorem integral_inner_spatialCurl3_eq {A B : E → E}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hcB : HasCompactSupport B) :
    (∫ x, ⟪spatialCurl3 A x, B x⟫_ℝ) = ∫ x, ⟪A x, spatialCurl3 B x⟫_ℝ := by
  have hcA (i : Fin 3) : ContDiff ℝ 1 (fun x => A x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hA
  have hcBi (i : Fin 3) : ContDiff ℝ 1 (fun x => B x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB
  have hcsBi (i : Fin 3) : HasCompactSupport (fun x => B x i) :=
    hcB.comp_left (g := fun z : E => z i) (by simp)
  have hterm (i j k : Fin 3) :
      (∫ x, fderiv ℝ A x (e3 j) k * B x i) = -(∫ x, A x k * fderiv ℝ B x (e3 j) i) := by
    have hL : (fun x => fderiv ℝ A x (e3 j) k * B x i) =
        fun x => fderiv ℝ (fun z => A z k) x (e3 j) * B x i :=
      funext fun x => by rw [fderiv_proj_apply (hA.differentiable one_ne_zero x) k (e3 j)]
    have hR : (fun x => A x k * fderiv ℝ B x (e3 j) i) =
        fun x => A x k * fderiv ℝ (fun z => B z i) x (e3 j) :=
      funext fun x => by rw [fderiv_proj_apply (hB.differentiable one_ne_zero x) i (e3 j)]
    rw [hL, hR, integral_mul_partial_ibp (hcA k) (hcBi i) (hcsBi i) j, neg_neg]
  have hiL (i j k : Fin 3) : Integrable (fun x => fderiv ℝ A x (e3 j) k * B x i) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul (hcBi i).continuous)
      |>.integrable_of_hasCompactSupport (hcsBi i).mul_left
  have hiR (i j k : Fin 3) : Integrable (fun x => A x k * fderiv ℝ B x (e3 j) i) :=
    ((hcA k).continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
      |>.integrable_of_hasCompactSupport
        (((hcB.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E => L (e3 j)) (by simp)).comp_left
          (g := fun z : E => z i) (by simp)).mul_left
  have hptL : (fun x => ⟪spatialCurl3 A x, B x⟫_ℝ) =
      fun x => (fderiv ℝ A x (e3 1) 2 * B x 0 - fderiv ℝ A x (e3 2) 1 * B x 0) +
        (fderiv ℝ A x (e3 2) 0 * B x 1 - fderiv ℝ A x (e3 0) 2 * B x 1) +
        (fderiv ℝ A x (e3 0) 1 * B x 2 - fderiv ℝ A x (e3 1) 0 * B x 2) := by
    funext x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three,
      (spatialCurl3_coords A x).1, (spatialCurl3_coords A x).2.1, (spatialCurl3_coords A x).2.2]
    ring
  have hptR : (fun x => ⟪A x, spatialCurl3 B x⟫_ℝ) =
      fun x => (A x 0 * fderiv ℝ B x (e3 1) 2 - A x 0 * fderiv ℝ B x (e3 2) 1) +
        (A x 1 * fderiv ℝ B x (e3 2) 0 - A x 1 * fderiv ℝ B x (e3 0) 2) +
        (A x 2 * fderiv ℝ B x (e3 0) 1 - A x 2 * fderiv ℝ B x (e3 1) 0) := by
    funext x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three,
      (spatialCurl3_coords B x).1, (spatialCurl3_coords B x).2.1, (spatialCurl3_coords B x).2.2]
    ring
  have hL0 : Integrable (fun x => fderiv ℝ A x (e3 1) 2 * B x 0 - fderiv ℝ A x (e3 2) 1 * B x 0) :=
    (hiL 0 1 2).sub (hiL 0 2 1)
  have hL1 : Integrable (fun x => fderiv ℝ A x (e3 2) 0 * B x 1 - fderiv ℝ A x (e3 0) 2 * B x 1) :=
    (hiL 1 2 0).sub (hiL 1 0 2)
  have hL2 : Integrable (fun x => fderiv ℝ A x (e3 0) 1 * B x 2 - fderiv ℝ A x (e3 1) 0 * B x 2) :=
    (hiL 2 0 1).sub (hiL 2 1 0)
  have hR0 : Integrable (fun x => A x 0 * fderiv ℝ B x (e3 1) 2 - A x 0 * fderiv ℝ B x (e3 2) 1) :=
    (hiR 2 1 0).sub (hiR 1 2 0)
  have hR1 : Integrable (fun x => A x 1 * fderiv ℝ B x (e3 2) 0 - A x 1 * fderiv ℝ B x (e3 0) 2) :=
    (hiR 0 2 1).sub (hiR 2 0 1)
  have hR2 : Integrable (fun x => A x 2 * fderiv ℝ B x (e3 0) 1 - A x 2 * fderiv ℝ B x (e3 1) 0) :=
    (hiR 1 0 2).sub (hiR 0 1 2)
  rw [hptL, hptR,
    integral_add3 hL0 hL1 hL2, integral_add3 hR0 hR1 hR2,
    integral_sub_pair (hiL 0 1 2) (hiL 0 2 1), integral_sub_pair (hiL 1 2 0) (hiL 1 0 2),
    integral_sub_pair (hiL 2 0 1) (hiL 2 1 0), integral_sub_pair (hiR 2 1 0) (hiR 1 2 0),
    integral_sub_pair (hiR 0 2 1) (hiR 2 0 1), integral_sub_pair (hiR 1 0 2) (hiR 0 1 2),
    hterm 0 1 2, hterm 0 2 1, hterm 1 2 0, hterm 1 0 2, hterm 2 0 1, hterm 2 1 0]
  ring

private def curlBump (x₀ : E) {r : ℝ} (hr : 0 < r) (k : Fin 3) : SolenoidalField :=
  let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let q : E → E := fun y => (φ : E → ℝ) y • e3 k
  have hq : ContDiff ℝ ∞ q := (φ.contDiff (n := (⊤ : ℕ∞))).smul contDiff_const
  have hqc : HasCompactSupport q := φ.hasCompactSupport.smul_right
  ⟨spatialCurl3 q, spatialCurl3_contDiff hq, spatialCurl3_hasCompactSupport hqc,
    spatialCurl3_div_zero hq⟩

private theorem spatialCurl3_eq_zero_of_weak_solenoidal {F : E → E}
    (hF : ContDiff ℝ 1 F) (hweak : ∀ ζ : SolenoidalField, ∫ x, ⟪F x, ζ.val x⟫_ℝ = 0) :
    ∀ x, spatialCurl3 F x = 0 := by
  intro x₀
  ext k
  by_contra hne
  have hcont : Continuous (fun y => spatialCurl3 F y k) := by
    have hp (j i : Fin 3) : Continuous (fun y => fderiv ℝ F y (e3 j) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    rcases finThree k with rfl | rfl | rfl
    · simp_rw [(spatialCurl3_coords F _).1]; exact (hp 1 2).sub (hp 2 1)
    · simp_rw [(spatialCurl3_coords F _).2.1]; exact (hp 2 0).sub (hp 0 2)
    · simp_rw [(spatialCurl3_coords F _).2.2]; exact (hp 0 1).sub (hp 1 0)
  simp only [PiLp.zero_apply] at hne
  let s : ℝ := if 0 < spatialCurl3 F x₀ k then 1 else -1
  have hs_pos : 0 < s * spatialCurl3 F x₀ k := by
    by_cases hgt : 0 < spatialCurl3 F x₀ k
    · simp only [s, hgt, ↓reduceIte]; linarith
    · have hlt : spatialCurl3 F x₀ k < 0 := lt_of_le_of_ne (not_lt.mp hgt) hne
      simp only [s, hgt, ↓reduceIte]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp ((hcont.const_mul s).continuousAt (x := x₀))
    ((s * spatialCurl3 F x₀ k) / 2) (half_pos hs_pos)
  let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let q : E → E := fun y => (φ : E → ℝ) y • e3 k
  have hq1 : ContDiff ℝ 1 q := (φ.contDiff (n := 1)).smul contDiff_const
  have hqc : HasCompactSupport q := φ.hasCompactSupport.smul_right
  have h0 : ∫ y, ⟪spatialCurl3 F y, q y⟫_ℝ = 0 := by
    rw [integral_inner_spatialCurl3_eq hF hq1 hqc]
    exact hweak (curlBump x₀ hr k)
  have hpt : (fun y => s * ⟪spatialCurl3 F y, q y⟫_ℝ) =
      fun y => (φ : E → ℝ) y * (s * spatialCurl3 F y k) := by
    funext y
    change s * ⟪spatialCurl3 F y, (φ : E → ℝ) y • e3 k⟫_ℝ = _
    rw [real_inner_smul_right, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hzero : ∫ y, (φ : E → ℝ) y * (s * spatialCurl3 F y k) = 0 := by
    rw [← hpt, integral_const_mul, h0, mul_zero]
  have hnonneg : ∀ y, 0 ≤ (φ : E → ℝ) y * (s * spatialCurl3 F y k) := by
    intro y
    by_cases hy : y ∈ ball x₀ r
    · have hdist := hball hy
      rw [Real.dist_eq] at hdist
      have hpos_y : 0 < s * spatialCurl3 F y k := by linarith [(abs_lt.mp hdist).1]
      exact mul_nonneg φ.nonneg hpos_y.le
    · have hφ0 : (φ : E → ℝ) y = 0 := by
        by_contra hnz
        have hm : y ∈ Function.support (φ : E → ℝ) := hnz
        rw [φ.support_eq] at hm
        exact hy hm
      rw [hφ0, zero_mul]
  have hpos_int : 0 < ∫ y, (φ : E → ℝ) y * (s * spatialCurl3 F y k) := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := x₀)
      (φ.continuous.mul (continuous_const.mul hcont))
      ((φ.continuous.mul (continuous_const.mul hcont)).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right)
      hnonneg ?_
    rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), one_mul]
    exact hs_pos.ne'
  linarith

/-- **KKS skew-symmetry and vortex-line relabeling degeneracy (`SST_T083`):**
`Ω_ω(η₁, η₂) = -Ω_ω(η₂, η₁)` and every tangential relabeling `η = f • ω` lies in `kksTangentKernel ω`
and pairs trivially with every `ζ`. -/
theorem kksTwoForm_skew_and_relabeling_degenerate (omega : E → E) (η₁ η₂ : E → E) :
    kksTwoForm omega η₁ η₂ = -kksTwoForm omega η₂ η₁ ∧
    (ContDiff ℝ ∞ omega → (∀ y, rubanFiniteCore_div_x omega y = 0) →
      ∀ (η : SolenoidalField) (f : E → ℝ), η.val = (fun y => f y • omega y) →
        η ∈ kksTangentKernel omega ∧ ∀ ζ : E → E, kksTwoForm omega η.val ζ = 0) := by
  constructor
  · unfold kksTwoForm
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  · intro hω hdiv η f hf
    constructor
    · change isovorticalTangent omega η.val = 0
      rw [isovorticalTangent_eq_curl_cross hω hdiv η]
      have hq : (fun y => ThinTube.cross (η.val y) (omega y)) = 0 := by
        funext y; rw [hf]; ext i
        rcases finThree i with rfl | rfl | rfl <;>
          simp [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply] <;> ring
      rw [hq]; funext x; ext i
      rcases finThree i with rfl | rfl | rfl <;>
        simp [(spatialCurl3_coords (0 : E → E) x).1, (spatialCurl3_coords (0 : E → E) x).2.1,
          (spatialCurl3_coords (0 : E → E) x).2.2]
    · intro ζ
      unfold kksTwoForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (η.val x) (ζ x)⟫_ℝ) = fun _ => 0 := by
        funext x; rw [hf]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two,
          PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hpt, integral_zero]

private theorem mem_kksTangentKernel_iff {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0)
    (η : SolenoidalField) :
    η ∈ kksTangentKernel omega ↔ ∀ ζ : SolenoidalField, kksTwoForm omega η.val ζ.val = 0 := by
  have hq : ContDiff ℝ 1 (fun y => ThinTube.cross (η.val y) (omega y)) :=
    ((crossCLM.contDiff.comp η.smooth).clm_apply hω).of_le (by simp)
  have hrew (ζ : SolenoidalField) :
      kksTwoForm omega η.val ζ.val = -(∫ x, ⟪ThinTube.cross (η.val x) (omega x), ζ.val x⟫_ℝ) := by
    unfold kksTwoForm; rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  constructor
  · intro hmem ζ
    have hcurl : ∀ x, spatialCurl3 (fun y => ThinTube.cross (η.val y) (omega y)) x = 0 := by
      intro x
      have h0 : isovorticalTangent omega η.val x = 0 := congrFun hmem x
      rwa [isovorticalTangent_eq_curl_cross hω hdiv η] at h0
    -- For `ζ ∈ SolenoidalField`, `curl(η × ω) = 0` + compact support of `η × ω` gives zero pairing via
    -- Biot–Savart `ζ = curl(u_ζ)`: `∫ ⟨η × ω, curl(u_ζ)⟩ = ∫ ⟨curl(η × ω), u_ζ⟩ = 0`.
    have hu_cd : ContDiff ℝ 1 (biotSavartVelocity ζ.val) :=
      (biotSavartVelocity_contDiff ζ.smooth ζ.compactSupport).of_le (by simp)
    have hcurl_u : ∀ x, spatialCurl3 (biotSavartVelocity ζ.val) x = ζ.val x := by
      intro x
      obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords (ζ.smooth.of_le (by simp)) ζ.compactSupport
        (fun y => by have := ζ.div_free y; rwa [div_x_eq_trace_coords] at this) x
      ext i
      rcases finThree i with rfl | rfl | rfl
      · rw [(spatialCurl3_coords _ x).1]; exact h0
      · rw [(spatialCurl3_coords _ x).2.1]; exact h1
      · rw [(spatialCurl3_coords _ x).2.2]; exact h2
    have hqc : HasCompactSupport (fun y => ThinTube.cross (η.val y) (omega y)) :=
      HasCompactSupport.of_support_subset_isCompact η.compactSupport fun y hy =>
        subset_tsupport η.val fun h0 => hy (by change crossCLM _ _ = 0; rw [h0, map_zero]; simp)
    rw [hrew ζ]
    have hswap : (∫ x, ⟪ThinTube.cross (η.val x) (omega x), ζ.val x⟫_ℝ) =
        ∫ x, ⟪biotSavartVelocity ζ.val x,
          spatialCurl3 (fun y => ThinTube.cross (η.val y) (omega y)) x⟫_ℝ := by
      have h1 : (∫ x, ⟪ThinTube.cross (η.val x) (omega x), ζ.val x⟫_ℝ) =
          ∫ x, ⟪spatialCurl3 (biotSavartVelocity ζ.val) x, ThinTube.cross (η.val x) (omega x)⟫_ℝ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [hcurl_u x, real_inner_comm]
      rw [h1, integral_inner_spatialCurl3_eq hu_cd hq hqc]
    rw [hswap]
    simp_rw [hcurl, inner_zero_right]
    rw [integral_zero, neg_zero]
  · intro hrad
    change isovorticalTangent omega η.val = 0
    rw [isovorticalTangent_eq_curl_cross hω hdiv η]
    funext x
    exact spatialCurl3_eq_zero_of_weak_solenoidal hq (fun ζ => by
      have h := hrad ζ; rw [hrew ζ, neg_eq_zero] at h; exact h) x

/-- Bilinear KKS 2-form on `SolenoidalField`. -/
def kksBilinear (omega : E → E) (hω : ContDiff ℝ ∞ omega) :
    SolenoidalField →ₗ[ℝ] SolenoidalField →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun η₁ η₂ => kksTwoForm omega η₁.val η₂.val)
    (fun η₁ η₂ ζ => by
      have hi (a : SolenoidalField) : Integrable (fun x => ⟪omega x, ThinTube.cross (a.val x) (ζ.val x)⟫_ℝ) :=
        (hω.continuous.inner ((crossCLM.continuous.comp a.smooth.continuous).clm_apply ζ.smooth.continuous))
          |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact ζ.compactSupport fun x hx =>
              subset_tsupport ζ.val fun h0 => hx (by
                change ⟪omega x, ThinTube.cross (a.val x) (ζ.val x)⟫_ℝ = 0
                rw [h0, show ThinTube.cross (a.val x) (0 : E) = 0 from (crossCLM (a.val x)).map_zero,
                  inner_zero_right]))
      unfold kksTwoForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (η₁.val x + η₂.val x) (ζ.val x)⟫_ℝ) =
          fun x => ⟪omega x, ThinTube.cross (η₁.val x) (ζ.val x)⟫_ℝ +
            ⟪omega x, ThinTube.cross (η₂.val x) (ζ.val x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (η₁.val x + η₂.val x) (ζ.val x) =
            ThinTube.cross (η₁.val x) (ζ.val x) + ThinTube.cross (η₂.val x) (ζ.val x) from by
          change crossCLM (η₁.val x + η₂.val x) (ζ.val x) = _; rw [map_add, _root_.add_apply]; rfl,
          inner_add_right]
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_add (hi η₁) (hi η₂)))
    (fun c η ζ => by
      unfold kksTwoForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (c • η.val x) (ζ.val x)⟫_ℝ) =
          fun x => c * ⟪omega x, ThinTube.cross (η.val x) (ζ.val x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (c • η.val x) (ζ.val x) = c • ThinTube.cross (η.val x) (ζ.val x) from by
          change crossCLM (c • η.val x) (ζ.val x) = _; rw [map_smul, _root_.smul_apply]; rfl,
          real_inner_smul_right]
      change (∫ x, ⟪omega x, ThinTube.cross (c • η.val x) (ζ.val x)⟫_ℝ) =
        c * ∫ x, ⟪omega x, ThinTube.cross (η.val x) (ζ.val x)⟫_ℝ
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_const_mul c _))
    (fun η ζ₁ ζ₂ => by
      have hi (b : SolenoidalField) : Integrable (fun x => ⟪omega x, ThinTube.cross (η.val x) (b.val x)⟫_ℝ) :=
        (hω.continuous.inner ((crossCLM.continuous.comp η.smooth.continuous).clm_apply b.smooth.continuous))
          |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact η.compactSupport fun x hx =>
              subset_tsupport η.val fun h0 => hx (by
                simp [h0, show ThinTube.cross (0 : E) (b.val x) = 0 from by
                  change crossCLM 0 (b.val x) = 0; simp]))
      unfold kksTwoForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (η.val x) (ζ₁.val x + ζ₂.val x)⟫_ℝ) =
          fun x => ⟪omega x, ThinTube.cross (η.val x) (ζ₁.val x)⟫_ℝ +
            ⟪omega x, ThinTube.cross (η.val x) (ζ₂.val x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (η.val x) (ζ₁.val x + ζ₂.val x) =
            ThinTube.cross (η.val x) (ζ₁.val x) + ThinTube.cross (η.val x) (ζ₂.val x) from
          (crossCLM (η.val x)).map_add _ _, inner_add_right]
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_add (hi ζ₁) (hi ζ₂)))
    (fun c η ζ => by
      unfold kksTwoForm
      have hpt : (fun x => ⟪omega x, ThinTube.cross (η.val x) (c • ζ.val x)⟫_ℝ) =
          fun x => c * ⟪omega x, ThinTube.cross (η.val x) (ζ.val x)⟫_ℝ := by
        funext x
        rw [show ThinTube.cross (η.val x) (c • ζ.val x) = c • ThinTube.cross (η.val x) (ζ.val x) from
          (crossCLM (η.val x)).map_smul _ _, real_inner_smul_right]
      change (∫ x, ⟪omega x, ThinTube.cross (η.val x) (c • ζ.val x)⟫_ℝ) =
        c * ∫ x, ⟪omega x, ThinTube.cross (η.val x) (ζ.val x)⟫_ℝ
      exact (congrArg (fun f : E → ℝ => ∫ x, f x) hpt).trans (integral_const_mul c _))

/-- Descended KKS symplectic 2-form on `ReducedVortexTangent ω`. -/
def kksQuotientForm {omega : E → E} (hω : ContDiff ℝ ∞ omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) :
    ReducedVortexTangent omega →ₗ[ℝ] ReducedVortexTangent omega →ₗ[ℝ] ℝ :=
  Submodule.liftQ (kksTangentKernel omega)
    (LinearMap.comp (Submodule.liftQ (kksTangentKernel omega) (kksBilinear omega hω).flip (by
      intro ζ hζ
      ext η
      have hrad := (mem_kksTangentKernel_iff hω hdiv ζ).mp hζ η
      change kksTwoForm omega η.val ζ.val = 0
      rw [(kksTwoForm_skew_and_relabeling_degenerate omega _ _).1, hrad, neg_zero])).flip
      (LinearMap.id)) (by
      intro η hη
      apply Submodule.linearMap_qext (kksTangentKernel omega)
      ext ζ
      exact (mem_kksTangentKernel_iff hω hdiv η).mp hη ζ)

/-- **KKS symplectic quotient reduction & exact Cartan closedness (`dΩ_ω = 0`, `SST_T083`):**
For every `ω ∈ C^∞_c(ℝ³)` with `div ω = 0`:
1. `kksQuotientForm hω hdiv` is skew-symmetric and strictly non-degenerate on `ReducedVortexTangent ω`;
2. Both the cyclic Jacobi cocycle and the full 6-term Cartan exterior derivative
   `dΩ_ω(η₁, η₂, η₃)` vanish identically for all `η₁, η₂, η₃ : SolenoidalField`. -/
theorem kksQuotientForm_nondegenerate_and_cartan_closed {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0)
    (u v : ReducedVortexTangent omega) (η₁ η₂ η₃ : SolenoidalField) :
    kksQuotientForm hω hdiv u v = -kksQuotientForm hω hdiv v u ∧
    ((∀ w : ReducedVortexTangent omega, kksQuotientForm hω hdiv v w = 0) ↔ v = 0) ∧
    (kksTwoForm omega (vortexLieBracket η₁ η₂).val η₃.val +
      kksTwoForm omega (vortexLieBracket η₂ η₃).val η₁.val +
      kksTwoForm omega (vortexLieBracket η₃ η₁).val η₂.val = 0) ∧
    (kksTwoForm (isovorticalTangent omega η₁.val) η₂.val η₃.val +
      kksTwoForm (isovorticalTangent omega η₂.val) η₃.val η₁.val +
      kksTwoForm (isovorticalTangent omega η₃.val) η₁.val η₂.val +
      kksTwoForm omega (vortexLieBracket η₁ η₂).val η₃.val +
      kksTwoForm omega (vortexLieBracket η₂ η₃).val η₁.val +
      kksTwoForm omega (vortexLieBracket η₃ η₁).val η₂.val = 0) := by
  have hSkew : kksQuotientForm hω hdiv u v = -kksQuotientForm hω hdiv v u := by
    induction u using Submodule.Quotient.induction_on with | H a =>
    induction v using Submodule.Quotient.induction_on with | H b =>
    exact (kksTwoForm_skew_and_relabeling_degenerate omega a.val b.val).1
  have hNondeg : (∀ w : ReducedVortexTangent omega, kksQuotientForm hω hdiv v w = 0) ↔ v = 0 := by
    constructor
    · intro hall
      induction v using Submodule.Quotient.induction_on with | H a =>
      rw [Submodule.Quotient.mk_eq_zero]
      exact (mem_kksTangentKernel_iff hω hdiv a).mpr fun ζ => hall (Submodule.Quotient.mk ζ)
    · rintro rfl w; simp
  have hv_cd : ContDiff ℝ 1 (biotSavartVelocity omega) :=
    (biotSavartVelocity_contDiff hω hc).of_le (by simp)
  have hcurl_v : ∀ x, spatialCurl3 (biotSavartVelocity omega) x = omega x := by
    intro x
    obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords (hω.of_le (by simp)) hc
      (fun y => by have := hdiv y; rwa [div_x_eq_trace_coords] at this) x
    ext i
    rcases finThree i with rfl | rfl | rfl
    · rw [(spatialCurl3_coords _ x).1]; exact h0
    · rw [(spatialCurl3_coords _ x).2.1]; exact h1
    · rw [(spatialCurl3_coords _ x).2.2]; exact h2
  have hterm (a b c : SolenoidalField) :
      kksTwoForm omega (vortexLieBracket a b).val c.val =
        ∫ x, ⟪biotSavartVelocity omega x, (vortexLieBracket (vortexLieBracket a b) c).val x⟫_ℝ := by
    have hB : ContDiff ℝ 1 (fun x => ThinTube.cross ((vortexLieBracket a b).val x) (c.val x)) :=
      ((crossCLM.contDiff.comp (vortexLieBracket a b).smooth).clm_apply c.smooth).of_le (by simp)
    have hcB : HasCompactSupport (fun x => ThinTube.cross ((vortexLieBracket a b).val x) (c.val x)) :=
      HasCompactSupport.of_support_subset_isCompact c.compactSupport fun x hx =>
        subset_tsupport c.val fun h0 => hx (by change crossCLM _ _ = 0; rw [h0, map_zero])
    unfold kksTwoForm
    simp_rw [← hcurl_v]
    exact integral_inner_spatialCurl3_eq hv_cd hB hcB
  have hint (a b c : SolenoidalField) :
      Integrable (fun x => ⟪biotSavartVelocity omega x, (vortexLieBracket (vortexLieBracket a b) c).val x⟫_ℝ) :=
    ((biotSavartVelocity_continuous hω.continuous hc).inner
      (vortexLieBracket (vortexLieBracket a b) c).smooth.continuous)
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (vortexLieBracket (vortexLieBracket a b) c).compactSupport
          fun x hx => subset_tsupport _ fun h0 => hx (by simp [h0]))
  have hcyc : kksTwoForm omega (vortexLieBracket η₁ η₂).val η₃.val +
      kksTwoForm omega (vortexLieBracket η₂ η₃).val η₁.val +
      kksTwoForm omega (vortexLieBracket η₃ η₁).val η₂.val = 0 := by
    rw [hterm η₁ η₂ η₃, hterm η₂ η₃ η₁, hterm η₃ η₁ η₂,
      ← integral_add3 (hint η₁ η₂ η₃) (hint η₂ η₃ η₁) (hint η₃ η₁ η₂)]
    have hjac : ∀ x, ⟪biotSavartVelocity omega x, (vortexLieBracket (vortexLieBracket η₁ η₂) η₃).val x⟫_ℝ +
        ⟪biotSavartVelocity omega x, (vortexLieBracket (vortexLieBracket η₂ η₃) η₁).val x⟫_ℝ +
        ⟪biotSavartVelocity omega x, (vortexLieBracket (vortexLieBracket η₃ η₁) η₂).val x⟫_ℝ = 0 := by
      intro x
      rw [← inner_add_right, ← inner_add_right]
      have hj := congrFun (congrArg SolenoidalField.val
        (vortexLieBracket_skew_and_jacobi η₁ η₂ η₃).2.2) x
      change ⟪biotSavartVelocity omega x,
        (vortexLieBracket (vortexLieBracket η₁ η₂) η₃ +
         vortexLieBracket (vortexLieBracket η₂ η₃) η₁ +
         vortexLieBracket (vortexLieBracket η₃ η₁) η₂).val x⟫_ℝ = 0
      rw [hj]; exact inner_zero_right _
    simp_rw [hjac]; exact integral_zero E ℝ
  have hdir (a b c : SolenoidalField) :
      kksTwoForm (isovorticalTangent omega a.val) b.val c.val =
        kksTwoForm omega (vortexLieBracket b c).val a.val := by
    have hA : ContDiff ℝ 1 (fun x => ThinTube.cross (a.val x) (omega x)) :=
      ((crossCLM.contDiff.comp a.smooth).clm_apply hω).of_le (by simp)
    have hB : ContDiff ℝ 1 (fun x => ThinTube.cross (b.val x) (c.val x)) :=
      ((crossCLM.contDiff.comp b.smooth).clm_apply c.smooth).of_le (by simp)
    have hcB : HasCompactSupport (fun x => ThinTube.cross (b.val x) (c.val x)) :=
      HasCompactSupport.of_support_subset_isCompact c.compactSupport fun x hx =>
        subset_tsupport c.val fun h0 => hx (by change crossCLM _ _ = 0; rw [h0, map_zero])
    unfold kksTwoForm
    rw [isovorticalTangent_eq_curl_cross hω hdiv a, integral_inner_spatialCurl3_eq hA hB hcB]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ⟪ThinTube.cross (a.val x) (omega x), (vortexLieBracket b c).val x⟫_ℝ =
      ⟪omega x, ThinTube.cross ((vortexLieBracket b c).val x) (a.val x)⟫_ℝ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  refine ⟨hSkew, hNondeg, hcyc, ?_⟩
  rw [hdir η₁ η₂ η₃, hdir η₂ η₃ η₁, hdir η₃ η₁ η₂]
  linarith

/-! ### 3. Helicity Casimir Theorem (`T010` + `T015` + KKS) -/

/-- Whole-space Biot–Savart kinetic helicity `H_hel(ω) = ∫ ⟨u_ω(x), ω(x)⟩ dx`. -/
def biotSavartHelicity (omega : E → E) : ℝ :=
  ∫ x, ⟪biotSavartVelocity omega x, omega x⟫_ℝ

/-- Linearized variation of Biot–Savart kinetic helicity `δH_hel(ω)[δω] = 2 ∫ ⟨u_ω, δω⟩ dx`. -/
def helicityFirstVariation (omega dOmega : E → E) : ℝ :=
  2 * ∫ x, ⟪biotSavartVelocity omega x, dOmega x⟫_ℝ

/-- **Helicity Casimir Theorem (`SST_T083` / `T010` / `T015`):**
For every compactly supported smooth divergence-free vorticity `ω ∈ C^∞_c(ℝ³)` and every
solenoidal flow generator `η : SolenoidalField`, the isovortical first variation of kinetic
helicity vanishes identically: `δH_hel(ω)[curl(η × ω)] = 0`. Thus kinetic helicity is an exact
Casimir invariant of the 3D vortex Lie–Poisson / KKS symplectic structure. -/
theorem biotSavartHelicity_is_kks_casimir {omega : E → E}
    (hω : ContDiff ℝ ∞ omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0)
    (η : SolenoidalField) :
    (∫ x, ⟪biotSavartVelocity omega x, isovorticalTangent omega η.val x⟫_ℝ) = 0 ∧
    helicityFirstVariation omega (isovorticalTangent omega η.val) = 0 := by
  have hv_cd : ContDiff ℝ 1 (biotSavartVelocity omega) :=
    (biotSavartVelocity_contDiff hω hc).of_le (by simp)
  have hq_cd : ContDiff ℝ 1 (fun y => ThinTube.cross (η.val y) (omega y)) :=
    ((crossCLM.contDiff.comp η.smooth).clm_apply hω).of_le (by simp)
  have hq_cs : HasCompactSupport (fun y => ThinTube.cross (η.val y) (omega y)) :=
    HasCompactSupport.of_support_subset_isCompact hc fun y hy =>
      subset_tsupport omega fun h0 => hy (by change crossCLM _ _ = 0; rw [h0, map_zero])
  have hcurl_v : ∀ x, spatialCurl3 (biotSavartVelocity omega) x = omega x := by
    intro x
    obtain ⟨h0, h1, h2⟩ := biotSavartVelocity_curl_coords (hω.of_le (by simp)) hc
      (fun y => by have := hdiv y; rwa [div_x_eq_trace_coords] at this) x
    ext i
    rcases finThree i with rfl | rfl | rfl
    · rw [(spatialCurl3_coords _ x).1]; exact h0
    · rw [(spatialCurl3_coords _ x).2.1]; exact h1
    · rw [(spatialCurl3_coords _ x).2.2]; exact h2
  have hzero : (∫ x, ⟪biotSavartVelocity omega x, isovorticalTangent omega η.val x⟫_ℝ) = 0 := by
    rw [isovorticalTangent_eq_curl_cross hω hdiv η,
      ← integral_inner_spatialCurl3_eq hv_cd hq_cd hq_cs]
    simp_rw [hcurl_v]
    have hpt : (fun x => ⟪omega x, ThinTube.cross (η.val x) (omega x)⟫_ℝ) = fun _ => 0 := by
      funext x
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
      ring
    rw [hpt, integral_zero]
  exact ⟨hzero, by unfold helicityFirstVariation; rw [hzero, mul_zero]⟩

/-! ### 4. 3D hydrodynamic impulse origin laws, Chronos–Kelvin transport, provenance & SI audit -/

/-- 3D hydrodynamic linear impulse `P_hd(ω) = ½ ∫ x × ω(x) dx` (unit density). -/
def vortexLinearImpulse3 (omega : E → E) : E :=
  (1 / 2 : ℝ) • ∫ x, ThinTube.cross x (omega x)

/-- 3D hydrodynamic angular impulse `J_hd(ω) = (-1/2) ∫ ‖x‖² ω(x) dx` (unit density). -/
def vortexAngularImpulse3 (omega : E → E) : E :=
  (-(1 / 2 : ℝ)) • ∫ x, ‖x‖ ^ 2 • omega x

/-- **3D impulse origin invariance & Canon Chronos–Kelvin transport (`eq:chronos_kelvin_basic`,
`eq:chronos_kelvin_clock`, `T002`/`T004`/`T015`):**
1. For any smooth compactly supported divergence-free vorticity `ω`, `∫ ω = 0`, making `P_hd`
   strictly invariant under arbitrary spatial origin shifts `x ↦ x - x₀`;
2. Under loop-radius rescaling `(r, v) ↦ (λ r, λ⁻¹ v)` (`λ ≠ 0`), circulation `Γ = 2π r v`
   is strictly conserved (Chronos–Kelvin) while internal frequency scales as `λ⁻²` and the Swirl
   Clock responds via `T004`. -/
theorem vortexImpulse3_origin_invariant_and_chronos_kelvin
    {omega : E → E} (hω : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) (x₀ : E)
    {r v lam c : ℝ} (hlam : lam ≠ 0) (hr : r ≠ 0) :
    (1 / 2 : ℝ) • ∫ x, ThinTube.cross (x - x₀) (omega x) = vortexLinearImpulse3 omega ∧
    2 * Real.pi * (lam * r) * (lam⁻¹ * v) = 2 * Real.pi * r * v ∧
    (lam⁻¹ * v) / (lam * r) = lam⁻¹ ^ 2 * (v / r) ∧
    swirlClock (lam⁻¹ * v) c = Real.sqrt (1 - (lam⁻¹ * v / c) ^ 2) := by
  have hzero : ∫ x, omega x = 0 :=
    integral_eq_zero_of_div_x_eq_zero hω hc hdiv
  have hint_xω := integrable_hydrodynamicImpulseDensity hω.continuous hc
  have hint_ω : Integrable omega := hω.continuous.integrable_of_hasCompactSupport hc
  have hint_x0ω : Integrable (fun x => ThinTube.cross x₀ (omega x)) :=
    (crossCLM x₀).integrable_comp hint_ω
  have hpt : (fun x => ThinTube.cross (x - x₀) (omega x)) =
      fun x => ThinTube.cross x (omega x) - ThinTube.cross x₀ (omega x) := by
    funext x
    change crossCLM (x - x₀) (omega x) = crossCLM x (omega x) - crossCLM x₀ (omega x)
    rw [map_sub, _root_.sub_apply]
  have hshift : (1 / 2 : ℝ) • ∫ x, ThinTube.cross (x - x₀) (omega x) =
      vortexLinearImpulse3 omega := by
    rw [hpt, integral_sub hint_xω hint_x0ω]
    have hx0int : (∫ a, ThinTube.cross x₀ (omega a)) = 0 := by
      change (∫ a, (crossCLM x₀) (omega a)) = 0
      rw [(crossCLM x₀).integral_comp_comm hint_ω, hzero, (crossCLM x₀).map_zero]
    rw [hx0int, sub_zero]
    rfl
  refine ⟨hshift, ?_, ?_, rfl⟩
  · field_simp [hlam]
  · field_simp [hlam, hr]

/-- Provenance guard (`T033` / `A004_EulerGen` ceiling): continuum KKS symplectic reduction and
FP32 GPU screening do not establish independent physical `ħ` or Electron Closure. -/
theorem vortexLiePoisson_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for 3D vorticity, helicity, KKS 2-form density,
and 3D hydrodynamic linear/angular impulses (at unit density). -/
theorem vortexLiePoisson_si_dimensions :
    let dLen : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let dTime : SIDimension := ⟨⟨0, 0, 1⟩, 0, 0, 0, 0⟩
    let dVel : SIDimension := dLen / dTime
    let dVort : SIDimension := dVel / dLen
    let dHel : SIDimension := dVel * dVort * dLen ^ (3 : ℕ)
    let dPhd : SIDimension := dLen * dVort * dLen ^ (3 : ℕ)
    let dJhd : SIDimension := dLen ^ (2 : ℕ) * dVort * dLen ^ (3 : ℕ)
    dHel = CanonV0836.dimensionOf .circulationQuantum ^ (2 : ℕ) ∧
    dPhd = ⟨⟨0, 4, -1⟩, 0, 0, 0, 0⟩ ∧
    dJhd = ⟨⟨0, 5, -1⟩, 0, 0, 0, 0⟩ ∧
    dVort * dLen ^ (2 : ℕ) * dLen ^ (3 : ℕ) = dJhd := by
  decide

end
end SST.Symplectic
