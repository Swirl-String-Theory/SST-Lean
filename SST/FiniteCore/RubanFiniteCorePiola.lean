import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import SST.FiniteCore.RubanTubularSmooth
import SST.FiniteCore.RubanTubularDeterminant
import SST.FiniteCore.RubanFiniteCoreFlux
/-!
# RC7-V3: concrete Euclidean Piola pushforward

For a parameter-domain flux `W : ℝ×ℝ×ℝ → ℝ×ℝ×ℝ` and the Ruban tubular map `Φ`,

```
A(p) = DΦ(p)
J(p) = det A(p) = rubanTubularJacobianAngular
ω̃(p) = A(p) · W(p) / J(p)
```

Local spatial divergence on the tube image satisfies the Piola identity

```
(div_x ω)(Φ(p)) = (div_p W)(p) / J(p)
```

for arbitrary smooth `W` (proved before specializing `div_p W = 0`).
-/

namespace SST.FiniteCore

open scoped ContDiff InnerProductSpace Topology

/-! ### Parameter divergence (generic) -/

/-- Coordinate-slice divergence on the parameter domain `(t,u,v)`. -/
noncomputable def rubanParam_div (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  let t := p.1
  let u := p.2.1
  let v := p.2.2
  deriv (fun t' => (W (t', u, v)).1) t +
    deriv (fun u' => (W (t, u', v)).2.1) u +
    deriv (fun v' => (W (t, u, v')).2.2) v

theorem rubanFiniteCore_div_p_eq_param_div (Γ aStar : ℝ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rubanFiniteCore_div_p Γ aStar χ p =
      rubanParam_div (rubanFiniteCoreW Γ aStar χ) p :=
  rfl

/-! ### Differential / Jacobian -/

/-- Fréchet derivative `A(p) = DΦ(p)` as a continuous linear map. -/
noncomputable def rubanFiniteCoreA (R0 b : ℝ) (p : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3 :=
  rubanTubularMapCLM R0 b p.1 p.2.1 p.2.2

/-- Oriented Jacobian `J(p) = det DΦ(p)`, identified with `rubanTubularJacobianAngular`. -/
noncomputable def rubanFiniteCoreJ (R0 b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  rubanTubularJacobianAngular R0 b p.1 p.2.1 p.2.2

theorem rubanFiniteCoreJ_eq_fderiv_det {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (p : ℝ × ℝ × ℝ) :
    rubanFiniteCoreJ R0 b p = rubanTubularMap_fderiv_det R0 b p.1 p.2.1 p.2.2 :=
  (rubanTubularMap_fderiv_det_eq hR0 hb0 hb1).symm

theorem rubanFiniteCoreA_eq_fderiv {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (p : ℝ × ℝ × ℝ) :
    rubanFiniteCoreA R0 b p = fderiv ℝ (rubanTubularLift R0 b) p := by
  have h := rubanTubularMap_hasFDerivAt hR0 hb0 hb1 p.1 p.2.1 p.2.2
  have hΦ :
      (fun q : ℝ × ℝ × ℝ => rubanTubularMap R0 b q.1 q.2.1 q.2.2) =
        rubanTubularLift R0 b := rfl
  simpa [rubanFiniteCoreA, hΦ] using h.fderiv.symm

theorem rubanFiniteCoreJ_ne_zero_of_mem_disk {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) {p : ℝ × ℝ × ℝ}
    (hp : p.2 ∈ openDisk a) :
    rubanFiniteCoreJ R0 b p ≠ 0 := by
  have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  have hr : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ a :=
    (Real.sqrt_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) ha.1.le).mpr hp |>.le
  exact (rubanTubularJacobianAngular_pos hR0 hb_lo hb_hi ha.1.le ha.2 hr).ne'

/-! ### Piola field in parameter coordinates -/

/-- Parameter-domain Piola field `ω̃(p) = A(p) · W(p) / J(p)`. -/
noncomputable def rubanFiniteCoreOmegaParam (R0 b : ℝ)
    (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : EulerSpace3 :=
  (rubanFiniteCoreJ R0 b p)⁻¹ • rubanFiniteCoreA R0 b p (W p)

theorem rubanFiniteCoreOmegaParam_apply (R0 b : ℝ)
    (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t u v : ℝ) :
    rubanFiniteCoreOmegaParam R0 b W (t, u, v) =
      let Wt := (W (t, u, v)).1
      let Wu := (W (t, u, v)).2.1
      let Wv := (W (t, u, v)).2.2
      let Dt :=
        deriv (rubanCenterline R0 b) t +
          u • deriv rubanTorusNormal t +
          v • deriv (rubanBinormal R0 b) t
      (rubanTubularJacobianAngular R0 b t u v)⁻¹ •
        (Wt • Dt + Wu • rubanTorusNormal t + Wv • rubanBinormal R0 b t) := by
  simp [rubanFiniteCoreOmegaParam, rubanFiniteCoreA, rubanFiniteCoreJ,
    rubanTubularMapCLM_apply]

/-- Tangential projection recovers the longitudinal flux component. -/
theorem inner_unitTangent_omegaParam {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (t u v : ℝ) (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    ⟪rubanFiniteCoreOmegaParam R0 b W (t, u, v), rubanUnitTangent R0 b t⟫_ℝ =
      (W (t, u, v)).1 := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hfr := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  have hα :=
    inner_unitTangent_tubularLongitudinal_eq_jacobianAngular
      (R0 := R0) (b := b) (t := t) (u := u) (v := v) hR0 hb0 hb1
  set J := rubanTubularJacobianAngular R0 b t u v
  set Wt := (W (t, u, v)).1
  set Dt :=
    deriv (rubanCenterline R0 b) t +
      u • deriv rubanTorusNormal t +
      v • deriv (rubanBinormal R0 b) t
  have hTN : ⟪rubanTorusNormal t, rubanUnitTangent R0 b t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.2.1
  have hTB : ⟪rubanBinormal R0 b t, rubanUnitTangent R0 b t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.2.2.1
  have hDtT : ⟪Dt, rubanUnitTangent R0 b t⟫_ℝ = J := by
    rw [real_inner_comm]; exact hα
  -- ⟨J⁻¹ • (Wt • Dt + Wu • N + Wv • B), T⟩ = J⁻¹ * (Wt * J) = Wt
  simp only [rubanFiniteCoreOmegaParam, rubanFiniteCoreA, rubanFiniteCoreJ,
    rubanTubularMapCLM_apply, real_inner_smul_left]
  change J⁻¹ * ⟪Wt • Dt + (W (t, u, v)).2.1 • rubanTorusNormal t +
      (W (t, u, v)).2.2 • rubanBinormal R0 b t, rubanUnitTangent R0 b t⟫_ℝ = Wt
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hTN, hTB, hDtT]
  ring_nf
  field_simp [hJ]

/-- Concrete Story-3 flux: `⟨ω̃, T⟩ = G(ξ)`. -/
theorem inner_unitTangent_omegaParam_finiteCore {R0 b Γ aStar : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (χ : ℝ → ℝ)
    (t u v : ℝ) (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    ⟪rubanFiniteCoreOmegaParam R0 b (rubanFiniteCoreW Γ aStar χ) (t, u, v),
        rubanUnitTangent R0 b t⟫_ℝ =
      rubanFiniteCoreG_uv Γ aStar u v := by
  rw [inner_unitTangent_omegaParam hR0 hb0 hb1 _ t u v hJ]
  simp [rubanFiniteCoreW]

/-! ### Spatial divergence -/

/-- Euclidean spatial divergence `div_x omega = tr(D omega)`. -/
noncomputable def rubanFiniteCore_div_x (omega : EulerSpace3 → EulerSpace3)
    (x : EulerSpace3) : ℝ :=
  LinearMap.trace ℝ EulerSpace3 (fderiv ℝ omega x).toLinearMap

/-! ### ContDiff of the Piola field -/

private theorem contDiff_Dt {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      deriv (rubanCenterline R0 b) p.1 +
        p.2.1 • deriv rubanTorusNormal p.1 +
        p.2.2 • deriv (rubanBinormal R0 b) p.1 := by
  have hC : ContDiff ℝ ∞ (deriv (rubanCenterline R0 b)) :=
    (rubanCenterline_contDiff R0 b).iterate_deriv 1
  have hN : ContDiff ℝ ∞ (deriv rubanTorusNormal) :=
    ((rubanTorusNormal_geometry 1 0).2.1).iterate_deriv 1
  have hB : ContDiff ℝ ∞ (deriv (rubanBinormal R0 b)) :=
    (rubanBinormal_contDiff hR0 hb0 hb1).iterate_deriv 1
  have hCt : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => deriv (rubanCenterline R0 b) p.1) :=
    hC.comp contDiff_fst
  have hNt : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => deriv rubanTorusNormal p.1) :=
    hN.comp contDiff_fst
  have hBt : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => deriv (rubanBinormal R0 b) p.1) :=
    hB.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have h := hCt.add ((hu.smul hNt).add (hv.smul hBt))
  convert h using 1
  funext p
  change
      deriv (rubanCenterline R0 b) p.1 +
          p.2.1 • deriv rubanTorusNormal p.1 +
          p.2.2 • deriv (rubanBinormal R0 b) p.1 =
        deriv (rubanCenterline R0 b) p.1 +
          (p.2.1 • deriv rubanTorusNormal p.1 +
            p.2.2 • deriv (rubanBinormal R0 b) p.1)
  abel

/-- `J = ⟨T, Dt⟩` is ContDiff under the geometry window. -/
private theorem contDiff_J {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanFiniteCoreJ R0 b) := by
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => rubanUnitTangent R0 b p.1 :=
    (rubanUnitTangent_contDiff hR0 hb0 hb1).comp contDiff_fst
  have hDt := contDiff_Dt hR0 hb0 hb1
  have hInner : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      ⟪rubanUnitTangent R0 b p.1,
        deriv (rubanCenterline R0 b) p.1 +
          p.2.1 • deriv rubanTorusNormal p.1 +
          p.2.2 • deriv (rubanBinormal R0 b) p.1⟫_ℝ :=
    ContDiff.inner (𝕜 := ℝ) hT hDt
  have hfun : rubanFiniteCoreJ R0 b = fun p : ℝ × ℝ × ℝ =>
      ⟪rubanUnitTangent R0 b p.1,
        deriv (rubanCenterline R0 b) p.1 +
          p.2.1 • deriv rubanTorusNormal p.1 +
          p.2.2 • deriv (rubanBinormal R0 b) p.1⟫_ℝ := by
    funext p
    exact (inner_unitTangent_tubularLongitudinal_eq_jacobianAngular
      hR0 hb0 hb1).symm
  rwa [hfun]

/-- ContDiff of the Piola field wherever `J ≠ 0` on an open set. -/
theorem rubanFiniteCoreOmegaParam_contDiff {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1)
    {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    {s : Set (ℝ × ℝ × ℝ)} (_hs : IsOpen s)
    (hJ : ∀ p ∈ s, rubanFiniteCoreJ R0 b p ≠ 0) :
    ContDiffOn ℝ ∞ (rubanFiniteCoreOmegaParam R0 b W) s := by
  have hDt := contDiff_Dt hR0 hb0 hb1
  have hJcd := contDiff_J hR0 hb0 hb1
  have hN : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => rubanTorusNormal p.1 :=
    ((rubanTorusNormal_geometry 1 0).2.1).comp contDiff_fst
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => rubanBinormal R0 b p.1 :=
    (rubanBinormal_contDiff hR0 hb0 hb1).comp contDiff_fst
  have hWt : ContDiff ℝ ∞ fun p => (W p).1 := contDiff_fst.comp hW
  have hWu : ContDiff ℝ ∞ fun p => (W p).2.1 :=
    (contDiff_fst.comp contDiff_snd).comp hW
  have hWv : ContDiff ℝ ∞ fun p => (W p).2.2 :=
    (contDiff_snd.comp contDiff_snd).comp hW
  have hvec : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (W p).1 • (deriv (rubanCenterline R0 b) p.1 +
          p.2.1 • deriv rubanTorusNormal p.1 +
          p.2.2 • deriv (rubanBinormal R0 b) p.1) +
        (W p).2.1 • rubanTorusNormal p.1 +
        (W p).2.2 • rubanBinormal R0 b p.1 := by
    have h := (hWt.smul hDt).add ((hWu.smul hN).add (hWv.smul hB))
    convert h using 1
    funext p
    change
        (W p).1 •
              (deriv (rubanCenterline R0 b) p.1 +
                p.2.1 • deriv rubanTorusNormal p.1 +
                p.2.2 • deriv (rubanBinormal R0 b) p.1) +
            (W p).2.1 • rubanTorusNormal p.1 +
            (W p).2.2 • rubanBinormal R0 b p.1 =
          (W p).1 •
              (deriv (rubanCenterline R0 b) p.1 +
                p.2.1 • deriv rubanTorusNormal p.1 +
                p.2.2 • deriv (rubanBinormal R0 b) p.1) +
            ((W p).2.1 • rubanTorusNormal p.1 +
              (W p).2.2 • rubanBinormal R0 b p.1)
    abel
  have hfun :
      rubanFiniteCoreOmegaParam R0 b W =
        fun p => (rubanFiniteCoreJ R0 b p)⁻¹ •
          ((W p).1 • (deriv (rubanCenterline R0 b) p.1 +
              p.2.1 • deriv rubanTorusNormal p.1 +
              p.2.2 • deriv (rubanBinormal R0 b) p.1) +
            (W p).2.1 • rubanTorusNormal p.1 +
            (W p).2.2 • rubanBinormal R0 b p.1) := by
    funext p
    simp [rubanFiniteCoreOmegaParam, rubanFiniteCoreA, rubanFiniteCoreJ,
      rubanTubularMapCLM_apply]
  rw [hfun]
  exact (hJcd.contDiffOn.inv hJ).smul hvec.contDiffOn

/-! ### Local spatial field via tubular chart inverse -/

/-- Local spatial Piola field on a tubular chart target:
`omega(x) = omegaParam(e.symm x)`. -/
noncomputable def rubanFiniteCoreOmegaLocal (R0 b : ℝ)
    (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) EulerSpace3)
    (x : EulerSpace3) : EulerSpace3 :=
  rubanFiniteCoreOmegaParam R0 b W (e.symm x)

/-- ContDiff of the local spatial field on the chart target when `J ≠ 0` on the source. -/
theorem rubanFiniteCoreOmegaLocal_contDiffOn {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (p : ℝ × ℝ × ℝ) (_hp : p.2 ∈ openDisk a)
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) EulerSpace3)
    (_he : (e : ℝ × ℝ × ℝ → EulerSpace3) = rubanTubularLift R0 b)
    (hsrc : e.source ⊆ rubanTubularWindow a p.1)
    (hsymm : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (rubanFiniteCoreOmegaLocal R0 b W e) e.target := by
  have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  have hJopen : IsOpen e.source := e.open_source
  have hJne : ∀ q ∈ e.source, rubanFiniteCoreJ R0 b q ≠ 0 := by
    intro q hq
    have hqdisk : q.2 ∈ openDisk a := (hsrc hq).2
    exact rubanFiniteCoreJ_ne_zero_of_mem_disk hR0 hb_lo hb_hi ha hqdisk
  have hω := rubanFiniteCoreOmegaParam_contDiff hR0 hb0 hb1 hW hJopen hJne
  have hcomp :
      ContDiffOn ℝ ∞ (rubanFiniteCoreOmegaParam R0 b W ∘ e.symm) e.target :=
    hω.comp hsymm fun _ hx => e.map_target hx
  change ContDiffOn ℝ ∞ (fun x => rubanFiniteCoreOmegaParam R0 b W (e.symm x)) e.target
  exact hcomp

/-! ### Concrete finite-core specializations (ContDiff) -/

theorem rubanFiniteCoreOmegaParam_contDiff_finiteCore {R0 b Γ aStar : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (haStar : aStar ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {s : Set (ℝ × ℝ × ℝ)} (hs : IsOpen s)
    (hJ : ∀ p ∈ s, rubanFiniteCoreJ R0 b p ≠ 0) :
    ContDiffOn ℝ ∞
      (rubanFiniteCoreOmegaParam R0 b (rubanFiniteCoreW Γ aStar χ)) s :=
  rubanFiniteCoreOmegaParam_contDiff hR0 hb0 hb1
    (rubanFiniteCoreW_contDiff haStar hχ) hs hJ

/-! ### Frame-derivative corollaries for the V3 Piola divergence identity -/

/-- Local orthonormal-frame reconstruction, built from the public frame-orthonormality
facts already certified in `RubanTubularImage`. -/
private theorem rubanPiola_frame_reconstruct {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1)
    (w : EulerSpace3) :
    w = ⟪rubanUnitTangent R0 b t, w⟫_ℝ • rubanUnitTangent R0 b t +
      ⟪rubanTorusNormal t, w⟫_ℝ • rubanTorusNormal t +
      ⟪rubanBinormal R0 b t, w⟫_ℝ • rubanBinormal R0 b t := by
  have hon := ruban_frame_orthonormalBasis (R0 := R0) (b := b) (t := t) hR0 hb
  have hsp := ruban_frame_span_top (R0 := R0) (b := b) (t := t) hR0 hb
  set bF := OrthonormalBasis.mk
    (v := ![rubanUnitTangent R0 b t, rubanTorusNormal t, rubanBinormal R0 b t]) hon hsp
  have hsum := bF.sum_repr' w
  simpa [bF, Fin.sum_univ_three] using hsum.symm

theorem rubanUnitTangent_inner_deriv_self_eq_zero {R0 b t : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪rubanUnitTangent R0 b t, deriv (rubanUnitTangent R0 b) t⟫_ℝ = 0 := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hTcd : ContDiff ℝ ∞ (rubanUnitTangent R0 b) := rubanUnitTangent_contDiff hR0 hb0 hb1
  have hTd : DifferentiableAt ℝ (rubanUnitTangent R0 b) t :=
    (hTcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hfun : (fun s => ⟪rubanUnitTangent R0 b s, rubanUnitTangent R0 b s⟫_ℝ) =
      fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, rubanUnitTangent_norm hR0 hb, one_pow]
  have hderiv0 :
      deriv (fun s => ⟪rubanUnitTangent R0 b s, rubanUnitTangent R0 b s⟫_ℝ) t = 0 := by
    rw [hfun]; exact deriv_const t 1
  have hsum :
      ⟪rubanUnitTangent R0 b t, deriv (rubanUnitTangent R0 b) t⟫_ℝ +
        ⟪deriv (rubanUnitTangent R0 b) t, rubanUnitTangent R0 b t⟫_ℝ = 0 := by
    have h := (deriv_inner_apply (𝕜 := ℝ) hTd hTd).symm
    rwa [hderiv0] at h
  have hcomm :
      ⟪deriv (rubanUnitTangent R0 b) t, rubanUnitTangent R0 b t⟫_ℝ =
        ⟪rubanUnitTangent R0 b t, deriv (rubanUnitTangent R0 b) t⟫_ℝ := real_inner_comm _ _
  linarith [hsum, hcomm]

theorem rubanTorusNormal_inner_deriv_self_eq_zero (t : ℝ) :
    ⟪rubanTorusNormal t, deriv rubanTorusNormal t⟫_ℝ = 0 := by
  have hNcd : ContDiff ℝ ∞ rubanTorusNormal := (rubanTorusNormal_geometry 1 0).2.1
  have hNd : DifferentiableAt ℝ rubanTorusNormal t :=
    (hNcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hfun : (fun s => ⟪rubanTorusNormal s, rubanTorusNormal s⟫_ℝ) = fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, rubanTorusNormal_norm, one_pow]
  have hderiv0 : deriv (fun s => ⟪rubanTorusNormal s, rubanTorusNormal s⟫_ℝ) t = 0 := by
    rw [hfun]; exact deriv_const t 1
  have hsum :
      ⟪rubanTorusNormal t, deriv rubanTorusNormal t⟫_ℝ +
        ⟪deriv rubanTorusNormal t, rubanTorusNormal t⟫_ℝ = 0 := by
    have h := (deriv_inner_apply (𝕜 := ℝ) hNd hNd).symm
    rwa [hderiv0] at h
  have hcomm :
      ⟪deriv rubanTorusNormal t, rubanTorusNormal t⟫_ℝ =
        ⟪rubanTorusNormal t, deriv rubanTorusNormal t⟫_ℝ := real_inner_comm _ _
  linarith [hsum, hcomm]

theorem rubanBinormal_inner_deriv_self_eq_zero {R0 b t : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪rubanBinormal R0 b t, deriv (rubanBinormal R0 b) t⟫_ℝ = 0 := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hBcd : ContDiff ℝ ∞ (rubanBinormal R0 b) := rubanBinormal_contDiff hR0 hb0 hb1
  have hBd : DifferentiableAt ℝ (rubanBinormal R0 b) t :=
    (hBcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hfun : (fun s => ⟪rubanBinormal R0 b s, rubanBinormal R0 b s⟫_ℝ) = fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, rubanBinormal_norm hR0 hb, one_pow]
  have hderiv0 :
      deriv (fun s => ⟪rubanBinormal R0 b s, rubanBinormal R0 b s⟫_ℝ) t = 0 := by
    rw [hfun]; exact deriv_const t 1
  have hsum :
      ⟪rubanBinormal R0 b t, deriv (rubanBinormal R0 b) t⟫_ℝ +
        ⟪deriv (rubanBinormal R0 b) t, rubanBinormal R0 b t⟫_ℝ = 0 := by
    have h := (deriv_inner_apply (𝕜 := ℝ) hBd hBd).symm
    rwa [hderiv0] at h
  have hcomm :
      ⟪deriv (rubanBinormal R0 b) t, rubanBinormal R0 b t⟫_ℝ =
        ⟪rubanBinormal R0 b t, deriv (rubanBinormal R0 b) t⟫_ℝ := real_inner_comm _ _
  linarith [hsum, hcomm]

theorem rubanUnitTangentDeriv_inner_normal {R0 b t : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪deriv (rubanUnitTangent R0 b) t, rubanTorusNormal t⟫_ℝ =
      rubanSpeed R0 b t * rubanKappa1 R0 b t := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hTcd : ContDiff ℝ ∞ (rubanUnitTangent R0 b) := rubanUnitTangent_contDiff hR0 hb0 hb1
  have hNcd : ContDiff ℝ ∞ rubanTorusNormal := (rubanTorusNormal_geometry 1 0).2.1
  have hTd : DifferentiableAt ℝ (rubanUnitTangent R0 b) t :=
    (hTcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hNd : DifferentiableAt ℝ rubanTorusNormal t :=
    (hNcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hfun :
      (fun s => ⟪rubanUnitTangent R0 b s, rubanTorusNormal s⟫_ℝ) = fun _ => (0 : ℝ) :=
    funext fun s => rubanUnitTangent_orthogonal_normal (R0 := R0) (b := b) (t := s) hR0 hb
  have hderiv0 :
      deriv (fun s => ⟪rubanUnitTangent R0 b s, rubanTorusNormal s⟫_ℝ) t = 0 := by
    simp [hfun, deriv_const]
  have hsum :
      ⟪rubanUnitTangent R0 b t, deriv rubanTorusNormal t⟫_ℝ +
        ⟪deriv (rubanUnitTangent R0 b) t, rubanTorusNormal t⟫_ℝ = 0 := by
    simpa [hderiv0] using (deriv_inner_apply (𝕜 := ℝ) hTd hNd).symm
  have hTN := inner_unitTangent_normalDeriv (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  linarith [hsum, hTN]

theorem rubanUnitTangentDeriv_inner_binormal {R0 b t : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ⟪deriv (rubanUnitTangent R0 b) t, rubanBinormal R0 b t⟫_ℝ =
      rubanSpeed R0 b t * rubanKappa2 R0 b t := by
  have hTcd : ContDiff ℝ ∞ (rubanUnitTangent R0 b) := rubanUnitTangent_contDiff hR0 hb0 hb1
  have hBcd : ContDiff ℝ ∞ (rubanBinormal R0 b) := rubanBinormal_contDiff hR0 hb0 hb1
  have hTd : DifferentiableAt ℝ (rubanUnitTangent R0 b) t :=
    (hTcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hBd : DifferentiableAt ℝ (rubanBinormal R0 b) t :=
    (hBcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  have hfun :
      (fun s => ⟪rubanUnitTangent R0 b s, rubanBinormal R0 b s⟫_ℝ) = fun _ => (0 : ℝ) :=
    funext fun s => rubanBinormal_orthogonal_tangent (R0 := R0) (b := b) (t := s)
  have hderiv0 :
      deriv (fun s => ⟪rubanUnitTangent R0 b s, rubanBinormal R0 b s⟫_ℝ) t = 0 := by
    simp [hfun, deriv_const]
  have hsum :
      ⟪rubanUnitTangent R0 b t, deriv (rubanBinormal R0 b) t⟫_ℝ +
        ⟪deriv (rubanUnitTangent R0 b) t, rubanBinormal R0 b t⟫_ℝ = 0 := by
    simpa [hderiv0] using (deriv_inner_apply (𝕜 := ℝ) hTd hBd).symm
  have hTB := inner_unitTangent_binormalDeriv (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  linarith [hsum, hTB]

theorem rubanTorusNormal_inner_velocity_eq_zero {R0 b t : ℝ} :
    ⟪rubanTorusNormal t, rubanVelocity R0 b t⟫_ℝ = 0 := by
  have hder : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
    (hasDerivAt_rubanCenterline R0 b t).deriv
  have h := ((rubanTorusNormal_geometry R0 b).2.2 t).2
  rw [hder] at h
  rwa [real_inner_comm]

theorem rubanBinormal_inner_velocity_eq_zero {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1) :
    ⟪rubanBinormal R0 b t, rubanVelocity R0 b t⟫_ℝ = 0 := by
  have hσpos := rubanVelocity_norm_pos (R0 := R0) (b := b) (t := t) hR0 hb
  have hTB := rubanBinormal_orthogonal_tangent (R0 := R0) (b := b) (t := t)
  have hTeq := rubanUnitTangent_eq_norm_inv (R0 := R0) (b := b) (t := t) hR0.le
  rw [hTeq, real_inner_smul_left] at hTB
  have := (mul_eq_zero.mp hTB).resolve_left (inv_ne_zero hσpos.ne')
  rwa [real_inner_comm]

/-! ### N- and B-components of the Piola field, and its orthonormal-frame decomposition -/

/-- Normal projection of the Piola field, mirroring `inner_unitTangent_omegaParam`. -/
theorem inner_torusNormal_omegaParam {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (t u v : ℝ) (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ =
      let Dt :=
        deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
          v • deriv (rubanBinormal R0 b) t
      ((W (t, u, v)).1 * ⟪rubanTorusNormal t, Dt⟫_ℝ + (W (t, u, v)).2.1) /
        rubanTubularJacobianAngular R0 b t u v := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hfr := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  set J := rubanTubularJacobianAngular R0 b t u v
  set Wt := (W (t, u, v)).1
  set Wu := (W (t, u, v)).2.1
  set Dt :=
    deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t + v • deriv (rubanBinormal R0 b) t
  have hNN : ⟪rubanTorusNormal t, rubanTorusNormal t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hfr.2.1, one_pow]
  have hNB : ⟪rubanTorusNormal t, rubanBinormal R0 b t⟫_ℝ = 0 := hfr.2.2.2.2.2.1
  show ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ =
      (Wt * ⟪rubanTorusNormal t, Dt⟫_ℝ + Wu) / J
  simp only [rubanFiniteCoreOmegaParam, rubanFiniteCoreA, rubanFiniteCoreJ,
    rubanTubularMapCLM_apply, real_inner_smul_right]
  change
      J⁻¹ *
          ⟪rubanTorusNormal t,
              Wt • Dt + (W (t, u, v)).2.1 • rubanTorusNormal t +
                (W (t, u, v)).2.2 • rubanBinormal R0 b t⟫_ℝ =
        (Wt * ⟪rubanTorusNormal t, Dt⟫_ℝ + Wu) / J
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hNN, hNB]
  field_simp
  ring

/-- Binormal projection of the Piola field, mirroring `inner_unitTangent_omegaParam`. -/
theorem inner_binormal_omegaParam {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (t u v : ℝ) (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ =
      let Dt :=
        deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
          v • deriv (rubanBinormal R0 b) t
      ((W (t, u, v)).1 * ⟪rubanBinormal R0 b t, Dt⟫_ℝ + (W (t, u, v)).2.2) /
        rubanTubularJacobianAngular R0 b t u v := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hfr := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  set J := rubanTubularJacobianAngular R0 b t u v
  set Wt := (W (t, u, v)).1
  set Wv := (W (t, u, v)).2.2
  set Dt :=
    deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t + v • deriv (rubanBinormal R0 b) t
  have hBB : ⟪rubanBinormal R0 b t, rubanBinormal R0 b t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hfr.2.2.1, one_pow]
  have hBN : ⟪rubanBinormal R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.2.2.2.1
  show ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ =
      (Wt * ⟪rubanBinormal R0 b t, Dt⟫_ℝ + Wv) / J
  simp only [rubanFiniteCoreOmegaParam, rubanFiniteCoreA, rubanFiniteCoreJ,
    rubanTubularMapCLM_apply, real_inner_smul_right]
  change
      J⁻¹ *
          ⟪rubanBinormal R0 b t,
              Wt • Dt + (W (t, u, v)).2.1 • rubanTorusNormal t +
                (W (t, u, v)).2.2 • rubanBinormal R0 b t⟫_ℝ =
        (Wt * ⟪rubanBinormal R0 b t, Dt⟫_ℝ + Wv) / J
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hBB, hBN]
  field_simp
  ring

/-- Orthonormal-frame decomposition of the Piola field:
`ω̃ = Wt • T + ⟨N,ω̃⟩ • N + ⟨B,ω̃⟩ • B`. -/
theorem rubanFiniteCoreOmegaParam_frame_decomp {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (t u v : ℝ) (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    rubanFiniteCoreOmegaParam R0 b W (t, u, v) =
      (W (t, u, v)).1 • rubanUnitTangent R0 b t +
        ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ •
          rubanTorusNormal t +
        ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ •
          rubanBinormal R0 b t := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hrec := rubanPiola_frame_reconstruct (R0 := R0) (b := b) (t := t) hR0 hb
    (rubanFiniteCoreOmegaParam R0 b W (t, u, v))
  have hT :
      ⟪rubanUnitTangent R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ =
        (W (t, u, v)).1 := by
    rw [real_inner_comm]
    exact inner_unitTangent_omegaParam hR0 hb0 hb1 W t u v hJ
  rw [hT] at hrec
  exact hrec

/-! ### Explicit scalar derivatives feeding the Piola cancellation -/

/-- `J(t,·,v)` is affine in `u` with slope `-σκ₁`. -/
theorem rubanTubularJacobianAngular_hasDerivAt_u (R0 b t u v : ℝ) :
    HasDerivAt (fun u' => rubanTubularJacobianAngular R0 b t u' v)
      (-(rubanSpeed R0 b t * rubanKappa1 R0 b t)) u := by
  have hfun : (fun u' => rubanTubularJacobianAngular R0 b t u' v) =
      fun u' => (rubanSpeed R0 b t - rubanSpeed R0 b t * rubanKappa2 R0 b t * v) -
        rubanSpeed R0 b t * rubanKappa1 R0 b t * u' := by
    funext u'
    unfold rubanTubularJacobianAngular rubanTubularJacobianFactor
    ring
  rw [hfun]
  have h1 := (hasDerivAt_id' u).const_mul (rubanSpeed R0 b t * rubanKappa1 R0 b t)
  have h2 := (hasDerivAt_const u
    (rubanSpeed R0 b t - rubanSpeed R0 b t * rubanKappa2 R0 b t * v)).sub h1
  have hval : (0 : ℝ) - rubanSpeed R0 b t * rubanKappa1 R0 b t * 1 =
      -(rubanSpeed R0 b t * rubanKappa1 R0 b t) := by ring
  rw [hval] at h2
  exact h2

/-- `J(t,u,·)` is affine in `v` with slope `-σκ₂`. -/
theorem rubanTubularJacobianAngular_hasDerivAt_v (R0 b t u v : ℝ) :
    HasDerivAt (fun v' => rubanTubularJacobianAngular R0 b t u v')
      (-(rubanSpeed R0 b t * rubanKappa2 R0 b t)) v := by
  have hfun : (fun v' => rubanTubularJacobianAngular R0 b t u v') =
      fun v' => (rubanSpeed R0 b t - rubanSpeed R0 b t * rubanKappa1 R0 b t * u) -
        rubanSpeed R0 b t * rubanKappa2 R0 b t * v' := by
    funext v'
    unfold rubanTubularJacobianAngular rubanTubularJacobianFactor
    ring
  rw [hfun]
  have h1 := (hasDerivAt_id' v).const_mul (rubanSpeed R0 b t * rubanKappa2 R0 b t)
  have h2 := (hasDerivAt_const v
    (rubanSpeed R0 b t - rubanSpeed R0 b t * rubanKappa1 R0 b t * u)).sub h1
  have hval : (0 : ℝ) - rubanSpeed R0 b t * rubanKappa2 R0 b t * 1 =
      -(rubanSpeed R0 b t * rubanKappa2 R0 b t) := by ring
  rw [hval] at h2
  exact h2

/-- The normal-direction longitudinal coefficient `⟨N,Dt⟩` does not depend on `u`. -/
theorem rubanPiola_longitudinal_normal_hasDerivAt_u {R0 b t v : ℝ} (u : ℝ) :
    HasDerivAt
      (fun u' : ℝ =>
        ⟪rubanTorusNormal t,
            deriv (rubanCenterline R0 b) t + u' • deriv rubanTorusNormal t +
              v • deriv (rubanBinormal R0 b) t⟫_ℝ)
      0 u := by
  have hfun :
      (fun u' : ℝ =>
          ⟪rubanTorusNormal t,
              deriv (rubanCenterline R0 b) t + u' • deriv rubanTorusNormal t +
                v • deriv (rubanBinormal R0 b) t⟫_ℝ) =
        fun _ => v * ⟪rubanTorusNormal t, deriv (rubanBinormal R0 b) t⟫_ℝ := by
    funext u'
    have hNX : ⟪rubanTorusNormal t, deriv (rubanCenterline R0 b) t⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact ((rubanTorusNormal_geometry R0 b).2.2 t).2
    have hNN := rubanTorusNormal_inner_deriv_self_eq_zero t
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hNX, hNN]
    ring
  rw [hfun]
  exact hasDerivAt_const u _

/-- The binormal-direction longitudinal coefficient `⟨B,Dt⟩` does not depend on `v`. -/
theorem rubanPiola_longitudinal_binormal_hasDerivAt_v {R0 b t u : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (v : ℝ) :
    HasDerivAt
      (fun v' : ℝ =>
        ⟪rubanBinormal R0 b t,
            deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
              v' • deriv (rubanBinormal R0 b) t⟫_ℝ)
      0 v := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hfun :
      (fun v' : ℝ =>
          ⟪rubanBinormal R0 b t,
              deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
                v' • deriv (rubanBinormal R0 b) t⟫_ℝ) =
        fun _ => u * ⟪rubanBinormal R0 b t, deriv rubanTorusNormal t⟫_ℝ := by
    funext v'
    have hBX : ⟪rubanBinormal R0 b t, deriv (rubanCenterline R0 b) t⟫_ℝ = 0 := by
      have hder : deriv (rubanCenterline R0 b) t = rubanVelocity R0 b t :=
        (hasDerivAt_rubanCenterline R0 b t).deriv
      rw [hder]; exact rubanBinormal_inner_velocity_eq_zero hR0 hb
    have hBB := rubanBinormal_inner_deriv_self_eq_zero (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hBX, hBB]
    ring
  rw [hfun]
  exact hasDerivAt_const v _

/-- `⟨T', ω̃⟩ = σκ₁·⟨N,ω̃⟩ + σκ₂·⟨B,ω̃⟩`: peels the `T`-component of the frame-derivative
contribution to the longitudinal (`t`) partial derivative of the Piola field. -/
theorem inner_unitTangentDeriv_omegaParam {R0 b : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (t u v : ℝ) (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    ⟪deriv (rubanUnitTangent R0 b) t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ =
      rubanSpeed R0 b t * rubanKappa1 R0 b t *
          ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ +
        rubanSpeed R0 b t * rubanKappa2 R0 b t *
          ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ := by
  have hdecomp := rubanFiniteCoreOmegaParam_frame_decomp hR0 hb0 hb1 W t u v hJ
  have hTT : ⟪deriv (rubanUnitTangent R0 b) t, rubanUnitTangent R0 b t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact rubanUnitTangent_inner_deriv_self_eq_zero hR0 hb0 hb1
  have hTN := rubanUnitTangentDeriv_inner_normal (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  have hTB := rubanUnitTangentDeriv_inner_binormal (R0 := R0) (b := b) (t := t) hR0 hb0 hb1
  calc
    ⟪deriv (rubanUnitTangent R0 b) t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ
        = ⟪deriv (rubanUnitTangent R0 b) t,
            (W (t, u, v)).1 • rubanUnitTangent R0 b t +
              ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ •
                rubanTorusNormal t +
              ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ •
                rubanBinormal R0 b t⟫_ℝ := by
          conv_lhs => rw [hdecomp]
      _ = rubanSpeed R0 b t * rubanKappa1 R0 b t *
              ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ +
            rubanSpeed R0 b t * rubanKappa2 R0 b t *
              ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ := by
          rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right, hTT, hTN, hTB]
          ring

private theorem rubanPiola_prod3_decomp (h : ℝ × ℝ × ℝ) :
    h = h.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + h.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        h.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  apply Prod.ext
  · simp
  · apply Prod.ext <;> simp

/-- Linearity readout of a continuous linear map `ℝ × ℝ × ℝ →L[ℝ] EulerSpace3` on a
coordinate triple. -/
private theorem rubanPiola_CLM_apply_eq (M : (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3) (a b c : ℝ) :
    M (a, b, c) = a • M (1, 0, 0) + b • M (0, 1, 0) + c • M (0, 0, 1) := by
  have h : ((a, b, c) : ℝ × ℝ × ℝ) =
      a • ((1, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, 1, 0) : ℝ × ℝ × ℝ) + c • ((0, 0, 1) : ℝ × ℝ × ℝ) :=
    rubanPiola_prod3_decomp (a, b, c)
  rw [h, map_add, map_add, map_smul, map_smul, map_smul]

/-- Trace of an endomorphism of `EulerSpace3`, computed via the oriented orthonormal
Ruban frame `(T,N,B)`. -/
private theorem rubanPiola_trace_eq_frame_sum {R0 b t : ℝ} (hR0 : 0 < R0) (hb : |b| < 1)
    (L : EulerSpace3 →ₗ[ℝ] EulerSpace3) :
    LinearMap.trace ℝ EulerSpace3 L =
      ⟪rubanUnitTangent R0 b t, L (rubanUnitTangent R0 b t)⟫_ℝ +
        ⟪rubanTorusNormal t, L (rubanTorusNormal t)⟫_ℝ +
        ⟪rubanBinormal R0 b t, L (rubanBinormal R0 b t)⟫_ℝ := by
  have hon := ruban_frame_orthonormalBasis (R0 := R0) (b := b) (t := t) hR0 hb
  have hsp := ruban_frame_span_top (R0 := R0) (b := b) (t := t) hR0 hb
  set bF := OrthonormalBasis.mk
    (v := ![rubanUnitTangent R0 b t, rubanTorusNormal t, rubanBinormal R0 b t]) hon hsp
  have hb0 : bF 0 = rubanUnitTangent R0 b t := by simp [bF]
  have hb1 : bF 1 = rubanTorusNormal t := by simp [bF]
  have hb2 : bF 2 = rubanBinormal R0 b t := by simp [bF]
  rw [LinearMap.trace_eq_matrix_trace ℝ bF.toBasis, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, hb0, hb1, hb2, OrthonormalBasis.repr_apply_apply]

/-! ### V3 mandatory endpoint: parameter-space Piola divergence identity -/

/-- Core V3 Piola identity in parameter coordinates: the spatial divergence of the Piola
field, expressed as the trace of `Dω̃(p) ∘ A(p)⁻¹`, equals `(div_p W)(p) / J(p)` for
arbitrary `ContDiff` `W`. -/
theorem rubanFiniteCoreOmegaParam_div_x_eq {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (t u v : ℝ) (hJ : rubanTubularJacobianAngular R0 b t u v ≠ 0) :
    LinearMap.trace ℝ EulerSpace3
        (((fderiv ℝ (rubanFiniteCoreOmegaParam R0 b W) (t, u, v)).comp
            (rubanTubularMapCLMInv R0 b t u v)).toLinearMap) =
      rubanParam_div W (t, u, v) / rubanTubularJacobianAngular R0 b t u v := by
  have hb : |b| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hb0, hb1⟩
  have hfr := rubanFrame_orthonormal (R0 := R0) (b := b) (t := t) hR0 hb
  -- Differentiability of ω̃ at `p`, via an explicit open `J ≠ 0` neighborhood.
  have hJcont : Continuous (rubanFiniteCoreJ R0 b) := (contDiff_J hR0 hb0 hb1).continuous
  have hSopen : IsOpen {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} := by
    have heq : {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} =
        rubanFiniteCoreJ R0 b ⁻¹' {(0 : ℝ)}ᶜ := rfl
    rw [heq]; exact isOpen_compl_singleton.preimage hJcont
  have hpS : (t, u, v) ∈ {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} := hJ
  have hOmegaCDOn : ContDiffOn ℝ ∞ (rubanFiniteCoreOmegaParam R0 b W)
      {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} :=
    rubanFiniteCoreOmegaParam_contDiff hR0 hb0 hb1 hW hSopen (fun q hq => hq)
  have hOmegaDiffOn : DifferentiableOn ℝ (rubanFiniteCoreOmegaParam R0 b W)
      {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} :=
    hOmegaCDOn.differentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hOmegaFD : HasFDerivAt (rubanFiniteCoreOmegaParam R0 b W)
      (fderiv ℝ (rubanFiniteCoreOmegaParam R0 b W) (t, u, v)) (t, u, v) :=
    (hOmegaDiffOn.differentiableAt (hSopen.mem_nhds hpS)).hasFDerivAt
  set M := fderiv ℝ (rubanFiniteCoreOmegaParam R0 b W) (t, u, v) with hM_def
  -- Slice derivatives of `ω̃` along each coordinate direction.
  have hpathT : HasDerivAt (fun t' : ℝ => ((t', u, v) : ℝ × ℝ × ℝ)) (1, 0, 0) t := by
    simpa using (hasDerivAt_id t).prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_const t v))
  have hpathU : HasDerivAt (fun u' : ℝ => ((t, u', v) : ℝ × ℝ × ℝ)) (0, 1, 0) u := by
    simpa using ((hasDerivAt_const u t).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)))
  have hpathV : HasDerivAt (fun v' : ℝ => ((t, u, v') : ℝ × ℝ × ℝ)) (0, 0, 1) v := by
    simpa using ((hasDerivAt_const v t).prodMk ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)))
  have hSliceT :
      HasDerivAt (fun t' => rubanFiniteCoreOmegaParam R0 b W (t', u, v)) (M (1, 0, 0)) t := by
    exact hOmegaFD.comp_hasDerivAt t hpathT
  have hSliceU :
      HasDerivAt (fun u' => rubanFiniteCoreOmegaParam R0 b W (t, u', v)) (M (0, 1, 0)) u := by
    exact hOmegaFD.comp_hasDerivAt u hpathU
  have hSliceV :
      HasDerivAt (fun v' => rubanFiniteCoreOmegaParam R0 b W (t, u, v')) (M (0, 0, 1)) v := by
    exact hOmegaFD.comp_hasDerivAt v hpathV
  -- Eventual non-vanishing of `J` along each coordinate slice.
  have hJcontT : ContinuousAt (fun t' => rubanFiniteCoreJ R0 b (t', u, v)) t := by
    have hembT : Continuous (fun t' : ℝ => ((t', u, v) : ℝ × ℝ × ℝ)) := by fun_prop
    exact hJcont.continuousAt.comp hembT.continuousAt
  have hJt_ev : ∀ᶠ t' in nhds t, rubanFiniteCoreJ R0 b (t', u, v) ≠ 0 := hJcontT.eventually_ne hJ
  have hJcontU : ContinuousAt (fun u' => rubanFiniteCoreJ R0 b (t, u', v)) u := by
    have hembU : Continuous (fun u' : ℝ => ((t, u', v) : ℝ × ℝ × ℝ)) := by fun_prop
    exact hJcont.continuousAt.comp hembU.continuousAt
  have hJu_ev : ∀ᶠ u' in nhds u, rubanFiniteCoreJ R0 b (t, u', v) ≠ 0 := hJcontU.eventually_ne hJ
  have hJcontV : ContinuousAt (fun v' => rubanFiniteCoreJ R0 b (t, u, v')) v := by
    have hembV : Continuous (fun v' : ℝ => ((t, u, v') : ℝ × ℝ × ℝ)) := by fun_prop
    exact hJcont.continuousAt.comp hembV.continuousAt
  have hJv_ev : ∀ᶠ v' in nhds v, rubanFiniteCoreJ R0 b (t, u, v') ≠ 0 := hJcontV.eventually_ne hJ
  -- `⟨T,Lu⟩` and `⟨T,Lv⟩`: the tangential component commutes with the `u`,`v` slices
  -- since `T` does not depend on `u` or `v`.
  have hTLu1 :
      HasDerivAt
        (fun u' => ⟪rubanUnitTangent R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u', v)⟫_ℝ)
        (⟪rubanUnitTangent R0 b t, M (0, 1, 0)⟫_ℝ) u := by
    simpa using (hasDerivAt_const u (rubanUnitTangent R0 b t)).inner ℝ hSliceU
  have hTWtEqU :
      (fun u' => ⟪rubanUnitTangent R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u', v)⟫_ℝ) =ᶠ[
        nhds u] fun u' => (W (t, u', v)).1 := by
    filter_upwards [hJu_ev] with u' hu'
    rw [real_inner_comm]; exact inner_unitTangent_omegaParam hR0 hb0 hb1 W t u' v hu'
  have hTWtU : HasDerivAt (fun u' => (W (t, u', v)).1)
      (⟪rubanUnitTangent R0 b t, M (0, 1, 0)⟫_ℝ) u := hTLu1.congr_of_eventuallyEq hTWtEqU.symm
  have hTLv1 :
      HasDerivAt
        (fun v' => ⟪rubanUnitTangent R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v')⟫_ℝ)
        (⟪rubanUnitTangent R0 b t, M (0, 0, 1)⟫_ℝ) v := by
    simpa using (hasDerivAt_const v (rubanUnitTangent R0 b t)).inner ℝ hSliceV
  have hTWtEqV :
      (fun v' => ⟪rubanUnitTangent R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v')⟫_ℝ) =ᶠ[
        nhds v] fun v' => (W (t, u, v')).1 := by
    filter_upwards [hJv_ev] with v' hv'
    rw [real_inner_comm]; exact inner_unitTangent_omegaParam hR0 hb0 hb1 W t u v' hv'
  have hTWtV : HasDerivAt (fun v' => (W (t, u, v')).1)
      (⟪rubanUnitTangent R0 b t, M (0, 0, 1)⟫_ℝ) v := hTLv1.congr_of_eventuallyEq hTWtEqV.symm
  -- `⟨T,Lt⟩`: product rule against `⟨T(·), ω̃(·,u,v)⟩ = Wt(·,u,v)`.
  have hTderiv : HasDerivAt (rubanUnitTangent R0 b) (deriv (rubanUnitTangent R0 b) t) t :=
    ((rubanUnitTangent_contDiff hR0 hb0 hb1).differentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hTWtEqT :
      (fun t' => ⟪rubanUnitTangent R0 b t', rubanFiniteCoreOmegaParam R0 b W (t', u, v)⟫_ℝ) =ᶠ[
        nhds t] fun t' => (W (t', u, v)).1 := by
    filter_upwards [hJt_ev] with t' ht'
    rw [real_inner_comm]; exact inner_unitTangent_omegaParam hR0 hb0 hb1 W t' u v ht'
  have hTWtT : HasDerivAt (fun t' => (W (t', u, v)).1)
      (⟪rubanUnitTangent R0 b t, M (1, 0, 0)⟫_ℝ +
        ⟪deriv (rubanUnitTangent R0 b) t, rubanFiniteCoreOmegaParam R0 b W (t, u, v)⟫_ℝ) t :=
    (hTderiv.inner ℝ hSliceT).congr_of_eventuallyEq hTWtEqT.symm
  -- `⟨N,Lu⟩` via the closed `N`-component formula and the explicit quotient rule.
  have hNLu1 :
      HasDerivAt
        (fun u' => ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u', v)⟫_ℝ)
        (⟪rubanTorusNormal t, M (0, 1, 0)⟫_ℝ) u := by
    simpa using (hasDerivAt_const u (rubanTorusNormal t)).inner ℝ hSliceU
  have hNFormEqU :
      (fun u' => ⟪rubanTorusNormal t, rubanFiniteCoreOmegaParam R0 b W (t, u', v)⟫_ℝ) =ᶠ[nhds u]
        fun u' => ((W (t, u', v)).1 * ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u' v⟫_ℝ +
            (W (t, u', v)).2.1) / rubanTubularJacobianAngular R0 b t u' v := by
    filter_upwards [hJu_ev] with u' hu'
    exact inner_torusNormal_omegaParam hR0 hb0 hb1 W t u' v hu'
  have hNClosedU :
      HasDerivAt
        (fun u' => ((W (t, u', v)).1 * ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u' v⟫_ℝ +
            (W (t, u', v)).2.1) / rubanTubularJacobianAngular R0 b t u' v)
        (⟪rubanTorusNormal t, M (0, 1, 0)⟫_ℝ) u :=
    hNLu1.congr_of_eventuallyEq hNFormEqU.symm
  -- `W`'s own differentiability supplies the `u`-slice of `Wu`.
  have hWdiff : DifferentiableAt ℝ W (t, u, v) :=
    (hW.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
  have hWFD : HasFDerivAt W (fderiv ℝ W (t, u, v)) (t, u, v) := hWdiff.hasFDerivAt
  have hWSliceU : HasDerivAt (fun u' => W (t, u', v)) (fderiv ℝ W (t, u, v) (0, 1, 0)) u :=
    hWFD.comp_hasDerivAt u hpathU
  have hprojU : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (W (t, u, v)) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hWuU : HasDerivAt (fun u' => (W (t, u', v)).2.1)
      ((fderiv ℝ W (t, u, v) (0, 1, 0)).2.1) u := by
    exact hprojU.comp_hasDerivAt u hWSliceU
  have hβ_u : HasDerivAt
      (fun u' => ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u' v⟫_ℝ) 0 u :=
    rubanPiola_longitudinal_normal_hasDerivAt_u (R0 := R0) (b := b) (t := t) (v := v) u
  have hJu_deriv := rubanTubularJacobianAngular_hasDerivAt_u R0 b t u v
  have hNnum :
      HasDerivAt (fun u' => (W (t, u', v)).1 * ⟪rubanTorusNormal t,
          rubanLongitudinal R0 b t u' v⟫_ℝ + (W (t, u', v)).2.1)
        (⟪rubanUnitTangent R0 b t, M (0, 1, 0)⟫_ℝ *
            ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u v⟫_ℝ + (fderiv ℝ W (t, u, v) (0,1,0)).2.1)
        u := by
    have h := (hTWtU.mul hβ_u).add hWuU
    simp only [mul_zero, add_zero] at h
    exact h
  have hNexplicit :
      HasDerivAt
        (fun u' => ((W (t, u', v)).1 * ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u' v⟫_ℝ +
            (W (t, u', v)).2.1) / rubanTubularJacobianAngular R0 b t u' v)
        ((((⟪rubanUnitTangent R0 b t, M (0, 1, 0)⟫_ℝ *
                ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (fderiv ℝ W (t, u, v) (0, 1, 0)).2.1) *
            rubanTubularJacobianAngular R0 b t u v) -
          ((W (t, u, v)).1 * ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (W (t, u, v)).2.1) * (-(rubanSpeed R0 b t * rubanKappa1 R0 b t))) /
          rubanTubularJacobianAngular R0 b t u v ^ 2)
        u :=
    hNnum.div hJu_deriv hJ
  have hNvalue :
      ⟪rubanTorusNormal t, M (0, 1, 0)⟫_ℝ =
        (((⟪rubanUnitTangent R0 b t, M (0, 1, 0)⟫_ℝ *
                ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (fderiv ℝ W (t, u, v) (0, 1, 0)).2.1) *
            rubanTubularJacobianAngular R0 b t u v) -
          ((W (t, u, v)).1 * ⟪rubanTorusNormal t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (W (t, u, v)).2.1) * (-(rubanSpeed R0 b t * rubanKappa1 R0 b t))) /
          rubanTubularJacobianAngular R0 b t u v ^ 2 :=
    hNClosedU.unique hNexplicit
  -- `⟨B,Lv⟩` via the closed `B`-component formula and the explicit quotient rule.
  have hBLv1 :
      HasDerivAt
        (fun v' => ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v')⟫_ℝ)
        (⟪rubanBinormal R0 b t, M (0, 0, 1)⟫_ℝ) v := by
    simpa using (hasDerivAt_const v (rubanBinormal R0 b t)).inner ℝ hSliceV
  have hBFormEqV :
      (fun v' => ⟪rubanBinormal R0 b t, rubanFiniteCoreOmegaParam R0 b W (t, u, v')⟫_ℝ) =ᶠ[nhds v]
        fun v' => ((W (t, u, v')).1 * ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v'⟫_ℝ +
            (W (t, u, v')).2.2) / rubanTubularJacobianAngular R0 b t u v' := by
    filter_upwards [hJv_ev] with v' hv'
    exact inner_binormal_omegaParam hR0 hb0 hb1 W t u v' hv'
  have hBClosedV :
      HasDerivAt
        (fun v' => ((W (t, u, v')).1 * ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v'⟫_ℝ +
            (W (t, u, v')).2.2) / rubanTubularJacobianAngular R0 b t u v')
        (⟪rubanBinormal R0 b t, M (0, 0, 1)⟫_ℝ) v :=
    hBLv1.congr_of_eventuallyEq hBFormEqV.symm
  have hWSliceV : HasDerivAt (fun v' => W (t, u, v')) (fderiv ℝ W (t, u, v) (0, 0, 1)) v :=
    hWFD.comp_hasDerivAt v hpathV
  have hprojV : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (W (t, u, v)) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hWvV : HasDerivAt (fun v' => (W (t, u, v')).2.2)
      ((fderiv ℝ W (t, u, v) (0, 0, 1)).2.2) v := by
    exact hprojV.comp_hasDerivAt v hWSliceV
  have hγ_v : HasDerivAt
      (fun v' => ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v'⟫_ℝ) 0 v :=
    rubanPiola_longitudinal_binormal_hasDerivAt_v (R0 := R0) (b := b) (t := t) (u := u)
      hR0 hb0 hb1 v
  have hJv_deriv := rubanTubularJacobianAngular_hasDerivAt_v R0 b t u v
  have hBnum :
      HasDerivAt (fun v' => (W (t, u, v')).1 * ⟪rubanBinormal R0 b t,
          rubanLongitudinal R0 b t u v'⟫_ℝ + (W (t, u, v')).2.2)
        (⟪rubanUnitTangent R0 b t, M (0, 0, 1)⟫_ℝ *
            ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ +
          (fderiv ℝ W (t, u, v) (0, 0, 1)).2.2)
        v := by
    have h := (hTWtV.mul hγ_v).add hWvV
    simp only [mul_zero, add_zero] at h
    exact h
  have hBexplicit :
      HasDerivAt
        (fun v' => ((W (t, u, v')).1 * ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v'⟫_ℝ +
            (W (t, u, v')).2.2) / rubanTubularJacobianAngular R0 b t u v')
        ((((⟪rubanUnitTangent R0 b t, M (0, 0, 1)⟫_ℝ *
                ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (fderiv ℝ W (t, u, v) (0, 0, 1)).2.2) *
            rubanTubularJacobianAngular R0 b t u v) -
          ((W (t, u, v)).1 * ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (W (t, u, v)).2.2) * (-(rubanSpeed R0 b t * rubanKappa2 R0 b t))) /
          rubanTubularJacobianAngular R0 b t u v ^ 2)
        v :=
    hBnum.div hJv_deriv hJ
  have hBvalue :
      ⟪rubanBinormal R0 b t, M (0, 0, 1)⟫_ℝ =
        (((⟪rubanUnitTangent R0 b t, M (0, 0, 1)⟫_ℝ *
                ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (fderiv ℝ W (t, u, v) (0, 0, 1)).2.2) *
            rubanTubularJacobianAngular R0 b t u v) -
          ((W (t, u, v)).1 * ⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ +
              (W (t, u, v)).2.2) * (-(rubanSpeed R0 b t * rubanKappa2 R0 b t))) /
          rubanTubularJacobianAngular R0 b t u v ^ 2 :=
    hBClosedV.unique hBexplicit
  -- Orthonormality facts for the base frame at `t`.
  have hTT : ⟪rubanUnitTangent R0 b t, rubanUnitTangent R0 b t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hfr.1, one_pow]
  have hNN : ⟪rubanTorusNormal t, rubanTorusNormal t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hfr.2.1, one_pow]
  have hBB : ⟪rubanBinormal R0 b t, rubanBinormal R0 b t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hfr.2.2.1, one_pow]
  have hTN : ⟪rubanUnitTangent R0 b t, rubanTorusNormal t⟫_ℝ = 0 := hfr.2.2.2.1
  have hTB : ⟪rubanUnitTangent R0 b t, rubanBinormal R0 b t⟫_ℝ = 0 := hfr.2.2.2.2.1
  have hNT : ⟪rubanTorusNormal t, rubanUnitTangent R0 b t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.2.1
  have hBT : ⟪rubanBinormal R0 b t, rubanUnitTangent R0 b t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.2.2.1
  have hBN : ⟪rubanBinormal R0 b t, rubanTorusNormal t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.2.2.2.1
  -- `A(p)⁻¹`-images of `T`, `N`, `B`.
  have hFinvT :
      rubanTubularMapCLMInv R0 b t u v (rubanUnitTangent R0 b t) =
        ((rubanTubularJacobianAngular R0 b t u v)⁻¹,
          -(⟪rubanTorusNormal t, rubanLongitudinal R0 b t u v⟫_ℝ *
              (rubanTubularJacobianAngular R0 b t u v)⁻¹),
          -(⟪rubanBinormal R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ *
              (rubanTubularJacobianAngular R0 b t u v)⁻¹)) := by
    rw [rubanTubularMapCLMInv_apply]
    simp only [hTT, hNT, hBT]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hFinvN : rubanTubularMapCLMInv R0 b t u v (rubanTorusNormal t) = (0, 1, 0) := by
    rw [rubanTubularMapCLMInv_apply]
    simp only [hTN, hNN, hBN]
    norm_num
  have hFinvB : rubanTubularMapCLMInv R0 b t u v (rubanBinormal R0 b t) = (0, 0, 1) := by
    rw [rubanTubularMapCLMInv_apply]
    have hNB : ⟪rubanTorusNormal t, rubanBinormal R0 b t⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact hBN
    simp only [hTB, hNB, hBB]
    norm_num
  -- Trace of `M ∘ A(p)⁻¹` via the oriented frame.
  set L : EulerSpace3 →ₗ[ℝ] EulerSpace3 :=
    (M.comp (rubanTubularMapCLMInv R0 b t u v)).toLinearMap with hL_def
  have htrace := rubanPiola_trace_eq_frame_sum (R0 := R0) (b := b) (t := t) hR0 hb L
  have hLapply : ∀ x : EulerSpace3, L x = M (rubanTubularMapCLMInv R0 b t u v x) := fun _ => rfl
  rw [hLapply, hLapply, hLapply, hFinvT, hFinvN, hFinvB,
    rubanPiola_CLM_apply_eq M _ _ _] at htrace
  rw [htrace, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  -- Unpack the `t`-, `u`-, `v`-derivative values feeding `div_p W`.
  have hDtWt := hTWtT.deriv
  have hDuWu := hWuU.deriv
  have hDvWv := hWvV.deriv
  have hTprime := inner_unitTangentDeriv_omegaParam hR0 hb0 hb1 W t u v hJ
  have hωN := inner_torusNormal_omegaParam hR0 hb0 hb1 W t u v hJ
  have hωB := inner_binormal_omegaParam hR0 hb0 hb1 W t u v hJ
  rw [hTprime] at hDtWt
  simp only [rubanParam_div, hDtWt, hDuWu, hDvWv, hNvalue, hBvalue, hωN, hωB, rubanLongitudinal]
  field_simp
  ring

/-! ### Chain rule from the local chart, and the V3 local Piola lemma -/

/-- `ω̃` is Fréchet-differentiable at any parameter point where `J ≠ 0`. -/
private theorem rubanFiniteCoreOmegaParam_hasFDerivAt {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W) {p : ℝ × ℝ × ℝ}
    (hJ : rubanFiniteCoreJ R0 b p ≠ 0) :
    HasFDerivAt (rubanFiniteCoreOmegaParam R0 b W)
      (fderiv ℝ (rubanFiniteCoreOmegaParam R0 b W) p) p := by
  have hJcont : Continuous (rubanFiniteCoreJ R0 b) := (contDiff_J hR0 hb0 hb1).continuous
  have hSopen : IsOpen {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} := by
    have heq : {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} =
        rubanFiniteCoreJ R0 b ⁻¹' {(0 : ℝ)}ᶜ := rfl
    rw [heq]; exact isOpen_compl_singleton.preimage hJcont
  have hpS : p ∈ {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} := hJ
  have hOmegaCDOn : ContDiffOn ℝ ∞ (rubanFiniteCoreOmegaParam R0 b W)
      {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} :=
    rubanFiniteCoreOmegaParam_contDiff hR0 hb0 hb1 hW hSopen (fun q hq => hq)
  have hOmegaDiffOn : DifferentiableOn ℝ (rubanFiniteCoreOmegaParam R0 b W)
      {q : ℝ × ℝ × ℝ | rubanFiniteCoreJ R0 b q ≠ 0} :=
    hOmegaCDOn.differentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0)
  exact (hOmegaDiffOn.differentiableAt (hSopen.mem_nhds hpS)).hasFDerivAt

/-- **V3 mandatory endpoint (local Piola lemma).** On a tubular chart `e` agreeing with
`Φ = rubanTubularLift R0 b` on its source, the spatial divergence of the local Piola field
at `Φ(p)` equals `(div_p W)(p) / J(p)`, for arbitrary `ContDiff` `W`. -/
theorem rubanFiniteCoreOmegaLocal_div_x_eq {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (p : ℝ × ℝ × ℝ) (hp : p.2 ∈ openDisk a)
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) EulerSpace3)
    (he : (e : ℝ × ℝ × ℝ → EulerSpace3) = rubanTubularLift R0 b)
    (hpe : p ∈ e.source) :
    rubanFiniteCore_div_x (rubanFiniteCoreOmegaLocal R0 b W e) (rubanTubularLift R0 b p) =
      rubanParam_div W p / rubanFiniteCoreJ R0 b p := by
  have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 20) hb_lo
  have hb1 : b < 1 := lt_of_le_of_lt hb_hi (by norm_num)
  have hJ : rubanFiniteCoreJ R0 b p ≠ 0 :=
    rubanFiniteCoreJ_ne_zero_of_mem_disk hR0 hb_lo hb_hi ha hp
  have hJ' : rubanTubularJacobianAngular R0 b p.1 p.2.1 p.2.2 ≠ 0 := hJ
  -- `A(p)` as a continuous linear equivalence, and `Φ`'s strict derivative at `p`.
  have hAp : HasFDerivAt (rubanTubularLift R0 b) (rubanTubularMapCLM R0 b p.1 p.2.1 p.2.2) p :=
    rubanTubularMap_hasFDerivAt hR0 hb0 hb1 p.1 p.2.1 p.2.2
  have hAeq : (rubanTubularMapCLE hR0 hb0 hb1 hJ' : (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3) =
      rubanTubularMapCLM R0 b p.1 p.2.1 p.2.2 := rubanTubularMapCLE_toCLM hR0 hb0 hb1 hJ'
  have hApCLE : HasFDerivAt (rubanTubularLift R0 b)
      (rubanTubularMapCLE hR0 hb0 hb1 hJ' : (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3) p := by
    rw [hAeq]; exact hAp
  have hΦCDAt : ContDiffAt ℝ ∞ (rubanTubularLift R0 b) p :=
    (rubanTubularMap_contDiff hR0 hb0 hb1).contDiffAt
  have hΦStrict : HasStrictFDerivAt (rubanTubularLift R0 b)
      (rubanTubularMapCLE hR0 hb0 hb1 hJ' : (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3) p :=
    hΦCDAt.hasStrictFDerivAt' hApCLE (by simp : (∞ : ℕ∞ω) ≠ 0)
  -- Local-inverse chain rule for `e.symm` near `Φ(p)`.
  have hg : ∀ᶠ x in nhds p, e.symm (rubanTubularLift R0 b x) = x := by
    have h := e.eventually_left_inverse hpe
    filter_upwards [h] with x hx
    rwa [he] at hx
  have hFsymmStrict : HasStrictFDerivAt e.symm
      ((rubanTubularMapCLE hR0 hb0 hb1 hJ').symm : EulerSpace3 →L[ℝ] (ℝ × ℝ × ℝ))
      (rubanTubularLift R0 b p) :=
    hΦStrict.to_local_left_inverse hg
  have hFsymmFD : HasFDerivAt e.symm (rubanTubularMapCLMInv R0 b p.1 p.2.1 p.2.2)
      (rubanTubularLift R0 b p) := by
    have hsymmEq := rubanTubularMapCLE_symm_toCLM hR0 hb0 hb1 hJ'
    rw [← hsymmEq]; exact hFsymmStrict.hasFDerivAt
  -- `ω̃` is differentiable at `p`, relocated to `e.symm (Φ(p)) = p`.
  have hOmegaFDp : HasFDerivAt (rubanFiniteCoreOmegaParam R0 b W)
      (fderiv ℝ (rubanFiniteCoreOmegaParam R0 b W) p) p :=
    rubanFiniteCoreOmegaParam_hasFDerivAt hR0 hb0 hb1 hW hJ
  have hept : e.symm (rubanTubularLift R0 b p) = p := by
    have h := e.left_inv hpe
    rwa [he] at h
  have hOmegaFDp' : HasFDerivAt (rubanFiniteCoreOmegaParam R0 b W)
      (fderiv ℝ (rubanFiniteCoreOmegaParam R0 b W) p)
      (e.symm (rubanTubularLift R0 b p)) := by
    rw [hept]; exact hOmegaFDp
  have hcomp := hOmegaFDp'.comp (rubanTubularLift R0 b p) hFsymmFD
  have hcomp' : HasFDerivAt (rubanFiniteCoreOmegaLocal R0 b W e)
      ((fderiv ℝ (rubanFiniteCoreOmegaParam R0 b W) p).comp
        (rubanTubularMapCLMInv R0 b p.1 p.2.1 p.2.2))
      (rubanTubularLift R0 b p) := by
    exact hcomp
  show LinearMap.trace ℝ EulerSpace3
      (fderiv ℝ (rubanFiniteCoreOmegaLocal R0 b W e) (rubanTubularLift R0 b p)).toLinearMap =
    rubanParam_div W p / rubanFiniteCoreJ R0 b p
  rw [hcomp'.fderiv]
  exact rubanFiniteCoreOmegaParam_div_x_eq hR0 hb0 hb1 hW p.1 p.2.1 p.2.2 hJ'

/-- **V3 specialization.** When `div_p W = 0` (the hypothesis satisfied by every
finite-core flux of Story 3), the local spatial Piola field is divergence-free at `Φ(p)`. -/
theorem rubanFiniteCoreOmegaLocal_div_x_eq_zero {R0 b a : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a)
    {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (hdiv : rubanParam_div W = fun _ => (0 : ℝ))
    (p : ℝ × ℝ × ℝ) (hp : p.2 ∈ openDisk a)
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) EulerSpace3)
    (he : (e : ℝ × ℝ × ℝ → EulerSpace3) = rubanTubularLift R0 b)
    (hpe : p ∈ e.source) :
    rubanFiniteCore_div_x (rubanFiniteCoreOmegaLocal R0 b W e) (rubanTubularLift R0 b p) = 0 := by
  rw [rubanFiniteCoreOmegaLocal_div_x_eq hR0 hb_lo hb_hi ha hW p hp e he hpe, hdiv]
  simp

/-- **V3 specialization to the concrete finite-core flux.** The local spatial Piola field
built from `rubanFiniteCoreW` is divergence-free at `Φ(p)`, reusing the Story-3
divergence-free identity `rubanFiniteCore_div_p_eq_zero`. -/
theorem rubanFiniteCoreOmegaLocal_finiteCore_div_x_eq_zero {R0 b a Γ aStar : ℝ}
    (hR0 : 0 < R0) (hb_lo : (3 : ℝ) / 20 ≤ b) (hb_hi : b ≤ 39 / 250)
    (ha : RubanTubeRadiusAdmissible R0 a) (haStar : aStar ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : ℝ × ℝ × ℝ) (hp : p.2 ∈ openDisk a)
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) EulerSpace3)
    (he : (e : ℝ × ℝ × ℝ → EulerSpace3) = rubanTubularLift R0 b)
    (hpe : p ∈ e.source) :
    rubanFiniteCore_div_x
        (rubanFiniteCoreOmegaLocal R0 b (rubanFiniteCoreW Γ aStar χ) e)
        (rubanTubularLift R0 b p) = 0 := by
  have hdiv : rubanParam_div (rubanFiniteCoreW Γ aStar χ) = fun _ => (0 : ℝ) := by
    funext q
    obtain ⟨t, u, v⟩ := q
    rw [← rubanFiniteCore_div_p_eq_param_div]
    exact rubanFiniteCore_div_p_eq_zero haStar hχ t u v
  exact rubanFiniteCoreOmegaLocal_div_x_eq_zero hR0 hb_lo hb_hi ha
    (rubanFiniteCoreW_contDiff haStar hχ) hdiv p hp e he hpe

/-- Recorded: the V3 local Piola divergence identity, its zero-divergence specialization,
and the concrete finite-core application are all proved (no `sorry`), replacing the former
open-obligation note. -/
def rubanFiniteCorePiolaDivIdentityNote : String :=
  "V3_ENDPOINT_PROVED: rubanFiniteCoreOmegaLocal_div_x_eq establishes \
(div_x omega)(Phi p) = (div_p W)(p) / J(p) for arbitrary ContDiff W via the parameter-space \
identity rubanFiniteCoreOmegaParam_div_x_eq (Piola/cofactor cancellation through the Ruban \
frame) composed with the local-inverse chain rule; rubanFiniteCoreOmegaLocal_div_x_eq_zero and \
rubanFiniteCoreOmegaLocal_finiteCore_div_x_eq_zero specialize to div_p W = 0 and to the \
concrete rubanFiniteCoreW flux."

theorem rubanFiniteCorePiolaDivIdentityNote_recorded :
    rubanFiniteCorePiolaDivIdentityNote =
      "V3_ENDPOINT_PROVED: rubanFiniteCoreOmegaLocal_div_x_eq establishes \
(div_x omega)(Phi p) = (div_p W)(p) / J(p) for arbitrary ContDiff W via the parameter-space \
identity rubanFiniteCoreOmegaParam_div_x_eq (Piola/cofactor cancellation through the Ruban \
frame) composed with the local-inverse chain rule; rubanFiniteCoreOmegaLocal_div_x_eq_zero and \
rubanFiniteCoreOmegaLocal_finiteCore_div_x_eq_zero specialize to div_p W = 0 and to the \
concrete rubanFiniteCoreW flux." :=
  rfl

end SST.FiniteCore
