import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Basic
import SST.FiniteCore.RubanTubularMap

/-!
# Actual Fréchet differential of the Ruban tubular map (RC6.5.1 Block B1)

For `Φ(t,u,v) = X(t) + u • N(t) + v • B(t)` on the product parameter space
`ℝ × ℝ × ℝ → EulerSpace3`,

```
DΦ(h_t, h_u, h_v)
  = h_t • (X' + u • N' + v • B') + h_u • N + h_v • B.
```

The scalar expression `rubanTubularJacobianAngular` is **not** identified with
`det DΦ` in this file; that bridge is Block B2.
-/

namespace SST.FiniteCore

open scoped ContDiff InnerProductSpace Topology

/-! ### Continuous linear derivative map -/

/-- Actual Fréchet derivative of `rubanTubularMap` as a continuous linear map on
`(ℝ × ℝ × ℝ)`. -/
noncomputable def rubanTubularMapCLM (R0 b t u v : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3 :=
  let Xt := deriv (rubanCenterline R0 b) t
  let Nt := deriv rubanTorusNormal t
  let Bt := deriv (rubanBinormal R0 b) t
  ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (Xt + u • Nt + v • Bt) +
    ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (rubanTorusNormal t) +
    ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (rubanBinormal R0 b t)

theorem rubanTubularMapCLM_apply (R0 b t u v : ℝ) (h : ℝ × ℝ × ℝ) :
    rubanTubularMapCLM R0 b t u v h =
      h.1 • (deriv (rubanCenterline R0 b) t +
          u • deriv rubanTorusNormal t +
          v • deriv (rubanBinormal R0 b) t) +
        h.2.1 • rubanTorusNormal t +
        h.2.2 • rubanBinormal R0 b t := by
  simp [rubanTubularMapCLM]

/-! ### Partial derivatives along coordinate axes -/

private theorem rubanTubularMap_eq_piAdd (R0 b t' u v : ℝ) :
    rubanTubularMap R0 b t' u v =
      (rubanCenterline R0 b + (fun s => u • rubanTorusNormal s) +
        fun s => v • rubanBinormal R0 b s) t' := by
  simp [rubanTubularMap, Pi.add_apply]

theorem hasDerivAt_rubanTubularMap_t {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) :
    HasDerivAt (fun t' => rubanTubularMap R0 b t' u v)
      (deriv (rubanCenterline R0 b) t +
        u • deriv rubanTorusNormal t +
        v • deriv (rubanBinormal R0 b) t) t := by
  have hC := hasDerivAt_rubanCenterline R0 b t
  have hC' : HasDerivAt (rubanCenterline R0 b)
      (deriv (rubanCenterline R0 b) t) t :=
    hC.congr_deriv hC.deriv.symm
  have hNcd : ContDiff ℝ ∞ rubanTorusNormal :=
    (rubanTorusNormal_geometry 1 0).2.1
  have hBcd : ContDiff ℝ ∞ (rubanBinormal R0 b) :=
    rubanBinormal_contDiff hR0 hb0 hb1
  have hN : HasDerivAt rubanTorusNormal (deriv rubanTorusNormal t) t :=
    (hNcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hB : HasDerivAt (rubanBinormal R0 b) (deriv (rubanBinormal R0 b) t) t :=
    (hBcd.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hNsmul : HasDerivAt (fun t' => u • rubanTorusNormal t')
      (u • deriv rubanTorusNormal t) t :=
    hN.const_smul u
  have hBsmul : HasDerivAt (fun t' => v • rubanBinormal R0 b t')
      (v • deriv (rubanBinormal R0 b) t) t :=
    hB.const_smul v
  have hsum := (hC'.add hNsmul).add hBsmul
  have hEq : (fun t' => rubanTubularMap R0 b t' u v) =ᶠ[𝓝 t]
      (rubanCenterline R0 b + (fun s => u • rubanTorusNormal s) +
        fun s => v • rubanBinormal R0 b s) :=
    Filter.Eventually.of_forall fun t' => rubanTubularMap_eq_piAdd R0 b t' u v
  refine (hsum.congr_of_eventuallyEq hEq).congr_deriv ?_
  abel

theorem hasDerivAt_rubanTubularMap_u (R0 b t u v : ℝ) :
    HasDerivAt (fun u' => rubanTubularMap R0 b t u' v)
      (rubanTorusNormal t) u := by
  have hconstC := hasDerivAt_const (x := u) (c := rubanCenterline R0 b t)
  have hlinN := (hasDerivAt_id u).smul_const (rubanTorusNormal t)
  have hconstB := hasDerivAt_const (x := u) (c := v • rubanBinormal R0 b t)
  have hsum := (hconstC.add hlinN).add hconstB
  have hEq : (fun u' => rubanTubularMap R0 b t u' v) =ᶠ[𝓝 u]
      ((fun _ => rubanCenterline R0 b t) + (fun u' => u' • rubanTorusNormal t) +
        fun _ => v • rubanBinormal R0 b t) := by
    refine Filter.Eventually.of_forall fun u' => ?_
    simp [rubanTubularMap, Pi.add_apply]
  refine (hsum.congr_of_eventuallyEq hEq).congr_deriv (by simp)

theorem hasDerivAt_rubanTubularMap_v (R0 b t u v : ℝ) :
    HasDerivAt (fun v' => rubanTubularMap R0 b t u v')
      (rubanBinormal R0 b t) v := by
  have hconstC := hasDerivAt_const (x := v) (c := rubanCenterline R0 b t)
  have hconstN := hasDerivAt_const (x := v) (c := u • rubanTorusNormal t)
  have hlinB := (hasDerivAt_id v).smul_const (rubanBinormal R0 b t)
  have hsum := (hconstC.add hconstN).add hlinB
  have hEq : (fun v' => rubanTubularMap R0 b t u v') =ᶠ[𝓝 v]
      ((fun _ => rubanCenterline R0 b t) + (fun _ => u • rubanTorusNormal t) +
        fun v' => v' • rubanBinormal R0 b t) := by
    refine Filter.Eventually.of_forall fun v' => ?_
    simp [rubanTubularMap, Pi.add_apply]
  refine (hsum.congr_of_eventuallyEq hEq).congr_deriv (by simp)

/-! ### HasFDerivAt via ContDiff + coordinate partials -/

theorem rubanTubularMap_differentiableAt {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2)
      (t, u, v) :=
  ((rubanTubularMap_contDiff hR0 hb0 hb1).differentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt

private theorem rubanTubularMap_fderiv_basis_t {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (t u v : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2) (t, u, v)
        (1, 0, 0) =
      deriv (rubanCenterline R0 b) t +
        u • deriv rubanTorusNormal t +
        v • deriv (rubanBinormal R0 b) t := by
  have hda := rubanTubularMap_differentiableAt hR0 hb0 hb1 t u v
  have hpath : HasDerivAt (fun t' : ℝ => ((t', u, v) : ℝ × ℝ × ℝ)) (1, 0, 0) t := by
    simpa using
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_const t v))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt t hpath
  exact HasDerivAt.unique hslice (hasDerivAt_rubanTubularMap_t hR0 hb0 hb1 t u v)

private theorem rubanTubularMap_fderiv_basis_u {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (t u v : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2) (t, u, v)
        (0, 1, 0) =
      rubanTorusNormal t := by
  have hda := rubanTubularMap_differentiableAt hR0 hb0 hb1 t u v
  have hpath : HasDerivAt (fun u' : ℝ => ((t, u', v) : ℝ × ℝ × ℝ)) (0, 1, 0) u := by
    simpa using
      ((hasDerivAt_const u t).prodMk
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt u hpath
  exact HasDerivAt.unique hslice (hasDerivAt_rubanTubularMap_u R0 b t u v)

private theorem rubanTubularMap_fderiv_basis_v {R0 b : ℝ}
    (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1) (t u v : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2) (t, u, v)
        (0, 0, 1) =
      rubanBinormal R0 b t := by
  have hda := rubanTubularMap_differentiableAt hR0 hb0 hb1 t u v
  have hpath : HasDerivAt (fun v' : ℝ => ((t, u, v') : ℝ × ℝ × ℝ)) (0, 0, 1) v := by
    simpa using
      ((hasDerivAt_const v t).prodMk
        ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)))
  have hslice := hda.hasFDerivAt.comp_hasDerivAt v hpath
  exact HasDerivAt.unique hslice (hasDerivAt_rubanTubularMap_v R0 b t u v)

private theorem prod3_decomp (h : ℝ × ℝ × ℝ) :
    h = h.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        h.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        h.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
  apply Prod.ext
  · simp
  · apply Prod.ext <;> simp

theorem rubanTubularMap_fderiv {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2) (t, u, v) =
      rubanTubularMapCLM R0 b t u v := by
  apply ContinuousLinearMap.ext
  intro h
  have ht := rubanTubularMap_fderiv_basis_t hR0 hb0 hb1 t u v
  have hu := rubanTubularMap_fderiv_basis_u hR0 hb0 hb1 t u v
  have hv := rubanTubularMap_fderiv_basis_v hR0 hb0 hb1 t u v
  have hL :=
    calc
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2) (t, u, v)
          (h.1 • (1, 0, 0) + h.2.1 • (0, 1, 0) + h.2.2 • (0, 0, 1))
          =
        h.1 • fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2)
            (t, u, v) (1, 0, 0) +
          h.2.1 • fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2)
            (t, u, v) (0, 1, 0) +
          h.2.2 • fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2)
            (t, u, v) (0, 0, 1) := by
        simp only [map_add, map_smul]
      _ = h.1 • (deriv (rubanCenterline R0 b) t +
              u • deriv rubanTorusNormal t +
              v • deriv (rubanBinormal R0 b) t) +
            h.2.1 • rubanTorusNormal t +
            h.2.2 • rubanBinormal R0 b t := by
        rw [ht, hu, hv]
      _ = rubanTubularMapCLM R0 b t u v h := by
        rw [rubanTubularMapCLM_apply]
  rw [← prod3_decomp h] at hL
  exact hL

theorem rubanTubularMap_hasFDerivAt {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2)
      (rubanTubularMapCLM R0 b t u v) (t, u, v) := by
  have hda := rubanTubularMap_differentiableAt hR0 hb0 hb1 t u v
  rw [← rubanTubularMap_fderiv hR0 hb0 hb1 t u v]
  exact hda.hasFDerivAt

theorem rubanTubularMap_fderiv_apply {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) (h : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => rubanTubularMap R0 b p.1 p.2.1 p.2.2) (t, u, v) h =
      h.1 • (deriv (rubanCenterline R0 b) t +
          u • deriv rubanTorusNormal t +
          v • deriv (rubanBinormal R0 b) t) +
        h.2.1 • rubanTorusNormal t +
        h.2.2 • rubanBinormal R0 b t := by
  rw [rubanTubularMap_fderiv hR0 hb0 hb1 t u v, rubanTubularMapCLM_apply]

end SST.FiniteCore
