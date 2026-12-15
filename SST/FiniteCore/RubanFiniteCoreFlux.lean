import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import SST.FiniteCore.RubanFiniteCoreProfile
import SST.FiniteCore.RubanTubularCovariance

/-!
# RC7-V2: parameter-domain finite-core flux

For a smooth winding phase `χ` and amplitude `Γ`,

```
W(t,u,v) = G(ξ) · (1, −χ'(t)·v, χ'(t)·u)
```

with `ξ = (u²+v²)/aStar²`. Components are flux-density in parameter coordinates.

The actual Cartesian-parameter divergence vanishes by transverse cancellation:

```
∂u G = (2u/aStar²) G_ξ'(ξ),  ∂v G = (2v/aStar²) G_ξ'(ξ)
⇒  ∂u W_u + ∂v W_v = −χ' v ∂u G + χ' u ∂v G = 0
```

and `∂t W_t = 0` since `G` is independent of `t`.
-/

namespace SST.FiniteCore

open Real
open scoped ContDiff Topology

/-- Parameter-domain flux field `W = G(ξ) · (1, −χ' v, χ' u)`. -/
noncomputable def rubanFiniteCoreW (Γ aStar : ℝ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let t := p.1
  let u := p.2.1
  let v := p.2.2
  let g := rubanFiniteCoreG_uv Γ aStar u v
  let χ' := deriv χ t
  (g, g * (-χ' * v), g * (χ' * u))

theorem rubanFiniteCoreW_apply (Γ aStar : ℝ) (χ : ℝ → ℝ) (t u v : ℝ) :
    rubanFiniteCoreW Γ aStar χ (t, u, v) =
      let g := rubanFiniteCoreG_uv Γ aStar u v
      let χ' := deriv χ t
      (g, g * (-χ' * v), g * (χ' * u)) :=
  rfl

theorem rubanFiniteCoreW_eq_zero_outside
    {Γ aStar : ℝ} (ha : 0 < aStar) (χ : ℝ → ℝ) {t u v : ℝ}
    (h : aStar ^ 2 ≤ u ^ 2 + v ^ 2) :
    rubanFiniteCoreW Γ aStar χ (t, u, v) = (0, 0, 0) := by
  have hg := rubanFiniteCoreG_uv_eq_zero_outside (Γ := Γ) ha h
  simp [rubanFiniteCoreW, hg]

/-- ContDiff of `W` when `χ` is ContDiff and `aStar ≠ 0`. -/
theorem rubanFiniteCoreW_contDiff {Γ aStar : ℝ} (ha : aStar ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (rubanFiniteCoreW Γ aStar χ) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      rubanFiniteCoreG_uv Γ aStar p.2.1 p.2.2) :=
    (rubanFiniteCoreG_uv_contDiff (Γ := Γ) ha).comp
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))
  have hχ' : ContDiff ℝ ∞ (deriv χ) := hχ.iterate_deriv 1
  have hχt : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => deriv χ p.1) :=
    hχ'.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hWu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      rubanFiniteCoreG_uv Γ aStar p.2.1 p.2.2 * (-deriv χ p.1 * p.2.2)) :=
    hg.mul (hχt.neg.mul hv)
  have hWv : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      rubanFiniteCoreG_uv Γ aStar p.2.1 p.2.2 * (deriv χ p.1 * p.2.1)) :=
    hg.mul (hχt.mul hu)
  exact hg.prodMk (hWu.prodMk hWv)

theorem rubanFiniteCoreW_differentiableAt {Γ aStar : ℝ} (ha : aStar ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (rubanFiniteCoreW Γ aStar χ) p :=
  ((rubanFiniteCoreW_contDiff ha hχ).differentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt

/-! ### Divergence identities -/

/-- Radial factor `r² = u² + v²`. -/
noncomputable def rubanFiniteCoreR2 (u v : ℝ) : ℝ := u ^ 2 + v ^ 2

/-- `G` as a function of the radial squared coordinate scale. -/
noncomputable def rubanFiniteCoreG_of_xi (Γ aStar : ℝ) (ξ : ℝ) : ℝ :=
  rubanFiniteCoreG Γ aStar ξ

private theorem hasDerivAt_xi_u (aStar u v : ℝ) :
    HasDerivAt (fun u' => rubanFiniteCoreXi aStar u' v) (2 * u / aStar ^ 2) u := by
  have hsq : HasDerivAt (fun x => x * x) (1 * u + u * 1) u :=
    ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply])
  have hadd : HasDerivAt (fun x => x * x + v * v) (1 * u + u * 1 + 0) u :=
    (hsq.add (hasDerivAt_const u (v * v))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [Pi.add_apply])
  have hdiv :
      HasDerivAt (fun x => (x * x + v * v) / (aStar * aStar))
        ((1 * u + u * 1 + 0) / (aStar * aStar)) u :=
    hadd.div_const (aStar * aStar)
  have hxi :
      HasDerivAt (fun u' => rubanFiniteCoreXi aStar u' v)
        ((1 * u + u * 1 + 0) / (aStar * aStar)) u :=
    hdiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by
        simp [rubanFiniteCoreXi, pow_two])
  exact hxi.congr_deriv (by ring)

private theorem hasDerivAt_xi_v (aStar u v : ℝ) :
    HasDerivAt (fun v' => rubanFiniteCoreXi aStar u v') (2 * v / aStar ^ 2) v := by
  have hsq : HasDerivAt (fun x => x * x) (1 * v + v * 1) v :=
    ((hasDerivAt_id' v).mul (hasDerivAt_id' v)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply])
  have hadd : HasDerivAt (fun x => u * u + x * x) (0 + (1 * v + v * 1)) v :=
    ((hasDerivAt_const v (u * u)).add hsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [Pi.add_apply])
  have hdiv :
      HasDerivAt (fun x => (u * u + x * x) / (aStar * aStar))
        ((0 + (1 * v + v * 1)) / (aStar * aStar)) v :=
    hadd.div_const (aStar * aStar)
  have hxi :
      HasDerivAt (fun v' => rubanFiniteCoreXi aStar u v')
        ((0 + (1 * v + v * 1)) / (aStar * aStar)) v :=
    hdiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by
        simp [rubanFiniteCoreXi, pow_two])
  exact hxi.congr_deriv (by ring)

/-- Chain rule for `∂u (G∘ξ)`. -/
theorem hasDerivAt_rubanFiniteCoreG_uv_u
    {Γ aStar : ℝ} (_ha : aStar ≠ 0) (u v : ℝ) :
    HasDerivAt (fun u' => rubanFiniteCoreG_uv Γ aStar u' v)
      (deriv (rubanFiniteCoreG Γ aStar) (rubanFiniteCoreXi aStar u v) *
        (2 * u / aStar ^ 2)) u := by
  have hξ := hasDerivAt_xi_u aStar u v
  have hG : HasDerivAt (rubanFiniteCoreG Γ aStar)
      (deriv (rubanFiniteCoreG Γ aStar) (rubanFiniteCoreXi aStar u v))
      (rubanFiniteCoreXi aStar u v) :=
    (rubanFiniteCoreG_contDiff_xi Γ aStar).differentiable
        (by simp : (∞ : ℕ∞ω) ≠ 0) |>.differentiableAt.hasDerivAt
  simpa only [Function.comp_def, rubanFiniteCoreG_uv] using hG.comp u hξ

theorem hasDerivAt_rubanFiniteCoreG_uv_v
    {Γ aStar : ℝ} (_ha : aStar ≠ 0) (u v : ℝ) :
    HasDerivAt (fun v' => rubanFiniteCoreG_uv Γ aStar u v')
      (deriv (rubanFiniteCoreG Γ aStar) (rubanFiniteCoreXi aStar u v) *
        (2 * v / aStar ^ 2)) v := by
  have hξ := hasDerivAt_xi_v aStar u v
  have hG : HasDerivAt (rubanFiniteCoreG Γ aStar)
      (deriv (rubanFiniteCoreG Γ aStar) (rubanFiniteCoreXi aStar u v))
      (rubanFiniteCoreXi aStar u v) :=
    (rubanFiniteCoreG_contDiff_xi Γ aStar).differentiable
        (by simp : (∞ : ℕ∞ω) ≠ 0) |>.differentiableAt.hasDerivAt
  simpa only [Function.comp_def, rubanFiniteCoreG_uv] using hG.comp v hξ

/-- Parameter-space divergence of `W`. -/
noncomputable def rubanFiniteCore_div_p (Γ aStar : ℝ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  let t := p.1
  let u := p.2.1
  let v := p.2.2
  let W := rubanFiniteCoreW Γ aStar χ
  -- ∂t W_t + ∂u W_u + ∂v W_v via 1D slices
  deriv (fun t' => (W (t', u, v)).1) t +
    deriv (fun u' => (W (t, u', v)).2.1) u +
    deriv (fun v' => (W (t, u, v')).2.2) v

/-- Actual divergence-free identity in parameter coordinates. -/
theorem rubanFiniteCore_div_p_eq_zero
    {Γ aStar : ℝ} (ha : aStar ≠ 0)
    {χ : ℝ → ℝ} (_hχ : ContDiff ℝ ∞ χ)
    (t u v : ℝ) :
    rubanFiniteCore_div_p Γ aStar χ (t, u, v) = 0 := by
  set χ' := deriv χ t
  set gξ := deriv (rubanFiniteCoreG Γ aStar) (rubanFiniteCoreXi aStar u v)
  -- W_t = g (independent of t)
  have hWt : HasDerivAt (fun t' => (rubanFiniteCoreW Γ aStar χ (t', u, v)).1) 0 t := by
    change HasDerivAt (fun _ => rubanFiniteCoreG_uv Γ aStar u v) 0 t
    exact hasDerivAt_const t _
  -- W_u = g(u,v) * (-χ' * v); χ' fixed in the u-slice at fixed t
  have hgu := hasDerivAt_rubanFiniteCoreG_uv_u (Γ := Γ) ha u v
  have hWu :
      HasDerivAt (fun u' => (rubanFiniteCoreW Γ aStar χ (t, u', v)).2.1)
        ((gξ * (2 * u / aStar ^ 2)) * (-χ' * v)) u := by
    have hfun :
        (fun u' => (rubanFiniteCoreW Γ aStar χ (t, u', v)).2.1) =
          fun u' => rubanFiniteCoreG_uv Γ aStar u' v * (-χ' * v) := by
      funext u'
      simp [rubanFiniteCoreW, χ']
    rw [hfun]
    exact hgu.mul_const (-χ' * v)
  have hgv := hasDerivAt_rubanFiniteCoreG_uv_v (Γ := Γ) ha u v
  have hWv :
      HasDerivAt (fun v' => (rubanFiniteCoreW Γ aStar χ (t, u, v')).2.2)
        ((gξ * (2 * v / aStar ^ 2)) * (χ' * u)) v := by
    have hfun :
        (fun v' => (rubanFiniteCoreW Γ aStar χ (t, u, v')).2.2) =
          fun v' => rubanFiniteCoreG_uv Γ aStar u v' * (χ' * u) := by
      funext v'
      simp [rubanFiniteCoreW, χ']
    rw [hfun]
    exact hgv.mul_const (χ' * u)
  have hsum :
      deriv (fun t' => (rubanFiniteCoreW Γ aStar χ (t', u, v)).1) t +
          deriv (fun u' => (rubanFiniteCoreW Γ aStar χ (t, u', v)).2.1) u +
          deriv (fun v' => (rubanFiniteCoreW Γ aStar χ (t, u, v')).2.2) v =
        0 + (gξ * (2 * u / aStar ^ 2)) * (-χ' * v) +
          (gξ * (2 * v / aStar ^ 2)) * (χ' * u) := by
    rw [hWt.deriv, hWu.deriv, hWv.deriv]
  simp only [rubanFiniteCore_div_p, hsum]
  ring

/-! ### Phase specializations -/

theorem rubanFiniteCoreW_contDiff_angular {Γ aStar : ℝ} (ha : aStar ≠ 0) (m : ℤ) :
    ContDiff ℝ ∞ (rubanFiniteCoreW Γ aStar (rubanAngularWindingPhase m)) :=
  rubanFiniteCoreW_contDiff ha (rubanAngularWindingPhase_contDiff m)

theorem rubanFiniteCore_div_p_eq_zero_angular {Γ aStar : ℝ} (ha : aStar ≠ 0)
    (m : ℤ) (t u v : ℝ) :
    rubanFiniteCore_div_p Γ aStar (rubanAngularWindingPhase m) (t, u, v) = 0 :=
  rubanFiniteCore_div_p_eq_zero ha (rubanAngularWindingPhase_contDiff m) t u v

theorem rubanFiniteCoreW_contDiff_arclength {Γ aStar b : ℝ} (ha : aStar ≠ 0)
    (m : ℤ) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (rubanFiniteCoreW Γ aStar (rubanArclengthWindingPhase b m)) :=
  rubanFiniteCoreW_contDiff ha (rubanArclengthWindingPhase_contDiff m hb0 hb1)

theorem rubanFiniteCore_div_p_eq_zero_arclength {Γ aStar b : ℝ} (ha : aStar ≠ 0)
    (m : ℤ) (hb0 : 0 ≤ b) (hb1 : b < 1) (t u v : ℝ) :
    rubanFiniteCore_div_p Γ aStar (rubanArclengthWindingPhase b m) (t, u, v) = 0 :=
  rubanFiniteCore_div_p_eq_zero ha
    (rubanArclengthWindingPhase_contDiff m hb0 hb1) t u v

/-- Native (unwound) phase `χ ≡ 0`. -/
theorem rubanFiniteCore_div_p_eq_zero_native {Γ aStar : ℝ} (ha : aStar ≠ 0)
    (t u v : ℝ) :
    rubanFiniteCore_div_p Γ aStar (fun _ => (0 : ℝ)) (t, u, v) = 0 :=
  rubanFiniteCore_div_p_eq_zero ha contDiff_const t u v

/-- Recorded ContDiff / periodicity hypotheses for the three phase conventions. -/
def rubanFiniteCoreChiHypothesesNote : String :=
  "NATIVE: ContDiff const 0; ANGULAR: ContDiff of m*t + Periodic frames; \
ARCLENGTH: ContDiff of rubanArclengthWindingPhase under 0≤b<1 + period increment"

theorem rubanFiniteCoreChiHypothesesNote_recorded :
    rubanFiniteCoreChiHypothesesNote =
      "NATIVE: ContDiff const 0; ANGULAR: ContDiff of m*t + Periodic frames; \
ARCLENGTH: ContDiff of rubanArclengthWindingPhase under 0≤b<1 + period increment" :=
  rfl

end SST.FiniteCore
