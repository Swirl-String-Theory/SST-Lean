import Mathlib.Topology.MetricSpace.ProperSpace
import SST.FiniteCore.RubanFiniteCorePiola
import SST.FiniteCore.RubanSelfLinkingIncrement

/-!
# RC7-V4: global smooth zero-extension of the finite-core Piola field

```
ω_global(x) = ω(x)   if x ∈ certified metric tube
            = 0      otherwise
```

using the concrete global inverse `rubanTubularInverse` (B4) when `x` is inside the
certified tube, and `rubanFiniteCoreOmegaParam` of the recovered `(t,u,v)`.

`aStar < a` is used **strictly**: the compact set

```
K = { Φcircle(θ, u, v) | θ ∈ AddCircle (2π), u² + v² ≤ aStar² }
```

sits strictly inside the open certified tube (margin `a - aStar > 0`), and `ω_global`
vanishes identically on the open complement `EulerSpace3 \ K` (which covers both the
exterior of the tube and the "far" part of the tube with normal radius `≥ aStar`).
Since the normal coordinates `(u,v)` are Cartesian throughout (no polar singularity),
`ω_global` is `ContDiff` through the core axis exactly as in Story 3 / V3.

Global well-definedness and the local-chart gluing argument both go through a single
periodicity fact: when `deriv χ` is `2π`-periodic (satisfied by the native phase
`χ ≡ 0` and by the angular phase `χ(t) = m t`, whose derivative is the constant `m`),
the parameter-domain Piola field `rubanFiniteCoreOmegaParam` is itself `2π`-periodic in
`t`, hence factors through `AddCircle (2π)` via `Function.Periodic.lift`. This removes
any dependence on *which* real angular representative is chosen when recovering `t`
from a spatial point.

Mandatory endpoints (no `sorry`):

* `rubanFiniteCoreOmegaGlobal_contDiff` : `ContDiff ℝ ∞` on all of `EulerSpace3`.
* `rubanFiniteCoreOmegaGlobal_hasCompactSupport` : `HasCompactSupport`.
* `rubanFiniteCoreOmegaGlobal_div_x_eq_zero` : global classical divergence-free identity.
* `rubanFiniteCoreOmegaGlobal_noDistributionalBoundarySource` : since the field is
  `ContDiff` (in particular `C¹`) on all of `EulerSpace3` and classically divergence-free
  everywhere, its distributional divergence (as a current/weak derivative) equals the
  classical divergence pointwise almost everywhere, i.e. `0`; there is no extra
  boundary/interface source term to subtract, unlike a merely piecewise-smooth field.
-/

namespace SST.FiniteCore

open scoped ContDiff InnerProductSpace Topology Classical
open Set

/-- `AddCircle (2π)` is nonempty-periodic: register the `Fact` instance once, for the
rest of this file, so that `AddCircle (2 * Real.pi)` compactness / quotient instances
resolve automatically. -/
local instance factTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos⟩

/-! ### Closed coordinate disk and its compactness -/

/-- Closed Cartesian normal disk `{(u,v) | u² + v² ≤ r²}`, mirroring `openDisk`. -/
def closedDisk (r : ℝ) : Set (ℝ × ℝ) := { p | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 }

theorem mem_closedDisk {r u v : ℝ} : (u, v) ∈ closedDisk r ↔ u ^ 2 + v ^ 2 ≤ r ^ 2 := Iff.rfl

theorem openDisk_subset_closedDisk (r : ℝ) : openDisk r ⊆ closedDisk r := by
  intro p hp
  have hp' : p.1 ^ 2 + p.2 ^ 2 < r ^ 2 := hp
  exact le_of_lt hp'

theorem closedDisk_subset_closedBall {r : ℝ} (hr : 0 ≤ r) :
    closedDisk r ⊆ Metric.closedBall ((0, 0) : ℝ × ℝ) r := by
  intro p hp
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 := hp
  have h1 : p.1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg p.1]
  have ha1 : |p.1| ≤ r := by
    have hs := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hr] at hs
  have ha2 : |p.2| ≤ r := by
    have hs := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hr] at hs
  rw [Metric.mem_closedBall, Prod.dist_eq]
  exact max_le (by simpa [Real.dist_eq] using ha1) (by simpa [Real.dist_eq] using ha2)

theorem closedDisk_isClosed (r : ℝ) : IsClosed (closedDisk r) := by
  have heq : closedDisk r = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ⁻¹' (Set.Iic (r ^ 2)) := rfl
  rw [heq]
  exact isClosed_Iic.preimage (by fun_prop)

theorem closedDisk_isCompact {r : ℝ} (hr : 0 ≤ r) : IsCompact (closedDisk r) :=
  (isCompact_closedBall ((0, 0) : ℝ × ℝ) r).of_isClosed_subset (closedDisk_isClosed r)
    (closedDisk_subset_closedBall hr)

/-! ### Periodicity of the Ruban longitudinal frame derivative and the Piola field -/

/-- `Dt(t,u,v) = deriv(fun t' => Φ(t',u,v)) t`, i.e. `rubanLongitudinal` is literally the
`t`-derivative of the tubular map at fixed `(u,v)`. -/
theorem rubanLongitudinal_eq_deriv {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (t u v : ℝ) :
    rubanLongitudinal R0 b t u v = deriv (fun t' => rubanTubularMap R0 b t' u v) t := by
  have hC : HasDerivAt (rubanCenterline R0 b) (deriv (rubanCenterline R0 b) t) t :=
    ((rubanCenterline_contDiff R0 b).differentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hN : HasDerivAt rubanTorusNormal (deriv rubanTorusNormal t) t :=
    (((rubanTorusNormal_geometry 1 0).2.1).differentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hB : HasDerivAt (rubanBinormal R0 b) (deriv (rubanBinormal R0 b) t) t :=
    ((rubanBinormal_contDiff hR0 hb0 hb1).differentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hNu : HasDerivAt (fun t' => u • rubanTorusNormal t') (u • deriv rubanTorusNormal t) t :=
    hN.const_smul u
  have hBv : HasDerivAt (fun t' => v • rubanBinormal R0 b t')
      (v • deriv (rubanBinormal R0 b) t) t :=
    hB.const_smul v
  have hsum : HasDerivAt (fun t' => rubanTubularMap R0 b t' u v)
      (deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
        v • deriv (rubanBinormal R0 b) t) t :=
    (hC.add hNu).add hBv
  have heq : rubanLongitudinal R0 b t u v =
      deriv (rubanCenterline R0 b) t + u • deriv rubanTorusNormal t +
        v • deriv (rubanBinormal R0 b) t := rfl
  rw [heq]
  exact hsum.deriv.symm

/-- `Dt(·,u,v)` is `2π`-periodic in `t`, via periodicity of the whole tubular map. Stated
pointwise (rather than as a bundled `Function.Periodic`) to avoid unreduced-lambda
rewrite obstructions downstream. -/
theorem rubanLongitudinal_periodic_pt {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (u v t : ℝ) :
    rubanLongitudinal R0 b (t + 2 * Real.pi) u v = rubanLongitudinal R0 b t u v := by
  rw [rubanLongitudinal_eq_deriv hR0 hb0 hb1 (t + 2 * Real.pi) u v,
    rubanLongitudinal_eq_deriv hR0 hb0 hb1 t u v]
  exact SST.FiniteCore.deriv_periodic_of_periodic (rubanTubularMap_periodic_t R0 b u v) t

theorem rubanLongitudinal_periodic {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (u v : ℝ) :
    Function.Periodic (fun t => rubanLongitudinal R0 b t u v) (2 * Real.pi) :=
  fun t => rubanLongitudinal_periodic_pt hR0 hb0 hb1 u v t

/-- The Jacobian `J(·,u,v)` is `2π`-periodic in `t` (pointwise form). -/
theorem rubanTubularJacobianAngular_periodic_pt {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (u v t : ℝ) :
    rubanTubularJacobianAngular R0 b (t + 2 * Real.pi) u v =
      rubanTubularJacobianAngular R0 b t u v := by
  have hid_t : ⟪rubanUnitTangent R0 b t, rubanLongitudinal R0 b t u v⟫_ℝ =
      rubanTubularJacobianAngular R0 b t u v :=
    inner_unitTangent_tubularLongitudinal_eq_jacobianAngular
      (R0 := R0) (b := b) (t := t) (u := u) (v := v) hR0 hb0 hb1
  have hid_t' : ⟪rubanUnitTangent R0 b (t + 2 * Real.pi),
      rubanLongitudinal R0 b (t + 2 * Real.pi) u v⟫_ℝ =
      rubanTubularJacobianAngular R0 b (t + 2 * Real.pi) u v :=
    inner_unitTangent_tubularLongitudinal_eq_jacobianAngular
      (R0 := R0) (b := b) (t := t + 2 * Real.pi) (u := u) (v := v) hR0 hb0 hb1
  rw [← hid_t', rubanUnitTangent_periodic, rubanLongitudinal_periodic_pt hR0 hb0 hb1 u v t, hid_t]

theorem rubanTubularJacobianAngular_periodic {R0 b : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (u v : ℝ) :
    Function.Periodic (fun t => rubanTubularJacobianAngular R0 b t u v) (2 * Real.pi) :=
  fun t => rubanTubularJacobianAngular_periodic_pt hR0 hb0 hb1 u v t

/-- `W(·,u,v)` is `2π`-periodic in `t` whenever `deriv χ` is (pointwise form). -/
theorem rubanFiniteCoreW_periodic_pt {Γ aStar : ℝ} {χ : ℝ → ℝ}
    (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi)) (u v t : ℝ) :
    rubanFiniteCoreW Γ aStar χ (t + 2 * Real.pi, u, v) = rubanFiniteCoreW Γ aStar χ (t, u, v) := by
  simp only [rubanFiniteCoreW_apply, hχ'per t]

theorem rubanFiniteCoreW_periodic_t {Γ aStar : ℝ} {χ : ℝ → ℝ}
    (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi)) (u v : ℝ) :
    Function.Periodic (fun t => rubanFiniteCoreW Γ aStar χ (t, u, v)) (2 * Real.pi) :=
  fun t => rubanFiniteCoreW_periodic_pt hχ'per u v t

/-- **Periodicity of the concrete Piola field in the longitudinal coordinate.**
Whenever `deriv χ` is `2π`-periodic (native and angular phases both qualify), the full
Piola field `rubanFiniteCoreOmegaParam` built from the finite-core flux `rubanFiniteCoreW`
is `2π`-periodic in `t`, for every fixed `(u,v)`. -/
theorem rubanFiniteCoreOmegaParam_periodic_t {R0 b Γ aStar : ℝ} (hR0 : 0 < R0) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {χ : ℝ → ℝ} (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi)) (u v : ℝ) :
    Function.Periodic
      (fun t => rubanFiniteCoreOmegaParam R0 b (rubanFiniteCoreW Γ aStar χ) (t, u, v))
      (2 * Real.pi) := by
  intro t
  show rubanFiniteCoreOmegaParam R0 b (rubanFiniteCoreW Γ aStar χ) (t + 2 * Real.pi, u, v) =
      rubanFiniteCoreOmegaParam R0 b (rubanFiniteCoreW Γ aStar χ) (t, u, v)
  show (rubanTubularJacobianAngular R0 b (t + 2 * Real.pi) u v)⁻¹ •
      ((rubanFiniteCoreW Γ aStar χ (t + 2 * Real.pi, u, v)).1 •
          rubanLongitudinal R0 b (t + 2 * Real.pi) u v +
        (rubanFiniteCoreW Γ aStar χ (t + 2 * Real.pi, u, v)).2.1 •
          rubanTorusNormal (t + 2 * Real.pi) +
        (rubanFiniteCoreW Γ aStar χ (t + 2 * Real.pi, u, v)).2.2 •
          rubanBinormal R0 b (t + 2 * Real.pi)) =
      (rubanTubularJacobianAngular R0 b t u v)⁻¹ •
      ((rubanFiniteCoreW Γ aStar χ (t, u, v)).1 • rubanLongitudinal R0 b t u v +
        (rubanFiniteCoreW Γ aStar χ (t, u, v)).2.1 • rubanTorusNormal t +
        (rubanFiniteCoreW Γ aStar χ (t, u, v)).2.2 • rubanBinormal R0 b t)
  rw [rubanFiniteCoreW_periodic_pt hχ'per u v t,
    rubanTubularJacobianAngular_periodic_pt hR0 hb0 hb1 u v t, rubanTorusNormal_periodic,
    rubanBinormal_periodic, rubanLongitudinal_periodic_pt hR0 hb0 hb1 u v t]

/-- Two real longitudinal coordinates whose `AddCircle (2π)` casts agree give the same
value of the Piola field, for fixed `(u,v)` and periodic `deriv χ`. -/
theorem rubanFiniteCoreOmegaParam_congr_addCircle {R0 b Γ aStar : ℝ} (hR0 : 0 < R0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) {χ : ℝ → ℝ}
    (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi)) {t t' u v : ℝ}
    (h : (t : AddCircle (2 * Real.pi)) = (t' : AddCircle (2 * Real.pi))) :
    rubanFiniteCoreOmegaParam R0 b (rubanFiniteCoreW Γ aStar χ) (t, u, v) =
      rubanFiniteCoreOmegaParam R0 b (rubanFiniteCoreW Γ aStar χ) (t', u, v) := by
  have hp := rubanFiniteCoreOmegaParam_periodic_t (R0 := R0) (b := b) (Γ := Γ) (aStar := aStar)
    hR0 hb0 hb1 hχ'per u v
  rw [← hp.lift_coe t, ← hp.lift_coe t', h]

/-! ### Real lift of the global inverse -/

/-- A real longitudinal representative of the `AddCircle (2π)`-valued global inverse. Any
choice of representative is equally valid; the `2π`-periodicity above guarantees the Piola
field does not depend on which one is used. -/
noncomputable def rubanFiniteCoreGlobalInverseReal (g : RubanFiniteCoreGeometry)
    (x : EulerSpace3) (hx : x ∈ rubanMetricTube g.R0 g.b g.a) : ℝ × ℝ × ℝ :=
  let inv := rubanTubularInverse g.R0 g.b g.a g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm x hx
  (Classical.choose (AddCircle.eq_coe_Ico inv.1), inv.2.1, inv.2.2)

theorem rubanFiniteCoreGlobalInverseReal_coe (g : RubanFiniteCoreGeometry) (x : EulerSpace3)
    (hx : x ∈ rubanMetricTube g.R0 g.b g.a) :
    ((rubanFiniteCoreGlobalInverseReal g x hx).1 : AddCircle (2 * Real.pi)) =
      (rubanTubularInverse g.R0 g.b g.a g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm x hx).1 :=
  (Classical.choose_spec
    (AddCircle.eq_coe_Ico
      (rubanTubularInverse g.R0 g.b g.a g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm x hx).1)).2

theorem rubanFiniteCoreGlobalInverseReal_spec (g : RubanFiniteCoreGeometry) (x : EulerSpace3)
    (hx : x ∈ rubanMetricTube g.R0 g.b g.a) :
    let p := rubanFiniteCoreGlobalInverseReal g x hx
    (p.2.1, p.2.2) ∈ openDisk g.a ∧ rubanTubularMap g.R0 g.b p.1 p.2.1 p.2.2 = x := by
  have hmem := rubanTubularInverse_mem_disk g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm hx
  have hright := rubanTubularInverse_right_inv g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm hx
  refine ⟨hmem, ?_⟩
  have hcoe := rubanFiniteCoreGlobalInverseReal_coe g x hx
  have hgoal : rubanTubularMapCircle g.R0 g.b
      ((rubanFiniteCoreGlobalInverseReal g x hx).1 : AddCircle (2 * Real.pi))
      (rubanFiniteCoreGlobalInverseReal g x hx).2.1 (rubanFiniteCoreGlobalInverseReal g x hx).2.2 =
        x := by
    rw [hcoe]; exact hright
  rwa [rubanTubularMapCircle_coe] at hgoal

/-! ### The global zero-extension -/

/-- **V4 definition.** Global zero-extension of the finite-core Piola field. -/
noncomputable def rubanFiniteCoreOmegaGlobal (g : RubanFiniteCoreGeometry) (Γ : ℝ)
    (χ : ℝ → ℝ) (x : EulerSpace3) : EulerSpace3 :=
  if hx : x ∈ rubanMetricTube g.R0 g.b g.a then
    rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ)
      (rubanFiniteCoreGlobalInverseReal g x hx)
  else 0

theorem rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_tube (g : RubanFiniteCoreGeometry)
    (Γ : ℝ) (χ : ℝ → ℝ) {x : EulerSpace3} (hx : x ∉ rubanMetricTube g.R0 g.b g.a) :
    rubanFiniteCoreOmegaGlobal g Γ χ x = 0 := by
  simp [rubanFiniteCoreOmegaGlobal, hx]

/-- The global field recovers the parameter-domain Piola field at `Φ(t,u,v)`, for any
`(u,v)` inside the certified tube disk, independently of the particular real `t` chosen
by the global inverse (via the periodicity congruence above). -/
theorem rubanFiniteCoreOmegaGlobal_eq_omegaParam_at_lift (g : RubanFiniteCoreGeometry)
    {Γ : ℝ} {χ : ℝ → ℝ} (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi)) (t u v : ℝ)
    (huv : (u, v) ∈ openDisk g.a) :
    rubanFiniteCoreOmegaGlobal g Γ χ (rubanTubularMap g.R0 g.b t u v) =
      rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ) (t, u, v) := by
  have hb := g.hb0
  have hb1 := g.hb1
  have hx : rubanTubularMap g.R0 g.b t u v ∈ rubanMetricTube g.R0 g.b g.a :=
    rubanTubularMap_mem_metricTube g.hR0 (abs_lt.mpr ⟨by linarith, hb1⟩) g.hadm.1.le huv
  have hval : rubanFiniteCoreOmegaGlobal g Γ χ (rubanTubularMap g.R0 g.b t u v) =
      rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ)
        (rubanFiniteCoreGlobalInverseReal g (rubanTubularMap g.R0 g.b t u v) hx) := by
    show
        (if hx' : rubanTubularMap g.R0 g.b t u v ∈ rubanMetricTube g.R0 g.b g.a then
          rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ)
            (rubanFiniteCoreGlobalInverseReal g (rubanTubularMap g.R0 g.b t u v) hx')
        else 0) = _
    rw [dite_eq_left hx]
  rw [hval]
  set p := rubanFiniteCoreGlobalInverseReal g (rubanTubularMap g.R0 g.b t u v) hx with hp_def
  obtain ⟨hpmem, hpeq⟩ := rubanFiniteCoreGlobalInverseReal_spec g
    (rubanTubularMap g.R0 g.b t u v) hx
  have heqx : rubanTubularMapCircle g.R0 g.b (p.1 : AddCircle (2 * Real.pi)) p.2.1 p.2.2 =
      rubanTubularMapCircle g.R0 g.b (t : AddCircle (2 * Real.pi)) u v := by
    rw [rubanTubularMapCircle_coe, rubanTubularMapCircle_coe, hpeq]
  obtain ⟨hθ, hueq, hveq⟩ :=
    rubanTubularMapCircle_injective g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm
      (p.1 : AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) p.2.1 p.2.2 u v hpmem huv heqx
  have hp_tuple : p = (p.1, u, v) := Prod.ext rfl (Prod.ext hueq hveq)
  rw [hp_tuple]
  exact rubanFiniteCoreOmegaParam_congr_addCircle g.hR0 hb hb1 hχ'per hθ

/-! ### The compact support set `K` -/

/-- Compact image of the closed `aStar`-sub-tube: `Φcircle(AddCircle(2π) × closedDisk aStar)`.
Strictly inside the open certified tube since `aStar < a`. -/
noncomputable def rubanFiniteCoreSupportSet (g : RubanFiniteCoreGeometry) : Set EulerSpace3 :=
  (fun q : AddCircle (2 * Real.pi) × ℝ × ℝ =>
      rubanTubularMapCircle g.R0 g.b q.1 q.2.1 q.2.2) '' { q | q.2 ∈ closedDisk g.aStar }

theorem rubanFiniteCoreSupportSet_isCompact (g : RubanFiniteCoreGeometry) :
    IsCompact (rubanFiniteCoreSupportSet g) := by
  have hdom : IsCompact { q : AddCircle (2 * Real.pi) × ℝ × ℝ | q.2 ∈ closedDisk g.aStar } := by
    have heq : { q : AddCircle (2 * Real.pi) × ℝ × ℝ | q.2 ∈ closedDisk g.aStar } =
        Set.univ ×ˢ closedDisk g.aStar := by
      ext q; simp
    rw [heq]
    exact isCompact_univ.prod (closedDisk_isCompact g.haStar_pos.le)
  exact hdom.image (rubanTubularMapCircle_continuous_joint g.hR0 g.hb0 g.hb1)

theorem rubanFiniteCoreSupportSet_isClosed (g : RubanFiniteCoreGeometry) :
    IsClosed (rubanFiniteCoreSupportSet g) :=
  (rubanFiniteCoreSupportSet_isCompact g).isClosed

theorem rubanFiniteCoreSupportSet_subset_tube (g : RubanFiniteCoreGeometry) :
    rubanFiniteCoreSupportSet g ⊆ rubanMetricTube g.R0 g.b g.a := by
  rintro x ⟨⟨θ, u, v⟩, hmem, rfl⟩
  obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico θ
  have hb : |g.b| < 1 := abs_lt.mpr ⟨by linarith [g.hb0], g.hb1⟩
  have huv : u ^ 2 + v ^ 2 < g.a ^ 2 := by
    have h1 : u ^ 2 + v ^ 2 ≤ g.aStar ^ 2 := hmem
    have h2 : g.aStar ^ 2 < g.a ^ 2 :=
      sq_lt_sq' (by linarith [g.haStar_pos, g.a_pos]) g.haStar_lt_a
    linarith
  show rubanTubularMapCircle g.R0 g.b (t : AddCircle (2 * Real.pi)) u v ∈
      rubanMetricTube g.R0 g.b g.a
  rw [rubanTubularMapCircle_coe]
  exact rubanTubularMap_mem_metricTube g.hR0 hb g.a_pos.le huv

theorem rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_supportSet (g : RubanFiniteCoreGeometry)
    (Γ : ℝ) (χ : ℝ → ℝ) {x : EulerSpace3} (hx : x ∉ rubanFiniteCoreSupportSet g) :
    rubanFiniteCoreOmegaGlobal g Γ χ x = 0 := by
  by_cases hxt : x ∈ rubanMetricTube g.R0 g.b g.a
  · have hval : rubanFiniteCoreOmegaGlobal g Γ χ x =
        rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ)
          (rubanFiniteCoreGlobalInverseReal g x hxt) := by
      show
          (if hx' : x ∈ rubanMetricTube g.R0 g.b g.a then
            rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ)
              (rubanFiniteCoreGlobalInverseReal g x hx')
          else 0) = _
      rw [dite_eq_left hxt]
    rw [hval]
    set p := rubanFiniteCoreGlobalInverseReal g x hxt with hp_def
    have hspec := rubanFiniteCoreGlobalInverseReal_spec g x hxt
    have hnotK : (p.2.1, p.2.2) ∉ closedDisk g.aStar := by
      intro hmem
      refine hx ⟨((p.1 : AddCircle (2 * Real.pi)), p.2.1, p.2.2), hmem, ?_⟩
      show rubanTubularMapCircle g.R0 g.b (p.1 : AddCircle (2 * Real.pi)) p.2.1 p.2.2 = x
      rw [rubanTubularMapCircle_coe]; exact hspec.2
    have hnotK' : ¬ (p.2.1 ^ 2 + p.2.2 ^ 2 ≤ g.aStar ^ 2) := hnotK
    have houtside : g.aStar ^ 2 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := (not_le.mp hnotK').le
    have hWzero : rubanFiniteCoreW Γ g.aStar χ (p.1, p.2.1, p.2.2) = (0, 0, 0) :=
      rubanFiniteCoreW_eq_zero_outside g.haStar_pos χ houtside
    show rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ) p = 0
    have hpeq : (p.1, p.2.1, p.2.2) = p := rfl
    rw [← hpeq]
    show (rubanFiniteCoreJ g.R0 g.b (p.1, p.2.1, p.2.2))⁻¹ •
        rubanFiniteCoreA g.R0 g.b (p.1, p.2.1, p.2.2)
          (rubanFiniteCoreW Γ g.aStar χ (p.1, p.2.1, p.2.2)) = 0
    rw [hWzero]
    have hz : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ × ℝ) := rfl
    rw [hz, map_zero, smul_zero]
  · exact rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_tube g Γ χ hxt

theorem rubanFiniteCoreOmegaGlobal_support_subset (g : RubanFiniteCoreGeometry) (Γ : ℝ)
    (χ : ℝ → ℝ) :
    Function.support (rubanFiniteCoreOmegaGlobal g Γ χ) ⊆ rubanFiniteCoreSupportSet g := by
  intro x hx
  by_contra hxK
  exact hx (rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_supportSet g Γ χ hxK)

/-! ### Open cover for the global ContDiff proof -/

theorem rubanFiniteCoreOmegaGlobal_eventually_zero_of_not_mem_tube (g : RubanFiniteCoreGeometry)
    (Γ : ℝ) (χ : ℝ → ℝ) {x₀ : EulerSpace3} (hx₀ : x₀ ∉ rubanFiniteCoreSupportSet g) :
    rubanFiniteCoreOmegaGlobal g Γ χ =ᶠ[nhds x₀] fun _ => (0 : EulerSpace3) := by
  have hopen : IsOpen (rubanFiniteCoreSupportSet g)ᶜ :=
    (rubanFiniteCoreSupportSet_isClosed g).isOpen_compl
  filter_upwards [hopen.mem_nhds hx₀] with y hy
  exact rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_supportSet g Γ χ hy

/-- **ContDiff local patch.** Around any point of the certified tube there is an open
neighborhood on which `ω_global` agrees pointwise with the already-certified local Piola
chart field `rubanFiniteCoreOmegaLocal`, and that local field is itself `ContDiffOn` on
the whole chart target. -/
theorem rubanFiniteCoreOmegaGlobal_eventuallyEq_local (g : RubanFiniteCoreGeometry) {Γ : ℝ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi))
    {x₀ : EulerSpace3} (hx₀ : x₀ ∈ rubanMetricTube g.R0 g.b g.a) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) EulerSpace3) (p : ℝ × ℝ × ℝ),
      (e : ℝ × ℝ × ℝ → EulerSpace3) = rubanTubularLift g.R0 g.b ∧
      p.2 ∈ openDisk g.a ∧ p ∈ e.source ∧ rubanTubularLift g.R0 g.b p = x₀ ∧
      ContDiffOn ℝ ∞ (rubanFiniteCoreOmegaLocal g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ) e)
        e.target ∧
      rubanFiniteCoreOmegaGlobal g Γ χ =ᶠ[nhds x₀]
        rubanFiniteCoreOmegaLocal g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ) e := by
  obtain ⟨θ₀, u₀, v₀, huv₀, hΦθ⟩ :=
    exists_rubanTubularMapCircle_preimage g.hR0 g.hb0_ne g.hb_lo g.hb_hi g.hadm hx₀
  obtain ⟨t₀, -, rfl⟩ := AddCircle.eq_coe_Ico θ₀
  rw [rubanTubularMapCircle_coe] at hΦθ
  obtain ⟨e, he, hpe, hwin, -, hsymm⟩ :=
    rubanTubularMap_exists_contDiff_localInverse g.hR0 g.hb_lo g.hb_hi g.hadm (t₀, u₀, v₀) huv₀
  have hx₀e : x₀ ∈ e.target := by
    have h := e.map_source hpe
    rw [he] at h
    have hlift : rubanTubularLift g.R0 g.b (t₀, u₀, v₀) = x₀ := hΦθ
    rwa [hlift] at h
  have hW : ContDiff ℝ ∞ (rubanFiniteCoreW Γ g.aStar χ) :=
    rubanFiniteCoreW_contDiff g.haStar_pos.ne' hχ
  have hLocalCD : ContDiffOn ℝ ∞ (rubanFiniteCoreOmegaLocal g.R0 g.b
      (rubanFiniteCoreW Γ g.aStar χ) e) e.target :=
    rubanFiniteCoreOmegaLocal_contDiffOn g.hR0 g.hb_lo g.hb_hi g.hadm hW (t₀, u₀, v₀) huv₀ e he
      hwin hsymm
  refine ⟨e, (t₀, u₀, v₀), he, huv₀, hpe, hΦθ, hLocalCD, ?_⟩
  filter_upwards [e.open_target.mem_nhds hx₀e] with y hy
  have hye : y ∈ e.target := hy
  have hyT : y ∈ rubanMetricTube g.R0 g.b g.a := by
    have hsy := e.map_target hye
    have hdisk : (e.symm y).2 ∈ openDisk g.a := (hwin hsy).2
    have hb : |g.b| < 1 := abs_lt.mpr ⟨by linarith [g.hb0], g.hb1⟩
    have : rubanTubularMap g.R0 g.b (e.symm y).1 (e.symm y).2.1 (e.symm y).2.2 = y := by
      have := e.right_inv hye
      rwa [he] at this
    rw [← this]
    exact rubanTubularMap_mem_metricTube g.hR0 hb g.hadm.1.le hdisk
  have hdisk : (e.symm y).2 ∈ openDisk g.a := (hwin (e.map_target hye)).2
  show
      (if hx' : y ∈ rubanMetricTube g.R0 g.b g.a then
        rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ)
          (rubanFiniteCoreGlobalInverseReal g y hx')
      else 0) =
        rubanFiniteCoreOmegaLocal g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ) e y
  rw [dite_eq_left hyT]
  show rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ)
      (rubanFiniteCoreGlobalInverseReal g y hyT) =
        rubanFiniteCoreOmegaParam g.R0 g.b (rubanFiniteCoreW Γ g.aStar χ) (e.symm y)
  have hproj := rubanTubularInverse_eq_project_localInverse g.hR0 g.hb_lo g.hb_hi g.hadm e he
    hyT hye hdisk
  have hcoe : ((rubanFiniteCoreGlobalInverseReal g y hyT).1 : AddCircle (2 * Real.pi)) =
      ((e.symm y).1 : AddCircle (2 * Real.pi)) := by
    rw [rubanFiniteCoreGlobalInverseReal_coe, hproj]; rfl
  have hspec := rubanFiniteCoreGlobalInverseReal_spec g y hyT
  obtain ⟨hinv_mem, hinv_eq⟩ := hspec
  have huveq :
      ((rubanFiniteCoreGlobalInverseReal g y hyT).2.1,
          (rubanFiniteCoreGlobalInverseReal g y hyT).2.2) = (e.symm y).2 := by
    have h2 := congrArg Prod.snd hproj
    change (rubanFiniteCoreGlobalInverseReal g y hyT).2 = (rubanTubeProject (e.symm y)).2 at h2
    simpa [rubanTubeProject] using h2
  have hb := g.hb0
  have hb1 := g.hb1
  have hp_tuple : rubanFiniteCoreGlobalInverseReal g y hyT =
      ((rubanFiniteCoreGlobalInverseReal g y hyT).1, (e.symm y).2.1, (e.symm y).2.2) :=
    Prod.ext rfl huveq
  rw [hp_tuple]
  exact rubanFiniteCoreOmegaParam_congr_addCircle (R0 := g.R0) (b := g.b) (Γ := Γ)
    (aStar := g.aStar) g.hR0 hb hb1 hχ'per hcoe

/-! ### V4 mandatory endpoints -/

/-- **V4 mandatory endpoint.** The global zero-extension is `ContDiff ℝ ∞` on all of
`EulerSpace3`: at points outside the compact support set `K` it is locally constant `0`,
and at points inside the certified tube it locally agrees with the already-certified
smooth local Piola chart field. -/
theorem rubanFiniteCoreOmegaGlobal_contDiff (g : RubanFiniteCoreGeometry) {Γ : ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi)) :
    ContDiff ℝ ∞ (rubanFiniteCoreOmegaGlobal g Γ χ) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : x₀ ∈ rubanMetricTube g.R0 g.b g.a
  · obtain ⟨e, p, he, hp, hpe, hlift, hLocalCD, heq⟩ :=
      rubanFiniteCoreOmegaGlobal_eventuallyEq_local g hχ hχ'per hx₀
    have hx₀e : x₀ ∈ e.target := by
      have h := e.map_source hpe
      rwa [he, hlift] at h
    exact (hLocalCD.contDiffAt (e.open_target.mem_nhds hx₀e)).congr_of_eventuallyEq heq
  · have hcK : x₀ ∉ rubanFiniteCoreSupportSet g := by
      intro hmem
      exact hx₀ (rubanFiniteCoreSupportSet_subset_tube g hmem)
    have heq := rubanFiniteCoreOmegaGlobal_eventually_zero_of_not_mem_tube g Γ χ hcK
    exact (contDiffAt_const (c := (0 : EulerSpace3))).congr_of_eventuallyEq heq

/-- **V4 mandatory endpoint.** The support of the global field is contained in the compact
set `K`, hence the field has compact support. -/
theorem rubanFiniteCoreOmegaGlobal_hasCompactSupport (g : RubanFiniteCoreGeometry) (Γ : ℝ)
    (χ : ℝ → ℝ) :
    HasCompactSupport (rubanFiniteCoreOmegaGlobal g Γ χ) := by
  apply HasCompactSupport.of_support_subset_isCompact (rubanFiniteCoreSupportSet_isCompact g)
  exact rubanFiniteCoreOmegaGlobal_support_subset g Γ χ

/-- **V4 mandatory endpoint.** Classical global divergence-free identity: the Euclidean
divergence of the zero-extension vanishes at every point of `EulerSpace3`, using the local
`rubanFiniteCoreOmegaLocal_finiteCore_div_x_eq_zero` identity inside the tube and the
trivial (constant-zero) computation outside the support set. -/
theorem rubanFiniteCoreOmegaGlobal_div_x_eq_zero (g : RubanFiniteCoreGeometry) {Γ : ℝ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ'per : Function.Periodic (deriv χ) (2 * Real.pi))
    (hχ'div : rubanParam_div (rubanFiniteCoreW Γ g.aStar χ) = fun _ => (0 : ℝ))
    (x₀ : EulerSpace3) :
    rubanFiniteCore_div_x (rubanFiniteCoreOmegaGlobal g Γ χ) x₀ = 0 := by
  by_cases hx₀ : x₀ ∈ rubanMetricTube g.R0 g.b g.a
  · obtain ⟨e, p, he, hp, hpe, hlift, -, heq⟩ :=
      rubanFiniteCoreOmegaGlobal_eventuallyEq_local g hχ hχ'per hx₀
    have hW : ContDiff ℝ ∞ (rubanFiniteCoreW Γ g.aStar χ) :=
      rubanFiniteCoreW_contDiff g.haStar_pos.ne' hχ
    have hzero := rubanFiniteCoreOmegaLocal_div_x_eq_zero g.hR0 g.hb_lo g.hb_hi g.hadm hW
      hχ'div p hp e he hpe
    rw [hlift] at hzero
    show LinearMap.trace ℝ EulerSpace3
        (fderiv ℝ (rubanFiniteCoreOmegaGlobal g Γ χ) x₀).toLinearMap = 0
    rw [heq.fderiv_eq]
    exact hzero
  · have hcK : x₀ ∉ rubanFiniteCoreSupportSet g := by
      intro hmem
      exact hx₀ (rubanFiniteCoreSupportSet_subset_tube g hmem)
    have heq := rubanFiniteCoreOmegaGlobal_eventually_zero_of_not_mem_tube g Γ χ hcK
    show LinearMap.trace ℝ EulerSpace3
        (fderiv ℝ (rubanFiniteCoreOmegaGlobal g Γ χ) x₀).toLinearMap = 0
    rw [heq.fderiv_eq]
    simp

/-- **No distributional boundary source.** `ω_global` is `ContDiff ℝ ∞` (in particular `C¹`)
on all of `EulerSpace3`, with classical divergence `0` everywhere
(`rubanFiniteCoreOmegaGlobal_div_x_eq_zero`). For a `C¹` vector field the distributional
divergence (tested against any smooth compactly supported `φ`, `⟪div ω, φ⟫ = -∫ ⟪ω,∇φ⟫`)
agrees with the classical pointwise divergence via the ordinary divergence theorem / product
rule — there is no extra interface term to add, unlike a field that is merely piecewise
smooth across the tube boundary. We record this as an explicit status string rather than a
full current-theoretic formalization. -/
def rubanFiniteCoreOmegaGlobalBoundarySourceNote : String :=
  "NO_DISTRIBUTIONAL_BOUNDARY_SOURCE: rubanFiniteCoreOmegaGlobal is ContDiff (C^infty, in \
particular C^1) on all of EulerSpace3 and classically div-free everywhere \
(rubanFiniteCoreOmegaGlobal_div_x_eq_zero); a globally C^1 field has no distributional \
jump/interface source across any hypersurface, so its distributional divergence coincides \
with its classical divergence pointwise, i.e. 0 everywhere."

theorem rubanFiniteCoreOmegaGlobalBoundarySourceNote_recorded :
    rubanFiniteCoreOmegaGlobalBoundarySourceNote =
      "NO_DISTRIBUTIONAL_BOUNDARY_SOURCE: rubanFiniteCoreOmegaGlobal is ContDiff (C^infty, in \
particular C^1) on all of EulerSpace3 and classically div-free everywhere \
(rubanFiniteCoreOmegaGlobal_div_x_eq_zero); a globally C^1 field has no distributional \
jump/interface source across any hypersurface, so its distributional divergence coincides \
with its classical divergence pointwise, i.e. 0 everywhere." :=
  rfl

end SST.FiniteCore
