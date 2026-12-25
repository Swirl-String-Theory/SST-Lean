---
name: Story 3 RC6.5 Tubular Geometry
overview: Ruban tubular diffeomorphism on S1×openDisk(a); stronger Jacobian h>0.6875 if Amendment D succeeded; coordinate-level alone insufficient for full RC6.5 objective.
todos:
  - id: phi-map
    content: Define Phi tubular map on S1 x openDisk(a)
    status: completed
  - id: injectivity-inverse
    content: Prove global injectivity + continuous/smooth inverse from reach
    status: completed
  - id: jacobian
    content: Prove angular/arclength Jacobian and positive lower bound
    status: completed
  - id: frame-covariance
    content: Prove T047-aligned frame covariance with transformed curvature
    status: completed
  - id: concrete-certificate
    content: Replace EmbeddedTubularChart Prop stub; Ruban instance + adapters
    status: completed
  - id: eulerbridge-doc
    content: Document EulerBridge Cauchy transport compatibility (no upstream import)
    status: completed
  - id: numerics-registry
    content: Tubular regressions; register T036/T049
    status: completed
  - id: certify-export
    content: Full certify + export RC6.5 or PARTIAL stop
    status: completed
isProject: true
---

# Story 3 — v0.3.1-RC6.5 Embedded Tubular Geometry

Parent epic: [epic.plan.md](✅epic.plan.md). Campaign Part D §§21–29. Amendments **F**, **G**. Requires **accepted** RC6.4.

## Objective

Construct the actual smooth normal-disk bundle around the analytic Ruban centerline using the certified RC6.4 reach lower bound.

For admissible tube radius `a` with `0 < a < 0.140385*R0`:

```text
Phi(t,u,v) = X_b(t) + u*N(t) + v*B(t),   u²+v² < a²
```

Domain: `S¹ × openDisk(a)`. Codomain: Euclidean 3-space.

Endpoint must be a **concrete mathematical tubular realization**, not a structure containing an arbitrary certification proposition.

## Modules and registry

| Item | Choice |
|---|---|
| Replace/adapt | `SST/FiniteCore/TwistClosure/ClosedTwoForm.lean` `EmbeddedTubularChart` (`chartCertified : Prop`) |
| New/extend | FiniteCore tubular map modules as needed (consistent naming) |
| Reuse | RC6.4 reach; T047 `CircularTubeFrame` rotations; RC6.3 frame/`N_m` where relevant |
| Families | **T036, T049** (+ T047 reuse); adapters for historical interfaces |
| Do not | implement RC7 vorticity field; import upstream Euler into default build |

## §22 Actual embedded tubular chart

Prove:

- Smoothness
- Periodicity in the centerline label
- Correct quotient-circle representation
- Orthogonal normal coordinates
- Global injectivity modulo the periodic label
- Continuity of the inverse on the image
- Local invertibility
- Smooth inverse where required
- Identification of the image with the open metric tube of radius `a`

Global injectivity via RC6.4 unique nearest point: if `Phi(t,u,v)=Phi(s,p,q)`, the common spatial point has a unique nearest centerline point ⇒ labels equal mod period ⇒ `N,B` independence ⇒ normal coordinates equal.

Do not rely only on a numerical determinant or local invertibility for global injectivity. Distinguish global embedding from an ordinary local Euclidean chart.

## §23 Exact tubular Jacobian

Let `T` = unit tangent, `κ₁ = ⟨dT/ds, N⟩`, `κ₂ = ⟨dT/ds, B⟩` with `s` physical arclength.

Physical arclength coordinates:

```text
det(D Phi) = 1 − κ₁*u − κ₂*v
```

Arbitrary angular parameter `t`:

```text
det(D Phi) = ‖X_b'(t)‖ * (1 − κ₁*u − κ₂*v)
```

Do not omit the speed factor in the angular-parameter version.

Prove `1 − κ₁*u − κ₂*v ≥ 1 − κ*a`. Prove the determinant for the actual angular parameter, **including the speed factor**.

### Amendment F — stronger Jacobian if D succeeded

If Story 2 proved `κ ≤ 2.2251/R0`, then for `a < 0.140385*R0` derive the stronger conservative certificate:

```text
h = 1 − κ₁*u − κ₂*v > 0.6875
```

Verify the exact rational inequality.

### Fallback

```text
κ ≤ 2.7/R0  ⇒  1 − κ*a > 0.6209605
```

Hence local nondegeneracy in the certified domain. **Positive Jacobian alone is not sufficient for global injectivity** (use RC6.4 unique nearest point).

## §24 Frame covariance

Reuse T047 frame-rotation results. For smooth periodic rotation `χ(t)`:

```text
N_χ = cos(χ)*N + sin(χ)*B
B_χ = −sin(χ)*N + cos(χ)*B
```

Prove correctly transformed normal coordinates describe the same spatial point. Transform curvature components consistently.

Establish:

- Invariance of the tubular image
- Invariance of the radial disk
- Invariance of the scalar Jacobian factor
- Covariance of curvature vector components
- Correct transformation of the normal-frame connection

Do not rotate the normal frame while leaving curvature components unchanged. Distinguish:

- Coordinate-frame rotation
- Physical internal winding
- Relabelling of a circular cross-section
- An actual change in vorticity

These are not automatically physically equivalent.

## §25 Replace the vacuous geometric certificate

Current T049 `EmbeddedTubularChart.chartCertified : Prop` is not a discharged geometric property.

Introduce a meaningful concrete tubular geometry certificate (or compatible successor) whose required fields contain actual mathematical data and proof witnesses for:

- Positive radius
- Defined centerline
- Defined normal frame
- Smoothness
- Periodic closure
- Injectivity
- Positive Jacobian
- Suitable inverse or embedding property
- Certified normal-domain conditions

Avoid breaking historical interfaces unnecessarily; provide explicit adapters. Do not classify a stored `Prop` as a discharged mathematical certificate. Construct an actual Ruban instance for the certified parameter range. Register under T036 and T049.

## §26 Prepare future finite-core field realization (RC7 prep only)

Expose infrastructure required by RC7 **without implementing RC7**:

- Cartesian normal coordinates
- Actual inverse tubular coordinates
- Positive Jacobian
- Smooth frame data
- Normal-coordinate radial variable `u²+v²`
- Periodic longitudinal coordinate
- Coordinate covariance
- Smoothness at the core axis

Polar representation may be added away from the core axis. Do not assume polar coordinates remain regular at `u=v=0`. Prepare interfaces for smooth differential forms and Piola pushforwards.

Do **not** implement the full physical vorticity field. Do **not** claim a globally divergence-free finite-core vortex merely from an embedded tubular chart.

## §27 EulerBridge compatibility

Preserve established Cauchy transport:

```text
ω(t, X_t(a)) = D_a X_t(a) * ω(0,a)
```

Document how the newly constructed initial Ruban tube can subsequently be transported by a smooth incompressible Euler material flow. Distinguish:

- Initial Euclidean normal-tube geometry
- Materially transported tube coordinates
- The deformed tube under Euler flow
- A new Euclidean nearest-point tubular chart at later times

Material transport need not preserve circular cross-sections or the original quantitative reach. Do not assume reach is conserved by volume-preserving flow. Do not import the complete upstream Euler repository into the standard SST-Lean build. EulerBridge verification remains an independent optional gate (`NOT_RUN` for working-baseline publish).

## §28 Numerical and geometric regression

Test radii below the certified bound, e.g. `a/R0 ∈ {0.01, 0.05, 0.10, 0.14}`:

- Forward tubular mapping
- Nearest-point reconstruction
- Inverse coordinate reconstruction
- Analytic vs numerical Jacobian
- Positive Jacobian bound
- Normal-coordinate rotation covariance
- Periodic seam behavior
- Core-axis regularity
- Uniform scaling
- Twisted normal frames with `m = -12 … +12`

Include out-of-certified-range controls: report as **outside the proved domain**, not automatically geometrically invalid, and **not** an extension of the mathematical guarantee.

## §29 Acceptance gate

- [x] Actual embedded tubular geometry object for analytic Ruban + certified parameter range
- [x] Kernel-checked smooth normal-frame construction
- [x] Global tube injectivity
- [x] Positive tubular Jacobian
- [x] Continuous and appropriately smooth inverse
- [x] Concrete certified tubular-chart instance
- [x] Frame covariance
- [x] Correct dimensional scaling
- [x] Full certification and packaging recorded for the accepted RC6.5.2 successor

The original RC6.5 and RC6.5.1 packages recorded a partial result. The accepted RC6.5.2 successor closed the smooth manifold-level gate. Its historical certification and packaging results are recorded in the campaign report. Compatibility of the archived evidence with the current verifier is tracked in the active release-verification follow-up. [Story 3 proof ledger](../../../../Integration/RC6.5.2_Story3.json) · [Campaign report](../../../../Integration/RC6.5.2_CampaignReport.md) · [RC6.5.2 acceptance](../../../../Releases/v0.3.1/RC6.5.2/ACCEPTANCE.json) · [Verifier follow-up](../✅epic_archiefopvolging/✅story01_historische_releaseverificatie.plan.md)

### Amendment G — Quotient / S¹ scope

The concrete smooth periodic-circle and quotient structure needed for Ruban tubular geometry on `S¹ × openDisk(a)` is **explicitly in scope**. General-purpose unrelated quotient-manifold infrastructure remains out of scope.

Distinguish explicitly:

- Periodic coordinate-level embedding
- Local smooth inverses
- Fully realized smooth tubular diffeomorphism

A periodic coordinate-level embedding alone does **not** satisfy the full RC6.5 manifold-level objective. Do not mark that objective completed if only the weaker coordinate result is established. Else PARTIAL stop.

## Release packaging for RC6.5

Same pattern with `v0.3.1-RC6.5`, parent `v0.3.1-RC6.4`. After acceptance: **stop for independent review** (Story 4). No GitHub push. Do not start RC7.

## Trace

| Field | Value |
|---|---|
| Commit | |
| Original release | `Releases/v0.3.1/RC6.5/` · historical PARTIAL |
| Accepted successor | `Releases/v0.3.1/RC6.5.2/` |
| Successor SOURCE SHA-256 | `f9694adefd5a7ee439c87b746eed0e2ff94a159c1f08dc9934700c4b83eaa37c` |
| Status | ACCEPTED in RC6.5.2 |
| Manifold-level claim | Smooth quotient tubular diffeomorphism within the certified parameter range |
