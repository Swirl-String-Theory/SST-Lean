---
name: Story 2 RC6.4 Ruban Reach
overview: Prove reach≥0.140385 R0; prefer Amendment D accel/curv (4+15b, κ≤2.2251/R0) with 4+22b fallback; reuse Story 1 shared separation lemmas.
parent: ✅done/✅epic_rc6_3_to_rc6_5_ruban_geometry/✅epic.plan.md
todos:
  - id: chord-identity
    content: Prove exact chord identity + d-reduction to [0,π]
    status: completed
  - id: accel-d-route
    content: "Amendment D: exact X'' in cylindrical basis; ‖X''‖≤(4+15b)R0; κ≤198125/89042 / R0"
    status: completed
  - id: speed-accel-curv
    content: Speed bound; retain 4+22b / κ≤2.7/R0 as fallback
    status: completed
  - id: region-estimates
    content: Near/intermediate/antipodal chord and normal estimates
    status: completed
  - id: unique-nearest
    content: Prove unique nearest-point / metric reach lower bound
    status: completed
  - id: scaling-dims
    content: Scaling theorem + dimensional consistency notes
    status: completed
  - id: numerics-registry
    content: Reach diagnostics; update rubanReachCandidate obligation
    status: completed
  - id: certify-export
    content: Full certify + export RC6.4 or PARTIAL stop
    status: completed
isProject: true
---

# Story 2 — v0.3.1-RC6.4 Quantitative Ruban Reach

Parent epic: [epic.plan.md](✅epic.plan.md). Campaign Part C §§12–20. Amendments **D**, **E**. Requires **accepted** RC6.3.

## Objective

Establish a rigorous lower bound for the reach of the analytic Ruban centerline.

Primary range: `R0 > 0`, `0.150 ≤ b ≤ 0.156`.

Primary candidate: `reach(X_b) ≥ 0.140385 * R0`.

This is an **analytical** proof target, not a numerically certified result. Record a stronger valid bound separately if proved without excessive expansion. If the proposed bound fails, identify failure and prove the strongest independently justified conservative alternative. Never calibrate the bound to a desired physical vortex radius `r_c`.

## Modules and registry

| Item | Choice |
|---|---|
| Modules | `SST/FiniteCore/RubanChordBounds.lean`, `RubanCurvature.lean`, `RubanReach.lean` |
| Reuse | RC6.3 twisted/native separation bound; existing analytic derivatives / speed-squared identities |
| Endpoint | `rubanReach_ge_certifiedRadius` (or equivalent) |
| Obligation | update `rubanReachCandidate` / T036 reach obligation accurately |
| Families | existing T036 (and related as needed); no unnecessary new families |

## §13 Exact chord identity

With `r_s = 1+b*cos(3s)`, `r_t = 1+b*cos(3t)`, and `d` the angular-label difference, prove:

```text
‖X_b(t)−X_b(s)‖² / R0²
  = 4*b²*sin²(3d/2) + 4*r_s*r_t*sin²(d)
```

Use periodicity to reduce absolute parameter difference to `0 ≤ d ≤ π`. For distinct points: `0 < d ≤ π`. Prove reduction explicitly, including the periodic seam.

## §14 Velocity, acceleration, curvature

Reuse existing analytic derivative and speed-squared identities. Reuse Story 1 shared chord/separation lemmas where applicable (Amendment E).

Prove:

```text
‖X_b'‖ ≥ 2*(1−b)*R0
```

### Amendment D — preferred stronger bound

Orthonormal cylindrical basis:

```text
e_r(t) = (cos(2t), sin(2t), 0)
e_φ(t) = (−sin(2t), cos(2t), 0)
e_z = (0,0,1)
```

Prove exact second derivative:

```text
X_b''(t)/R0 =
  −(4+13*b*cos(3t))*e_r(t)
  −12*b*sin(3t)*e_φ(t)
  −9*b*sin(3t)*e_z
```

Using orthonormality:

```text
‖X_b''/R0 + 4*e_r‖²
  = b²*(169*cos(3t)² + 225*sin(3t)²)
  ≤ 225*b²
```

For `b > 0`:

```text
‖X_b''‖ ≤ (4+15*b)*R0
```

Combine with speed lower bound:

```text
κ ≤ (4+15*b) / (4*(1−b)² * R0)
```

For `0.150 ≤ b ≤ 0.156`, endpoint coefficient is exactly `198125/89042` (≈ 2.2250735607915364). Use exact rational comparisons. Convenient rounded certificate:

```text
κ ≤ 2.2251 / R0
```

Improved near-diagonal radius threshold ≈ `0.44345100696810374 * R0`.

### Fallback (original)

```text
‖X_b''‖ ≤ (4+22*b)*R0
κ ≤ 2.60832/R0   (conservative certificate κ ≤ 2.7/R0)
```

Retain this route if Amendment D is not completed.

**Mandatory reach target unchanged:** `reach(X_b) ≥ 0.140385*R0`. Do **not** promote the stronger curvature candidate as reach until the metric-projection theorem is kernel-checked.

All Lean constants from exact/rational/certified transcendental inequalities. **No floating-point hypotheses.**

## §15 Near-diagonal normal-chord estimate

Let `δ = 1/5`. For `0 < d ≤ δ`:

```text
‖X_b(t)−X_b(s)‖ ≥ 2*(1−b)*R0*sin(d)
```

Use `sin(d) ≥ d*(1−δ²/6)`, then a lower bound proportional to `d`.

For normal `n` at `X_b(s)`, use first-order Taylor remainder `X_b(t)−X_b(s)−d*X_b'(s)`. Under verified acceleration bound `M`:

```text
|⟨n, X_b(t)−X_b(s)⟩| ≤ ‖n‖ * M * d² / 2
```

Handle signed shortest parameter displacement consistently. Linear tangent contribution vanishes because `n ⊥ X_b'(s)`. Use these to control nearest-point uniqueness without an unproved reach theorem.

## §16 Intermediate and antipodal regions

Split remaining domain:

- **A.** `δ ≤ d ≤ π−δ`: `‖X_b(t)−X_b(s)‖ ≥ 2*(1−b)*R0*sin(δ)`
- **B.** `π−δ ≤ d ≤ π`: `‖X_b(t)−X_b(s)‖ ≥ 2*b*R0*cos(3*δ/2)` (meridional part of exact chord identity)

Use rational trigonometric lower bounds where convenient.

Proposed conservative intermediate values for primary `b` range (reproduce exact inequalities in Lean):

| Quantity | Approx value |
|---|---|
| Near-region chord coefficient `2*(1−0.156)*(1−0.2²/6)` | ≈ 1.6767466667 |
| Acceleration coefficient `4+22*0.156` | = 7.432 |
| Near-region normal radius threshold `1.6767466667²/7.432` | ≈ 0.3782937815 |
| Intermediate half-chord `(1−0.156)*(0.2−0.2³/6)` | ≈ 0.1676746667 |
| Antipodal half-chord `0.150*(1−0.3²/2)` | = 0.14325 |

All three thresholds exceed primary target `0.140385`.

## §17 Unique nearest-point projection / metric reach

For centerline point `X_b(s)` and normal displacement `n`, set `x = X_b(s)+n`. For any different `X_b(t)`:

```text
‖x−X_b(t)‖² − ‖n‖²
  = ‖X_b(t)−X_b(s)‖² − 2*⟨n, X_b(t)−X_b(s)⟩
```

Combine three region estimates to prove strict positivity whenever `‖n‖ < 0.140385*R0`. Conclude `X_b(s)` is the unique nearest centerline point to `x` — for **every** normal direction, not only the native outward normal.

Then use:

- Compactness of the closed centerline image
- Existence of a nearest point
- Orthogonality of nearest-point displacement to the tangent
- Established strict nearest-point inequality

Prove every point whose distance to the centerline is `< 0.140385*R0` has a unique nearest point. This is the actual metric reach property.

If Mathlib lacks a suitable reach definition, introduce a precise definition via metric projection uniqueness. Do **not** substitute `chartCertified : Prop`. Do **not** merely prove absence of intersections in a sampled point cloud.

## §18 Scaling and dimensional consistency

Prove `reach(λ*X_b) = λ*reach(X_b)` for positive uniform scale where feasible, or prove the required scaled reach lower-bound theorem directly.

Verify dimensions: `R0` length; `b` dimensionless; angular labels dimensionless; curvature inverse length; reach length.

Do **not** identify with each other:

- Ruban minor radius `b*R0`
- Outward ribbon-width interval
- Physical SST core radius `r_c`
- Actual geometric reach

## §19 Numerical verification

Independent diagnostics for `b ∈ {0.150, 0.152, 0.154, 0.156}`:

- Analytic vs numerical derivatives
- Exact chord identity
- Speed / acceleration / curvature bounds
- Near-diagonal normal-chord inequality
- Intermediate and antipodal regions
- Sampled nearest-point projection
- Periodic seam approach

Dense sampling is validation only — cannot replace the global mathematical proof.

Report differences between:

- Proven lower bound
- Numerically estimated actual reach
- Curvature-based local focal radius
- Possible global bottleneck radius

## §20 Acceptance gate

- [x] Kernel-checked unique-nearest-point property at certified radius
- [x] Preferred endpoint `rubanReach_ge_certifiedRadius`
- [x] `rubanReachCandidate` obligation updated accurately
- [x] Lower bound ≠ claimed exact reach (unless matching upper+lower proved)
- [x] Full certify + packaging PASS
- [x] RC6.3 mathematics preserved

Else: PARTIAL experimental candidate, exact blocker, **stop**.

## Release packaging for RC6.4

Same pattern as Story 1 with `v0.3.1-RC6.4`, parent `v0.3.1-RC6.3.1`. Push authorized separately after acceptance.

## Trace

| Field | Value |
|---|---|
| Commit | `cbffa5dc` (on `origin/main`) |
| Release dir | `Releases/v0.3.1/RC6.4/` |
| SOURCE SHA-256 | `cb02e354f6f6bc3214c577582003d972a68e8fd6f0bd254548192b84d22db679` |
| Math SHA-256 | `5e941c2d99ce4dfe9306989a5ccdf5d0fd7ec6a5d0e8860537beca9d201dbdd9` |
| Status | **ACCEPTED** (`WORKING_BASELINE_ACCEPTED=true`; `RELEASE_QUALIFIED=false`; `EXPLORATORY_NOT_CERTIFIED`) |
| Blocker | |
