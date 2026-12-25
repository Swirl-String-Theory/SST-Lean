---
name: Story 5 V6-V8 Winding covariance certification
overview: Field-line ODEs and ribbon correspondence, passive frame covariance of W/omega, independent numerical suite, source-bound certification. No helicity/Euler stability/Electron Closure.
todos:
  - id: v6-field-lines
    content: "V6: du/dt, dv/dt; constant radius; z phase evolution; zero Gamma separate"
    status: completed
  - id: v6-ribbon-corr
    content: "V6: field-line↔ribbon correspondence; radial homotopy bridge to rubanSafeRadius"
    status: completed
  - id: v6-linking-homotopy
    content: "V6: RC6.4 separation + T013 homotopy; phase homotopy; orientation vs signed Gamma"
    status: completed
  - id: v7-active-passive
    content: "V7: separate psi active vs chi passive; W_(psi-chi)(G_chi)=DG_chi W_psi"
    status: completed
  - id: v7-sl-bridge
    content: "V7: relative m-k / frame SL=-6+k / physical SL=m-6 bridges before topology claim"
    status: completed
  - id: v8-numerics
    content: "V8: independent CPU diagnostics with tolerances, m, scales, winding modes"
    status: completed
  - id: v8-cert-export
    content: "V8: freeze source; Windows/Linux cert; GPU NOT_RUN≠PASS; export; PARTIAL if open"
    status: completed
isProject: true
---

# Story 5 — V6–V8 Winding, frame covariance, numerics, certification

**Status: ACCEPTED** — ledger [`Integration/RC7_Story5.json`](../../../../Integration/RC7_Story5.json).
All mandatory V6–V8 endpoints landed; `open: []`. Scientific status remains
`EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false`. GPU lanes `NOT_RUN`
(not reported as PASS).

Parent: [epic.plan.md](✅epic.plan.md). After Story 4 (V3–V5).

## Progress checklist

### V6 field-lines ([`RubanFiniteCoreWinding.lean`](../../../../SST/FiniteCore/RubanFiniteCoreWinding.lean))

- [x] `du/dt = −ψ′ v`, `dv/dt = ψ′ u` (normalized graph)
- [x] Constant normal radius along the graph
- [x] Phase evolution `z(t) = z(t₀) exp(i(ψ(t)−ψ(t₀)))`
- [x] Explicit phase path + spatial tangency to Piola / `ω_global`
- [x] Zero-Γ: fields vanish; parameter curves constant

### V6 ribbon / linking ([`RubanFiniteCoreLinking.lean`](../../../../SST/FiniteCore/RubanFiniteCoreLinking.lean))

- [x] Field-line ↔ angular / equal-arclength ribbon correspondence
- [x] Radial homotopy bridge down to `rubanSafeRadius`
- [x] RC6.4 separation + T013 Gauss-linking homotopy
- [x] Disjoint initial-phase homotopy
- [x] Orientation: longitudinal vs signed-Γ convention (`J/G`)

### V7 ([`RubanFiniteCoreFrameField.lean`](../../../../SST/FiniteCore/RubanFiniteCoreFrameField.lean))

- [x] `ψ` active vs `χ` passive; `W_(ψ−χ)(G_χ)=DG_χ W_ψ`
- [x] Bridges `m−k`, frame SL=`−6+k`, physical SL=`m−6`

### V8

- [x] Independent CPU diagnostics suite
  ([`Verification/rc7_finite_core_vorticity_numerical.py`](../../../../Verification/rc7_finite_core_vorticity_numerical.py))
- [x] Freeze / Windows+Linux cert / export; GPU `NOT_RUN`≠PASS
  ([`Releases/v0.3.1/_review_RC7/`](../../../../Releases/v0.3.1/RC7))

## V6 — Material winding + linking-radius bridge (refined)

Where `G ≠ 0`, parameter-domain field lines satisfy:

```text
du/dt = −ψ'(t) v
dv/dt = ψ'(t) u
```

(using the **active** phase `ψ`; see V7). Prove constant radius and
`z(t) = z(t₀) exp(i(ψ(t)−ψ(t₀)))` where appropriate.

**Zero circulation:** no nontrivial oriented vortex-line winding.

### Linking-radius bridge

RC6.3.1 ribbon linking uses `rubanSafeRadius`. RC7 support `aStar` may exceed
`rubanSafeRadius` while remaining inside the larger certified RC6.4 tubular radius.

- [x] Do **not** apply the old theorem outside its proven hypotheses
- [x] Use an actual **radial homotopy** from any admissible positive field-line radius
  down to a radius ≤ `rubanSafeRadius`
- [x] Use RC6.4 all-normal separation and **T013** Gauss-linking homotopy invariance
- [x] Include arbitrary constant initial phase via a separate smooth **disjoint phase**
  homotopy
- [x] Prove actual correspondence between field-line paths and accepted angular /
  equal-arclength ribbons
- [x] Distinguish increasing-longitudinal-coordinate orientation from orientation
  induced by **signed circulation**
- [x] These are **static vorticity-line** results — **not** Euler material transport

**Forbidden without separate proof:** `H = Γ² (m − 6)`. (Still forbidden; not claimed.)

## V7 — Active vs passive phases (refined)

```text
ψ(t)  — active internal winding phase
χ(t)  — passive normal-coordinate frame rotation

W_ψ = G(ξ) · (1, −ψ' v, ψ' u)
```

Proved:

```text
W_(ψ−χ)(G_χ(p)) = DG_χ(p) · W_ψ(p)
```

Transformed relative phase is `ψ − χ`. Actual differential covariance gives
equality of the resulting physical spatial vorticity fields.

For integer winding increments `m` (active) and `k` (passive frame):

```text
relative winding = m − k
rotated reference-frame self-linking = −6 + k
physical self-linking = (−6 + k) + (m − k) = m − 6
```

Mathematical bridges proved before any topology-classification claim.
Positive / negative / zero Γ controls included via field identities.

## V8 — Numerical diagnostics + formal certification

Independent CPU reference for the analytic field:

- [x] `b ∈ {0.150, 0.152, 0.154, 0.156}`
- [x] Multiple certified `a/R0`, `aStar/a`, `R0` scales
- [x] `m ∈ [-12, +12]` where relevant
- [x] Native / angular / equal-arclength winding
- [x] Positive / negative / zero Γ

Tests landed: field reconstruction; core-axis / support-boundary regularity;
analytical vs FD divergence; flux quadrature; resolution refinement; frame
covariance; phase winding; dimensional consistency.

Justified tolerances recorded; observed errors in `VALIDATION.md`.

Lanes:

1. [x] Python/C++ reference (CPU suite green)
2. [x] Intel Arc / NVIDIA — `NOT_RUN` (never reported as GPU PASS)

SST-Workbench was not modified in this Lean tranche.

### Certification scope

- [x] RC7 mathematical working-baseline acceptance separate from G7–G9
  (G7–G9 stayed `NOT_RUN`)
- [x] Mandatory mathematical endpoints complete (`RC7_Story5.json` ACCEPTED)
- [x] Freeze + Windows/Linux cert + regressions + SOURCE/CERT/NUM/REVIEW/COMPLETE
- [x] KEEP decision included in export packaging
- [x] Freeze/cert/export before any same-repository ITG execution
- [x] GPU `NOT_RUN` ≠ GPU `PASS`

## Lean / Verification modules

| Artifact | Role | Status |
|---|---|---|
| `SST/FiniteCore/RubanFiniteCoreWinding.lean` | V6 field-lines | landed |
| `SST/FiniteCore/RubanFiniteCoreLinking.lean` | V6 ribbon / linking | landed |
| `SST/FiniteCore/RubanFiniteCoreFrameField.lean` | V7 | landed |
| `Verification/rc7_finite_core_vorticity_numerical.py` | V8 CPU | landed |
| Existing exporter / `certify.py` | V8 cert | executed (RC7 review pack) |

## Stop policy (unchanged)

No helicity, Euler stability, or Electron Closure promotion to close gaps.
