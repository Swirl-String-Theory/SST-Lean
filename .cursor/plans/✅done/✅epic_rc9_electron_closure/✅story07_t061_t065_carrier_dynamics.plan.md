---
name: Story 07 T061-T065 Carrier Dynamics
overview: D1.0 research contracts for T061–T065 — vorticity realization, Biot–Savart reuse, material twist, relative equilibrium, operational stability; no full 3D Euler regularity.
todos:
  - id: t061-t063
    content: Spec dynamical field realization vs geometric ribbon
    status: completed
  - id: t064-t065
    content: Spec electron-relevant existence/stability only
    status: completed
isProject: true
---

# Story 7 — T061–T065 carrier dynamics (D1.0)

Parent: [✅epic.plan.md](✅epic.plan.md). Addendum §27.1–27.2. Depends on Story 5 RC8 bridge.

## Goal

Research contracts for historical candidates:

| ID | Familie | Focus |
|----|---------|--------|
| T061 | EulerVorticityRealization | Divergence-free vorticity on Ruban tube |
| T062 | FiniteCoreBiotSavart | Self-induced velocity (prefer T015 reuse) |
| T063 | MaterialTwistTransport | Twist under Euler / material laws |
| T064 | VortexRelativeEquilibrium | Electron-relevant relative equilibrium |
| T065 | VortexStability | Operational stability for closure |

## Target / Refs

- Story 5 overlap analysis; RC7 vorticity; RC8 A1–A7
- EC D0 carrier fixed-state requirements
- Roadmap domains **D1.0**

## T-IDs covered

**T061, T062, T063, T064, T065** (candidates; allocate only if gap after reuse).

## Distinctions

- Geometric ribbon ≠ Euler solution
- Analytic stability ≠ numerical persistence ≠ short simulation without observed instability
- Do **not** require solving general 3D Euler regularity first

## Work

- [x] Verify / cite div-free, circulation, regularity, tube support from RC7/RC8
- [x] State Biot–Savart reconstruction status (A1–A7) vs remaining SelfRealization / helicity opens
- [x] Define material twist transport obligations under explicit hypotheses
- [x] Bound T064–T065 to Electron Closure needs (stationary / RPO / rest branch / local regularity / relevant modes)

## Acceptance

- Per-ID claim, hypotheses, prerequisites, falsifiers drafted
- Overlap decisions recorded (especially T062 ↔ T015)
- No registry write unless this story’s acceptance requires allocation under whole-epic RC9 EXECUTE (no duplicate families)

## Non-goals

- Full Kelvin–Helmholtz / global Euler program
- Physical mass/EM closure

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
