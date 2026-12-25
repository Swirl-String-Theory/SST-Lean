---
name: Story 06 D0 Provenance TC00-TC02
overview: Electron Closure D0 provenance DAG, circularity C1–C6, and Trefoil Closure gates TC00–TC02; no solver; no physical PASS from planning.
todos:
  - id: provenance-dag
    content: Specify parameter DAG and forbidden target paths for prediction route P
    status: completed
  - id: tc00-tc02
    content: Contract TC00 historical replay, TC01 provenance, TC02 geometry freeze
    status: completed
isProject: true
---

# Story 6 — D0 provenance and TC00–TC02

Parent: [✅epic.plan.md](✅epic.plan.md). Source: [electron_closure.plan.md](../../electron_closure.plan.md) §§2–3, §9.1–9.5, D0 block.

## Goal

Make provenance and early Trefoil Closure gates executable as research contracts. D0 feeds all later D-gates and T066–T080 independence claims.

## Target / Refs

- EC §§1–3 (epistemic classes, inputs, circularity C1–C6)
- EC §9 Trefoil Closure routes H / BEM / Ruban
- Gates **TC00, TC01, TC02** / D0
- Workbench: Framework v1.1.2, Euler Trajectory Generator v0.4.0, Ruban seed (on EXECUTE in SST-Workbench)

## T-IDs covered

Enables all **T054–T080** independence claims; no family allocation.

## Work

- [x] Build directed provenance DAG: symbol, SI unit, value, source, parents, label VAST/DEF/POST/COND/HYP/CAL/OPEN
- [x] Document C1–C6 circularities (horn mass, α-scales, force, density scaling, EM/g, relativistic inertia)
- [x] Freeze H (historical, α-dependent allowed) vs P (prediction, α-transitively free) manifests
- [x] TC00: locate exact historical ~0.08–0.09% metric/source or leave UNRESOLVED
- [x] TC01: zero target paths for P; leakage ⇒ FAIL independence claim
- [x] TC02: topology/framing/reach vs tube; N-ladder geometry audit

## Acceptance

- Written readiness for D1 pilot inputs (allowed vs forbidden)
- Missing history ⇒ TC00 `UNRESOLVED`, not fake PASS
- No mass prediction from closure-defined density

## Non-goals

- Building the inertia solver (Story 9)
- Full TC03–TC10 (Story 13)

## Deliverables (on EXECUTE)

`PROVENANCE.md`, `parameter_dag.json`, `circularity_register.csv`, `seed_manifest.json`, `D1_READINESS.md`

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
