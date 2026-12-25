---
name: Story 05 RC8 Field Foundations Bridge
overview: Inventory RC7 vorticity and RC8 P0/A1–A7 (later B1–B5) as prerequisites for candidate T061–T062; forbid new families when existing IDs cover the math.
todos:
  - id: inventory-rc8
    content: List P0/A1–A7 modules, families used, open helicity B1–B5
    status: completed
  - id: overlap-t061-t062
    content: Overlap matrix candidate T061–T062 vs T015/T036/T049/RC7
    status: completed
isProject: true
---

# Story 5 — RC8 field foundations bridge → T061–T062

Parent: [✅epic.plan.md](✅epic.plan.md). Maps addendum §26.

## Goal

Inventory authorized RC8 finite-core field work as the bridge from P1 geometry into P2 carrier dynamics. Feed research contracts for historical candidates **T061–T062** without duplicating mathematics already under existing families.

## Target / Refs

- [epic_rc8/epic.plan.md](../✅epic_rc8_itg_biot_savart_helicity/✅epic.plan.md) Stories 7–11
- [Integration/RC8_Story8.md](../../../../Integration/RC8_Story8.md) A1–A7 under `SST_T015`
- Field certificate under `SST_T036`
- RC7 finite-core vorticity (V0–V8) reuse T036/T047/T049
- Candidates: EulerVorticityRealization (T061), FiniteCoreBiotSavart (T062)

## T-IDs covered

Bridge for **T061, T062** (and prerequisites for T063–T065). Existing: T015, T036, T049, related.

## Inventory checklist

- [x] Finite-core vorticity field (RC7) — status / evidence path
- [x] P0 field certificate (Story 7)
- [x] Biot–Savart velocity A1–A7 (Story 8) — family T015
- [x] Coherent strands / helicity B1–B5 (Story 9) — inventoried in RC9 and subsequently accepted in [RC8](../../../../Integration/RC8_Story9.md)
- [x] Numerics N / Checkpoint B — inventoried in RC9 and subsequently recorded in [RC8 Story 10](../../../../Integration/RC8_Story10.md) and [RC8 Story 11](../../../../Integration/RC8_Story11.md)
- [x] Overlap decision: allocate new T061/T062 **only if** gap remains after reuse analysis

## Acceptance

- Written overlap table: candidate claim → existing declaration or `GAP`
- Explicit rule: no new family when result correctly lives in existing ID
- Immutable RC7 + KEEP_VERIFIED overlay constraints restated

## Non-goals

- Finishing RC8 Story 9–11 inside RC9
- Silent allocation of T061/T062

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
