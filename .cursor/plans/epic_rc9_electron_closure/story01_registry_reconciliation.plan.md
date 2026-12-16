---
name: Story 01 Registry Reconciliation
overview: Define THEOREM_REGISTRY_RECONCILIATION for historical T054–T080 versus live registry and T060 research ledger; mark unallocated candidates.
todos:
  - id: schema
    content: Define reconciliation JSON schema fields
    status: pending
  - id: fill-t054-t080
    content: Fill rows for every historical ID T054–T080
    status: pending
isProject: true
---

# Story 1 — Registry reconciliation T054–T080

Parent: [epic.plan.md](epic.plan.md).

## Goal

Produce a machine-readable reconciliation of the **entire** historical continuum T054–T080 against live SST-Lean state. This does not allocate IDs.

## Target / Refs

- [THEOREM_REGISTRY.json](../../THEOREM_REGISTRY.json) — `SST_T054`–`SST_T059`
- [Integration/RC8_Story4_T060.json](../../Integration/RC8_Story4_T060.json)
- [Integration/ITG_T054_T060_ProofSpec.md](../../Integration/ITG_T054_T060_ProofSpec.md)
- [VALIDATION.md](../../VALIDATION.md) T054–T080 table
- Epic continuum table in [epic.plan.md](epic.plan.md)

## T-IDs covered

**T054–T080** (all rows required).

## Proposed deliverable schema

Future artifact `Integration/THEOREM_REGISTRY_RECONCILIATION.json` (create only when this story is EXECUTED):

| Field | Purpose |
|--------|--------|
| `historical_id` | T054 … T080 |
| `historical_family_name` | e.g. RubanIntrinsicTwist |
| `live_registry_id` | SST_T### or null |
| `live_status` | `registered` / `research_ledger` / `unallocated_candidate` |
| `formal_proof_status` | from registry or `N/A` |
| `overlap_existing_families` | e.g. T062 ↔ T015 |
| `wave` | P1 / P2 / P3 |
| `open_obligations` | short list or pointer |

## Work

- [ ] Enumerate T054–T059 from registry (inventory paths, declaration counts, opens)
- [ ] Record T060 as research ledger; note historical draft name `IndependentElectronAnomaly` was not registered as Lean family
- [ ] Mark T061–T080 `unallocated_candidate` with wave and primary D-gate
- [ ] Flag T062 / T061 overlap risks with RC7–RC8 existing families

## Acceptance

- Every ID T054–T080 has a row in the story checklist or future JSON
- No silent promotion of candidates to registered
- Overlap warnings recorded for T061–T062

## Non-goals

- Editing `THEOREM_REGISTRY.json`
- Implementing Lean theorems

## Trace

| Field | Value |
|--------|--------|
| Status | PLAN |
| Commit | — |
