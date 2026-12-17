---
name: Story 13 Trefoil Closure TC03-TC10
overview: Workbench-heavy Trefoil Closure campaign contract for TC03–TC10 supporting D2/D4/D7/D9; Lean only via authorized L-lemmas.
todos:
  - id: tc-table
    content: Freeze TC03–TC10 pass/fail/blocked criteria from EC §9.6
    status: completed
  - id: lanes
    content: Require separate reference and GPU lane status rules
    status: completed
isProject: true
---

# Story 13 — Trefoil Closure TC03–TC10

Parent: [✅epic.plan.md](✅epic.plan.md). EC §9.6. Depends on Story 6 (TC00–TC02).

## Goal

Campaign contract for remaining Trefoil Closure falsification gates after provenance/geometry freeze. Supports D2, D4, D7, D9 without bypassing prerequisites.

## Target / Refs

- EC §9.1–9.6 routes H / BEM / Ruban
- Gates **TC03–TC10**
- SST-Workbench execution on EXECUTE; SST-Lean L-lemmas via Story 18 when authorized

## T-IDs covered

Supports continuum **T066–T074, T079–T080**; no direct allocation.

## Gate summary

| Gate | Focus |
|------|--------|
| TC03 | Variation/continuation; stationarity; RPO; no forced equilibrium |
| TC04 | Spectral problem positivity; benchmarks |
| TC05 | Mesh/core/domain/M ladders; finite part |
| TC06 | b=2 / soft-budget; multiknot controls |
| TC07 | Identifiability Jacobian/SVD; no α-fit |
| TC08 | Dual backend parity (reference + GPU) |
| TC09 | EM coupling + blind reveal (needs D7) |
| TC10 | Independent reproduction / frozen parameter set |

## Work

- [x] Copy operational PASS/FAIL/BLOCKED/UNRESOLVED meanings from EC
- [x] Forbid α as selection criterion for M_max, soft modes, operators, or b
- [x] Blind prediction hash freeze before reveal (TC09/D9)
- [x] Deliverable list: manifests, spectrum, convergence, gate_report, blind/reveal

## Acceptance

- Executable gate table with start statuses
- Unexecuted lanes remain BLOCKED
- No physical α PASS from small numerical deviation alone

## Non-goals

- Replacing D1 inertia pilot
- Canon edits

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
