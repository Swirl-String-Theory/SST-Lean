---
name: Story 4 T060 Diagnostics Import
overview: Import the handoff multitarget dependency audit and twist numerical suite into Verification with regressions; keep T060 as supplementary diagnostic until G5 schema integration is authorized.
todos:
  - id: import-twist-numerical
    content: Add itg_twist_numerical.py + tests; wire runnable from repo root
    status: completed
  - id: import-multitarget
    content: Add itg_multitarget_audit.py + tests against live RC7 graphs
    status: completed
  - id: registry-t060
    content: Add SST_T060 as software/diagnostic family with UNRESOLVED provenance opens
    status: completed
  - id: run-regressions
    content: Run new unit tests + audit; paste results; no G5 promotion
    status: completed
isProject: true
---

# Story 4 — T060 diagnostics and numerical import

Parent: [✅epic.plan.md](✅epic.plan.md). Unified source-scope and authorization rules are normative.

## Goal

Land the handoff Python diagnostics in-tree:

- `Verification/itg_twist_numerical.py` (+ tests)
- `Verification/itg_multitarget_audit.py` (+ tests)

Reserve/register `SST_T060` as a **supplementary diagnostic** only in a representation compatible with the actual registry schema. If a Lean-declaration family is required, use the research ledger for software evidence instead of fabricating a theorem. The family identifier does not certify independence. Do not claim official G5 certification-schema integration until a separate authorization edits those schemas.

## Acceptance notes

- Absence of a declared independent path ≠ proof of independence
- Existing RC7 routes remaining `TARGET_DEPENDENT` / `UNRESOLVED` must stay labeled as such
- No physical closure promotion from audit PASS

## Verify

- [x] `python -B -m unittest` for the new test modules PASS
- [x] Audit runs on live repo graphs; evidence JSON written under `.lake/release-runs/` or handoff out path
- [x] VALIDATION.md records observed results; unexecuted gates `NOT_RUN`

## Trace

| Field | Value |
|---|---|
| Commit | See `Integration/RC8_Story4_T060.json` |
| Test output | 17 unit tests PASS (Windows + WSL); twist suite 70/70 · `.lake/release-runs/rc8-story4-t060-20261215/` |

Run the audit early if useful, independently of T055. Preserve aliases, transitive edges, missing provenance, cycles, model/geometry-selection history and retrospective exposure to all eight targets. Never infer independence from an incomplete graph.
