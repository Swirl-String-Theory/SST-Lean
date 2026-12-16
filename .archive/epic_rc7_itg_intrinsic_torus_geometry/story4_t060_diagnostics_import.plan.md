---
name: Story 4 T060 Diagnostics Import
overview: Import the handoff multitarget dependency audit and twist numerical suite into Verification with regressions; keep T060 as supplementary diagnostic until G5 schema integration is authorized.
todos:
  - id: import-twist-numerical
    content: Add itg_twist_numerical.py + tests; wire runnable from repo root
    status: pending
  - id: import-multitarget
    content: Add itg_multitarget_audit.py + tests against live RC7 graphs
    status: pending
  - id: registry-t060
    content: Add SST_T060 as software/diagnostic family with UNRESOLVED provenance opens
    status: pending
  - id: run-regressions
    content: Run new unit tests + audit; paste results; no G5 promotion
    status: pending
isProject: true
---

# Story 4 — T060 diagnostics and numerical import

Parent: [epic.plan.md](epic.plan.md).

## Goal

Land the handoff Python diagnostics in-tree:

- `Verification/itg_twist_numerical.py` (+ tests)
- `Verification/itg_multitarget_audit.py` (+ tests)

Register `SST_T060` as a **supplementary diagnostic** family. Do not claim official G5 certification-schema integration until a separate authorization edits those schemas.

## Acceptance notes

- Absence of a declared independent path ≠ proof of independence
- Existing RC7 routes remaining `TARGET_DEPENDENT` / `UNRESOLVED` must stay labeled as such
- No physical closure promotion from audit PASS

## Verify

- [ ] `python -B -m unittest` for the new test modules PASS
- [ ] Audit runs on live repo graphs; evidence JSON written under `.lake/release-runs/` or handoff out path
- [ ] VALIDATION.md records observed results; unexecuted gates `NOT_RUN`

## Trace

| Field | Value |
|---|---|
| Commit | |
| Test output | |
