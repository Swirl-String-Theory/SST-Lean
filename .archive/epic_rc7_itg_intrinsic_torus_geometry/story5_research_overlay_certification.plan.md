---
name: Story 5 ITG Research Overlay Certification
overview: Freeze the ITG research overlay against immutable RC7 parent fingerprints, run full pinned certification, export a separately hashed overlay receipt, and leave RELEASE_QUALIFIED false with no series-pointer advance.
todos:
  - id: parent-delta
    content: Classify SOURCE delta vs RC7 parent per RELEASE_PACKAGING_STANDARD
    status: pending
  - id: full-certify
    content: Run Verification/certify.py with evidence dir; registry + axiom + kernel replay
    status: pending
  - id: python-gates
    content: Run baseline Verification unittest + ITG numerical/audit suites
    status: pending
  - id: overlay-receipt
    content: Export hashed overlay receipt; preserve immutable RC7 archives
    status: pending
  - id: status-lock
    content: Record EXPLORATORY_NOT_CERTIFIED; NOT_ALLOCATED; no CURRENT_RELEASE bump
    status: pending
isProject: true
---

# Story 5 — Research overlay certification (no release allocation)

Parent: [epic.plan.md](epic.plan.md). After Stories 1–2 (required) and 3–4 (PARTIAL allowed).

## Goal

Produce a **new** source-bound certification of the ITG research tree on the RC7 parent. Historical RC6.5.2 overlay receipts remain evidence-only.

## Commands (adjust paths to actual pins)

```powershell
python -B Verification/certify.py --report .lake/release-runs/itg-rc7/CERTIFICATE.json --evidence-dir .lake/release-runs/itg-rc7
python -B -m unittest discover -s Verification
```

Windows and Linux separately when available. GPU = `NOT_RUN` unless executed.

## Hard stops

- Do not rewrite `Releases/v0.3.1/RC7/`
- Do not advance `CURRENT_RELEASE.json` / `RELEASE_HISTORY.json` from PARTIAL
- Do not allocate `v0.3.1-RC8` or an ITG release id without a later explicit authorization
- Do not certify a tree that also contains unfinished RC8 Biot–Savart WIP in the same SOURCE freeze

## Verify

- [ ] Parent fingerprint still matches RC7 SOURCE archive when claimed as parent
- [ ] Certificate / axiom audit / registry reverse coverage recorded with actual exit codes
- [ ] Overlay receipt hashes Lean + registry deltas
- [ ] VALIDATION.md updated; failures pasted; no false PASS

## Trace

| Field | Value |
|---|---|
| Commit | |
| Certificate | |
| Overlay receipt SHA-256 | |
| RELEASE_QUALIFIED | false |
