---
name: Story 5 ITG Research Overlay Certification
overview: Freeze the ITG research overlay against immutable RC7 parent fingerprints, run full pinned certification, export a separately hashed overlay receipt, and leave RELEASE_QUALIFIED false with no series-pointer advance.
todos:
  - id: parent-delta
    content: Classify SOURCE delta vs RC7 parent per RELEASE_PACKAGING_STANDARD
    status: completed
  - id: full-certify
    content: Run Verification/certify.py with evidence dir; registry + axiom + kernel replay
    status: completed
  - id: python-gates
    content: Run baseline Verification unittest + ITG numerical/audit suites
    status: completed
  - id: overlay-receipt
    content: Export hashed overlay receipt; preserve immutable RC7 archives
    status: completed
  - id: status-lock
    content: Record EXPLORATORY_NOT_CERTIFIED; NOT_ALLOCATED; no CURRENT_RELEASE bump
    status: completed
isProject: true
---

# Story 5 — Research overlay certification (no release allocation)

Parent: [✅epic.plan.md](✅epic.plan.md). Unified source-scope and authorization rules are normative. After the current authorized proof attempts. T054/T055 are required for an ACCEPTED priority tranche; if unresolved, freeze and certify the sound subset as PARTIAL. Stories 3–4 may remain PARTIAL. A failed gate does not prevent an honest partial receipt.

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
- Do not certify a tree containing RC8 WIP. Export the exact ITG source delta and a reconstructable candidate SOURCE or equivalent manifest with additions, replacements, deletions, baseline hash, registry/import/test changes, hashes and logs. A receipt without source bytes is insufficient. Verify clean reconstruction and test isolation. Preserve rejected attempts. After checkpoint A, stop for Story 6 scope decision.

## Verify

- [x] Parent fingerprint still matches RC7 SOURCE archive when claimed as parent
- [x] Certificate / axiom audit / registry reverse coverage recorded with actual exit codes
- [x] Overlay receipt hashes Lean + registry deltas
- [x] VALIDATION.md updated; failures pasted; no false PASS

## Trace

| Field | Value |
|---|---|
| Commit | Checkpoint A accepted 2026-12-16 (see `VALIDATION.md`) |
| Certificate | `.lake/release-runs/rc8-story5-itg-overlay-20261216/windows/CERTIFICATE.json` · `.../linux/CERTIFICATE.json` |
| Overlay receipt SHA-256 | receipt `a8cbe9645f0c5278e8b316186b1b9d7b389a81530ad78db444bdb2d46258801c` · evidence zip `1b0e6a5fd8d2b5b880635d1b6467691817f51d981818b0aa0a70dc8c9f5b5035` |
| RELEASE_QUALIFIED | false |
