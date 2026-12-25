---
name: Story 00 RC9 Intake Preservation
overview: Inventory live registry, Checkpoint A, Story 6, RC7/RC8 certificates; outline ROADMAP_PRESERVATION_AUDIT; no status promotion.
todos:
  - id: inventory-sources
    content: List live registry, Checkpoint A, KEEP_VERIFIED, RC7/RC8 cert paths and fingerprints
    status: completed
  - id: preservation-outline
    content: Outline ROADMAP_PRESERVATION_AUDIT.md fields without inventing PASS
    status: completed
isProject: true
---

# Story 0 — RC9 intake and preservation audit

Parent: [✅epic.plan.md](✅epic.plan.md). Whole-epic owner `RC9 EXECUTE` is in force ([RC9_EXECUTE.json](../../../../Integration/Decisions/RC9_EXECUTE.json)); this intake story remains executable under that authorization.

## Goal

Establish a frozen intake baseline before any RC9 research execution. Map addendum §24 / §34–35 onto existing SST-Lean evidence without promoting scientific status.

## Target / Refs

- [THEOREM_REGISTRY.json](../../../../THEOREM_REGISTRY.json)
- [VALIDATION.md](../../../../VALIDATION.md)
- [Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json](../../../../Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json)
- Checkpoint A / Story 5–6 evidence under `.lake/release-runs/`
- RC7 acceptance under `Releases/v0.3.1/RC7/`
- Source plans: [electron_closure.plan.md](../../electron_closure.plan.md), [T060-T080.plan.md](../../T060-T080.plan.md)

## T-IDs covered

Tracking scaffold for **T054–T080** (no allocation).

## Work

- [x] Record live family count and last registered ID (`SST_T054`–`SST_T059` present; T060 ledger-only)
- [x] Bind Checkpoint A receipt/seal paths and Story 6 KEEP_VERIFIED decision digests
- [x] Note RC8 Stories 7–8 cert hashes from VALIDATION; Stories 9–11 still pending under epic_rc8
- [x] Outline future deliverable `ROADMAP_PRESERVATION_AUDIT.md` (which EC/addendum sections mapped; what is KEEP; what is OPEN)

## Acceptance

- Written inventory of authoritative paths and fingerprints (or explicit `NOT_VERIFIED_HERE`)
- No change to registry, Canon, or certification status
- Explicit list of documents that must remain unshortened

## Non-goals

- No Lean edits or registry writes in this intake story
- No ChatGPT Space page creation (§33)
- Git commit after this story completes is authorized by whole-epic EXECUTE (push still excluded)

## Stop rules

Missing fingerprint → leave `UNRESOLVED` for that item; do not invent PASS.

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | pending_this_turn |
