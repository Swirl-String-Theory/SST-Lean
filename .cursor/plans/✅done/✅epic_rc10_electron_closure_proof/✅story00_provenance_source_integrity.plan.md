---
name: S0 Provenance Source Integrity
overview: "RC8 provenance/circularity audit, SOURCE fingerprint discrepancy, RC9 contract inventory; CONTRACT_COMPLETE for audit docs only."
todos:
  - id: derive
    content: Exact claim + Lean statements + hypotheses
    status: completed
  - id: implement
    content: Lean endpoints (or explicit DEFERRED/BLOCKED)
    status: completed
  - id: numerical
    content: Pre-registered numerical gate if claimed
    status: completed
  - id: verify
    content: Kernel/certify + status vocabulary update
    status: completed
isProject: true
---

# S0 Provenance Source Integrity

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

Inventory and classify provenance for all 59 registry families; explain RC8 SOURCE 56e0↔09e8 discrepancy; freeze RC9 as CONTRACT_BASELINE_ONLY.

## Proposed Lean theorem-statements

None required for S0 complete (documentation/audit). Must not claim FORMAL_COMPLETE.

## Minimal hypotheses

RC8 Checkpoint B receipts and live THEOREM_REGISTRY.json are authoritative inputs.

## Existing Lean prerequisites

Releases/v0.3.1/RC8/, THEOREM_REGISTRY.json, Integration/RC9_*

## New proof obligations

- Seven Integration audit artifacts
- Fingerprint report
- RC9 inventory

## Named source modules

N/A (audit)

## Numerical tests

NOT_REQUIRED for S0; do not invent NUMERICAL_PASS

## Acceptance criteria (pre-registered)

Artifacts present; discrepancy explained; no G7-PASS; no Lean edits

## Stop rules / blockers

Missing delta archive does not block S0 if discrepancy is documented OPEN

## Kernel / axiom audit expectation

NOT_RUN for S0

## Physical application status

PHYSICAL_UNRESOLVED / NOT_APPLICABLE per family — audit only

## Status vocabulary

Allowed: CONTRACT_COMPLETE, DERIVATION_COMPLETE, IMPLEMENTED, KERNEL_VERIFIED, NUMERICAL_PASS, FORMAL_COMPLETE, PARTIAL, BLOCKED, PHYSICAL_UNRESOLVED, DEFERRED.

**A plan, definition, contract, or TODO list is never FORMAL_COMPLETE.**

## Work

- [x] Freeze claim + Lean names (audit scope)
- [x] Deliver seven Integration audit artifacts + fingerprint + RC9 inventory
- [x] Explain SOURCE 56e0↔09e8 discrepancy (exporter verify-only remains OPEN)
- [x] Annotate RC9 CONTRACT_BASELINE_ONLY / CONTRACT_COMPLETE
- [x] Hand off S1–S9 proof plans for owner review (out of S0 scope; tracked on epic)

## Trace

| Field | Value |
|--------|--------|
| Status | CONTRACT_COMPLETE (audit docs) |
| Proof status | not FORMAL_COMPLETE |
| Next | Owner review of RC10 epic S1–S9 before Lean EXECUTE |
| Commit | owner-requested only |
