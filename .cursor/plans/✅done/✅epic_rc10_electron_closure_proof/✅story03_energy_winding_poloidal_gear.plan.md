---
name: S3 Energy Winding Poloidal Gear
overview: "Helicity generalisation H=Γ²(m−pq) after S2; connect T057 poloidal gear symmetry without dynamical selection claims."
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

# S3 Energy Winding Poloidal Gear

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

If S2 holds, SelfRealization route yields H=Γ²(m−pq) for admissible finite-core lifts; T057 equivariance statements remain conditional geometry.

## Proposed Lean theorem-statements

  - `theorem finiteCore_helicity_eq_gammaSq_m_sub_pq ...`

## Minimal hypotheses

S2 self-linking; T015 SelfRealization hypotheses

## Existing Lean prerequisites

S2 FORMAL_COMPLETE or explicit PARTIAL handoff; SST_T015; SST_T057

## New proof obligations

- Generalise strandRibbon self-linking from m−6

## Named source modules

Helicity / strandTube modules under T015

## Numerical tests

Helicity numeric for at least one non-trefoil sample if available

## Acceptance criteria (pre-registered)

Depends on S2; else BLOCKED/PARTIAL

## Stop rules / blockers

BLOCKED while S2 opens remain

## Kernel / axiom audit expectation

Required

## Physical application status

PHYSICAL_UNRESOLVED

## Status vocabulary

Allowed: CONTRACT_COMPLETE, DERIVATION_COMPLETE, IMPLEMENTED, KERNEL_VERIFIED, NUMERICAL_PASS, FORMAL_COMPLETE, PARTIAL, BLOCKED, PHYSICAL_UNRESOLVED, DEFERRED.

**A plan, definition, contract, or TODO list is never FORMAL_COMPLETE.**

## Work

- [x] Freeze claim + Lean names
- [x] Implement or mark BLOCKED/DEFERRED with evidence
- [x] Run numerical gate if claimed (else leave NOT_RUN and do not claim NUMERICAL_PASS)
- [x] Kernel/certify for landed Lean
- [x] Update Trace status honestly

## Trace

| Field | Value |
|--------|--------|
| Status | PARTIAL (even-q open; tube construction hyp) |
| Proof status | PO-S3-H-T23 KERNEL_VERIFIED; PO-S3-H-GEN odd-q KERNEL_VERIFIED (`torus_total_helicity_eq_m_sub_pq_odd`); even-q open with MER; T057 conditional geometry only |
| Numerical | NOT_RUN for general non-trefoil helicity campaign |
| Checkpoint | `.lake/rc10-checkpoints/20261217-s3-h-gen-odd/` |
| Commit | owner-requested only |
