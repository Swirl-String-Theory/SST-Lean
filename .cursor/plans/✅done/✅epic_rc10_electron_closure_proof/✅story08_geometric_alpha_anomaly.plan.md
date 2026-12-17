---
name: S8 Geometric Alpha Anomaly
overview: "Geometric alpha/anomaly independence audit vs T059 — no α as input."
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

# S8 Geometric Alpha Anomaly

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

Either derive alternative b(x) law independent of experimental α, or prove 9/5 hypothesis is not hydrodynamically forced; keep QED discrepancy visible.

## Decision

**UNRESOLVED / PARTIAL** — per S0 provisional intake and OPO-014 / T059 policy: T059 remains a conditional, target-dependent amplitude relation under `b²=(9/5)x` with QED comparator exposure. No independent α or anomaly derivation is claimed. Acceptance allows retained UNRESOLVED.

## Evidence

- `Integration/RC10_S0_PROVISIONAL_INTAKE.md` (T059 note)
- `Integration/RC10_OPO_RECONCILED.json` (`T059_note`, constant classes)
- Existing G5 / FineStructure dependency audits (TARGET_DEPENDENT / UNRESOLVED)

## Work

- [x] Freeze claim + Lean names
- [x] Implement or mark BLOCKED/DEFERRED with evidence
- [x] Run numerical gate if claimed (else leave NOT_RUN and do not claim NUMERICAL_PASS)
- [x] Kernel/certify for landed Lean
- [x] Update Trace status honestly

## Trace

| Field | Value |
|--------|--------|
| Status | PARTIAL (independence UNRESOLVED) |
| Proof status | no independent α; T059 conditional |
| Numerical | no α-fit (forbidden) |
| Commit | owner-requested only |
