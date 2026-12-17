---
name: S7 Symplectic Action Spin
overview: "Symplectic/action candidates and spinor-lift obligations — no automatic spin-1/2."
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

# S7 Symplectic Action Spin

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

State symplectic/action formalisms under hypotheses; document blockers to spin-1/2 identification from writhe/helicity alone.

## Decision

**DEFERRED** — no executable Lean obligation closed this tranche. Writhe/helicity alone do not identify spin-1/2; ħ not imposed. Acceptance explicitly allows DEFERRED without false FORMAL_COMPLETE.

## Work

- [x] Freeze claim + Lean names
- [x] Implement or mark BLOCKED/DEFERRED with evidence
- [x] Run numerical gate if claimed (else leave NOT_RUN and do not claim NUMERICAL_PASS)
- [x] Kernel/certify for landed Lean
- [x] Update Trace status honestly

## Trace

| Field | Value |
|--------|--------|
| Status | DEFERRED |
| Proof status | not FORMAL_COMPLETE; no spin-1/2 claim |
| Numerical | NOT_REQUIRED |
| Commit | owner-requested only |
