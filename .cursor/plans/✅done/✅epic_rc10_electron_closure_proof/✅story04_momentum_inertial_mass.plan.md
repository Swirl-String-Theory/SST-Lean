---
name: S4 Momentum Inertial Mass
overview: "Hydrodynamic momentum finiteness; inertial-mass boost expansion deferred until dynamics readiness."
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

# S4 Momentum Inertial Mass

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

J_hd and/or linear momentum integrals finite under A5 decay; boost inertia M_in stated as obligation, not claimed without D-readiness.

## Proposed Lean theorem-statements

  - `theorem integrable_cross_position_velocity ...`
  - `theorem angularMomentum_rotation_equivariance ...`

## Minimal hypotheses

T015 A5 decay; reference density ρ0 as explicit hypothesis if used

## Existing Lean prerequisites

S1 energy lemmas helpful; T015

## New proof obligations

- Boosted energy expansion DEFERRED/BLOCKED until S5

## Named source modules

`SST/FiniteCore/BiotSavartMoments.lean`

## Numerical tests

Optional momentum integral numeric; no m_e fit — NOT_RUN (optional)

## Acceptance criteria (pre-registered)

Finiteness lemmas KERNEL_VERIFIED; inertial mass may remain DEFERRED

## Stop rules / blockers

Do not claim M_in=2E/c² as proved

## Kernel / axiom audit expectation

Required for finiteness claims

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
| Status | PARTIAL |
| Proof status | Compact vorticity moments KERNEL_VERIFIED; velocity moments conditional on decay hypotheses; boost inertia DEFERRED |
| Evidence | `SST/FiniteCore/BiotSavartMoments.lean` |
| Numerical | NOT_RUN (optional) |
| Commit | owner-requested only |
