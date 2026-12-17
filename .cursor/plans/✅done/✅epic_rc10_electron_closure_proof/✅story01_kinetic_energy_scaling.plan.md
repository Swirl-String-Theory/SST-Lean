---
name: S1 Kinetic Energy Scaling
overview: "First Lean proof tranche: kinetic energy of RC8 finite-core Biot–Savart field — finiteness, positivity, circulation and homothety scaling, relation to helicity."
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

# S1 Kinetic Energy Scaling

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

For admissible compactly supported div-free ω (RC8/T015 hypotheses), E[u]=½∫|u|² is finite; E scales as Γ² under circulation scaling; homothetic spatial scaling laws as stated; relation/non-relation to H=Γ²(m−6) documented without claiming Euler dynamics.

## Proposed Lean theorem-statements

  - `theorem integrable_sq_biotSavartVelocity ...`
  - `theorem kineticEnergy_nonneg ...`
  - `theorem kineticEnergy_homogeneous_circulation ...`
  - `theorem kineticEnergy_homothety_scaling ...`
  - `theorem kineticEnergy_helicity_relation_statement_or_gap ...`

## Minimal hypotheses

T015 A1–A5 field class; C¹_c or stated ContDiff+compact support; div ω=0 where required; no m_e/α inputs.

## Existing Lean prerequisites

SST_T015 biotSavartVelocity_*; RC8 Story 8–9 modules; SST_T036 field certificate where needed

## New proof obligations

- New energy lemmas under existing T015 or authorized extension
- CPU energy estimate with RC8-canon scales (no m_e fit)

## Named source modules

SST/FiniteCore Biot–Savart / helicity modules used by T015

## Numerical tests

Pre-register tolerance; CPU binary64 energy estimate; GPU NOT_RUN

## Acceptance criteria (pre-registered)

KERNEL_VERIFIED for named lemmas + NUMERICAL_PASS for pre-registered CPU gate → FORMAL_COMPLETE only if both; else PARTIAL/BLOCKED

## Stop rules / blockers

BLOCKED if energy proof needs unauthorized axioms; BLOCKED if numerical uses electron-mass calibration

## Kernel / axiom audit expectation

Required after Lean landing

## Physical application status

PHYSICAL_UNRESOLVED — energy-equivalent mass interpretation deferred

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
| Status | KERNEL_VERIFIED + NUMERICAL_PASS |
| Proof status | FORMAL_COMPLETE (math endpoints under T015; physical mass interpretation PHYSICAL_UNRESOLVED) |
| Evidence | `SST/FiniteCore/BiotSavartKineticEnergy.lean`; `.lake/rc10-checkpoints/20261217-s1-energy-moments/` |
| Numerical | CPU PASS (`rc10_kinetic_energy_numerical.py`); GPU/CUDA/Intel NOT_RUN |
| Commit | owner-requested only |
