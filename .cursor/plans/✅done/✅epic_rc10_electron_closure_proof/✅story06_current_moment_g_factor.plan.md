---
name: S6 Current Moment G Factor
overview: "Charge-current candidate, magnetic moment algebra, g-factor criterion from T058 — no g≈2 fit."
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

# S6 Current Moment G Factor

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

Construct integrable j_corr from geometric/twist structure; prove g−1 identity instance; forbid numerical g target.

## Proposed Lean theorem-statements

  - `def geometricCurrentCorrection ...`
  - `theorem currentCorrectionMoment_matches_T058 ...`

## Minimal hypotheses

T058 moment hypotheses; M>0, Q≠0, L≠0 as needed

## Existing Lean prerequisites

SST_T058; T054–T057 geometry

## Named source modules

`SST/FiniteCore/CurrentMoment.lean`

## Numerical tests

Forbidden to fit g≈2; numerical NOT_RUN / not claimed

## Acceptance criteria (pre-registered)

KERNEL_VERIFIED reuse of T058 criterion + integrable geometric candidate; physical EM realization may remain open → PARTIAL

## Stop rules / blockers

Do not claim g≈2 from numerics

## Physical application status

PHYSICAL_UNRESOLVED — EM/spin coupling open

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
| Proof status | `rubanVorticityCurrentCorrection` + `currentCorrectionMoment_criterion` KERNEL_VERIFIED; physical coupling open |
| Evidence | `SST/FiniteCore/CurrentMoment.lean` |
| Numerical | NOT_RUN (g-fit forbidden) |
| Commit | owner-requested only |
