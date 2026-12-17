---
name: Story 08 T066-T068 Independent Scales
overview: Independent selection contracts for Gamma, r_c, and swirl speed; dimensional identifiability; EC D2; no silent m_e/alpha calibration.
todos:
  - id: identifiability
    content: Dimensional identifiability analysis for Gamma, r_c, v
    status: completed
  - id: d2-gate
    content: Map EC D2 gate criteria and stop rules
    status: completed
isProject: true
---

# Story 8 — T066–T068 independent scales (D2)

Parent: [✅epic.plan.md](✅epic.plan.md). Addendum §27.3; EC D2.

## Goal

Research contracts for independent selection of:

- Γ (T066 IndependentCirculation)
- r_c (T067 IndependentCoreRadius)
- characteristic swirl speed (T068 IndependentSwirlSpeed)

Also track local tube radius, effective fluid density, and action unit as related scale freedoms.

## Target / Refs

- EC §2 inputs table; C2/C4 circularities
- Gate **D2**
- Story 6 provenance constraints

## T-IDs covered

**T066, T067, T068**

## Key constraint

An identity such as Γ = 2π r_c |v| does **not** by itself select all three quantities. Remaining scale freedoms must be explicit.

## Work

- [x] Rank test / SVD plan for absolute response observables vs free parameters
- [x] Forbid m_e / e / ħ / α fits on the independent route
- [x] Separate horn-envelope r_c from local a_core
- [x] Document which dimensionless combos can follow from Euler+topology vs which need extra physics

## Acceptance

- Per-ID research contract with independence conditions and falsifiers
- Explicit residual free scales listed
- Links to TC07 identifiability when Story 13 runs

## Non-goals

- Claiming absolute mass (D5 / T070)
- EM identification of α (T074)

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
