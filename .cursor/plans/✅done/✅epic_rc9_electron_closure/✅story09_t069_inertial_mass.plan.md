---
name: Story 09 T069 Inertial Mass
overview: D1 / T069 translational inertia — energy-momentum Hessian pilot D1a–D1d; dimensionless K first; no m_e fit; dual lanes on EXECUTE.
todos:
  - id: d1a-contract
    content: Freeze D1a fixed-state Hessian pilot acceptance criteria
    status: completed
  - id: scaling-audit
    content: Specify density rescaling lambda audit for Euler-only baseline
    status: completed
isProject: true
---

# Story 9 — T069 inertial mass (D1)

Parent: [✅epic.plan.md](✅epic.plan.md). EC §5, §7 D1a–D1d; addendum §27.4.

## Goal

Derive (research → later implement) the constrained energy–momentum branch for a finite-core Ruban Trefoil and the translational inertia Hessian. Historical family **T069 InertialMass**.

## Target / Refs

- EC §5.1–5.3 energy/impulse, branch, dimensionless pre-analysis
- Gate **D1** (priority first after D0 readiness)
- Story 6 `D1_READINESS`
- Workbench Framework v1.1.2 / ETG v0.4.0 / Ruban seed (EXECUTE in Workbench)

## T-IDs covered

**T069**

## Pilot criteria (proposed; freeze before EXECUTE)

- Constrained branch at 0, ±h e_i, mixed directions
- Nested h; N ladder 128/256/512; domain/core refinement
- Pilot ε_K ≤ 0.01 including error budget; residue ≤ 1e-6 normalized
- Dual lanes: Python/C++ reference and GPU; unexecuted lane = BLOCKED
- Density rescaling λ = 0.1,1,10: E,P ∝ λ; M_I ∝ λ; K invariant (Euler-only)
- No m_e, ρ_core, or imposed Lorentz factor in normalization

## Work

- [x] Fix tube/horn/circulation/profile/topology/domain; rest-branch status explicit
- [x] Write E_hyd, I_K dimensionless; state held invariants
- [x] Hessian construction and eigenvalue reporting plan
- [x] Decision tree after D1a (K≈I → D2; c-incompatible → D3 hypothesis; undecided → refine dominant error)

## Acceptance

- Complete D1a contract + deliverable list without claiming physical PASS from planning
- Stop rules for missing rest branch / topology change / unstable stencil

## Non-goals

- Absolute mass PASS (D5)
- Registry allocation outside this story’s acceptance / whole-epic RC9 EXECUTE

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
