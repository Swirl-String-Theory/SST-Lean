---
name: Story 15 T075-T077 Spin
overview: Configuration space, spin-1/2 representation, and fermionic exchange — EC D6; distinguish S_z and S^2; no spin from writhe alone.
todos:
  - id: config-space
    content: Spec configuration space and rotation holonomy obligations
    status: completed
  - id: exchange
    content: Spec two-carrier exchange sector separately from spin Casimir
    status: completed
isProject: true
---

# Story 15 — T075–T077 spin and statistics (D6)

Parent: [✅epic.plan.md](✅epic.plan.md). Addendum §28.2; EC D6.

## Goal

| ID | Familie | Focus |
|----|---------|--------|
| T075 | SpinorConfigurationSpace | Config space and nontrivial rotation paths |
| T076 | SpinHalf | Physical spin representation |
| T077 | FermionicExchange | Fermionic exchange statistics |

## Target / Refs

- Gate **D6** (BLOCKED on D4)
- Story 11 symplectic/action prerequisites
- EC note: knot/helicity/writhe alone ⇏ spin-1/2 or fermion statistics

## T-IDs covered

**T075, T076, T077**

## Distinctions

- S_z = ±ħ/2 versus S² = 3ħ²/4 — separate obligations
- Rotation holonomy, spin operator/algebra, quantization, exchange sector — each explicit
- Extra physical hypotheses required to go from geometric topology to QM spin representation

## Work

- [x] Config-space topology and 2π/4π holonomy plan
- [x] Spin operator / Casimir spectrum criteria
- [x] Two identical carriers exchange sector
- [x] List hypotheses that would still be POST/HYP after formal lemmas

## Acceptance

- Per-ID contracts; no imposed ħ/2 as derivation
- Clear blockers until D4 readiness

## Non-goals

- Magnetic moment (Story 16)
- Claiming fermion SST from ribbon framing alone

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
