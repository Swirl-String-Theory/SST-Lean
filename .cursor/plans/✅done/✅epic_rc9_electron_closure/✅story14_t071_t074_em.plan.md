---
name: Story 14 T071-T074 EM
overview: Electromagnetic closure contracts T071–T074 and EC D7; conserved current before charge/alpha identification; L11 bridge hypotheses.
todos:
  - id: current-first
    content: Require conserved current and Gauss flux before Q or alpha ID
    status: completed
  - id: alpha-ref
    content: Treat alpha SI identity as comparison reference not SST derivation
    status: completed
isProject: true
---

# Story 14 — T071–T074 electromagnetic closure (D7)

Parent: [✅epic.plan.md](✅epic.plan.md). Addendum §28.1; EC D7; L11.

## Goal

| ID | Familie | Focus |
|----|---------|--------|
| T071 | EffectiveElectricCharge | Emergent sign and magnitude of Q |
| T072 | CoulombInteraction | Electrostatic long-range limit |
| T073 | ElectromagneticFieldBridge | Vortex fields ↔ EM observables |
| T074 | IndependentFineStructure | Independent physical ID of α |

## Target / Refs

- Gate **D7** (BLOCKED on D2–D4)
- EC C5; TC09
- Story 18 L11 electromagnetic_bridge (formal lemma when authorized)
- Story 4 T060 diagnostics as independence audit input only

## T-IDs covered

**T071, T072, T073, T074**

## Rules

- Derive physical current sector before identifying a geometric number with e or α
- α = Q²/(4π ε₀ ħ c) is conventional low-energy SI comparison — not an SST derivation by itself
- Ropelength–α⁻¹ numerical match ≠ EM identification
- No α leakage inputs on prediction route (EC §9.4)

## Work

- [x] Conserved current ∂t ρ_q + ∇·j = 0 with j in A/m²
- [x] Gauss flux; sign/units of Q
- [x] Coulomb and Maxwell limits; causal field propagation
- [x] Independent absolute EM normalization plan

## Acceptance

- Per-ID contracts with independence and falsifiers
- Explicit rejection of calibrated α injection as prediction

## Non-goals

- Spin sector (Story 15)
- Joint blind reveal without D5–D8 readiness

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
