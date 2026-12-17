---
name: S5 Euler Material Twist
overview: "Euler compatibility test/obstruction + material twist transport — geometry ≠ stationarity."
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

# S5 Euler Material Twist

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

Either construct pressure p with (u·∇)u=−∇p for special cases, or prove an obstruction; define material twist transport obligations under hypotheses.

## Landed Lean

- `Helicity.stationary_curl_cross_vorticity_eq_zero` — necessary condition
- `RubanFiniteCoreFieldCertificate.velocity_stationaryEuler_obstruction` — nonzero `curl(u×ω)` blocks smooth stationary Euler pressure
- `TwistClosure` pressure Poisson source algebra (T050)

## Open

- Concrete numerical/Lean witness that `curl(u×ω)≠0` on a specific Ruban sample point
- Material twist transport under a compatible flow

## Acceptance criteria (pre-registered)

KERNEL_VERIFIED construction OR documented obstruction theorem → PARTIAL when mechanism is proved but residual witness open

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
| Proof status | Obstruction implication KERNEL_VERIFIED; concrete residual witness OPEN; material twist DEFERRED |
| Evidence | `SST/FiniteCore/BiotSavartVelocity.lean`, `SST/Vorticity/Helicity.lean`, `SST/FiniteCore/TwistClosure/EulerPressureChirality.lean` |
| Numerical | NOT_RUN |
| Commit | owner-requested only |
