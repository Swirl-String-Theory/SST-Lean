---
name: Story 03 ITG T054-T059 Reconcile
overview: Reconcile addendum §§25.1–25.4 with registered KEEP_VERIFIED ITG results; record open T056 obligations; no reach transfer.
todos:
  - id: map-registered
    content: Map T054–T059 registry scopes to addendum formulas
    status: completed
  - id: open-t056
    content: List T056 PARTIAL rotated-ribbon obligations
    status: completed
isProject: true
---

# Story 3 — ITG T054–T059 reconcile (KEEP_VERIFIED)

Parent: [✅epic.plan.md](✅epic.plan.md). Wave P1 — reconcile only; not epic end.

## Goal

Align historical Intrinsic Torus Twist & Gyromagnetic Closure text with **actually registered** Lean families T054–T059 under KEEP_VERIFIED. Import only verified results; keep numerical and physical statuses separate.

## Target / Refs

- Registry: `SST_T054`–`SST_T059`
- Lean: `RubanIntrinsicTwist.lean`, `TorusTwistAsymptotics.lean`, `TorusNativeLinking.lean`, `TorusPoloidalSymmetry.lean`, `CurrentMoment.lean`, `TorusAnomalyCoefficients.lean`
- [Integration/RC8_Story2_T055.md](../../../../Integration/RC8_Story2_T055.md), [Integration/RC8_Story3_T056_T059.md](../../../../Integration/RC8_Story3_T056_T059.md)
- [Integration/ITG_T054_T060_ProofSpec.md](../../../../Integration/ITG_T054_T060_ProofSpec.md)

## T-IDs covered

**T054, T055, T056, T057, T058, T059**

## Research contract (reconcile, do not re-derive blindly)

### T054 Exact Intrinsic Twist

Formalize hypotheses for Tw₀(p,q,b) integral and lim b→0⁺ Tw₀ = −q. Distinguish thin-limit of the integral from embedded torus at b = 0. Live thin-limit theorem exists; general Ribbon identification obligations as in registry.

### T055 Rigorous Twist Asymptotics

Do not treat draft Taylor coefficients as new theorems until checked against registered fourth-degree + sixth-order remainder declarations. Compare with CPU twist suite evidence (numerical only).

### T056 General Torus Linking

Native outward SL = −pq proved under stated hypotheses. Open: rotated push-off safe width, meridional +1, SL = m−pq. **No transfer of T(2,3) reach.**

### T057 Poloidal Gear Selection

Keep geometric/conditional lattice results separate from physical locking. Integer frequency ratio ≠ dynamical selection proof.

### T058–T059

Classical g = 1 no-go / correction criterion (T058); conditional geometric anomaly coefficients (T059). Physical EM/spin realization remains OPEN.

## Acceptance

- Written map: addendum claim → Lean declaration or `OPEN`
- T056 opens explicitly listed
- KEEP_VERIFIED retained as research decision

## Non-goals

- Re-proving kernel-checked endpoints without discrepancy
- New registry families
- Physical anomaly PASS

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
