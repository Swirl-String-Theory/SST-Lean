---
name: Story 16 T078 Magnetic Moment
overview: T078 / D8 magnetic moment from physical current integral; integrate T058–T060 evidence classes; separate g≈2 and anomaly.
todos:
  - id: moment-integral
    content: Spec mu = 1/2 int x cross j with independent j, M, S
    status: completed
  - id: anomaly-split
    content: Separate leading g and a_e tests; use T058–T060 as inputs only
    status: completed
isProject: true
---

# Story 16 — T078 magnetic moment (D8)

Parent: [✅epic.plan.md](✅epic.plan.md). Addendum §28.3; EC D8.

## Goal

Historical family **T078 ElectronMagneticMoment**: magnetic moment and gyromagnetic coupling from independently derived current, mass, and spin sectors.

## Target / Refs

- Gate **D8** (BLOCKED on D5–D7)
- T058 classical current-moment no-go / correction criterion
- T059 conditional geometric anomaly coefficients
- T060 diagnostic independence audit (not physical PASS)
- Comparison model μ_e = −g_e (e/(2 m_e)) S (experimental reference)

## T-IDs covered

**T078** (uses evidence classes from **T058–T060**)

## Rules

- μ = ½ ∫ x × j d³x with physical j
- Leading-order g-ratio and anomaly a_e = (g_e−2)/2 tested separately
- No promotion of geometric candidate to physical prediction without independent current and spin ID
- No fit of g or a_e on the prediction route

## Work

- [x] Integrate T058 hypotheses with realized j_Q, p_mech, M, S
- [x] Weak external test-field response protocol
- [x] Sign, g ≈ 2, and anomaly channels as separate gates
- [x] Map T059 discrepancy status as COND model comparison only

## Acceptance

- Written D8 contract with blockers and falsifiers
- Explicit non-claim from T059/T060 alone

## Non-goals

- Joint blind closure (Story 17)
- Redefining T060 as Lean IndependentElectronAnomaly without authorization

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
