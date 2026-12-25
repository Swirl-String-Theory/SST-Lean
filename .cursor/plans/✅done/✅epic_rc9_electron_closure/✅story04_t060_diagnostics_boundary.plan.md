---
name: Story 04 T060 Diagnostics Boundary
overview: Keep T060 as supplementary ITG diagnostics; record IndependentElectronAnomaly as historical name; hand off into P2/P3; no G5 promotion.
todos:
  - id: ledger-status
    content: Confirm Story 4 ledger software_status and open obligations
    status: completed
  - id: handoff
    content: Document handoff of anomaly independence work into T071–T080 / D7–D9 stories
    status: completed
isProject: true
---

# Story 4 — T060 diagnostics boundary (handoff, not stop)

Parent: [✅epic.plan.md](✅epic.plan.md). Wave P1.

## Goal

Freeze the boundary of `SST_T060`: supplementary multitarget dependency audit + twist CPU diagnostics. Historical draft name `IndependentElectronAnomaly` is **not** a registered Lean family. This story **hands off** independence/anomaly physical work into P2/P3 (especially T074, T078–T080, D7–D9). Epic continues through T080.

## Target / Refs

- [Integration/RC8_Story4_T060.json](../../../../Integration/RC8_Story4_T060.json)
- [Integration/ITG_T054_T060_ProofSpec.md](../../../../Integration/ITG_T054_T060_ProofSpec.md) § T060
- VALIDATION RC8 Story 4 section
- Downstream: Stories 14, 16, 17

## T-IDs covered

**T060** (boundary); references historical IndependentElectronAnomaly; enables **T071–T080** continuum.

## Distinctions (§25.5)

- Geometric candidate relations ≠ independent EM coupling
- a_e = (g_e−2)/2 ≠ α
- No fit to α, a_e, g_e, m_e, μ_e in independence claims
- T060 stays diagnostic while physical prerequisites missing
- **No automatic G5 promotion**

## Work

- [x] Quote ledger fields: software_status, provenance_independence, official_g5_integration
- [x] List open obligations from Story 4 JSON
- [x] Explicit handoff matrix: diagnostic finding → owning P2/P3 story

## Acceptance

- Written statement that epic does **not** end at T060
- G5 integration remains `NOT_RUN` / unauthorized unless separate decision
- Historical name mapping documented

## Non-goals

- Promoting T060 to IndependentElectronAnomaly Lean family without authorization
- Closing D8/D9 physical anomaly

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
