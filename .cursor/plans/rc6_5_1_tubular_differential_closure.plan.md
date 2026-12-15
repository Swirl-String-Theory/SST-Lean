---
name: RC6.5.1 Tubular Differential Closure
overview: Close remaining Story 3 obligations — actual FDeriv, det, full inverse, smooth quotient charts — as mathematical revision v0.3.1-RC6.5.1; preserve immutable RC6.5 archives.
todos:
  - id: audit-rc65
    content: Source-bound RC6.5 audit + reserve RC6.5.1
    status: completed
  - id: b1-fderiv
    content: "B1: HasFDerivAt / fderiv for Phi"
    status: completed
  - id: b2-det
    content: "B2: det DPhi = sigma*(1-k1 u-k2 v) + invertible"
    status: completed
  - id: b3-image
    content: "B3: Circle injectivity + range = metric tube"
    status: completed
  - id: b4-inverse
    content: "B4: Full inverse from x in tube"
    status: completed
  - id: b5-smooth
    content: "B5: Local smooth inverses + quotient diffeomorphism PARTIAL"
    status: completed
  - id: b6-cert
    content: "B6: Complete concrete T049 certificate"
    status: completed
  - id: covariance-num
    content: Frame covariance chi(t) + strengthened numerics
    status: completed
  - id: certify-export
    content: Registry, Story3 ledger, certify, export RC6.5.1
    status: completed
isProject: true
---

# RC6.5.1 — Actual Tubular Differential and Smooth Inverse Closure

Parent: immutable `v0.3.1-RC6.5` (PARTIAL coordinate-level Story 3).
Proposed release: `v0.3.1-RC6.5.1` (reserved in `Integration/ReleaseCandidates/RC6.5.1.json`).

## Verified RC6.5 baseline

| Artifact | Expected | Observed |
|---|---|---|
| COMPLETE | `289bb6adc0…2af91559` | match |
| SOURCE zip | `74fe0276f9…1f29890a` | match |
| Certified fingerprint | `f7e765e8aa…74e20370` | match (CURRENT) |
| Decls | 1134 | match |

Do not restart RC6.5. Do not implement RC7/ITG.

## Blocks

1. **B1** `rubanTubularMap_hasFDerivAt` — CLOSED
2. **B2** det = σ(1−κ₁u−κ₂v), invertible differential — CLOSED
3. **B3** Circle injectivity + range = metric tube — CLOSED
4. **B4** Full inverse from x alone — CLOSED
5. **B5** Local IFT + quotient diffeomorphism — PARTIAL (honest)
6. **B6** Complete concrete T049 certificate — CLOSED (B1–B4 witnesses; diffeomorphism not claimed)
7. Covariance χ(t) + strengthened numerics — CLOSED
8. Certify + export RC6.5.1 PARTIAL — COMPLETE; Story 4 blocked until Story 3 fully accepted

## Trace

| Field | Value |
|---|---|
| Parent COMPLETE | `289bb6adc0f164949fa85468ee062071ff148326ee2f1442103362f92af91559` |
| RC6.5.1 COMPLETE | `6941fe9cc9ffa1911d700b7a904ec2508c1db3ab1afc751142b7899d8695cc77` |
| RC6.5.1 SOURCE zip | `3e0e5e6ce813046a39a8f700463b55debf3702652d80ae53020775b23e56c87f` |
| Certified fingerprint | `5e1d28cc62a5f77cb1300c88246566c658403e1e8a5859bee0ac109e749b7899` |
| Status | PARTIAL exported; stopped for independent review |
| Manifold claim | B1–B4 closed; B5 PARTIAL |
| Story 3 | `RUBAN_STORY_3.status = PARTIAL` |
| Story 4 | blocked (Story 3 not fully accepted) |
| Platforms | Windows PASS; Linux/Darwin NOT_RUN |
