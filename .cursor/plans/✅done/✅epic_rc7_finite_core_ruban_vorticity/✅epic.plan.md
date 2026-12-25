---
name: Epic RC7 Finite-Core Ruban Vorticity
overview: Realize a smooth globally defined divergence-free finite-core vorticity field on the certified Ruban tube (kinematic continuum; EXPLORATORY_NOT_CERTIFIED). Start from independently reviewed RC6.5.2. Route B KEEP authorized; no Route B expansion; ITG is PLAN_ONLY research outside mandatory release scope.
todos:
  - id: p0-reconciliation
    content: "RC7-P0: campaign reconciliation + Route B KEEP (RESOLVED)"
    status: completed
  - id: p1-covariance
    content: "RC7-P1: HasFDerivAt G_chi/G_-chi + chain-rule + angular/arclength differential covariance"
    status: completed
  - id: p2-numerical-chi-arc
    content: "RC7-P2: equal-arclength integral chi_arc + strengthened numerical acceptance"
    status: completed
  - id: story3-v0v2
    content: "Story 3: V0–V2 geometry / smooth profile / div-free W"
    status: completed
  - id: story4-v3v5
    content: "Story 4: V3–V5 Piola / global extension / exact flux"
    status: completed
  - id: story5-v6v8
    content: "Story 5: V6–V8 winding / frame covariance / numerics / cert"
    status: completed
  - id: story6-itg
    content: "Story 6 ITG research ledger — PLAN_ONLY; not RC7 mandatory scope; no blind patch"
    status: completed
isProject: true
---

# Epic: SST-Lean v0.3.1-RC7 — Concrete Finite-Core Ruban Vorticity

## Target / Refs

- **Repo:** SST-Lean
- **Authoritative baseline:** `v0.3.1-RC6.5.2` (independently reviewed)
- **COMPLETE SHA-256:** `bc0c99c535118d871592e01a727620ca395a69ddc9d0a5566ceeb00ec9563429`
- **SOURCE archive SHA-256:** `f9694adefd5a7ee439c87b746eed0e2ff94a159c1f08dc9934700c4b83eaa37c`
- **Certified source fingerprint:** `1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6`
- **Frozen registry (RC6.5.2 SOURCE):** 53 families · 1205 decls · 698 substantive · 76 open obligations · 0 UNCLASSIFIED · 82 kernel modules
- **Scientific status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false`
- **Route B KEEP:** AUTHORIZED 2026-12-15 — publication blocker **RESOLVED**
  ([Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json](../../../../Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json))
- **ITG research patch:** `UNVERIFIED_RESEARCH_PATCH` based on RC6.2 — **PLAN_ONLY**; do not apply blindly; not mandatory RC7 scope

## Stories

| Story | File | Gate | Status |
|---|---|---|---|
| 0 · P0 reconciliation | [story0_p0_campaign_reconciliation.plan.md](✅story0_p0_campaign_reconciliation.plan.md) | docs / KEEP | completed |
| 1 · P1 covariance | [story1_p1_geometric_covariance.plan.md](✅story1_p1_geometric_covariance.plan.md) | math prerequisite | ACCEPTED |
| 2 · P2 numerical χ_arc | [story2_p2_equal_arclength_numerical.plan.md](✅story2_p2_equal_arclength_numerical.plan.md) | numerical fix | completed |
| 3 · V0–V2 | [story3_v0_v2_geometry_profile_flux.plan.md](✅story3_v0_v2_geometry_profile_flux.plan.md) | V0–V2 | ACCEPTED |
| 4 · V3–V5 | [story4_v3_v5_piola_extension_flux.plan.md](✅story4_v3_v5_piola_extension_flux.plan.md) | V3–V5 | ACCEPTED |
| 5 · V6–V8 | [story5_v6_v8_winding_covariance_cert.plan.md](✅story5_v6_v8_winding_covariance_cert.plan.md) | V6–V8 | ACCEPTED |
| 6 · ITG research ledger | [story6_itg_intrinsic_torus_geometry.plan.md](✅story6_itg_intrinsic_torus_geometry.plan.md) | **not RC7 PASS** | PLAN_ONLY |

Execute Stories **0→5 sequentially**. Story 6 never blocks RC7 gates and must not enter certified SOURCE without a separate authorized ITG tranche after RC7 freeze.

## Dependency graph

```mermaid
flowchart TD
  P0[Story0_P0_KEEP_docs] --> P1[Story1_P1_Gchi_chain_rule]
  P1 --> P2[Story2_P2_chi_arc_numerics]
  P2 --> S3[Story3_V0_V2]
  S3 --> S4[Story4_V3_V5]
  S4 --> S5[Story5_V6_V8]
  P1 -.reuse.-> S5
  P2 -.reuse.-> S5
  S5 --> RC7exp[RC7_certify_export]
  RC7exp -.after freeze only.-> ITG[Story6_ITG_PLAN_ONLY]
  KEEP[RouteB_KEEP_AUTHORIZED] --> P0
```

Reuse map (Lean):

| Need | Prefer existing |
|---|---|
| Tubular geometry / diffeomorphism | `RubanTubularSmooth`, `RubanEmbeddedTubularCertificate`, B1–B5 |
| `DΦ`, `det DΦ`, CLE | `RubanTubularDifferential`, `RubanTubularDeterminant` |
| Passive `G_χ` / Φ_χ | `RubanTubularCovariance` (P1) |
| Frame connection | T047 / `TwistClosure.CircularTubeFrame` |
| Local flux / curl identities | T049 |
| Angular / arclength ribbons | RC6.3.1 `RubanTwistedRibbon*` |
| Euler vorticity defs | existing Euler / vorticity modules |

**No new theorem families** (no T054–T060) in mandatory RC7 scope.

## Mandatory endpoints per gate (V0–V8)

| Gate | Mandatory endpoints |
|---|---|
| **V0** | Concrete geometry from `RubanEmbeddedTubularCertificate` + `RubanSmoothTubularDiffeomorphism`; `0 < aStar < a < 0.140385 R0`; positive Jacobian; smooth local inverse; **no** deprecated `chartCertified := True` adapter as RC7 witness |
| **V1** | Explicit nonnegative smooth profile; `F'` vanishes for `ξ≥1` and is C∞ across `ξ=1`; `F` may be constant outside; strict positivity on `0≤ξ<1`; normalize by actual positive integral; support on quotient×disk — **not** unwrapped longitudinal ℝ |
| **V2** | `W = G(ξ)(1, −ψ' v, ψ' u)` (active phase); actual differentiability; periodicity; support; **actual** `div_p W = 0`; native / angular / arclength |
| **V3** | Decomposed Piola (∂A, mixed symmetry, ∂J, Jacobi, trace/product, cancel ∇J terms) for **arbitrary** smooth W first; then apply `div_p W=0`; concrete Ruban coords; no assumed identity |
| **V4** | Global extension by 0 outside tube; vanishing nbhd of tube boundary via `aStar < a`; global C∞; compact support; global `div=0`; no distributional boundary source |
| **V5** | `⟨ω(Φ), T⟩ = G(ξ)`; disk integral `= Γ`; section independence; signed / zero / positive Γ controls; real area measure (no `localFluxNormalized` stub) |
| **V6** | Field-line ODEs; constant radius; phase evolution; ribbon correspondence; radial homotopy to `rubanSafeRadius` + RC6.4/T013; phase homotopy; orientation vs signed Γ; zero Γ separate; static lines ≠ material transport; no helicity without proof |
| **V7** | Separate `ψ` active / `χ` passive; `W_(ψ−χ)(G_χ)=DG_χ W_ψ`; physical ω equality; bridges `m−k`, frame SL=`−6+k`, physical SL=`m−6` before topology claim |
| **V8** | CPU diagnostics; working-baseline ≠ G7–G9; GPU `NOT_RUN`≠PASS; freeze/cert/export/isolation before any ITG; PARTIAL if open |

## Acceptance / PARTIAL stop

- **ACCEPT** a gate only with actual proof/verification evidence for that gate’s endpoints.
- If a mandatory endpoint remains open: **preserve** completed proofs; export **PARTIAL**; do **not** weaken the endpoint.
- Route B KEEP does **not** clear scientific closure or set `RELEASE_QUALIFIED`.
- Story 6 ITG never required for RC7 PASS.
- Parent-SOURCE delta classification required before every freeze
  ([RELEASE_PACKAGING_STANDARD.md](../../../../Integration/RELEASE_PACKAGING_STANDARD.md)).

## Absolute restrictions

- No automatic Git commit / GitHub push
- No A008 / Coupled Twist Closure / upstream Euler edits
- No toolchain migration / α / anomaly / radius fitting
- No Route B expansion; KEEP authorized extras unchanged
- No blind RESEARCH_PATCH import; no ITG in certified RC7 SOURCE without post-freeze authorized tranche
- No new theorem families in mandatory RC7
- No stationary/stable Euler or Electron Closure claims
- Preserve immutable RC6.5.2 archives
- Do not start RC8 automatically

## Trace

| Field | Value |
|---|---|
| Baseline | `v0.3.1-RC6.5.2` |
| Route B KEEP | AUTHORIZED 2026-12-15 — blocker RESOLVED |
| P0 | completed (incl. KEEP reconciliation) |
| P1 | **ACCEPTED** — ledger `Integration/RC7_Story1.json`; arclength cov reuses existing `rubanArclengthWindingPhase_contDiff` (not P2) |
| P2 | completed — normalized integral `chi_arc`; eleven gates retained and green |
| Story 3 / V0–V2 | **ACCEPTED** — ledger `Integration/RC7_Story3.json` |
| Story 4 / V3–V5 | **ACCEPTED** — ledger `Integration/RC7_Story4.json` |
| Story 5 / V6–V8 | **ACCEPTED** — ledger `Integration/RC7_Story5.json` (V6–V8 complete; RELEASE_QUALIFIED false) |
| Story 6 | PLAN_ONLY research ledger **LOCKED** — `Integration/RC7_Story6.json` + `Decisions/ITG_PLAN_ONLY.json`; no EXECUTE; patch unapplied |
| Plan audit | revised 2026-12-15 (Stories 3–5 created; 0–2/6 refined) |
