---
name: Epic RC7 ITG Intrinsic Torus Geometry
overview: "Authorized research tranche on immutable v0.3.1-RC7: develop T054–T060 as an isolated ITG overlay (priority T054 Ribbon bridge, then T055 sixth-order remainder). Historical RC7 archives untouched; no release allocation; EXPLORATORY_NOT_CERTIFIED."
todos:
  - id: story0-intake
    content: "Story 0: handoff intake, decision unlock, hash correction, recovery dry-run"
    status: pending
  - id: story1-t054
    content: "Story 1 (priority): T054 general (p,q) ThinTube.Ribbon + twistDensity bridge"
    status: pending
  - id: story2-t055
    content: "Story 2 (priority): T055 asymptotics + explicit uniform sixth-order remainder"
    status: pending
  - id: story3-t056-t059
    content: "Story 3: T056–T059 PARTIAL stubs + registry obligations only"
    status: pending
  - id: story4-t060
    content: "Story 4: T060 multitarget audit + twist numerical into Verification/"
    status: pending
  - id: story5-cert
    content: "Story 5: fresh RC7-parent research overlay certification; no release allocation"
    status: pending
isProject: true
---

# Epic: SST-Lean RC7 — ITG Intrinsic Torus Geometry (T054–T060)

Canonical copy (epic + stories): [`.cursor/plans/epic_rc7_itg_intrinsic_torus_geometry/`](c:/workspace/projects/SST-Lean/.cursor/plans/epic_rc7_itg_intrinsic_torus_geometry/epic.plan.md)

## Target / Refs

- **Repo:** SST-Lean
- **Authoritative baseline:** independently reviewed `v0.3.1-RC7` SOURCE (immutable)
- **COMPLETE SHA-256:** `66d585fc77f6980bf1337c1b1aa0cc71e1fb74f0bb8f51fbcd5de0f1dbbdd157`
- **SOURCE archive SHA-256:** `e355aaeb919a742ae7a741f9b61014b6e43cb4497347a25bea00d7eb30e3f64e`
- **Certified source fingerprint:** `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303`
- **RC7 registry snapshot:** 53 families · 1396 declarations
- **Handoff:** `SST-Lean_RC7_ITG_RESEARCH_HANDOFF_PARTIAL.zip` (PARTIAL; historical receipts ≠ new RC7 cert)
- **Predecessor:** Story 6 ITG ledger + `Integration/Decisions/ITG_PLAN_ONLY.json`
- **Release allocation:** `NOT_ALLOCATED`
- **Scientific status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false`

## Live baseline facts

- T036 `RubanTwistedRibbon.lean` already matches historical overlay hash; native twist theorem present
- T054 thin-limit already in `RubanIntrinsicTwist.lean`; handoff hash was truncated — use live LF `da6109c8…367…20bb9`
- Blind `--apply` unnecessary for source recovery; `SST_T055`–`T060` absent from registry

## Stories

| Story | File | Status |
|---|---|---|
| 0 · Handoff intake / unlock | `story0_handoff_intake_unlock.plan.md` | pending |
| 1 · T054 Ribbon bridge | `story1_t054_general_ribbon_twist.plan.md` | pending · priority |
| 2 · T055 remainder | `story2_t055_sixth_order_remainder.plan.md` | pending · priority |
| 3 · T056–T059 ledger | `story3_t056_t059_partial_ledger.plan.md` | pending |
| 4 · T060 + numerics | `story4_t060_diagnostics_import.plan.md` | pending |
| 5 · Overlay certification | `story5_research_overlay_certification.plan.md` | pending |

Execute **0 → 5 sequentially**. Stories 1–2 are priority; 3–4 may remain PARTIAL.

## Dependency graph

```mermaid
flowchart TD
  RC7[Immutable_RC7_SOURCE] --> S0[Story0_Intake_Unlock]
  S0 --> S1[Story1_T054_Ribbon]
  S1 --> S2[Story2_T055_Remainder]
  S2 --> S3[Story3_T056_T059_PARTIAL]
  S2 --> S4[Story4_T060_Diagnostics]
  S1 --> S5[Story5_Overlay_Cert]
  S2 --> S5
  S3 -.->|PARTIAL_ok| S5
  S4 --> S5
  RC8[Epic_RC8_BiotSavart] -.->|isolated| S5
  HistRC7[Historical_RC7_Archives] -.->|never_rewrite| S5
```

## Absolute restrictions

- No rewrite of historical RC7 archives; no series-pointer advance from PARTIAL
- No blind RESEARCH_PATCH overlay; no α/anomaly fitting; no Electron Closure promotion
- No mixing ITG into RC8 certification SOURCE
- No automatic commit/push; GPU `NOT_RUN` unless executed

## Trace

| Field | Value |
|---|---|
| Canonical plan dir | `.cursor/plans/epic_rc7_itg_intrinsic_torus_geometry/` |
| Authorization | T054–T060 on RC7; T054 then T055 priority |
| NEW_KERNEL_CERTIFICATION | NOT_RUN |
