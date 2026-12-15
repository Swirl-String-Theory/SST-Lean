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

## Target / Refs

- **Repo:** SST-Lean
- **Authoritative baseline:** independently reviewed `v0.3.1-RC7` SOURCE (immutable)
- **COMPLETE SHA-256:** `66d585fc77f6980bf1337c1b1aa0cc71e1fb74f0bb8f51fbcd5de0f1dbbdd157`
- **SOURCE archive SHA-256:** `e355aaeb919a742ae7a741f9b61014b6e43cb4497347a25bea00d7eb30e3f64e`
- **Certified source fingerprint:** `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303`
- **RC7 registry snapshot:** 53 families · 1396 declarations (EXPORT_INDEX / handoff baseline)
- **Handoff package:** `SST-Lean_RC7_ITG_RESEARCH_HANDOFF_PARTIAL.zip` (PARTIAL; historical receipts ≠ new RC7 cert)
- **Predecessor ledger:** [story6_itg_intrinsic_torus_geometry.plan.md](../epic_rc7_finite_core_ruban_vorticity/story6_itg_intrinsic_torus_geometry.plan.md) · [`Integration/Decisions/ITG_PLAN_ONLY.json`](../../../Integration/Decisions/ITG_PLAN_ONLY.json)
- **Proof spec / obligations:** handoff `Integration/ITG_T054_T060_ProofSpec.md` · `ITG_PROOF_OBLIGATIONS.json`
- **Release allocation:** `NOT_ALLOCATED` · do not create RC8 / ITG release pointers from this epic
- **Scientific status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false` · `PHYSICAL_CLOSURE: UNRESOLVED`
- **Plan location:** [`.cursor/plans/epic_rc7_itg_intrinsic_torus_geometry/`](.)

## Live baseline facts (do not re-discover)

| Asset | Live status |
|---|---|
| `SST/FiniteCore/RubanTwistedRibbon.lean` | LF SHA-256 **matches** historical T036 overlay `d1b2cccc…84506859`; `rubanTwistedRibbon_native_twist_eq_integral` already proved |
| `SST/FiniteCore/RubanIntrinsicTwist.lean` | Thin-limit `torusNativeTwistIntegral_tendsto_thin` present; live LF SHA-256 `da6109c8…367…20bb9` (handoff listed a **truncated 61-char** hash — fix before recovery `--apply`) |
| Registry `SST_T054` | `PROOF_DECLARED`; open obligation = identify general (p,q) integral with actual `ThinTube.Ribbon.twist` |
| `SST_T055`–`SST_T060` | **absent** from live registry |
| Blind `--apply` of historical overlay | **unnecessary** for finding bytes; both sources already in worktree |

## Stories

| Story | File | Gate | Status |
|---|---|---|---|
| 0 · Handoff intake / unlock | [story0_handoff_intake_unlock.plan.md](story0_handoff_intake_unlock.plan.md) | decision + recovery dry-run | pending |
| 1 · T054 Ribbon bridge | [story1_t054_general_ribbon_twist.plan.md](story1_t054_general_ribbon_twist.plan.md) | Lean + registry | pending · **priority** |
| 2 · T055 remainder | [story2_t055_sixth_order_remainder.plan.md](story2_t055_sixth_order_remainder.plan.md) | Lean + registry | pending · **priority** |
| 3 · T056–T059 ledger | [story3_t056_t059_partial_ledger.plan.md](story3_t056_t059_partial_ledger.plan.md) | PARTIAL obligations | pending |
| 4 · T060 + numerics | [story4_t060_diagnostics_import.plan.md](story4_t060_diagnostics_import.plan.md) | Python gates | pending |
| 5 · Overlay certification | [story5_research_overlay_certification.plan.md](story5_research_overlay_certification.plan.md) | certify / isolate | pending |

Execute Stories **0 → 5 sequentially**. Do not start the next story until the current story’s verify gate passes and Trace is updated. Stories 1 and 2 are the authorized priority; 3–4 may remain PARTIAL without blocking Story 5’s honest `NOT_RUN` / PARTIAL reporting.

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
  RC8[Epic_RC8_BiotSavart] -.->|isolated_no_shared_cert_source| S5
  HistRC7[Historical_RC7_Archives] -.->|never_rewrite| S5
```

## Reuse map (Lean)

| Need | Prefer existing |
|---|---|
| Native T(2,3) Ribbon twist = integral | `rubanTwistedRibbon_native_twist_eq_integral` in [`RubanTwistedRibbon.lean`](../../../SST/FiniteCore/RubanTwistedRibbon.lean) |
| Thin-limit scalar integral → −q | [`RubanIntrinsicTwist.lean`](../../../SST/FiniteCore/RubanIntrinsicTwist.lean) |
| Framing increment Tw_m = Tw_0 + m | T047 / twisted-ribbon winding theorems |
| Ribbon API | `ThinTube.Ribbon`, `twistDensity`, `Ribbon.twist` |
| Lattice minima (T057 later) | T053 general lattice minimizer theorems |
| Scalar algebra candidates (uncompiled) | handoff `proof_candidates/TorusTwistAlgebra.lean` — adapt, do not register as certified |

## Absolute restrictions

- Preserve immutable `Releases/v0.3.1/RC7/` archives; no HISTORY rewrite; no series-pointer advance from PARTIAL work
- No blind overlay of old `SST-Lean_v0.3.1-RC7_RESEARCH_PATCH.zip` (RC6.2 parent)
- No automatic Git commit / GitHub push
- No A008 / Route B expansion / upstream Euler / toolchain migration
- No α / anomaly / radius fitting; no Electron Closure promotion; `|g|=|Tw0|` stays exploratory
- Do not transfer RC6.4 `reach(T(2,3))` to other (p,q)
- Do not mix ITG edits into an RC8 certification SOURCE; keep campaigns isolated
- Candidate Lean without kernel check stays unregistered or marked open
- GPU claims remain `NOT_RUN` unless actually executed

## Acceptance / PARTIAL stop

- **ACCEPT** a story only with actual Lean/Python evidence for that story’s endpoints
- Historical RC6.5.2 overlay PASS is **not** new RC7 certification
- If a mandatory Story 1/2 endpoint remains open: preserve completed proofs; export PARTIAL; do not weaken the endpoint
- T056–T059 may stay PARTIAL with explicit obligations in registry / `ITG_PROOF_OBLIGATIONS`
- Parent-SOURCE delta classification required before any freeze
  ([RELEASE_PACKAGING_STANDARD.md](../../../Integration/RELEASE_PACKAGING_STANDARD.md))

## Trace

| Field | Value |
|---|---|
| Baseline | `v0.3.1-RC7` immutable SOURCE |
| Authorization | T054–T060 development on RC7 baseline; T054 then T055 priority |
| Isolation | ITG research overlay; historical RC7 release unchanged |
| Story 0 | pending |
| Story 1 T054 | pending |
| Story 2 T055 | pending |
| Story 3 T056–T059 | pending |
| Story 4 T060 | pending |
| Story 5 cert | pending · `NEW_KERNEL_CERTIFICATION: NOT_RUN` |
| RC8 epic | remains separate; ITG not bundled into Biot–Savart scope |
