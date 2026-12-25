---
name: Epic RC6.3-RC6.5 Ruban Geometry
overview: Sequential SST-Lean releases RC6.3–RC6.5 on isolated RC6.2 baseline. Preserve T038 separately. Dual RC6.3 linking routes. Stronger curvature candidate. No GitHub push. Execute one story at a time.
todos:
  - id: story-0-baseline
    content: "Story 0: preserve T038 snapshot; isolated RC6.2 worktree; baseline certify"
    status: completed
  - id: story-1-rc63
    content: "Story 1: RC6.3 twisted ribbon (writhe+twist and/or direct Lk); certify/export or PARTIAL"
    status: completed
  - id: story-2-rc64
    content: "Story 2: RC6.4 reach with stronger accel/curv candidate; certify/export or PARTIAL"
    status: completed
  - id: story-3-rc65
    content: "Story 3: RC6.5 tubular diffeomorphism; stronger Jacobian if D succeeds"
    status: completed
  - id: story-4-summary
    content: "Story 4: campaign summary + Trace"
    status: completed
isProject: true
---


# Epic: RC6.3–RC6.5 Ruban Geometry Campaign

## Review addendum

Approved with Amendments **A–I** (2026-12-14). Structure, mathematical objectives, certification, and packaging policy of Stories 0–4 are preserved; this epic and the story files incorporate the targeted amendments below.

## Location

- [epic.plan.md](✅epic.plan.md) (this file)
- [story0_baseline_lock.plan.md](✅story0_baseline_lock.plan.md)
- [story1_rc6_3_twisted_ribbon.plan.md](✅story1_rc6_3_twisted_ribbon.plan.md)
- [story2_rc6_4_ruban_reach.plan.md](✅story2_rc6_4_ruban_reach.plan.md)
- [story3_rc6_5_tubular_geometry.plan.md](✅story3_rc6_5_tubular_geometry.plan.md)
- [story4_campaign_summary.plan.md](✅story4_campaign_summary.plan.md)

## Target / Refs

- **Repo:** SST-Lean
- **Baseline:** `v0.3.1-RC6.2` (`Releases/v0.3.1/CURRENT_RELEASE.json`)
- **Freeze stats:** 675 decls, 232 substantive, 76 open obligations, 60 kernel modules, 135 Python tests
- **SOURCE archive SHA-256:** `08883be42fdc52a39e02a8b814ee36a5a10e405415121b945c1ec5cfa76d1c9a`
- **Live worktree drift:** 676/233 (post-freeze T038) — **preserve separately** (Amendment A); do not include in RC6.3 unless explicitly authorized
- **Campaign workspace:** isolated worktree/checkout from accepted RC6.2 SOURCE snapshot
- **Restrictions:** no GitHub push; no RC7; no A008 / Coupled Twist Closure / upstream Euler edits; no unauthorized axioms; no α fitting; no physical closure promotion; `EXPLORATORY_NOT_CERTIFIED`

## Amendment index

| ID | Topic | Primary files |
|---|---|---|
| A | Preserve T038; isolated RC6.2 campaign worktree | Story 0 |
| B | Scheduled-task concurrency beyond end-of-dev publish lock | Epic + Story 0/4 |
| C | RC6.3 alternative direct linking-increment proof | Story 1 |
| D | Stronger accel/curvature bound `4+15b` / `κ≤2.2251/R0` | Story 2 |
| E | Share RC6.3→RC6.4 chord/separation prerequisites | Stories 1–2 |
| F | Stronger Jacobian `h>0.6875` if D succeeds | Story 3 |
| G | Ruban tubular quotient/S¹ structure in scope | Epic + Story 3 |
| H | Source freeze ↔ certify fingerprint binding | Epic (all releases) |
| I | Stop condition / no invented accepted releases | Epic + Story 4 |

## Sequential flow

```mermaid
flowchart TD
  B62[Story0_preserve_T038_isolated_RC62] --> S63[Story1_RC6.3]
  S63 --> A63{SL_m_kernel_checked?}
  A63 -->|yes| E63[Certify_export_accept]
  A63 -->|no| P63[PARTIAL_experimental_stop]
  E63 --> S64[Story2_RC6.4]
  S64 --> A64{reach_lower_bound?}
  A64 -->|yes| E64[Certify_export_accept]
  A64 -->|no| P64[PARTIAL_experimental_stop]
  E64 --> S65[Story3_RC6.5]
  S65 --> A65{tubular_diffeomorphism?}
  A65 -->|yes| E65[Certify_export_accept]
  A65 -->|no| P65[PARTIAL_experimental_stop]
  E65 --> S4[Story4_summary_review]
```

Execute **one story at a time**. Story 1 only after Story 0 PASS.

### Per-release sequential discipline (§2)

1. Verify preceding accepted source snapshot  
2. Baseline certification  
3. Inspect results and obligations  
4. Implement only authorized tranche  
5. Compile incrementally  
6. Complete certification  
7. Freeze accepted source snapshot  
8. Export artifacts  
9. Verify archives  
10. Isolated archive regressions  
11. Update history / CURRENT_RELEASE (atomic; Amendment B)  
12. Next release only after acceptance  

### Amendment H — Source freezing and certification order

For every candidate:

1. Finish mathematical and registry changes  
2. Freeze the complete certification-covered source  
3. Compute the source fingerprint  
4. Execute full certification  
5. Verify the source fingerprint is unchanged  
6. Export exactly the certified source  
7. Verify exported archives  
8. Execute isolated archive tests  
9. Publish atomically  
10. Update `CURRENT_RELEASE` only after successful acceptance  

Do not modify certified source after final certification without invalidating the source binding. Preserve all historical certificates. Do **not** force a gate to `NOT_RUN` if it was actually executed — record its actual supported status. Optional EulerBridge, Comparator, and scientific gates remain independent of main-library certification.

### Amendment B — Scheduled-task concurrency

Do not rely solely on a publication lock at end of development. Use:

- Isolated campaign worktrees
- Reserved release identifiers (`Integration/ReleaseCandidates/RC6.N.json` early)
- Recorded parent source fingerprints
- Atomic release publication
- Current-release compare-and-swap validation
- Conflict detection before updating `CURRENT_RELEASE.json`

If another scheduled task advances the authoritative baseline during this campaign: **do not overwrite its release pointer silently**. Preserve both mathematical development paths and report the required integration decision. Do not change external scheduled tasks without explicit authorization.

### Amendment I — Campaign stop condition

Retain `RC6.2 → RC6.3 → RC6.4 → RC6.5`. If a mandatory endpoint remains unresolved:

- Preserve all valid intermediate proofs
- Record the exact remaining mathematical obligation
- Export a clearly labelled experimental candidate
- Preserve the last accepted release
- Stop for review

Do **not** invent an accepted release to continue the sequence.

## Shared release gate

**Must PASS:** `ARCHIVE_INTEGRITY`, `SOURCE_INTEGRITY`, `ISOLATED_PYTHON_REGRESSIONS`, `LEAN_BUILD`, `KERNEL_REPLAY`, `AXIOM_AUDIT`, `REGISTRY_AUDIT`, `NUMERICAL_VALIDATION`

**Must remain:** `WORKING_BASELINE_ACCEPTED: true`, `RELEASE_QUALIFIED: false`, `EXPLORATORY_NOT_CERTIFIED`

Optional / independent: EulerBridge, Comparator, scientific — record actual status if run; otherwise `NOT_RUN`. G7–G9 independent review gates as executed.

## Shared engineering constraints

- Preserve RC6.2 math listed in original epic; A008 / CTC / upstream Euler read-only
- Zero UNCLASSIFIED; no sorry/admit/unauthorized axioms; Python ≠ Lean verification
- Packaging excludes build caches / oleans / venvs / temps; keep fixtures and needed cert evidence
- No GitHub push; no α fitting; no fabricated cert; no physical closure promotion; no RC7

### Amendment G — Quotient-manifold scope

- **In scope:** concrete smooth periodic-circle / quotient structure needed for Ruban tubular geometry on `S¹ × openDisk(a)` (Story 3 full manifold-level objective)
- **Out of scope:** general-purpose unrelated quotient-manifold infrastructure; DiscreteToSmoothFilamentGap; B007→Ruban reach transfer; global `dω=0` / axis smoothness from off-axis closedness alone

A periodic coordinate-level embedding alone does **not** satisfy the full RC6.5 manifold-level objective.

## Trace

| Item | Status |
|---|---|
| Amendments A–I applied to plans | done |
| Story 0 — T038 preserve + campaign worktree + verify + reserves + before-manifest | **done** |
| Story 0 — baseline certify | **PASS** (Windows; unblocks Story 1) |
| Story 1 — proof recovery S1.1–S1.6 | **ACCEPTED / done** (angular + equal-arclength Tw/SL; `v0.3.1-RC6.3` + math revision `v0.3.1-RC6.3.1`) |
| Story 2 — RC6.4 reach | **ACCEPTED / done** (`reach ≥ 0.140385 R0`; Amendment D; `v0.3.1-RC6.4`) |
| Story 3 — RC6.5 tubular | **ACCEPTED via RC6.5.2** (historical PARTIAL at RC6.5 / RC6.5.1; B5 closed at `v0.3.1-RC6.5.2`) |
| Story 4 — campaign summary | **done (RC7-P0)** — [`Integration/RC6_3_5_CampaignSummary.md`](../../../../Integration/RC6_3_5_CampaignSummary.md); RC6.5.2 independently reviewed |
| T038 research snapshot | `.archive/t038-postfreeze-research-snapshot/` + branch `research/t038-spherical-laplace` |
| Campaign worktree | removed after sync into main `SST-Lean` |
| Campaign baseline commit | `829773d2` (historical) |
| CURRENT release | `v0.3.1-RC6.5.2`; fingerprint `1d61f477…`; math SHA `bb84fa58…`; parent `v0.3.1-RC6.5.1`; Route B **KEEP authorized** 2026-12-15 |
| Commits / push | `c8460a6d` (RC6.3), `212fcf25` (RC6.3.1), `cbffa5dc` (RC6.4) on `origin/main`; RC6.5–RC6.5.2 packaged locally — **no GitHub push** from Stories 3–4 / RC7-P0 |
| Stop reason | Campaign math closed at RC6.5.2; RC7 opened separately; Route B KEEP not fabricated |
