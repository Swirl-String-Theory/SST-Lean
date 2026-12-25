---
name: Epic RC8 Biot-Savart Helicity
overview: "SUPERSEDED by completed unified epic. P0→A→B1–B5→N→RC8 freeze all done under ✅epic_rc8_itg_biot_savart_helicity. Candidate v0.3.1-RC8 allocated as Checkpoint B series package; EXPLORATORY_NOT_CERTIFIED."
todos:
  - id: p0-field-certificate
    content: "P0: global finite-core field certificate + Helicity.div/polar/volume adapters + phase periodicity"
    status: completed
  - id: story-a-biot-savart
    content: "Story A: whole-space Biot–Savart u with A1–A7 (curl recovery is primary blocker)"
    status: completed
  - id: story-b1-strand-family
    content: "Story B1: PhiHat Tube + embedded disk Profile from RC7 bump with proved atomlessness"
    status: completed
  - id: story-b2-represents-current
    content: "Story B2: strand-current CoV and actual RepresentsCurrent for Story A velocity"
    status: completed
  - id: story-b3-pairwise-linking
    content: "Story B3: a.e. pairwise RibbonPairDeformation/CoherentRibbon with linking m-6"
    status: completed
  - id: story-b4-self-realization
    content: "Story B4: spatial density domination, BS integrability, inducedVelocity equality, SelfRealization"
    status: completed
  - id: story-b5-exact-helicity
    content: "Story B5: total_eq_ribbonSelfHelicity ⇒ H=Γ²(m-6) for actual RC7 field+velocity"
    status: completed
  - id: story-n-numerical
    content: "Story N: independent CPU Biot–Savart/helicity diagnostics; GPU NOT_RUN≠PASS; no Workbench edits"
    status: completed
  - id: release-freeze-gate
    content: "On explicit auth only: allocate RC8, parent-delta, certify, isolate; keep EXPLORATORY_NOT_CERTIFIED"
    status: completed
isProject: false
---

# Epic: SST-Lean Post-RC7 — Biot–Savart and Exact Finite-Core Helicity

> **Status (2026-12-21 audit):** All workstreams below are **complete**. Authoritative closed campaign:
> [`.cursor/plans/✅done/✅epic_rc8_itg_biot_savart_helicity/✅epic.plan.md`](✅epic_rc8_itg_biot_savart_helicity/✅epic.plan.md)
> (Stories 7–11). Series package: [`Releases/v0.3.1/RC8/`](../../../Releases/v0.3.1/RC8/).
> Scientific status remains `EXPLORATORY_NOT_CERTIFIED`; G7–G9 / GPU still `NOT_RUN`.

The current directory verifier rejects the frozen RC8 export index. The compatibility and evidence checks are planned as a separate follow-up. [Historical release verification](✅epic_archiefopvolging/✅story01_historische_releaseverificatie.plan.md)

## Target / Refs

- **Repo:** SST-Lean
- **Authoritative baseline:** independently reviewed `v0.3.1-RC7` SOURCE (immutable)
- **COMPLETE SHA-256:** `66d585fc77f6980bf1337c1b1aa0cc71e1fb74f0bb8f51fbcd5de0f1dbbdd157`
- **SOURCE archive SHA-256:** `e355aaeb919a742ae7a741f9b61014b6e43cb4497347a25bea00d7eb30e3f64e`
- **Certified source fingerprint:** `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303`
- **Delivered release:** `v0.3.1-RC8` Checkpoint B (`ALLOCATED_SERIES_PACKAGE`); parent RC7; CURRENT pointer not advanced
- **Scientific status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false`

## Execution checkoffs

1. [x] P0 — Field certificate (`RubanFiniteCoreFieldCertificate.lean` + adapters)
2. [x] Story A — Whole-space Biot–Savart A1–A7 (`BiotSavartVelocity.lean` et al.)
3. [x] Story B1 — Concrete coherent strand family
4. [x] Story B2 — Strand-current / `RepresentsCurrent`
5. [x] Story B3 — Pairwise linking / `CoherentRibbon`
6. [x] Story B4 — Absolute integrability / `SelfRealization`
7. [x] Story B5 — Exact `H = Γ²(m−6)`
8. [x] Story N — Independent CPU numerical diagnostics (GPU `NOT_RUN`)
9. [x] Authorized RC8 freeze / Checkpoint B certification

## Trace

| Field | Value |
|--------|--------|
| Closed epic | [✅epic_rc8_itg_biot_savart_helicity](✅epic_rc8_itg_biot_savart_helicity/✅epic.plan.md) |
| Decision | [`Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json`](../../../Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json) |
| Package | [`Releases/v0.3.1/RC8/`](../../../Releases/v0.3.1/RC8/) |
| Review | [Grok_Release-Candidate-8-Review_20261217-1347.md](../Grok_Release-Candidate-8-Review_20261217-1347.md) |

Historical PLAN_ONLY inventory, dependency graph, and acceptance gates are preserved in the closed unified epic and RC8 Story ledgers under `Integration/RC8_Story*.md`. This file is retained as the original PLAN_ONLY sketch with completion checkoffs only.
