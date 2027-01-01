---
name: RC9 Electron Closure Epic
overview: Fuse electron_closure.plan.md with the P1–P4 addendum into one RC9 epic spanning the full historical roadmap T054–T080 (not stopping at T060). Planning docs only until explicit RC9 EXECUTE; registry allocation remains gated per family.
todos:
  - id: epic-skeleton
    content: Create epic_rc9_electron_closure/epic.plan.md (RC9, full T054–T080 scope, mermaid, story index, Trace)
    status: completed
  - id: stories-p0
    content: Write Stories 0–2 (intake, registry reconciliation through T080, claim matrix)
    status: completed
  - id: stories-p1
    content: Write Stories 3–5 (ITG T054–T060 reconcile as Wave 1 only; RC8 bridge into T061–T062)
    status: completed
  - id: stories-p2
    content: Write Stories 6–13 covering candidates T061–T070 + D0–D5 + TC03–TC10
    status: completed
  - id: stories-p3-p4
    content: Write Stories 14–20 covering T071–T080 + D6–D9 + L01–L11 + P4 + RC9 gate
    status: completed
  - id: supersede-banners
    content: Banner-mark electron_closure.plan.md and T060-T080.plan.md; note RC9 full T054–T080 in VALIDATION
    status: completed
isProject: false
---

# RC9 · Electron Closure Epic (fused roadmap through T080)

## Goal

One clear **RC9** epic that merges:

- [`.cursor/plans/electron_closure.plan.md`](.cursor/plans/electron_closure.plan.md) (v0.2.1 D0–D9, TC00–TC10, L01–L11, circularity)
- The addendum §§24–35 (P0–P4, **full T054–T080**, claim/status distinctions, deliverables)
- Live facts from RC7/RC8 / [`VALIDATION.md`](VALIDATION.md) T054–T080 table / [`THEOREM_REGISTRY.json`](THEOREM_REGISTRY.json)

Pattern: same as [`epic_rc8/epic.plan.md`](.cursor/plans/epic_rc8/epic.plan.md) — thin epic index + one detailed story file each.

**Scope floor/ceiling:** roadmap coverage is **T054 through T080 inclusive**. P1 (T054–T060) is only the first wave (reconcile what RC8 already did). The epic does **not** stop at T060; P2/P3 carry **T061–T080** as in-scope Electron Closure work.

## Locked decisions

- **Series name:** RC9 (new; not yet in releases). Folder: `.cursor/plans/epic_rc9_electron_closure/`.
- **Status:** `PLAN_ONLY` until explicit owner `RC9 EXECUTE`. Scientific status remains `EXPLORATORY / NOT CERTIFIED`.
- **Full family continuum:** every historical family T054–T080 gets a home in a story (reconcile, research contract, or deferred-with-criteria). Endpoint of the epic roadmap is **T080 FalsifiablePredictions**, not T060.
- **Registry vs roadmap:** historical T054–T080 numbers are roadmap references. Writing the epic through T080 does **not** by itself allocate new `THEOREM_REGISTRY.json` IDs. T054–T059 are already registered; T060 remains supplementary diagnostics until separately authorized; T061–T080 enter the registry only when a later EXECUTE story proves/declares them (or reuses an existing family after overlap check).
- **No auto-implement** in the planning write; no Canon change, no commit/push, no production falsifier campaigns in this planning tranche.
- **Preserve sources:** keep `electron_closure.plan.md` and `T060-T080.plan.md` as historical inputs; epic supersedes them as the *active* schedule. Do not delete or shorten research content — move/map it into stories.
- **RC8 relationship:** RC8 Stories 9–11 stay the active SST-Lean math tranche for helicity. RC9 Story 5 inventories field results as prerequisites for **T061–T065**; prefer reuse of existing IDs (e.g. T015/T036) over duplicate families when overlap is exact. RC9 Lean/Workbench EXECUTE waits for owner gate; planning files may be written now.

## Epic file (overview only)

Create [`epic_rc9_electron_closure/epic.plan.md`](.cursor/plans/epic_rc9_electron_closure/epic.plan.md) with:

- Authority, status, KEEP_VERIFIED / RC8 parent pointers
- Status taxonomy (historical ID vs assigned ID vs declarations vs kernel-checked vs source-certified vs numerical vs physical vs unallocated)
- Explicit continuum table T054→T080 with wave ownership
- Dependency mermaid: P0 → P1 → P2 (T061–T070) → P3 (T071–T080); P4 deferred beyond Electron Closure
- Story index + Trace placeholders
- Guardrail: covering T061–T080 in stories ≠ silent registry allocation

```mermaid
flowchart TD
  P0[P0 registry and source integrity] --> P1[P1 T054-T060 ITG reconcile]
  P0 --> RC8inv[RC8 field inventory]
  RC8inv --> P2[P2 T061-T070 physical foundations]
  P1 --> P2
  P2 --> P3[P3 T071-T080 electron closure]
  P3 --> EndT080[T080 falsifiable predictions]
  EndT080 --> P4[P4 extended SST deferred]
  D0[D0 provenance TC] --> D1[D1 inertia]
  D0 --> D2[D2 scales]
  D0 --> D3[D3 causal]
  D0 --> D4[D4 action]
  D1 --> D5[D5 mass]
  D2 --> D5
  D4 --> D6[D6 spin]
  D2 --> D7[D7 EM]
  D5 --> D8[D8 moment]
  D6 --> D8
  D7 --> D8
  D5 --> D9[D9 joint blind]
  D8 --> D9
  D9 --> EndT080
```

## Story set (detailed files)

Each story: goals, Target/Refs, acceptance, stop rules, mapped EC sections / addendum §§, deliverables, explicit T-IDs covered, non-goals. One active story at a time when later executed.

### Wave P0 — integrity (enables full T054–T080 tracking)

| Story | File | Content |
|-------|------|--------|
| 0 | `story00_rc9_intake_preservation.plan.md` | §24/§34–35: inventory registry, Checkpoint A, Story 6, RC7/RC8; preservation audit; no status promotion |
| 1 | `story01_registry_reconciliation.plan.md` | Reconciliation for **entire** historical list T054–T080 vs live registry; mark registered / diagnostic / candidate-unallocated |
| 2 | `story02_claim_registries_and_matrix.plan.md` | Formal/Physical claim registries + matrix skeleton (§31) with **rows through T080** |

### Wave P1 — T054–T060 only as reconcile (not epic end)

| Story | File | Content |
|-------|------|--------|
| 3 | `story03_itg_t054_t059_reconcile.plan.md` | §§25.1–25.4 vs registered Lean; KEEP_VERIFIED; open T056 obligations; no reach transfer |
| 4 | `story04_t060_diagnostics_boundary.plan.md` | §25.5: T060 diagnostic boundary; historical IndependentElectronAnomaly name; **handoff into P2/P3 anomaly/EM work**, not a stop |
| 5 | `story05_rc8_field_foundations_bridge.plan.md` | §26: RC8 inventory → **feeds T061–T062** research contracts; reuse existing families when covered |

### Wave P2 — T061–T070 physical foundations (required continuum)

| Story | File | T-IDs | Content |
|-------|------|-------|--------|
| 6 | `story06_d0_provenance_tc00_tc02.plan.md` | (D0/TC) | EC §2–3, §9.1–9.5, TC00–TC02 |
| 7 | `story07_t061_t065_carrier_dynamics.plan.md` | **T061–T065** | §27.1–27.2 D1.0: vorticity, Biot–Savart reuse, twist transport, relative equilibrium, operational stability |
| 8 | `story08_t066_t068_independent_scales.plan.md` | **T066–T068** | §27.3 + EC D2: Γ, r_c, swirl speed |
| 9 | `story09_t069_inertial_mass.plan.md` | **T069** | EC §5 D1a–D1d + §27.4; Hessian; no m_e fit |
| 10 | `story10_d3_causal_propagation.plan.md` | (D3; feeds T068/T073) | EC D3 |
| 11 | `story11_d4_symplectic_action.plan.md` | (D4; feeds T063/T075) | EC D4 + named prerequisites without new IDs |
| 12 | `story12_t070_rest_energy.plan.md` | **T070** | EC D5 / §27.4 |
| 13 | `story13_trefoil_closure_tc03_tc10.plan.md` | (TC; supports D2/D4/D7/D9) | EC §9.6 TC03–TC10 |

### Wave P3 — T071–T080 full electron closure (required continuum)

| Story | File | T-IDs | Content |
|-------|------|-------|--------|
| 14 | `story14_t071_t074_em.plan.md` | **T071–T074** | §28.1 + EC D7 + L11 |
| 15 | `story15_t075_t077_spin.plan.md` | **T075–T077** | §28.2 + EC D6 |
| 16 | `story16_t078_magnetic_moment.plan.md` | **T078** | §28.3 + EC D8; uses T058–T060 evidence classes |
| 17 | `story17_t079_t080_joint_and_falsifiers.plan.md` | **T079–T080** | §28.4–28.5 + EC D9; epic roadmap endpoint |
| 18 | `story18_lean_l01_l11_candidates.plan.md` | (L01–L11) | EC §9.7; register only with separate authorization |

### Wave P4 — after T080 Electron Closure

| Story | File | Content |
|-------|------|--------|
| 19 | `story19_p4_extended_sst_deferred.plan.md` | §30 + §29; beyond Electron Closure; no theorem IDs |
| 20 | `story20_rc9_execute_gate.plan.md` | Owner EXECUTE; confirms stories cover **T054–T080**; allocation still per-family and explicit |

## What happens to existing plan files

- Banner on [`electron_closure.plan.md`](.cursor/plans/electron_closure.plan.md): superseded as active schedule by RC9 epic (through T080); content preserved.
- Banner on [`T060-T080.plan.md`](.cursor/plans/T060-T080.plan.md): same; emphasize P2/P3 absorb T061–T080.
- [`VALIDATION.md`](VALIDATION.md) T054–T080 note: historical roadmap under **RC9 full continuum**; not silent allocation.
- Do **not** create `THEOREM_REGISTRY` entries in the planning write; later EXECUTE stories may allocate **through T080** when authorized.

## Out of scope for this planning write

- Lean proofs, registry writes, Zenodo, commits/pushes
- Finishing RC8 Story 9–11 (stays under `epic_rc8`)
- ChatGPT Space page creation (§33) — optional human follow-up in epic Trace

## Acceptance for the planning tranche

- Epic + 21 story files under `.cursor/plans/epic_rc9_electron_closure/`
- **Every ID T054–T080** appears in at least one story’s Target/Refs
- P2/P3 stories are mandatory continuum, not optional appendixa
- Epic states RC9 PLAN_ONLY; registry allocation gated but **not capped at T060**
- Historical plans marked superseded-as-schedule, not deleted