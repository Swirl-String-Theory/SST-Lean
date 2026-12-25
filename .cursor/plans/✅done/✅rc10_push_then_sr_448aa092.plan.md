---
name: RC10 push then SR
overview: Eerst RC10-werk + README claims T001–T080 (eerlijke statuslagen) committen en naar GitHub pushen; daarna SR Story S0 (hand-rolled Lorentz op ℝ⁴) zonder CURRENT-promotie.
todos:
  - id: readme-t001-t080
    content: Extend README through T080 with status layers (T001–T059 proved families; T060 ledger; T061–T080 CONTRACT_COMPLETE) + RC10 snapshot
    status: completed
  - id: commit-rc10-tree
    content: Stage RC10 Lean/Integration/Releases/plans/README; exclude _prepare scratch; commit
    status: completed
  - id: push-origin-main
    content: Push main to origin (no force); verify RC10 + README through T080 on GitHub
    status: completed
  - id: sr-s0-epic-plan
    content: Author .cursor/plans/epic_sr_story_s0 epic + Story S0 plan after push
    status: completed
  - id: sr-s0-lean
    content: Implement SST/Relativity Minkowski/Lorentz S0 theorems, SST.lean import, registry entries; build gate
    status: completed
isProject: false
---

# RC10 publish, then SR Story S0

## Order (fixed)

1. Update [README.md](../../../README.md) so claims run **through T080** with honest status layers.
2. Commit + push RC10-related tree to `origin/main`.
3. Only then start **SR Story S0** (option 2 from the RC10 review).

Madelung spacetime port stays deferred. No CURRENT advance; RC10 stays the honest broken package.

```mermaid
flowchart LR
  readme[README T001-T080]
  commit[Commit RC10 tree]
  push[Push origin/main]
  sr[SR Story S0 Lean]
  readme --> commit --> push --> sr
```

## Work

- [x] Story A — README Formal foundations T001–T059 + Electron Closure roadmap T060–T080 + RC10 release snapshot
- [x] Story B — Commit RC10 tree (`de1e438e`) and push `origin/main`
- [x] Story C — SR Story S0 epic under `.cursor/plans/✅done/✅epic_sr_story_s0/`
- [x] Story C — `SST/Relativity/Minkowski.lean`, `SST_T081`, `lake build` PASS, Python S0 tests PASS (`a60da9ab` / Trace `8c443c1e`)

## Trace

- RC10 publish + README through T080: `de1e438e`
- SST_T081 Minkowski SR Story S0: `a60da9ab`
- SR epic Trace SHA update: `8c443c1e`
- SR epic archive: [`.cursor/plans/✅done/✅epic_sr_story_s0/✅epic.plan.md`](✅epic_sr_story_s0/✅epic.plan.md)

---

## Story A — README: claims and theorems through T080

[README.md](../../../README.md) Formal foundations currently stops at **SST_T033**. Live [THEOREM_REGISTRY.json](../../../THEOREM_REGISTRY.json) has **59 families** (`SST_T001`–`SST_T059`), all `PROOF_DECLARED`. Historical roadmap endpoint is **T080**; RC9 wrote **CONTRACT_COMPLETE** contracts for T061–T080 without allocating them into the live registry ([Integration/THEOREM_REGISTRY_RECONCILIATION.json](../../../Integration/THEOREM_REGISTRY_RECONCILIATION.json), [Integration/RC9_CONTRACT_INVENTORY.json](../../../Integration/RC9_CONTRACT_INVENTORY.json)).

**Do — two sections, never mixed without labels:**

### A1. Formal foundations (Lean registry) — T001–T059

- [x] Extend Formal foundations bullets through **SST_T059**, one line each, same house style (short scope + Lean link when a primary module exists).
- [x] Group lightly by era: T034–T035 remainders; T036 Ruban; T037–T045 Route B; T046–T053 twisted-core / internal; T054–T059 torus / ITG / moments.
- [x] Under the T056 / torus self-linking line, call out RC10 odd-q `SL_m = m − pq` / `H = Γ²(m − pq)` and that **even-q NT remains open**.
- [x] Source of truth: each family’s `scope` in [THEOREM_REGISTRY.json](../../../THEOREM_REGISTRY.json), plus RC10 modules imported from [SST.lean](../../../SST.lean) (`TorusSelfLinkingIncrement`, `BiotSavartKineticEnergy`, `BiotSavartMoments`).

### A2. Electron Closure roadmap claims — T060–T080 (not registry proofs)

- [x] Add clearly titled subsection **Electron Closure roadmap claims (T060–T080)** with per-ID bullets and honest status badges (`research_ledger` / `CONTRACT_COMPLETE` · `unallocated_candidate`).
- [x] Short **Release snapshot**: `v0.3.1-RC10` `BROKEN_CERTIFICATION_INCOMPLETE` / `final_certificate: NOT_ISSUED`; CURRENT remains `v0.3.1-RC6.5.2`.
- [x] Do **not** promote T060–T080 into [THEOREM_REGISTRY.json](../../../THEOREM_REGISTRY.json) in this publish step.

---

## Story B — Commit and push RC10 to GitHub

- [x] Stage RC10 Lean / Integration / Releases / plans / README (exclude `_prepare_*` scratch).
- [x] Commit: `de1e438e` — Publish RC10 package and README claims through T080.
- [x] Push `origin/main` (no force); verify remote has RC10 + README through T080.

---

## Story C — SR Story S0 (after push)

- [x] Epic + story plans authored and archived under `.cursor/plans/✅done/✅epic_sr_story_s0/`.
- [x] `SST/Relativity/Minkowski.lean` (Minkowski form on `Fin 4 → ℝ`, boosts, light-cone, γ-identity, collinear composition).
- [x] Import from [SST.lean](../../../SST.lean); register **SST_T081** (no T060–T080 allocation).
- [x] README Formal foundations bullet for T081.
- [x] Verify: `lake build SST.Relativity.Minkowski` PASS; `Verification/test_minkowski_sr_s0.py` 5/5 PASS.
- [x] Commits `a60da9ab` + Trace `8c443c1e` pushed to `origin/main`.

---

## Out of scope

- Madelung `QuantumBridge` port.
- leanchecker cache repair / RC10 recertify / CURRENT promotion.
- Zenodo mint/push.
- Inventing PASS for G7–G9.
