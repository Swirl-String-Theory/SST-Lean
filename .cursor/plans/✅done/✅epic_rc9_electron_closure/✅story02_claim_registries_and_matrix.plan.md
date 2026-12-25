---
name: Story 02 Claim Registries Matrix
overview: Skeleton Formal/Physical claim registries and theorem-to-derivation matrix with rows through T080 mapping D0–D9, TC, ITG, Workbench.
todos:
  - id: matrix-columns
    content: Freeze §31 fourteen-column matrix header
    status: completed
  - id: rows-t054-t080
    content: Ensure matrix rows exist for T054–T080 plus D/TC overlays
    status: completed
isProject: true
---

# Story 2 — Claim registries and theorem-to-derivation matrix

Parent: [✅epic.plan.md](✅epic.plan.md). Maps addendum §31.

## Goal

Define skeletons for:

- Formal Claim Registry
- Physical Claim Registry
- Theorem-to-Derivation Dependency Matrix (rows through **T080**)

Planning-only: schemas and row lists; fill evidence only when later stories execute.

## Target / Refs

- [electron_closure.plan.md](../../electron_closure.plan.md) §§1–6, §9
- Epic continuum T054–T080
- Gates D0–D9, TC00–TC10, L01–L11
- Workbench catalog (SST-Workbench) referenced, not modified here

## T-IDs covered

**T054–T080** matrix rows; plus overlay rows for D0–D9 / TC / L-lemmas.

## Matrix columns (§31)

1. Actuele registry-status  
2. Historische roadmapreferentie  
3. Exacte mathematische claim  
4. Minimale hypotheses  
5. Formele prerequisites  
6. Fysische prerequisites  
7. Beschikbare bewijzen  
8. Ontbrekende bewijzen  
9. Numerieke validatievereisten  
10. Onafhankelijkheidsvoorwaarden  
11. Falsificatiecriteria  
12. Deliverables  
13. Downstream-afhankelijkheden  
14. Eerstvolgende beslissende taak  

## Work

- [x] Draft CSV/MD header for `THEOREM_TO_DERIVATION_MATRIX` (artifact path reserved under `Integration/` on EXECUTE)
- [x] Seed one stub row per T054–T080 pointing at owning story
- [x] Separate formal vs physical claim registries so geometry PASS ≠ physical PASS
- [x] Cross-link D1.0 / D1a–D1d / TC00–TC10 / ITG evidence

## Acceptance

- Matrix design covers **through T080**
- No claim marked physically validated in PLAN_ONLY
- Prevents re-scheduling already kernel-checked T054–T059 endpoints as greenfield

## Non-goals

- Filling complete evidence cells for unexecuted Workbench/Lean work
- Registry allocation

## Trace

| Field | Value |
|--------|--------|
| Status | COMPLETE |
| Commit | see git log /  |
