# RC9 Story 05 · RC8 field foundations bridge → T061–T062

**Issued:** 2026-12-17T00:20:34Z

## Inventory (authorized evidence)

| Item | Status | Evidence |
|---|---|---|
| RC7 finite-core vorticity | KEEP / certified research | `Releases/v0.3.1/RC7/`, T036/T047/T049 |
| P0 field certificate | PASS (Story 7) | `.lake/release-runs/rc8-story7-p0-20261216/` |
| Biot–Savart A1–A7 | PROOF_DECLARED under `SST_T015` | `Integration/RC8_Story8.md` |
| Helicity B1–B5 | PROOF_DECLARED (Story 9 complete) | `Integration/RC8_Story9.md` |
| Numerics N | PASS CPU lane (Story 10) | `Integration/RC8_Story10.md` |
| Checkpoint B / RC8 package | ALLOCATED_SERIES_PACKAGE | `Releases/v0.3.1/RC8/` |

## Overlap table (candidates → existing / GAP)

| Candidate | Claim sketch | Existing coverage | Decision |
|---|---|---|---|
| T061 EulerVorticityRealization | Finite-core vorticity field realization | RC7/T036 field machinery | **REUSE** — no new family unless a documented GAP appears |
| T062 FiniteCoreBiotSavart | Whole-space Biot–Savart velocity | `SST_T015` A1–A7 | **REUSE T015** — do not duplicate |
| T063–T065 prerequisites | Material twist / equilibrium / stability | Partial via ribbon/helicity | Contract in Story 07; allocate only on true GAP |

## Rule

No new theorem family when the mathematics correctly lives under an existing ID (especially T015 / T036).

## Constraints restated

- Immutable RC7 archives unchanged
- KEEP_VERIFIED ITG overlay retained
- CURRENT_RELEASE unchanged; RELEASE_QUALIFIED=false
