# RC7 preflight requirements

Baseline: `v0.3.1-RC6.5.2`  
Scientific status: `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false`

## Cleared for RC7 mathematical work

| Item | Status |
|---|---|
| RC6.5.2 COMPLETE / SOURCE / fingerprint match | PASS (RC7-P0 audit) |
| Story 3 B5 smooth tubular diffeomorphism | ACCEPTED |
| Story 4 campaign summary through RC6.5.2 | Complete |
| Route B publication blocker | **RESOLVED — KEEP** ([Decisions/ROUTE_B_INTEGRATION_KEEP.json](Decisions/ROUTE_B_INTEGRATION_KEEP.json)) |
| Route B expansion in RC7 | **Forbidden** |
| Preserve T038–T040 Lean / registry / evidence | Required unchanged |

## Remaining RC7 blockers / open work

1. **RC7-P1:** **ACCEPTED** — ledger `Integration/RC7_Story1.json`.
2. **RC7-P2:** **DONE** — normalized integral `chi_arc` in
   `Verification/rc65_ruban_tubular_numerical.py`; eleven gates green.
3. **RC7 Story 3 / V0–V2:** **ACCEPTED** — ledger `Integration/RC7_Story3.json`
   (geometry interface, smooth profile, actual `div_p W = 0`).
4. **RC7 Story 4 / V3–V5:** **ACCEPTED** — ledger `Integration/RC7_Story4.json`
   (Piola div identity, global extension, exact circulation `= Γ`).
5. **RC7 Story 5 / V6–V8:** **ACCEPTED** — ledger `Integration/RC7_Story5.json`
   (field lines, ribbon/linking, passive covariance, CPU suite + cert export;
   GPU `NOT_RUN`; `RELEASE_QUALIFIED: false`).
6. **Story 6 ITG research ledger:** **LOCKED PLAN_ONLY** —
   [RC7_Story6.json](RC7_Story6.json),
   [Decisions/ITG_PLAN_ONLY.json](Decisions/ITG_PLAN_ONLY.json),
   [RC7_ITG_ComplementaryLedger.json](RC7_ITG_ComplementaryLedger.json),
   [ITG_ResearchLedger.md](ITG_ResearchLedger.md).
   Not required for RC7 PASS. No ITG Lean/registry/tests until explicit
   `EXECUTE_TRANCHE`. `UNVERIFIED_RESEARCH_PATCH` (RC6.2 parent) not applied.
7. **Scientific / physical obligations (unchanged by KEEP):** continuum Route B,
   Biot–Savart, Euler PDE, helicity, stability, closure; G7–G9 NOT_RUN.

## Packaging rules for the next certified release

- Do **not** mint a release solely for the KEEP administrative record.
- Include `Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json` and provenance
  docs in the next properly certified RC7 (or later) SOURCE.
- Run parent-SOURCE delta classification per
  [RELEASE_PACKAGING_STANDARD.md](RELEASE_PACKAGING_STANDARD.md).
- No automatic Git commit / push from agent sessions unless explicitly requested.
