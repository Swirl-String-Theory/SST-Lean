# ROADMAP_PRESERVATION_AUDIT — RC9 Story 00

**Status:** INTAKE_COMPLETE (research ledger)  
**Scientific status:** `EXPLORATORY_NOT_CERTIFIED`  
**RELEASE_QUALIFIED:** false  
**Date:** 2026-12-17  
**Parent intake:** `.lake/release-runs/rc9-story00-20261216/RC9_STORY00_INTAKE.md`  
**EXECUTE:** `Integration/Decisions/RC9_EXECUTE.json` (whole-epic)

This audit freezes how Electron Closure / addendum roadmap text maps onto live SST-Lean
evidence. It does **not** invent PASS, allocate families, or promote physical status.

## 1. Source identity and documents that must remain unshortened

| Document | Role | Digests / note |
|---|---|---|
| `.cursor/plans/electron_closure.plan.md` | Historical EC v0.2.1 contract (D0–D9, TC, L) | Keep full text; schedule superseded by RC9 epic |
| `.cursor/plans/T060-T080.plan.md` | Historical P2/P3 T061–T080 draft | Keep full text; absorbed by Stories 05–17 |
| `.cursor/plans/✅done/✅epic_rc9_electron_closure/` | Active epic + 21 story contracts | Keep all story plans |
| `.cursor/plans/✅done/✅epic_rc8_itg_biot_savart_helicity/` | Closed RC8 epic | KEEP |
| `THEOREM_REGISTRY.json` | Live families through `SST_T059` | Schema 3; 59 IDs |
| `VALIDATION.md` | Certification narrative | KEEP |
| `Integration/ITG_T054_T060_ProofSpec.md` | ITG proof obligations | KEEP |
| `Integration/RC8_Story*.md` / `RC8_Story4_T060.json` | RC8 research ledgers | KEEP |
| `Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json` | KEEP_VERIFIED overlay | KEEP |
| `Integration/Decisions/RC9_EXECUTE.json` | Whole-epic EXECUTE | KEEP |
| `Releases/v0.3.1/RC7/` | Immutable RC7 package | Verifier PASS (intake) |
| `Releases/v0.3.1/RC8/` + `RC8.zip` | Allocated RC8 series package | Research provenance verified; official `--verify-only` **OPEN** (index/manifest mismatch) |

Standalone addendum PDF section locators for §§24–35: `NOT_VERIFIED_HERE` (fused into epic prose).

## 2. Live registry baseline (T054–T080 scaffold)

| Band | Live status |
|---|---|
| `SST_T001`–`SST_T059` | Registered (59 families) |
| `SST_T054`–`SST_T059` | Registered ITG KEEP_VERIFIED subset |
| `SST_T060` | **Not** in registry — research ledger only (`Integration/RC8_Story4_T060.json`) |
| Historical T061–T080 | Unallocated candidates (Story 01 reconciliation rows) |

Declaration counts (Story 00 intake): T054=31, T055=14, T056=7, T057=14, T058=5, T059=3.

## 3. Bound fingerprints (authoritative paths)

See intake table in `RC9_STORY00_INTAKE.md` for exact SHA-256 values. Summary:

| Item | Fingerprint / SHA-256 |
|---|---|
| Closure / intake HEAD | `de863aa33640a39469f7ffe3afc965e428258c49` |
| CURRENT_RELEASE | `v0.3.1-RC6.5.2` / pointer `b1f50821…` |
| Checkpoint A overlay source | `7669798d…` |
| Checkpoint B research source | `8ed26bc8…` |
| Checkpoint B receipt | `4cda541d…` |
| RC8.zip | `39f64ea2…` |
| RC7 SOURCE archive | `e355aaeb…` / fingerprint `7a72bc8d…` |

RC8 Stories 7–11 certificates are recorded in the intake inventory (Windows/Linux where present). GPU and G7–G9 remain `NOT_RUN`.

## 4. Addendum §24 → story map (KEEP vs OPEN)

| Topic | KEEP | OPEN / next story |
|---|---|---|
| Registered ITG T054–T059 scopes | Exact Lean declarations under KEEP_VERIFIED | Story 03 reconcile map |
| T056 rotated-ribbon width / meridian / SL | Partial proofs retained | OPEN obligations → Story 03 |
| T060 diagnostics | Software ledger | No IndependentElectronAnomaly family; handoff Stories 04, 14, 16, 17 |
| T061–T062 field bridge | Reuse T015 / T036 / RC7–RC8 | Overlap before any allocation → Story 05 |
| D0–D9 / TC / L continuum | Contracts reserved | Stories 06–18 |
| T080 endpoint | Roadmap end of Electron Closure | Story 17 |
| P4 extended SST | Deferred | Story 19 |
| EXECUTE / close-out | Opening recorded | Story 20 close-out after 00–19 |

## 5. Addendum §§34–35 continuum (D / TC / L)

| Block | Owning stories | Status at intake |
|---|---|---|
| D0 provenance + TC00–TC02 | 06 | Research contract pending |
| T061–T065 carrier dynamics | 07 | Unallocated candidates |
| T066–T068 independent scales | 08 | Unallocated candidates |
| T069 inertial mass / D1 | 09 | Unallocated; Workbench lanes `NOT_RUN` |
| D3 causal | 10 | Contract pending |
| D4 symplectic action | 11 | Contract pending |
| T070 rest energy / D5 | 12 | Blocked on D1–D3 readiness |
| TC03–TC10 | 13 | Workbench `NOT_RUN` |
| T071–T074 / D7 EM | 14 | Unallocated candidates |
| T075–T077 / D6 spin | 15 | Unallocated candidates |
| T078 / D8 moment | 16 | Unallocated; not from T059/T060 alone |
| T079–T080 / D9 joint | 17 | Epic endpoint contracts |
| L01–L11 | 18 | Candidate tracking; no silent proofs |
| P4 deferred | 19 | No new IDs |

## 6. Official RC8 directory verification (OPEN)

Exporter `--verify-only` on `Releases/v0.3.1/RC8` remains **OPEN**: allocated index lacks `manifest_sha256` on archive records; embedded identities still carry Checkpoint-B packaging provenance. Research SHA-256 agreement with Checkpoint B is PASS. Do not invent exporter PASS.

## 7. Acceptance checklist (Story 00)

- [x] Written inventory of paths and fingerprints (or `NOT_VERIFIED_HERE`)
- [x] No registry / Canon / certification status promotion in this story
- [x] Explicit unshortened-document list (§1)
- [x] Preservation outline delivered as this file
