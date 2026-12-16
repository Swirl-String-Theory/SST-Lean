# RC8 Story 6 · KEEP_VERIFIED scope gate and RC8 EXECUTE

**Owner decision:** `KEEP_VERIFIED`  
**Authorization:** `RC8 EXECUTE`  
**Decision date:** 2026-12-16  
**Decision ledger:** [Decisions/RC8_KEEP_VERIFIED_EXECUTE.json](Decisions/RC8_KEEP_VERIFIED_EXECUTE.json)  
**Prior research authorization:** [Decisions/ITG_POST_RC7_EXECUTE.json](Decisions/ITG_POST_RC7_EXECUTE.json) (`rc8_source_inclusion_decision` updated to `KEEP_VERIFIED`)

## Scope choice

Retain the exact Checkpoint A source-bound, kernel-verified ITG overlay
inside the later RC8 candidate. Immutable mathematical parent remains
`v0.3.1-RC7`. Do not restore a clean RC7-only tree (`ISOLATE_ITG` was not
selected). Do not apply historical research patches blindly. Open research
obligations remain open; they are not treated as PASS endpoints.

## Checkpoint A verification

Evidence directory:
`.lake/release-runs/rc8-story5-itg-overlay-20261216/`

| Check | Result |
|---|---|
| Receipt SHA-256 | `a8cbe9645f0c5278e8b316186b1b9d7b389a81530ad78db444bdb2d46258801c` (match) |
| Evidence ZIP SHA-256 | `1b0e6a5fd8d2b5b880635d1b6467691817f51d981818b0aa0a70dc8c9f5b5035` (seal) |
| Windows certificate SHA-256 | `605a219decf65c86b362d6c7d5e3718b9890cb57c087afa0950f5f082a094e20` (match) |
| Linux certificate SHA-256 | `cb9090b40edfa1ea099a55a791b02ec1932a8bfdd96c3a981ea8d3f31fa40eee` (match) |
| Windows / Linux `execution_status` | `PASS` / `PASS` |
| Parent SOURCE fingerprint | `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303` |
| Overlay source fingerprint | `7669798d3f4781853c10ac46ac5afa63ced4bf1a2f646ad9f9ace94e7a4ac636` |
| Mathematical fingerprint | `7061119aaf6a9b7e3063de7b19fda94fa3e2b2d552fdd842ebc1ca23b7a9e5a1` |
| Registry / declarations | 59 IDs · 1,471 declarations · 0 UNCLASSIFIED |
| Kernel-checked research families | T054–T059 |
| Axiom / formal integrity | allowlist path; `substantive_proofs` 921 |
| G0–G4, G6 | PASS |
| G5 dependency audits | executed (`audit_execution=PASS`; independence routes `UNRESOLVED` / `TARGET_DEPENDENT` as recorded) |
| G7–G9 / GPU | `NOT_RUN` |

## Retained vs open

Retained as verified overlay mathematics: recovered T036 endpoint; T054–T059
kernel-checked subset; T060 supplementary diagnostics evidence.

Explicitly open (not PASS): rotated-ribbon T056 obligations; T058 spin/EM
realization; T059 independent radius/physical response; T060 independent
provenance and G5 schema integration.

## Preserved controls

- All RC7 declarations and finite-core endpoints
- Route B KEEP decision
- Pinned Lean / Mathlib toolchain
- Immutable RC7 archives untouched
- Series pointer remains `v0.3.1-RC6.5.2` (observed; not advanced)
- `EXPLORATORY_NOT_CERTIFIED`
- `RELEASE_QUALIFIED: false`
- No release allocation

## Combined-source certification before Stories 7–11

Story 6 requires a fresh full certification of the live combined RC7 + verified
ITG worktree **before** new RC8 mathematical modules are introduced. Results
are recorded below after the run.

### Pre-cert live inventory note

Compared against Checkpoint A Windows `local_sha256_lf` (250 bound files).
Documentation / decision-ledger edits for Story 6 itself are expected extras
relative to the frozen overlay certificate inventory; mathematical Lean/source
identity against Checkpoint A is checked in the certification report and in
the Story 6 completion update below.

### Combined certification (Windows)

| Field | Value |
|---|---|
| Evidence dir | `.lake/release-runs/rc8-story6-keep-verified-20261216/windows/` |
| Status | `PASS` |
| Certificate SHA-256 | `39ce661aaa7fac5004ef01d6c9aa9a42a6b93493ca5061a3f12a5c8719c45f00` |
| Modules / declarations | 99 / 1,471 |
| UNCLASSIFIED | 0 |
| Theorem families | 58 declared / 58 kernel-checked |
| Bound inventory | 252 files (`local_sha256_lf` matches live) |
| Mathematical fingerprint (live bound Lean) | `b101fe698166e863cbef90a7f32e188ed26f85f51ac60ef5851e0aa71755ffac` |
| G0–G4, G6 | PASS |
| G5 audits | executed (`audit_execution=PASS`; independence `UNRESOLVED` / `TARGET_DEPENDENT`) |
| G7–G9 / GPU | `NOT_RUN` |
| Python regressions | 161 PASS |
| ITG supplementary tests | 17 PASS |

Live Lean files bound in Checkpoint A inventory had **0** mathematical hash mismatches
before Story 7. Story 6 decision/ledger extras relative to Checkpoint A’s 250-file
inventory are documentation and authorization records only.

## Next

Stories 7 → 11 under `RC8_KEEP_VERIFIED_EXECUTE` (P0, A1–A7, B1–B5, N,
Checkpoint B). Final release allocation still requires separate authorization.

## Combined-source verification through Story 8

On 2026-12-16 the exact Checkpoint A proof modules were reconstructed with
the authorized Story 7 P0 field certificate and Story 8 A1–A7 Biot–Savart
additions. All 75 retained Checkpoint A declarations were located in the new
certificates with the same axioms. The fresh WSL Ubuntu 24.04 run and Cursor's
Windows run agree on 255 normalized proof and verification inputs, 103 Lean
modules and 1,607 registered declarations. The Windows report additionally
bound one generated pytest cache README. Both runs passed 161 Python tests.
[Combined receipt](../.lake/release-runs/rc8-combined-through-story8-20261216/RC8_COMBINED_RECEIPT.json) ·
[Linux certificate](../.lake/release-runs/rc8-combined-through-story8-20261216/linux/CERTIFICATE.json)
