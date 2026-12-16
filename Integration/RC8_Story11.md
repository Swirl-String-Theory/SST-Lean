# RC8 Story 11 · Checkpoint B certification + series package

**Date:** 2026-12-16  
**Decision:** `KEEP_VERIFIED` · `RC8 EXECUTE`  
**Release allocation:** `ALLOCATED_SERIES_PACKAGE`  
**Series package:** [`Releases/v0.3.1/RC8/`](../Releases/v0.3.1/RC8/) · [`Releases/v0.3.1/RC8.zip`](../Releases/v0.3.1/RC8.zip)  
**Candidate record:** [`Integration/ReleaseCandidates/RC8.json`](ReleaseCandidates/RC8.json)  
**Scientific status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED=false` · `WORKING_BASELINE_ACCEPTED=false`  
**CURRENT_RELEASE:** unchanged `v0.3.1-RC6.5.2`  
**Receipt:** `.lake/release-runs/rc8-story11-20261216/CHECKPOINT_B_RECEIPT.json`  
**Seal:** `.lake/release-runs/rc8-story11-20261216/CHECKPOINT_B_SEAL.json`  
**Receipt SHA-256:** `4cda541d41cad31b99f852c12a29e5dfd43e9e7948881b2be5c8fe7e6abeb07e`

## Scope verification

| Check | Result |
|---|---|
| Story 6 decision ledger | `Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json` |
| Parent RC7 SOURCE archive SHA-256 | `e355aaeb919a742ae7a741f9b61014b6e43cb4497347a25bea00d7eb30e3f64e` (match) |
| Parent RC7 SOURCE fingerprint | `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303` |
| Checkpoint A overlay fingerprint | `7669798d3f4781853c10ac46ac5afa63ced4bf1a2f646ad9f9ace94e7a4ac636` |
| KEEP_VERIFIED ITG Lean LF match vs Checkpoint A | PASS (preflight + freeze assert) |
| Accepted series pointer observed | `v0.3.1-RC6.5.2` (unchanged; SHA-256 `b1f5082147c6c8993fe3a4486e01013b601292abedababa2ae508ae2a696ebce`) |
| Immutable RC7 COMPLETE SHA-256 | `66d585fc77f6980bf1337c1b1aa0cc71e1fb74f0bb8f51fbcd5de0f1dbbdd157` (match) |

Parent-SOURCE delta classes follow `PARENT_SCOPE_PREFLIGHT.json`: authorized release-scope mathematics (Stories 7–10), KEEP_VERIFIED inherited ITG research (exact overlay bytes retained), packaging/provenance docs, and no unexpected out-of-scope Lean additions without review.

## Freeze

Frozen read-only commit: `784d0100d29bc16bc288e72cb34bf5a71b54acc0` (Story 10).

| Artifact | Path / digest |
|---|---|
| Scope | `.lake/release-runs/rc8-story11-20261216/RC8_CHECKPOINT_B_SCOPE.json` |
| SOURCE zip | `.lake/release-runs/rc8-story11-20261216/RC8_CHECKPOINT_B_SOURCE.zip` (`56e0899e…`) |
| Delta zip | `.lake/release-runs/rc8-story11-20261216/RC8_CHECKPOINT_B_DELTA.zip` (`c551a9e6…`) |
| Checkpoint B SOURCE fingerprint | `8ed26bc877bcdd4a46b7d7895ed19269fdbebd1cf91358b8cc97c58c9959e84d` |
| Mathematical fingerprint | `d2775cc753a7248293c92df3501edbcf431022a00a2e996b1aa298fa5795080e` |

## Platform certification

| Platform | Status | Certificate SHA-256 |
|---|---|---|
| Windows | PASS | `d0aeeb1e1c8e06aefa97cca81689789b47753dff182e7a78cffb234d87f0ea64` |
| Linux (WSL) | PASS | `45e665a4891c114969cd491e18b9bbf66c690b884a5fcf5648d12c7d1d398b49` |
| GPU | `NOT_RUN` | — |
| G7–G9 | `NOT_RUN` | — |

Dual-platform agreement: identical `gates`, `theorems`, `kernel_modules`, `local_sha256_lf`, and `formal_integrity_counts`. Observed: 59 theorem IDs, 107 kernel modules, 1630 declarations, 0 UNCLASSIFIED, 161 Python tests, 260 bound certificate inputs.

## Series package (epic closure)

Owner authorized packaging of `v0.3.1-RC8` into the series tree for RC8 epic closure / RC9 handoff. Component archives are **byte-identical** to Checkpoint B research zips; only outer filenames and packaging sidecars use the allocated `v0.3.1-RC8` identity.

| Kind | Series archive SHA-256 |
|---|---|
| SOURCE | `09e8abccccf98f8e7f99e3d8b7dad394008c4b452a806e10c09eeae54da0bdf7` |
| CERTIFICATION_EVIDENCE | `f057aaed785fe4b0bcaba5aeb3cf508519292be911eedc886bb8b8c52e4c3c18` |
| NUMERICAL_EVIDENCE | `7d995f7b8d33b10057c266454f530284df520bf60df9e490c6f7d0812cb5ec53` |
| REVIEW | `3d2045a258943efa9afaab0715f8599caa601a113b0a1130083b60576099eb2d` |
| COMPLETE | `8f4077d6520f775e15ff6f32fb5c15d6f5b89ba79a968852db0a02c8d7e33a75` |
| Convenience bundle `RC8.zip` | `39f64ea2e23df3a44e1ee49c337f0ef404a335324222f99a178ac6216c3f4991` |

Official `build_numerical` PASS for hopf, ruban, ruban_story1, ruban_reach, ruban_tubular, ruban_finite_core, rc8_finite_core. Isolated Python regressions: 161 (SOURCE) / 161 (REVIEW).

## What this is / is not

- **Is:** allocated RC8 series package under `Releases/v0.3.1/` for epic closure and RC9 start.
- **Is not:** `WORKING_BASELINE_ACCEPTED` pointer advance; `CURRENT_RELEASE.json` remains `v0.3.1-RC6.5.2`.
- **Is not:** physical qualification (`RELEASE_QUALIFIED` stays false).
- Independent scientific review and a later “echte release” / baseline promotion remain separate owner authorizations.
