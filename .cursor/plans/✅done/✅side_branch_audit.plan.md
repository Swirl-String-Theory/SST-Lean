---
name: "Side branch audit"
overview: "Audit van drie SST-Lean side-trees: twee zijn al in main of historisch; alleen RC8-Story11 had uncommitted release-policy werk. Salvaged onto main; alle drie trees opgeruimd."
todos:
  - id: "confirm-salvage"
    content: "Owner-keuze: policy/ledger salvage naar main, of alleen opruimen van de drie trees"
    status: completed
  - id: "salvage-policy"
    content: "Port release_policy + policies + schemas + deferred ledger; her-hook in huidige release_publish (niet worktree overwrite)"
    status: completed
  - id: "prune-trees"
    content: "Prune broken euler worktree; verwijder/archiveer RC62 extract en RC8-Story11 na salvage"
    status: completed
isProject: false
---

# Audit: drie SST-Lean side-trees vs main

`main` stond op `7b94dced` (RC10 electron-closure). Geen van de drie trees miste Lean-theorema's. RC8-Story11 had uncommitted packaging/policy-werk; dat is gesalvaged. Alle drie side-trees zijn opgeruimd.

## Execution checklist

- [x] Owner chose salvage + cleanup of all three trees
- [x] Port policy/ledger/schemas and re-hook into current packaging
- [x] Prune/remove the three side trees

## 1. `SST-Lean-euler-vortex-literature` — genegeerd + opgeruimd

- Kapotte git worktree (`W:`-pad ontbrak; `prunable`).
- Branch `codex/euler-vortex-literature` @ `9d367c2d`.
- Lean-inhoud stond al byte-identiek op main.
- **Actie gedaan:** worktree pruned; directory verwijderd.

## 2. `SST-Lean-RC62-SOURCE-extract` — genegeerd + opgeruimd

- Orphan-uitpak van `Releases/v0.3.1/RC6.2/..._SOURCE.zip` (225/225 identiek).
- **Actie gedaan:** directory verwijderd.

## 3. `SST-Lean-RC8-Story11` — policy gesalvaged + opgeruimd

- Detached `784d0100` was ancestor van main; geen unieke Lean-modules.
- Published `Integration/ReleaseCandidates/RC8.json` niet overschreven.

### Gesalvaged naar main

- `Verification/release_policy.py`
- `Integration/ReleasePolicies/v0.3.x.json` + `v0.4.0.json`
- `Integration/ReleaseSchemas/RELEASE_POLICY.schema.json` + `ACCEPTANCE.schema.json`
- `Integration/Decisions/RELEASE_POLICY_MIGRATION_FORMAL_RESEARCH.json`
- `Integration/Decisions/RC8_FORMAL_RESEARCH_RELEASE_AUTHORIZATION.json` (met salvage-note)
- `Integration/RC8_v0.4.0_DeferredValidationLedger.json`
- Hooks in huidige `release_pipeline.py` / `export_release.py` / `release_publish.py`
- Optional formal-qual fields in EXPORT_INDEX / RELEASE_METADATA schemas
- Docs in `Integration/RELEASE_PACKAGING_STANDARD.md`
- Policy unit tests in `Verification/test_release_packaging.py` (18 tests OK)

### Salvage notes

- `POLICY_PACKAGING_FILES` apart van `REQUIRED_SOURCE` zodat historische SOURCE-zips blijven verifiëren.
- Geen wholesale overwrite van `release_publish.py`.
- Worktree directory verwijderd na salvage.

## Conclusie

Geen missende wiskunde. FORMAL_RESEARCH policy/ledger staat nu op main; de drie side-trees zijn weg.
