# `.archive`

Versioned share packs and historical review bundles for SST-Lean.

## Policy

These project folders are **tracked in git** and must be included in commits when they change:

| Folder | Role |
|--------|------|
| `.archive/` | Review/share zips, manifests, and this README |
| `.cursor/` | Agent plans, rules, and workspace files |
| `.github/` | CI workflows and GitHub project config |
| `.idea/` | JetBrains/Lean project IDE config (respect local `.idea/.gitignore`) |

Do **not** treat them as disposable local-only directories. Agents and humans should stage updates here along with the related source change.

## What belongs here

- Named review packs such as `v0.3.1-RC2-t001-t053.zip` (+ `.sha256`)
- Older report-only or milestone zips that are still useful as provenance
- Short notes that explain what a pack contains

## What does **not** belong here

- Lake build products (`.lake/packages`, `.lake/build`, `.olean` / `.ilean`)
- Secrets, credentials, or machine-local caches
- Accidental Drive/upload temp trees (those live under `.tmp*` and stay untracked)

## Slim review packs

When building a share zip for independent review, prefer the exporter:

`python -B Verification/export_rc2_review_archive.py`

That pack includes source + a slim `.lake` (certification/config/logs) and excludes `.lake/packages` and `.lake/build`.
