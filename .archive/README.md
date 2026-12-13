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

- Named review packs such as `v0.3.1-RC3-t001-t053.zip` (+ `.sha256`)
- Older report-only or milestone zips (including RC2) kept as provenance
- Short notes that explain what a pack contains

## What does **not** belong here

- Lake build products (`.lake/packages`, `.lake/build`, `.olean` / `.ilean`)
- Secrets, credentials, or machine-local caches
- Accidental Drive/upload temp trees (those live under `.tmp*` and stay untracked)

## Slim review packs

Current independent-review share pack:

```text
python -B Verification/export_rc3_review_archive.py
```

Output: `v0.3.1-RC3-t001-t053.zip` (+ `.sha256`).

Contents: visible source + `.github` + slim `.lake` (certification/config/logs). Excludes `.lake/packages`, `.lake/build`, and other `.*` folders (`.cursor`, `.idea`, `.archive`, …).

Historical RC2 exporter (kept for provenance): `Verification/export_rc2_review_archive.py`.

## RC4 packaging (v0.3.1-RC4, T012 Hopf)

- `claude-artifacts-rc4-t012/` keeps the unmodified Claude source evidence (`HopfCore.lean`, `GaussDegreeWitness.lean`, `hopf_gauss_map_check.py`) and its README. These files are not `KERNEL_CHECKED`. The integrated modules live under `SST/Vorticity/`.
- After a passing `rc4-t012-hopf-final.json`, `python -B Verification/export_rc4.py --out-dir <new dir>` writes `SST-Lean_v0.3.1-RC4_{SOURCE,CERTIFICATION_EVIDENCE,NUMERICAL_EVIDENCE}.zip`, `EXPORT_INDEX.json` and `RC4_ACCEPTANCE.json`. It refuses an existing output directory and never rewrites RC3 packs. The SOURCE archive includes the Claude artifact folder.
- RC3 packs and `export_rc3*.py` stay as frozen provenance.
