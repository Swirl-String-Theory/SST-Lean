---
name: SST-Lean T001-T011 PDF Report
overview: Add `.tmp.driveupload/` to `SST-Lean/.gitignore`, create a backwards-compatible non-destructive `app_07-v0.2.2` sibling of `app_07-v0.2.1` with an `sst_lean_foundations` plugin and dedicated Lean T001-T011 visualizers, and render the SST-Lean T001-T011 PDF evidence report.
todos:
  - id: gitignore-update
    content: Add .tmp.driveupload/ to C:\workspace\projects\SST-Lean\.gitignore and verify git status
    status: completed
  - id: scaffold-v022
    content: Create non-destructive sibling copy app_07-v0.2.2 from app_07-v0.2.1 and update version metadata
    status: completed
  - id: sst-lean-plugin
    content: Implement app07/plugins/sst_lean.py and extend report_contract_v1.schema.json with sst_lean_foundations plugin enum
    status: completed
  - id: render-capabilities
    content: Add SST-Lean LaTeX sections and matplotlib figures (declarations bar chart + theorem dependency DAG) to app07/api.py
    status: completed
  - id: cli-gui-wiring
    content: Wire from-sst-lean in app07/cli.py, GUI mode in app07/gui.py, and run_sst_lean_report.cmd
    status: completed
  - id: unit-tests
    content: Add tests/test_sst_lean_report_v022.py and run all v0.2.0/v0.2.1/v0.2.2 tests to confirm backwards compatibility
    status: completed
  - id: render-pdf
    content: Generate and render the SST-Lean T001-T011 PDF report into app_07-v0.2.2-outputs and verify outputs
    status: completed
isProject: false
---

# SST-Lean T001-T011 PDF Report & `app_07-v0.2.2`

## 1. Update `SST-Lean/.gitignore`
- Add `.tmp.driveupload/` to [C:\workspace\projects\SST-Lean\.gitignore](C:\workspace\projects\SST-Lean\.gitignore) so the temporary upload cache is ignored by Git.
- Verify with `git status` that `.tmp.driveupload/` no longer appears as untracked.

## 2. Create Non-Destructive Sibling `app_07-v0.2.2`
- Leave [app_07-v0.2.1](C:\workspace\projects\SST-Workbench\05_apps\app_07_PDF_Diagnozer_Analyser_Visualizer\app_07-v0.2.1) completely untouched.
- Create sibling directory [app_07-v0.2.2](C:\workspace\projects\SST-Workbench\05_apps\app_07_PDF_Diagnozer_Analyser_Visualizer\app_07-v0.2.2) from `app_07-v0.2.1` (excluding `__pycache__` and `.pytest_cache`).
- Update `project.json`, `RELEASE_MANIFEST.json`, `CHANGELOG.md`, and add `README_SST_LEAN_v0.2.2.md`.
- Keep all existing plugins (`euler3d`, `a081`, `formal_lean`), CLI flags, GUI modes, and `report_contract_v1` contracts 100% backwards-compatible.

## 3. Add `sst_lean` Plugin (`sst_lean_foundations`)
The existing [app07/plugins/formal_lean.py](C:\workspace\projects\SST-Workbench\05_apps\app_07_PDF_Diagnozer_Analyser_Visualizer\app_07-v0.2.1\app07\plugins\formal_lean.py) is tailored to `FV01`–`FV02C2` (`SSTFormal.` prefix and passive-clock Euler narrative). Add a dedicated, read-only adapter:

- **Schema:** Add `"sst_lean_foundations"` to the `family.plugin` enum in `app07/schemas/report_contract_v1.schema.json` (strictly additive).
- **Plugin:** `app07/plugins/sst_lean.py`
  - Reads authoritative `SST-Lean` files from `C:\workspace\projects\SST-Lean` without executing Lean or promoting conditional theorems to physical claims:
    - [THEOREM_REGISTRY.json](C:\workspace\projects\SST-Lean\THEOREM_REGISTRY.json) (`SST_T001`–`SST_T011`, statuses, declarations, scopes, assumptions, Canon locators, `related_theorems`)
    - [CANON_MAPPING.json](C:\workspace\projects\SST-Lean\CANON_MAPPING.json) and [Integration/ElectronMassDependencies.json](C:\workspace\projects\SST-Lean\Integration\ElectronMassDependencies.json)
    - [VALIDATION.md](C:\workspace\projects\SST-Lean\VALIDATION.md), [ROADMAP.md](C:\workspace\projects\SST-Lean\ROADMAP.md), `lean-toolchain`, and `lake-manifest.json`
  - Computes local SHA-256 hashes of all inspected files and records the local Git `HEAD` commit & branch.
  - Emits one `runs` entry per theorem family (`SST_T001`–`SST_T011`) and `gates` entries for `G0`–`G9` (`PASS` for G0–G4, G6; `UNRESOLVED` for G5; `NOT_EXECUTED` for G7–G9).

## 4. New Render Capabilities in `app07/api.py`
Add plugin-specific rendering for `sst_lean_foundations` (leaving `euler3d`, `a081`, and `sst_formal_lean` rendering unchanged):

- **New figures (matplotlib, saved into `figures/` and embedded in `report.pdf`):**
  - `theorem_declarations.png`: horizontal bar chart of verified Lean declarations per theorem family (`SST_T001`–`SST_T011`), color-coded by status (`PROVEN` vs `CONDITIONAL`), with total count annotation.
  - `theorem_dependency_dag.png`: layered dependency diagram derived directly from `related_theorems` in `THEOREM_REGISTRY.json`, showing how `SST_T001` (SI dimensions/provenance) feeds the kinematic/clock chain (`T002`–`T005`), the electron-closure chain (`T006`–`T008`), and the Euler/vorticity/linking chain (`T009`–`T011`).
  - Existing `gates.png` chart showing the `G0`–`G9` certification gate breakdown.
- **New LaTeX report sections (`render_sst_lean_sections`):**
  - Repository, Lean/Mathlib toolchain, Git `HEAD`, and SHA-256 evidence table.
  - Executive matrix of `SST_T001`–`SST_T011` (ID, status, declaration count, related theorems, Canon tags).
  - Theorem-by-theorem subsections (`SST_T001` through `SST_T011`): mathematical/physical scope, explicit assumptions, exact Lean declaration names, Canon locators, and validation highlights from `VALIDATION.md`.
  - Electron-mass provenance audit section (`G5`: the three declared target-dependent paths to `m_e` and the unresolved independent candidate inputs).
  - Epistemic boundary & open obligations (`ROADMAP.md`, `G7`–`G9`).

## 5. CLI, GUI, Tests & PDF Generation
- Wire `from-sst-lean --repo <path> --contract <path>` in `app07/cli.py`, add GUI mode in `app07/gui.py`, and add `run_sst_lean_report.cmd`.
- Add `tests/test_sst_lean_report_v022.py` covering contract generation, schema validation, T001–T011 completeness, gate statuses G0–G9, new figure generation, and `.tex` rendering.
- Run the entire test suite (`test_diagnoser.py`, `test_report_contract_v020.py`, `test_formal_lean_report_v021.py`, `test_sst_lean_report_v022.py`) to verify 100% backwards compatibility.
- Render the SST-Lean T001–T011 report into a fresh output folder under `C:\workspace\projects\SST-Workbench\05_apps\app_07_PDF_Diagnozer_Analyser_Visualizer\app_07-v0.2.2-outputs\` using `pdflatex` and verify `report.pdf`, `contract.pdf`, `figures/*.png`, `REPORT_RESULT.json`, and `MANIFEST_SHA256.txt`.
