---
name: S05 Final G0-G6 certification, ledgers update, and Go/No-Go for Priorities 02-05
overview: Execute clean final G0-G6 certification and standalone kernel replay/axiom audit across all four Milestone 01 Lean modules, update ROADMAP.md, VALIDATION.md, and RC10_PROOF_OBLIGATION_QUEUE.json, write the Milestone 01 Go/No-Go decision document for Priorities 02-05, archive the completed epic under .cursor/plans/✅done/, and commit Story 05.
todos:
  - id: ledger-updates
    content: Update ROADMAP.md, VALIDATION.md, and Integration/RC10_PROOF_OBLIGATION_QUEUE.json with final Milestone 01 findings and SHA-256 digests
    status: pending
  - id: go-nogo-doc
    content: Write Integration/MILESTONE01_GO_NOGO_PRIORITIES_02_05.md translating Milestone 01 outcomes into concrete next actions for Priorities 02-05
    status: pending
  - id: final-certify-archive-commit
    content: Run clean final G0-G6 certify.py + full axiom/replay sweep, verify zero diff in SST/SST.lean/THEOREM_REGISTRY.json/Releases, check off and archive epic under .cursor/plans/✅done/, and commit Story 05
    status: pending
isProject: true
---

# Story 05 · Eindcertificering `G0–G6`, Ledgers & Go/No-Go voor Prioriteiten 02–05

[Epic](epic.plan.md) · Vereist Story 01–04

## Scope en epistemische grens

- Voert de afsluitende integrale verificatie uit over alle vier nieuwe Lean-modules, alle nieuwe Python-solvers en regressietests, en alle gegenereerde JSON/Markdown-bewijsartefacten.
- Houdt `SST/`, `SST.lean`, `THEOREM_REGISTRY.json` (`78` families / `2.226` declaraties), `Releases/` en `.cursor/plans/epic_extended_sst_t082_t097/` strikt ongewijzigd; rapporteert `G7`, `G8`, `G9`, Linux CI en GPU eerlijk als `NOT_RUN`.
- Vertaalt de gemeten uitkomst per kandidaat (`Fraenkel–Norbury ring`, `T(2,3) m=0/3/6`, `T(2,5)`, `T(3,4)`) zonder overstatement naar een datagedreven Go/No-Go-beslisdocument voor Prioriteiten 02–05.

## Werk en acceptatie

- [ ] Werk `ROADMAP.md`, `VALIDATION.md` en `Integration/RC10_PROOF_OBLIGATION_QUEUE.json` (`PO-S5-EU-01` en eventuele nieuwe traceerbare verplichtingen) bij met exacte hashes, testtellingen en eerlijke statuslabels.
- [ ] Schrijf `Integration/MILESTONE01_GO_NOGO_PRIORITIES_02_05.md` met:
  - Volledige vergelijkingstabel over alle kandidaten (ring, `T(2,3)` `m=0/3/6`, `T(2,5)`, `T(3,4)`): $R_\Sigma$, $R_{\mathrm{Lamb}}$, $R_{\mathrm{Helm}}$, $R_{\mathrm{Press}}$, $\|S\|_{\infty,\mathrm{op}}$, $\delta_{SE(3)}(T)$ en eindoordeel.
  - Concrete vervolgroutes per uitkomstklasse naar Prioriteit 02 (onafhankelijke geometrische selectie), Prioriteit 03 (Krein–Floquet / Lyapunov-stabiliteit), Prioriteit 04 (`D1` inertie-Hessiaan, Route B $\alpha$, spin/EM) en Prioriteit 05 (`T079–T080` / `G9`), inclusief eventueel benodigde GPU/Workbench-resolutiespecificatie.
- [ ] Draai een volledige, schone eindverificatie:
  - `lake env lean -DwarningAsError=true` + `leanchecker` + `#print axioms` op alle 4 nieuwe `Verification/*.lean`-modules.
  - Volledige `Verification/certify.py` `G0–G6 PASS` → `.lake/certification/milestone01-final-windows/CERTIFICATE.json`.
  - Controleer dat `git diff --stat -- SST/ SST.lean THEOREM_REGISTRY.json Releases/` leeg is.
- [ ] Werk alle checkoffs in dit story-plan en `epic.plan.md` bij, hernoem naar `✅story05_certify_docs_and_handoff.plan.md`, hernoem `epic.plan.md` → `✅epic.plan.md` en de epic-map naar `✅epic_constructive_euler_equilibrium`, verplaats onder `.cursor/plans/✅done/` en maak de afsluitende lokale commit (zonder push).

## Trace

- Nog niet gestart.
