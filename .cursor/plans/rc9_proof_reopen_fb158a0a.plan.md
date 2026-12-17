---
name: RC10 Electron Closure Proof
overview: "RC10 op bevroren RC9: eerst volledige RC8 provenance/circulariteitsaudit (7 deliverables), daarna S1–S8 Lean+numeriek proof-stories. G7–G9 uitgesteld tot v0.4.0; geen auto-commits/push/release."
todos:
  - id: rc8-provenance-audit
    content: "RC8 provenance+circularity audit: 7 Integration deliverables; prioriteit UNRESOLVED→TD→MIXED→NOT_ASSESSED→N/A; T007/T024/T033/T037/T015/T036/T054–T059"
    status: completed
  - id: freeze-rc9-baseline
    content: RC9 als CONTRACT_BASELINE_ONLY labelen (✅ blijft); Trace + VALIDATION annoteren
    status: pending
  - id: scaffold-rc10-epic
    content: Nieuwe map epic_rc10_electron_closure_proof/ met epic + S0–S8; S0 = audit intake
    status: completed
  - id: rc10-decision-record
    content: Integration/Decisions/RC10_PLAN.json; no auto-commit/push/release; EXPLORATORY_NOT_CERTIFIED
    status: pending
  - id: story-plans-s1-s8
    content: S1–S8 Lean+numeriek stories uit audit roadmap + Grok A–F ranking
    status: pending
  - id: packaging-debt-intake
    content: Claude RC8 packaging debt in audit/S0 ledger — geen G7-PASS
    status: pending
isProject: false
---

# RC10 — Electron Closure (audit-first, dan proof)

## Owner decisions (vast)

- **1B:** Lean kernel-checked + reproduceerbare numeriek voor later proof-complete.
- **2B:** RC10 nieuw; RC9 bevroren CONTRACT_BASELINE_ONLY.
- **Eerste uitvoerbare werk:** volledige **RC8 provenance- en circulariteitsaudit** (dit document §Audit).
- **Status:** `EXPLORATORY_NOT_CERTIFIED`; `RELEASE_QUALIFIED=false`; CURRENT ongewijzigd.
- **G7–G9 / empirische cert:** uitgesteld tot **v0.4.0** — audit ≠ G7-PASS.
- **Git:** geen automatische commits/pushes; geen Lean/`sorry`/`admit`/nieuwe axioma’s; geen release-archiefwijzigingen.

## Fase 0 — RC8 provenance & circularity audit (EXECUTE-scope)

Behandel RC8 (`v0.3.1-RC8` Checkpoint B) als bevroren formeel geverifieerde research-baseline. Wijzig geen bestaande Lean-bewijzen of releasearchieven.

### Live registry counts (SST-Lean `THEOREM_REGISTRY.json`, 59 families)

- **UNRESOLVED (10):** T024, T028, T033, T035, T045, T049, T050, T051, T058, T059
- **TARGET_DEPENDENT (2):** T007, T037
- **MIXED (2):** T001, T003
- **NOT_ASSESSED (40):** o.a. T015, T036, …
- **NOT_APPLICABLE (5):** T008, T054, T055, T056, T057
- **T060:** research ledger / diagnostiek — geen geregistreerde theorem-familie

### Auditvolgorde

1. De 10 UNRESOLVED
2. De 2 TARGET_DEPENDENT
3. De 2 MIXED
4. De 40 NOT_ASSESSED
5. Toets of de 5 N/A gerechtvaardigd zijn

**Prioriteit binnen/naast die rijen:** T007, T024, T033, T037, T054–T059, T015 (Biot–Savart + heliciteit), T036 (finite-core).

### Scheiding (per theorem, aparte kolommen)

- Lean-formele bewijsstatus
- Mathematische bewijsinhoud
- Fysische toepasbaarheid
- Herkomst fysische invoerparameters
- Target-onafhankelijkheid
- Empirische validatie

Conditioneel ≠ automatisch circulair. Zuivere wiskundige identiteit zonder fysisch target ≠ open fysische verplichting.

### Dependency-trace (niet alleen directe constanten)

Afgeleide constanten, aliases, gekalibreerde geometrie, historische parameterselectie, modelselectie op doelwaarden, externe datasets, regularisatie, referentiegeometrie, retrospectieve blootstelling.

Bijzondere targets: α, m_e, e, g, a_e, a_0, r_e, λ_C, SST-kernradius, swirl-snelheid, kerndichtheid, circulatieschaal. SST-canonieke constanten **niet** automatisch als onafhankelijke fundamentele invoer.

### Provenance-statussen (voorgesteld)

`INDEPENDENT_VERIFIED` | `INDEPENDENT_CANDIDATE` | `TARGET_DEPENDENT` | `CALIBRATED` | `CONDITIONAL` | `MIXED` | `UNRESOLVED` | `NOT_APPLICABLE`

`INDEPENDENT_VERIFIED` alleen bij aantoonbare volledige onafhankelijkheid van het specifieke target. Afwezigheid van een pad ≠ onafhankelijkheid.

### Multi-target matrix

Per theorem-familie × fysisch target: direct / indirect / historische kalibratie / target-gebaseerde modelselectie / onbekend / N/A.

### Electron Closure hergebruik

Identificeer RC8-resultaten herbruikbaar zonder gekalibreerde elektrondata voor: massa/inertie, ladingsstroom/EM, spin/statistiek, μ, g, α, anomalie — i.h.b. exacte finite-core heliciteit, Biot–Savart, kinetische-energienorm. Geometrie ≠ Euler-stationariteit ≠ fysisch elektronenmodel.

### Deliverables (onder `Integration/`)

- `RC8_PROVENANCE_AUDIT.md`
- `RC8_THEOREM_PROVENANCE_MATRIX.csv`
- `RC8_PROVENANCE_REGISTRY_PROPOSED.json`
- `RC8_MULTI_TARGET_DEPENDENCY_GRAPH.json`
- `RC8_CIRCULARITY_FINDINGS.md`
- `RC9_INDEPENDENT_DERIVATION_ROADMAP.md` (roadmap-naam; uitvoering onder RC10-tranche)
- `RC8_OPEN_PROOF_OBLIGATIONS.json`

Per bevinding: bronbestanden, theorem-namen, definities, dependency-ketens; bij onvoldoende bewijs expliciet `UNRESOLVED`.

### Slot van de audit

Geprioriteerd voorstel voor volgende onafhankelijke mathematische afleidingen (voedt RC10 S1–S8 / Grok A–F).

## Fase 1 — RC10 scaffold (na of parallel met audit-write)

- RC9 Trace: CONTRACT_BASELINE_ONLY
- Map `.cursor/plans/✅done/✅epic_rc10_electron_closure_proof/`
- `Integration/Decisions/RC10_PLAN.json`
- S0 = audit intake; S1–S8 = A1/E1/C1/B1/D1/F1 + packaging (zoals eerder)

## Blokker

Agent-mode switch is door de gebruiker geweigerd terwijl Plan mode actief was. **Schrijven van de 7 Integration-deliverables vereist Agent/EXECUTE-toestemming.** Readonly inventory (59 theorems, klasse-tellingen hierboven) is al gedaan.
