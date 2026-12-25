---
name: Materiële energievariatie en druk
overview: Sluit de overgang van de bewezen affine Biot–Savart-variatie naar een materiële baan en toets de omkering naar T064-druk.
todos:
  - id: material-derivative
    content: Bewijs differentiatie van de energie en impulsmomenten langs een compatibele materiaalbaan
    status: completed
  - id: weak-pressure-converse
    content: Leid de drukvoorwaarde af uit alle toegelaten zwakke solenoïdale tests
    status: completed
  - id: candidate-pressure-test
    content: Toets één afzonderlijke kandidaat met expliciete geometrie en drukvoorwaarden
    status: completed
isProject: true
---

# Story 02 · Materiële energievariatie en druk

[Epic](✅epic.plan.md) · [Afgeronde P4-story](../✅story04_variational_bridge.plan.md) · [Biot–Savart-paring en open aannames](../../../../Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md#4-whole-space-biot-savart-pairing-for-the-p4-variation) · [T063](../../../../Integration/T063_MATERIAL_TWIST_TRANSPORT.md)

- [x] Construeer of hergebruik de compatibele eindige-tijd push-forward met T049. Bewijs de benodigde differentiatie in een topologie die Biot–Savart-energie en beide momenten controleert, met een expliciete steun- en regulariteitsvoorwaarde.
- [x] Onderzoek de omkering van de zwakke Lamb-test. Gebruik compacte solenoïdale tests en geef de exacte overgang van testparen naar een globale gladde druk op ℝ³.
- [x] Leg de toestandsinvoer vast en pas het T064-criterium toe op een concrete kandidaat. Gebruik de P1-obstructie voor de native cirkelkern als controle. Rapporteer een bewezen obstructie of een expliciet resterend drukresidu als de nieuwe kandidaat open blijft.

Acceptatie voor de eerste tranche vraagt een Lean-resultaat voor de materiële afgeleide of de drukomkering, met een afzonderlijke status voor concrete evenwichtsexistentie. [P1-drukresidu](../../../../Integration/RC10_RUBAN_P1_PRESSURE_RESIDUAL.md)

## Trace

- **Lean-module (gecompileerd met `-DwarningAsError=true`, `leanchecker` PASS, 25 endpoints uitsluitend `[propext, Classical.choice, Quot.sound]`):** [Verification/MaterialEnergyPressure.lean](../../../../Verification/MaterialEnergyPressure.lean) (SHA-256 `34dd3effe8c34bd694a70b400b1632e5bd4fd6bf2033d6f596e1216d4ee4d7e6`).
- **Bewijsrapport & numerieke drukresidu-probe:** [Integration/STORY02_MATERIAL_ENERGY_PRESSURE.md](../../../../Integration/STORY02_MATERIAL_ENERGY_PRESSURE.md) · [Integration/STORY02_CANDIDATE_PRESSURE_PROBE.json](../../../../Integration/STORY02_CANDIDATE_PRESSURE_PROBE.json) · [Verification/story02_candidate_pressure_probe.py](../../../../Verification/story02_candidate_pressure_probe.py).
- **Bibliotheekcertificatie:** `G0–G6 PASS` (`121` kernelmodules, `1,900` declaraties, `170/170` Python-tests; `G7–G9`/Linux `NOT_RUN`), vastgelegd in [VALIDATION.md](../../../../VALIDATION.md).
- **Status evenwichtsexistentie:** `OPEN` (expliciet gescheiden van de bewezen materiële afgeleide en zwakke drukomkering).
