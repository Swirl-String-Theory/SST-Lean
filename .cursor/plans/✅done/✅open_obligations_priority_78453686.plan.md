---
name: Open Obligations Priority
overview: "Prioriteer de resterende open obligations van SST-Lean naar wetenschappelijke hefboom en dependency-volgorde: eerst onafhankelijke Γ/v/E-provenance, dan discrete BEM/trefoil-numeriek, daarna Lean-analyse (T023 remainder-afgeleide) en pas later zware topologie/spectra."
todos:
  - id: write-priority-plan
    content: Write open_obligations_priority.plan.md under SST-Lean/.cursor/plans/
    status: completed
  - id: update-roadmap-backlog
    content: Align ROADMAP.md and LegacyTrefoilRecovery.md Phase-2 backlog with P0-P5 order
    status: completed
  - id: start-p0-inventory-spec
    content: Specify IndependentMassProvenance.json schema fields for Gamma/v/E provenance inventory (doc only in this tranche)
    status: completed
isProject: false
---

# Prioritering open obligations

## Doel

Zet de open punten na T001–T033 in een vaste uitvoervolgorde. Criterum: wat blokkeert absolute claims (`a_*`, massa, `N_RT`) het hardst, en wat kan daarna Lean of Workbench concreet leveren.

```mermaid
flowchart TD
  P0["P0 Provenance inventory Gamma v E"] --> P1["P1 Discrete BEM trefoil campaign"]
  P1 --> P2["P2 T023 remainder derivative bound"]
  P1 --> P3["P3 Knot exterior divergence and spectrum"]
  P2 --> T024c["Continuum stationarity near 1/(2pi)"]
  P0 --> T033n["T033 numerical mass interval"]
  P3 --> T028n["T028 N_RT certification"]
  T033n --> G9["G9 empirical route"]
```

## Prioriteit (vast gekozen)

### P0 — Onafhankelijke provenance-inventaris voor `Γ`, `v`, `E` (T033 / G9-blokker)
- **Waarom eerst:** zonder dit blijft elke absolute straal/massa `UNRESOLVED`, ongeacht Lean.
- **Werk:** catalogiseer kandidaatbronnen in SST-Workbench (Canon, A054-pilot, Route-B outputs, horn/χE-archieven); markeer per input `independent` vs `calibrated` vs `missing`; schrijf een machine-leesbare inventaris onder `SST-Lean/Integration/` (bijv. `IndependentMassProvenance.json`) gekoppeld aan [IndependentMassScale.lean](../../../SST/ElectronClosure/IndependentMassScale.lean) en [ElectronMassDependencies.json](../../../Integration/ElectronMassDependencies.json).
- **Acceptatie:** elke vereiste T033-input heeft status + pad/SHA of expliciet `MISSING`; geen stilzwijgende `m_e`-injectie.

### P1 — Discrete trefoil / BEM-numerieke campagne (T023-fit, T027/T028)
- **Waarom:** voedt de open T023 mesh/fit-fout, Route-B `N_RT`, en geometrische constanten.
- **Werk in SST-Workbench:** CPU-referentielaan op de reeds gespecificeerde fixtures in [LegacyTrefoilRecovery.md](../../../Integration/LegacyTrefoilRecovery.md) (Gilbert-archief, Ruban 2048 A075, unit circle, Boocher `4_1`); freeze config-hash, backend, seeds; rapporteer `A`-fit vs `1/(4π)`, remainder-schatting, en BEM `M_max`/`L_cert` zonder wetenschappelijke promotie.
- **Lean-kant:** geen nieuwe claims; alleen registry/`VALIDATION.md` bijwerken met `NOT_RUN` → uitgevoerde numerieke status en artifact-paden.
- **Acceptatie:** reproduceerbare outputzip + summary JSON; geen claim dat `N_RT` fysisch is.

### P2 — T023 remainder-afgeleide-grens (Lean)
- **Waarom:** [targetFree_continuum_shift](../../../SST/FiniteCore/TargetFreeRadius.lean) wacht op `sup |R'| ≤ ε`; dat is de kortste Lean-brug naar continuum-stationariteit nabij `1/(2π)`.
- **Werk:** analyse van het genormaliseerde Biot–Savart-integraal met bewegende cutoff in [BiotSavartAsymptotics.lean](../../../SST/FiniteCore/BiotSavartAsymptotics.lean); bewijs of conditioneel een uniforme `|∂_a R|`-grens; koppel aan T024.
- **Acceptatie:** geregistreerde stelling + certify; exacte stationariteit bij `1/(2π)` alleen als `ε = 0` of equivalent.

### P3 — Glad buis-exterieur + knoopspectrum (T026/T028)
- **Waarom:** til abstracte Green/DtN-hypotheses naar een concrete trefoil-complementsetting.
- **Werk:** Lean-hypotheses/constructies voor tubular exterior divergence theorem; numeriek/analytisch spectrum-fragment voor `M_max` blijft conditioneel tot P1-data beschikbaar is.
- **Acceptatie:** Green-identiteit zonder losse `B_tube+B_cut+B_inf`-hypothese op een modelbuis, of expliciet welke geometrie-input nog ontbreekt.

### P4 — Topologische rest (T012 algemeen, T014 Taylor-remainder)
- **Waarom:** belangrijk voor v0.2.0-completeness, maar blokkeert T033/BEM-closure niet.
- **Werk:** algemene regular-fiber graadformule; uniforme T014-seam remainder zoals in [ROADMAP.md](../../../ROADMAP.md).

### P5 — Evidence gates
- **G8:** herhaal/documenteer de bestaande parity-suite als standaardgate (al deels PASS historisch).
- **G7:** reviewpacket laten invullen (extern).
- **G9:** pas na P0+P1 met onafhankelijke inputs.

## Deliverables van deze prioriteringstranche

1. Nieuw planbestand [`SST-Lean/.cursor/plans/open_obligations_priority.plan.md`](../open_obligations_priority.plan.md) met bovenstaande P0–P5.
2. Update [ROADMAP.md](../../../ROADMAP.md) sectie “Open evidence gates” / Phase-2 open obligations naar deze volgorde.
3. Korte sectie in [LegacyTrefoilRecovery.md](../../../Integration/LegacyTrefoilRecovery.md) onder “Phase 2 open numerical obligations” met P0–P3 als numbered backlog.
4. Geen Lean-bewijzen of Workbench-productieruns in deze documentatietranche; P0 start daarna als eerste uitvoerbare werkpakket.

## Bewuste niet-doelen nu

- Geen PhysLean/SciLean/Cadabra-integratie
- Geen claim dat T027–T033 fysisch gesloten zijn
- Geen overschrijven van historische VALIDATION-runs
