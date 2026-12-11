# Prioritering open obligations

## Doel

Zet de open punten na T001–T033 in een vaste uitvoervolgorde. Criterum: wat blokkeert absolute claims (`a_*`, massa, `N_RT`) het hardst, en wat kan daarna Lean of Workbench concreet leveren.

```mermaid
flowchart TD
  P0["P0 Provenance inventory Gamma v E"] --> P1["P1 Discrete BEM trefoil campaign"]
  P1 --> T034["T034 minimizer shift from |R|"]
  P1 --> T036["T036 Ruban geometry cert"]
  P1 --> T035["T035 / P2 |R'| package"]
  T035 --> T024c["Continuum stationarity near 1/(2pi)"]
  T034 --> T024m["Near 1/(2pi) for global minimizers"]
  T037["T037 FineStructure alpha audit"] --> G5b["Reject calibrated v_star / r_c / Gamma_0"]
  P1 --> P3["P3 Knot exterior / Phase B blocked"]
  P0 --> T033n["T033 numerical mass interval"]
  P3 --> T028n["T028 N_RT certification"]
  T033n --> G9["G9 empirical route"]
```

## Prioriteit (vast gekozen)

### P0 — Onafhankelijke provenance-inventaris voor `Γ`, `v`, `E` (T033 / G9-blokker)
- **Waarom eerst:** zonder dit blijft elke absolute straal/massa `UNRESOLVED`, ongeacht Lean.
- **Werk:** catalogiseer kandidaatbronnen in SST-Workbench (Canon, A054-pilot, Route-B outputs, horn/χE-archieven); markeer per input `independent` vs `calibrated` vs `missing`; schrijf een machine-leesbare inventaris onder `SST-Lean/Integration/IndependentMassProvenance.json` gekoppeld aan `SST/ElectronClosure/IndependentMassScale.lean` en `Integration/ElectronMassDependencies.json`.
- **Acceptatie:** elke vereiste T033-input heeft status + pad/SHA of expliciet `MISSING`; geen stilzwijgende `m_e`-injectie.

### P1 — Discrete trefoil / BEM-numerieke campagne (T023-fit, T027/T028)
- **Waarom:** voedt de open T023 mesh/fit-fout, Route-B `N_RT`, en geometrische constanten.
- **Werk in SST-Workbench:** CPU-referentielaan op de reeds gespecificeerde fixtures in `Integration/LegacyTrefoilRecovery.md` (Gilbert-archief, Ruban 2048 A075, unit circle, Boocher `4_1`); freeze config-hash, backend, seeds; rapporteer `A`-fit vs `1/(4π)`, remainder-schatting, en BEM `M_max`/`L_cert` zonder wetenschappelijke promotie.
- **Lean-kant:** geen nieuwe claims; alleen registry/`VALIDATION.md` bijwerken met `NOT_RUN` → uitgevoerde numerieke status en artifact-paden.
- **Acceptatie:** reproduceerbare outputzip + summary JSON; geen claim dat `N_RT` fysisch is.

### P2 → T035 — T023 remainder-afgeleide-grens (Lean; Phase A partial)
- **Waarom:** `targetFree_continuum_shift` wacht op `sup |R'| ≤ ε` voor continuum-stationariteit nabij `1/(2π)`.
- **Phase A gedaan:** T034 minimizer-route uit uniforme `|R|`; T035 noemt `continuumLogRemainder`, absolute envelope, en conditionele `|R'|`-packages; hard-cutoff afgeleide blijft open.
- **T036:** Ruban SHA `127de915…` certificaat + Lean-interface; discrete-to-smooth gap expliciet.
- **T037:** FineStructure dependency audit naast mass-gate; canonical α `TARGET_DEPENDENT`, candidate `UNRESOLVED`.
- **Nog open (P2 rest):** concrete uniforme `|∂_a R|`-grens voor hard chord cutoff of named smoothed model.
- **Acceptatie (rest):** geregistreerde stelling + certify; exacte stationariteit bij `1/(2π)` alleen als `ε = 0` of equivalent.

### P3 — Glad buis-exterieur + knoopspectrum (T026/T028; Phase B blocked)
- **Waarom:** til abstracte Green/DtN-hypotheses naar een concrete trefoil-complementsetting.
- **Status:** blocked pending Phase A review; no T038–T045 spectral operator proofs in this tranche.
- **Werk:** Lean-hypotheses/constructies voor tubular exterior divergence theorem; numeriek/analytisch spectrum-fragment voor `M_max` blijft conditioneel tot P1-data beschikbaar is.
- **Acceptatie:** Green-identiteit zonder losse `B_tube+B_cut+B_inf`-hypothese op een modelbuis, of expliciet welke geometrie-input nog ontbreekt.

### P4 — Topologische rest (T012 algemeen, T014 Taylor-remainder)
- **Waarom:** belangrijk voor v0.2.0-completeness, maar blokkeert T033/BEM-closure niet.
- **Werk:** algemene regular-fiber graadformule; uniforme T014-seam remainder zoals in `ROADMAP.md`.

### P5 — Evidence gates
- **G8:** herhaal/documenteer de bestaande parity-suite als standaardgate (al deels PASS historisch).
- **G7:** reviewpacket laten invullen (extern).
- **G9:** pas na P0+P1 met onafhankelijke inputs.

## Bewuste niet-doelen

- Geen PhysLean/SciLean/Cadabra-integratie
- Geen claim dat T027–T033 fysisch gesloten zijn
- Geen overschrijven van historische VALIDATION-runs
