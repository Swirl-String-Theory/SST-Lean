---
name: S04 Draft-tube instability benchmark
overview: Verify the scope and numerical evidence contract for a bounded laminar Navier–Stokes stability benchmark.
todos:
  - id: intake
    content: Pin the geometry, operating points, solver roles, and measured observables
    status: pending
  - id: lean-checks
    content: Prove interval checks and regime distinctions on exact input data
    status: pending
  - id: verify
    content: Verify the benchmark checks and document external evidence gates
    status: pending
isProject: true
---

# Story 04 · Helical vortex breakdown in a hydropower draft tube

[Epic](epic.plan.md) · [Artur Gesla, Yanis Pitaval en Eunok Yim, arXiv:2612.21929v1](https://arxiv.org/abs/2612.21929v1)

PDF SHA-256 `0b8dcd28f409d86b06587f1986f9d9ec944b55ff83b3877ae2cace4a4893ed14`.

## Analyse

De studie combineert axisymmetrische laminaire base flows, FreeFEM++-eigenwaarden voor globale lineaire stabiliteit en niet-lineaire 3D OpenFOAM-tijdintegratie in een conische diffuser met in- en uitstroom. De referentiegeometrie bij het 0.92BEP-profiel geeft voor de dominante helicale mode `m = 1` een kritieke Reynoldswaarde rond 2342,63. Binnen de vaste-lengtescan is de invloed van de openingshoek niet-monotoon, met een minimum bij ongeveer 7,85°. Uitstroomterugstroming kan de uitstroombenadering en de interpretatie van outlet-gelokaliseerde modes ongeldig maken. Zie §§3–5 en appendix A.

Op het rooster bij `Re = 2500` vindt §5.2 de grootste berekende groei bij `L₁ = 2` en `γ = 8°`, met bijbehorende lokale neutrale drempel rond 2303. Het roostermaximum van groei bij vast Re en een globaal minimum van de neutrale drempel over alle geometrieën zijn verschillende optimalisatievragen. In de aparte, geëxtrapoleerde `α = −0.4`-bedrijfstoestand rapporteert §6 een lineaire drempel rond 1519,5, een stationair probesignaal bij 1500 en periodieke vortex-rope-signalen bij 1600 en 2000. Bij `Re = 2000` zijn de gerapporteerde hoekfrequenties 0,9294 (OpenFOAM FFT) en 0,9202 (FreeFEM++ lineair). Figuur 20 geeft een amplitudekwadraat-fit rond een drempel van 1522,2, consistent met een superkritische Hopf-bifurcatie. De extrapolatie en de voorgestelde opstelling hebben geen directe experimentele validatie in deze preprint.

## Gevolg voor de families

- T065 geeft een eindige-tijdsschatting voor Euler in een geschikte referentiestroom. Een bovengrens met een exponentiële factor kan samengaan met instabiele modes. De draft-tube-uitkomst wordt bovendien bepaald door viscositeit, begrenzing en open randflux. T017/T050 leveren controlebegrippen voor energie en druk, maar de gemeten drukgradiënt is geen identificatie van de SST-drukfase-Hessiaan. [T065](../../../Integration/T065_VORTEX_STABILITY.md) · [EulerEnergy](../../../SST/Vorticity/EulerEnergy.lean)
- De uitkomst is numeriek tegenbewijs binnen het doorgerekende bereik tegen een universeel monotone hoekregel en tegen stabiliteit afleiden uit de geometrie alleen. Ze vult T080 aan als voorbeeld van vooraf vastgelegde observabelen en afkeurcriteria. De helicale `m = 1` is een azimutaal modetal. Ruban-winding, zelflinking en het T059-geometrische antwoord zijn eigen grootheden. [T080-contract](../../../Integration/RC9_Story17_T079_T080.md) · [Register](../../../THEOREM_REGISTRY.json)

## Werk en acceptatie

- [ ] Maak een benchmarkcontract in `Verification/` met domein, randvoorwaarden, profielparameter α, geometrie, `Re`, mode, solverrol, resolutie, tekenconventie `growth = Re(λ)`, eenheden en bronlocators. Gebruik drie afzonderlijke casussen voor referentie, vaste-Re-geometriescan en de geëxtrapoleerde 3D-tijdreeks. Leg vooraf vast welke modus onder roosterverfijning, domeinverlenging en een geldige outlet moet behouden blijven.
- [ ] Controleer in Lean exacte intervalrelaties op de gepubliceerde decimale invoer, bijvoorbeeld `1500 < 1519.5 < 1600` en `|0.9294 − 0.9202| = 0.0092`. Bewijs voor gecertificeerde intervallen dat een groeimodus alleen als groei mag worden aangemerkt bij een strikt positieve ondergrens. Een interval dat nul omvat geeft geen tekenbesluit. Behandel een figuurwaarde of decimaal zonder onderbouwde onzekerheidsmarge als gerapporteerde waarde. Maak de algebraïsche checks bijvoorbeeld met exacte rationale inputs en `norm_num`.
- [ ] Voor een externe nieuwe berekening zijn vooraf gefixeerde tolerantie en uitstroombeslisregel nodig. Sla mesh, timestep, outletdiagnostiek, eigenresidu, FFT-venster en solvercommit op. Bij ontbrekende data voor een herberekening blijft de reproduceerbaarheid open. Voor een eventuele Lean-Hopf-follow-up bewijst men eerst de amplitudewet van een **gegeven** normale vorm `r′ = μr − βr³` met `β > 0`. Een afleiding vanuit het spectrale Navier–Stokes-probleem vereist aanvullende hypothesen en bewijs.

Trace · §§4–7, vergelijkingen (35)–(36), (52)–(54), figuren 18–20 en appendix A. Uitvoering `NOT_RUN`.
