---
name: S02 Three-vortex collapse
overview: Verify the deterministic collapse and burst formulas before considering any stochastic limit theorem.
todos:
  - id: vector-field
    content: Define the planar collision-free field and prove its symmetries
    status: completed
  - id: singular-witness
    content: Prove explicit collapse and distinct continuous burst continuations
    status: completed
  - id: verify
    content: Verify the scope and record stochastic follow-up obligations
    status: completed
isProject: true
---

# Story 02 · Spontaneous stochasticity in three-vortex collapse

[Epic](✅epic.plan.md) · [Francesco Grotto en Milo Viviani, arXiv:2612.18314v1](https://arxiv.org/abs/2612.18314v1)

PDF SHA-256 `4919cb8140f6c559a72399f9578a1b8d7f37390e40d04b81092faf4c5d8f356b`.

## Analyse

Drie vlakke puntvortices met geschikte circulaties en beginvorm kunnen zelfgelijkvormig in eindige tijd botsen. De lengtes schalen als `√(T−t)` en de oriëntatie draait logaritmisch. Reflectie, tijdomkering en rotatie geven verschillende uitgaande trajecten die continu aansluiten op dezelfde botsingsconfiguratie en de ODE op hun botsingsvrije tijdsintervallen oplossen. De botsingsconfiguratie zelf ligt buiten het domein van het singuliere vectorveld. Zie §III A, vergelijkingen (15)–(16), en appendix A.

Voor grote genoeg Hurst-exponent (`H ≥ 1/2` binnen de beschouwde fBm-klasse) bewijst stelling 11 bij niet-nul circulaties en `Γc = Σ(i<j) γ_i γ_j = 0` bijna zekere globale botsingsvrijheid bij vaste positieve ruisamplitude. Voor `H < 1/2` kan met positieve kans een geïsoleerde binaire botsing al voor iedere vooraf gekozen horizon optreden. Bij reguliere collapse selecteert stelling 16 twee uitgaande vormklassen met elk kans ½. De hoek heeft een takafhankelijke term `κσ log ε`, zodat hoekwet en vormwet verschillend behandeld moeten worden. De paper geeft gerenormaliseerde en subsequente limieten. Bij het uitzonderlijke collineaire energieniveau heeft het uitblijven van een macroscopische burst kans ½, zie stelling 19.

## Gevolg voor de families

- T064 gaat over drukcompatibiliteit van een voorgeschreven rigide 3D-beweging. De collapse heeft een veranderende schaal en een botsing. T065 is een eindige-tijdsschatting voor reguliere Euler-oplossingen plus robuustheid van gescheiden strengen. Een unieke bepalingsregel door een singulariteit heen zou nieuwe hypotheses nodig hebben. De deterministische constructie weerlegt zo'n algemene regel in het puntvortexmodel. [RelativeEquilibrium](../../../../SST/FiniteCore/RelativeEquilibrium.lean) · [VortexStability](../../../../SST/FiniteCore/VortexStability.lean)
- T013/T063 vereisen gescheiden kernen en een geschikte gladde vervorming of flow. Die voorwaarden falen bij botsing, en 3D Gauss-linking is geen invariant van deze drie vlakke punten. T062 bevat positieve vaste dilaties van een glad veld. Een tijdsafhankelijke schaal die naar nul gaat vraagt een aparte dynamische afleiding. [MaterialTwistTransport](../../../../SST/FiniteCore/MaterialTwistTransport.lean) · [BiotSavartSimilarity](../../../../SST/FiniteCore/BiotSavartSimilarity.lean)

## Werk en acceptatie

- [x] Lean controleert het vectorveld op botsingsvrije configuraties, de gecombineerde schaal- en rotatiewet en het teken bij reflectie. De effectieve sterkten zijn circulaties gedeeld door `2π` en vermenigvuldiging met `i` is de positieve kwartslag.
- [x] Lean controleert de exacte veldsubstitutie, de afgeleiden van het voor- en natraject, hun botsingsvrije domeinen en de gemeenschappelijke limiet op tijd nul. De twee uitgaande takken verschillen op tijd één. Bij de botsing zelf faalt de botsingsvrije domeinvoorwaarde.
- [x] De gerichte Lean-check, de axiomaudit van de hoofdstellingen en online Windows-certificering G0–G6 zijn geslaagd. Fractionele Brownse beweging, padgewijze passageschattingen en de gerenormaliseerde hoekwet blijven bewijsverplichtingen voor een probabilistische vervolgtranche.

## Hervatting

De verificatiemodule gebruikt effectieve circulaties `(4, −3, 12)` in eenheden van `2π` en het gecentreerde profiel van de driehoek `(0,0), (1,0), (0,2)`. Exacte rationale substitutie bevestigde de veldwaarden `(6,3), (24/5,32/5), (−4/5,3/5)` en de profielcoëfficiënt `−6/5 + (17/5)i`. De Lean-bron werkt hiermee de schaal- en reflectiewetten, afgeleiden, botsingslimiet en twee uitgaande takken met rotatie-offset π uit. Het kansmodel blijft een vervolgfase.

De Windows-herhaling met Lean 4.34.0-rc2 en `LEAN_NUM_THREADS=2` slaagde voor `lake env lean -DwarningAsError=true Verification/ThreeVortexCollapse.lean`. De hoofdstellingen gebruiken alleen `propext`, `Classical.choice` en `Quot.sound`. De eindcertificering controleerde 120 modules, 1874 geregistreerde declaraties en 167 regressietests. G7–G9 staan op `NOT_RUN`.

Trace · §III A, vergelijkingen (15)–(16), appendix A, stellingen 11/16/19 en corollarium 22. [Lean-bron](../../../../Verification/ThreeVortexCollapse.lean) · [Validatie](../../../../VALIDATION.md) · [Certificaat](../../../../.lake/certification/stories01-02-windows-final/CERTIFICATE.json)
