---
name: S02 Three-vortex collapse
overview: Verify the deterministic collapse and burst formulas before considering any stochastic limit theorem.
todos:
  - id: vector-field
    content: Define the planar collision-free field and prove its symmetries
    status: pending
  - id: singular-witness
    content: Prove explicit collapse and distinct continuous burst continuations
    status: pending
  - id: verify
    content: Verify the scope and record stochastic follow-up obligations
    status: pending
isProject: true
---

# Story 02 · Spontaneous stochasticity in three-vortex collapse

[Epic](epic.plan.md) · [Francesco Grotto en Milo Viviani, arXiv:2612.18314v1](https://arxiv.org/abs/2612.18314v1)

PDF SHA-256 `4919cb8140f6c559a72399f9578a1b8d7f37390e40d04b81092faf4c5d8f356b`.

## Analyse

Drie vlakke puntvortices met geschikte circulaties en beginvorm kunnen zelfgelijkvormig in eindige tijd botsen. De lengtes schalen als `√(T−t)` en de oriëntatie draait logaritmisch. Reflectie, tijdomkering en rotatie geven verschillende uitgaande trajecten die continu aansluiten op dezelfde botsingsconfiguratie en de ODE op hun botsingsvrije tijdsintervallen oplossen. De botsingsconfiguratie zelf ligt buiten het domein van het singuliere vectorveld. Zie §III A, vergelijkingen (15)–(16), en appendix A.

Voor grote genoeg Hurst-exponent (`H ≥ 1/2` binnen de beschouwde fBm-klasse) bewijst stelling 11 bij niet-nul circulaties en `Γc = Σ(i<j) γ_i γ_j = 0` bijna zekere globale botsingsvrijheid bij vaste positieve ruisamplitude. Voor `H < 1/2` kan met positieve kans een geïsoleerde binaire botsing al voor iedere vooraf gekozen horizon optreden. Bij reguliere collapse selecteert stelling 16 twee uitgaande vormklassen met elk kans ½. De hoek heeft een takafhankelijke term `κσ log ε`, zodat hoekwet en vormwet verschillend behandeld moeten worden. De paper geeft gerenormaliseerde en subsequente limieten. Bij het uitzonderlijke collineaire energieniveau heeft het uitblijven van een macroscopische burst kans ½, zie stelling 19.

## Gevolg voor de families

- T064 gaat over drukcompatibiliteit van een voorgeschreven rigide 3D-beweging. De collapse heeft een veranderende schaal en een botsing. T065 is een eindige-tijdsschatting voor reguliere Euler-oplossingen plus robuustheid van gescheiden strengen. Een unieke bepalingsregel door een singulariteit heen zou nieuwe hypotheses nodig hebben. De deterministische constructie weerlegt zo'n algemene regel in het puntvortexmodel. [RelativeEquilibrium](../../../SST/FiniteCore/RelativeEquilibrium.lean) · [VortexStability](../../../SST/FiniteCore/VortexStability.lean)
- T013/T063 vereisen gescheiden kernen en een geschikte gladde vervorming of flow. Die voorwaarden falen bij botsing, en 3D Gauss-linking is geen invariant van deze drie vlakke punten. T062 bevat positieve vaste dilaties van een glad veld. Een tijdsafhankelijke schaal die naar nul gaat vraagt een aparte dynamische afleiding. [MaterialTwistTransport](../../../SST/FiniteCore/MaterialTwistTransport.lean) · [BiotSavartSimilarity](../../../SST/FiniteCore/BiotSavartSimilarity.lean)

## Werk en acceptatie

- [ ] Definieer het vectorveld op botsingsvrije configuraties van drie gelabelde punten in `ℝ²`. Bewijs rotatie-equivariantie, het teken bij reflectie, en homogeniteit met graad −1 voor positieve schaling. Leg de conventies voor `J`, `2π`, centra en circulatietekens vast.
- [ ] Verifieer een concreet botsingsvrij collapse-profiel uit appendix A of door exacte substitutie van een afgeleid profiel in `F(z̄) = −z̄/2 + ωJz̄`. Bewijs (15)–(16) met een expliciete afgeleide. Toon convergentie naar dezelfde botsingsconfiguratie en geef twee rotatie-offsets met verschillende gelabelde posities op één vast tijdstip na botsing. Verifieer zowel het voor- als natraject tegen de ODE en vermeld het ontbrekende ODE-tijdstip.
- [ ] Voor een latere probabilistische tranche staan fractionele Brownse beweging, padgewijze passageschattingen en de gerenormaliseerde hoekwet als afzonderlijke bewijsverplichtingen. Een kleine eerste lemma voor de kanskant kan de kans ½ uit symmetrie en atomloosheid van een gecentreerde, niet-gedegenereerde Gaussische impuls afleiden. Het koppelen van die impuls aan de daadwerkelijke uitgaande vorm vereist vervolgens stelling 16 of een formeel equivalent.

Trace · §III A, vergelijkingen (15)–(16), appendix A, stellingen 11/16/19 en corollarium 22. Voorgesteld als afzonderlijke verificatiemodule voor 2D-puntvortices. Uitvoering `NOT_RUN`.
