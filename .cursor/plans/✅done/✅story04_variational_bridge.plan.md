---
name: P4 Van energievariatie naar Euler-evenwicht
overview: Maak de brug tussen toegelaten continuumvariaties, relatieve stationariteit en stabiliteit exact.
todos:
  - id: variation-class
    content: Definieer de toegelaten variaties en hun behouden grootheden
    status: completed
  - id: stationarity
    content: Bewijs een Euler-implicatie of een gecontroleerde obstructie
    status: completed
  - id: stability
    content: Formuleer de aanvullende voorwaarden boven op T065
    status: completed
isProject: true
---

# Story P4 · Van energievariatie naar Euler-evenwicht

[Epic](✅epic_rc10_ruban_dynamical_selection/✅epic.plan.md) · [T064 relatieve evenwichten](../../../Integration/T064_RELATIVE_EQUILIBRIUM.md) · [T065 stabiliteit](../../../Integration/T065_VORTEX_STABILITY.md)

## Doel

Maak expliciet in welke configuratieruimte en onder welke variaties een kritisch punt van de energie een Euler-statement geeft. Een succes voor P3 selecteert hoogstens een kandidaat binnen de gebruikte fasefamilie. T063 houdt linking langs toegelaten materiële bewegingen vast. Variaties tussen verschillende heliciteitssectoren en toegelaten variaties binnen één sector krijgen elk hun eigen betekenis.

## Werk en acceptatie

- [x] Specificeer eerst compacte, gladde solenoïdale variatievelden en de bijbehorende infinitesimale transportvariatie van vorticiteit. Leg vast welke grootheden behouden zijn, welke momenten bestaan en hoe de starre symmetrierichtingen worden behandeld. Formuleer pas daarna een eventueel energie–impuls-functionaal met de bijbehorende multiplierconventie. Reuse de T049-materiaalidentiteit waar de variatie werkelijk uit een compatibele flow volgt.
- [x] Leid de eerste variatie af met expliciete integrabiliteit en randvoorwaarden. Begin met een controleerbare continue klasse, bijvoorbeeld stilstand of uniforme translatie. Leg vast welke Euler-implicatie daadwerkelijk bewezen wordt. Voor de concrete kandidaat vergelijk je met P1 en T064. Als een minimum uit P3 de continue eerste variatie niet impliceert, geef een afgebakende tegenproef of noem de ontbrekende variaties. Bij een al bewezen obstructie voor een kandidaat onderzoek je het criterium zonder die kandidaat als evenwicht te gebruiken.
- [x] Formuleer voor een overblijvende kandidaat de norm, invariantenset en groep van symmetrieën voor orbitale stabiliteit. Hergebruik het eindige-tijdsresultaat T065 als controle. Een uniform-in-de-tijd-resultaat vraagt bijvoorbeeld coerciviteit modulo symmetrie van een behouden functionaal én een compatibele oplossingsklasse op het volledige bedoelde tijdsinterval. Controle van vorticiteit, materiaalframes en strandposities vraagt passende sterkere normen. Laat elk van deze onderdelen apart open als het bewijs ontbreekt.

Acceptatie voor deze story kan een gekwalificeerde noodzakelijke eerste-variatiestelling zijn. Een positief evenwichtsresultaat of een strikt energieminimum alleen geeft nog geen stabiliteitsstatus. Koppel kwantitatieve uitkomsten aan dezelfde toestand uit P1 en P3.

Trace · T017/T018, T036, T049, T053, T063–T065, `PO-RC10-P4A`, `PO-RC10-P4B` · `Verification/FreeBoundaryCorrection.lean` (`D9FA911C...`) en `Verification/VariationalEulerBridge.lean` (`BAA93D60...`) PASS (`-DwarningAsError=true`, uitsluitend `[propext, Classical.choice, Quot.sound]`): `n = 2` oppervlaktebehoudende kaart, tubulaire injectiviteit, polaire oppervlaktebehoud-lemma, roterende Lamb-vectoridentiteit en equivalentie met T064-druk. Globale existentie van een kritiek punt en relatieve periodieke oplossingen blijven open. [P4-rapport](../../../Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md)

Trace · `Verification/IsovorticalFirstVariation.lean` · Eerste afgeleide van de werkelijke energie–impulsfunctionaal langs de affine raaklijn, nul bij een lokaal minimum op die lijn, en afzonderlijk de noodzakelijke zwakke Lamb-vectorvoorwaarde uit T064. Gerichte build met `warningAsError`, kernelreplay en axiomaudit van zes publieke stellingen zijn geslaagd. De gelijkheid tussen beide uitdrukkingen en de stap naar een werkelijke materiële baan staan als open verplichtingen in het [P4-rapport](../../../Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md#3-p4--first-variation-and-weak-euler-pressure-test).

Trace · De voorwaardelijke orbitale stabiliteitsopgave (L²-afstand, behoudswetten, symmetriegroep en coerciviteit) staat in het [P4-rapport](../../../Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md#conditional-orbital-stability-target-above-t065). De standaardverificatie van de werkboom gaf G0–G6 `PASS` en G7–G9 `NOT_RUN`. [Validatie](../../../VALIDATION.md#rc10-p4--isovortical-first-variation-and-weak-t064-pressure-test)
