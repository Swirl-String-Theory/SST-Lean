---
name: P4 Van energievariatie naar Euler-evenwicht
overview: Maak de brug tussen toegelaten continuumvariaties, relatieve stationariteit en stabiliteit exact.
todos:
  - id: variation-class
    content: Definieer de toegelaten variaties en hun behouden grootheden
    status: pending
  - id: stationarity
    content: Bewijs een Euler-implicatie of een gecontroleerde obstructie
    status: pending
  - id: stability
    content: Formuleer de aanvullende voorwaarden boven op T065
    status: pending
isProject: true
---

# Story P4 · Van energievariatie naar Euler-evenwicht

[Epic](epic.plan.md) · [T064 relatieve evenwichten](../../../Integration/T064_RELATIVE_EQUILIBRIUM.md) · [T065 stabiliteit](../../../Integration/T065_VORTEX_STABILITY.md)

## Doel

Maak expliciet in welke configuratieruimte en onder welke variaties een kritisch punt van de energie een Euler-statement geeft. Een succes voor P3 selecteert hoogstens een kandidaat binnen de gebruikte fasefamilie. T063 houdt linking langs toegelaten materiële bewegingen vast. Variaties tussen verschillende heliciteitssectoren en toegelaten variaties binnen één sector krijgen elk hun eigen betekenis.

## Werk en acceptatie

- [ ] Specificeer eerst compacte, gladde solenoïdale variatievelden en de bijbehorende infinitesimale transportvariatie van vorticiteit. Leg vast welke grootheden behouden zijn, welke momenten bestaan en hoe de starre symmetrierichtingen worden behandeld. Formuleer pas daarna een eventueel energie–impuls-functionaal met de bijbehorende multiplierconventie. Reuse de T049-materiaalidentiteit waar de variatie werkelijk uit een compatibele flow volgt.
- [ ] Leid de eerste variatie af met expliciete integrabiliteit en randvoorwaarden. Begin met een controleerbare continue klasse, bijvoorbeeld stilstand of uniforme translatie. Leg vast welke Euler-implicatie daadwerkelijk bewezen wordt. Voor de concrete kandidaat vergelijk je met P1 en T064. Als een minimum uit P3 de continue eerste variatie niet impliceert, geef een afgebakende tegenproef of noem de ontbrekende variaties. Bij een al bewezen obstructie voor een kandidaat onderzoek je het criterium zonder die kandidaat als evenwicht te gebruiken.
- [ ] Formuleer voor een overblijvende kandidaat de norm, invariantenset en groep van symmetrieën voor orbitale stabiliteit. Hergebruik het eindige-tijdsresultaat T065 als controle. Een uniform-in-de-tijd-resultaat vraagt bijvoorbeeld coerciviteit modulo symmetrie van een behouden functionaal én een compatibele oplossingsklasse op het volledige bedoelde tijdsinterval. Controle van vorticiteit, materiaalframes en strandposities vraagt passende sterkere normen. Laat elk van deze onderdelen apart open als het bewijs ontbreekt.

Acceptatie voor deze story kan een gekwalificeerde noodzakelijke eerste-variatiestelling zijn. Een positief evenwichtsresultaat of een strikt energieminimum alleen geeft nog geen stabiliteitsstatus. Koppel kwantitatieve uitkomsten aan dezelfde toestand uit P1 en P3.

Trace · T017/T018, T036, T049, T053, T063–T065 · uitvoering pending.
