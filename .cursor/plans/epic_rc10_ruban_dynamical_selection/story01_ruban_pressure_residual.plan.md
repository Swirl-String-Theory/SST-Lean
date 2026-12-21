---
name: P1 Concreet Ruban-drukresidu
overview: Toets een vaste Ruban-drager aan de volledige T064-voorwaarden voor relatief Euler-evenwicht.
todos:
  - id: carrier
    content: Leg één admissibele niet-nul genormaliseerde Ruban-toestand vast
    status: pending
  - id: residual
    content: Reduceer het T064-residu tot een stelsel in de bewegingsparameters
    status: pending
  - id: witness
    content: Toets stilstand, translatie en een begrensde rotklasse met gecontroleerde fouten
    status: pending
  - id: closure
    content: Certificeer de reikwijdte van het resultaat en de vervolgvoorwaarden voor T049
    status: pending
isProject: true
---

# Story P1 · Concreet Ruban-drukresidu

[Epic](epic.plan.md) · [T064](../../../SST/FiniteCore/RelativeEquilibrium.lean) · [T062](../../../Integration/T062_WHOLE_SPACE_BIOT_SAVART.md) · [T049-adapter](../../../EulerBridge/SSTEulerBridge/RelativeEquilibrium.lean)

## Doel

Toets het echte Biot–Savart-veld van één T061-certificaat. Gebruik in de eerste tranche de in de repository aanwezige genormaliseerde Ruban-geometrie, een positieve toegelaten steunradius en de native fase als eerste kandidaat. Leg de exacte radius- en fasekeuze vast vóór uitvoering. Gebruik dimensieloze eenheden, bijvoorbeeld `R₀ = 1` en `Γ = 1`, met expliciete verantwoording van de normalisatie. Onderscheid geometrieparameter `b` in T036 van de driftvector, hieronder `d`.

## Werk en acceptatie

- [ ] Pin geometrie, profiel, fase, circulatie, oriëntatie, parameterconventies, bronhash en Lean-constructornamen. Leg de nulcirculatiecontrole vast. Definieer per getoetst geval de admissibele beweging en maak onderscheid tussen stilstand, uniforme translatie en rotatie met eventuele drift.
- [ ] Koppel de componenten van het antisymmetrische deel van de afgeleide van de drukvorm aan T064. Voor vaste `v` is de lichaamsversnelling `Dv(v−d−By)+Bv` affien in `d,B`. Bewijs de overeenkomst met een eindig residustelsel op vooraf vastgelegde observatiepunten, met een scheefsymmetrische generator voor rotaties. Gebruik het stelsel als noodzakelijke toets. Voor een gevonden bewegingsgenerator moet de vereiste starre pose ook aan de T064-hypothesen voldoen.
- [ ] Begin met stilstand. Probeer daarna translatie en één begrensde rotklasse. Leg vooraf punten, resoluties, rationalisatie en foutbegroting vast. Gebruik T062 om te differentiëren via de gladde bron en verantwoord de bijdrage van de singuliere omgeving, quadratuur en afronding. Bewaar de ruwe waarden en intervallen. Een interval dat nul uitsluit, telt als rigorueuze obstructie voor precies de vastgelegde toestand en beweging. Een onverenigbaar stelsel voor een hele klasse vereist een gecontroleerd rang- of intervalbewijs voor die klasse.
- [ ] Bewijs voor een positieve kandidaat dat de drukvorm overal gesloten is. Koppel daarna de geconstrueerde druk aan Euler en specificeer de nog te bewijzen T049-klassevoorwaarden voor het materiaaltransport. Een klein residu op een rooster blijft een numerieke aanwijzing. Eindig bij een onbesliste toets met de beperkende foutschatting en de exacte eerstvolgende bewijsverplichting.

Een negatief resultaat voor de native fase kan tot een apart afgebakende toets van een andere fase leiden. Pas geometrie, fase en toleranties pas aan bij een nieuwe geregistreerde vergelijking.

Trace · `PO-S5-EU-01` · kandidaat, bewijsbinding en uitvoering pending.
