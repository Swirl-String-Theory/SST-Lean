---
name: P5 Impulsen, symplectische structuur en spin
overview: Leg voor dezelfde drager de klassieke momenten en een controleerbare actie- of symplectische kandidaat vast.
todos:
  - id: moments
    content: Onderbouw welke momenten voor de vastgelegde drager bestaan en behouden zijn
    status: pending
  - id: action
    content: Formuleer één bruikbare symplectische of presymplectische structuur
    status: pending
  - id: spin
    content: Leg de resterende rotatie- en kwantisatievragen vast
    status: pending
isProject: true
---

# Story P5 · Impulsen, symplectische structuur en spin

[Epic](epic.plan.md) · [Impulsintegralen](../../../SST/FiniteCore/BiotSavartMoments.lean) · [RC10 S7](../✅done/✅epic_rc10_electron_closure_proof/✅story07_symplectic_action_spin.plan.md) · [Licentie- en bronaudit](../../../Integration/RC8_PROVENANCE_AUDIT.md)

## Doel

Scheid lineaire impuls, hydrodynamische impuls en angulaire grootheden in de concrete gekozen klasse. Bepaal precies welk klassiek generator- of actiestatement uit bewijs volgt. Gebruik P4 voor een koppeling aan een evenwicht. Het bestaande literatuurepic behandelt een aparte geregulariseerde filamentactie.

## Werk en acceptatie

- [ ] Leg definities, eenheden, referentiepunt en oorsprongsafhankelijkheid vast. Hergebruik bestaand bewijs van integreerbaarheid van de compact gedragen momenten. Onderbouw eventuele absolute snelheidsmomenten met de benodigde sterkere vervalvoorwaarden. Een conform bewijs van behoud of een energie–impulsafleiding vraagt eigen compensatie- en randvoorwaarden.
- [ ] Kies vóór uitvoering één faseruimte en actie- of presymplectische kandidaat. Specificieer de toegelaten variaties, herparametriseringsvrijheid, eventuele quotiëntruimte en symmetriegenerator. Begin met een begrensd Lean-doel, bijvoorbeeld het aantonen van een degeneratierichting of een variatie-identiteit. Bewijs geslotenheid, niet-degeneratie na reductie en Hamilton-dynamica alleen voor de gevallen waar die worden geclaimd.
- [ ] Leg vast welke extra representatie, rotatieholonomie, actienormalisatie en kwantisatie nodig zijn voor spin-½ en statistiek. Gebruik de reële klassieke impulsen als invoer voor P6 alleen wanneer de mapping expliciet is. Iedere numerieke vergelijking met ħ of een elektrondoelwaarde komt na het bevriezen van de modelinvoer. Een klassiek moment, integer winding en een eventuele kwantumspinstelling krijgen elk een eigen bewijsstatus.

Acceptatie voor de eerste tranche is een controleerbaar momentum- of actielemma met een nauwkeurig afgebakende resterende reductie. Een onafhankelijke afleiding van spin-½ behoort pas tot de uitvoering wanneer de extra wiskundige en fysische hypothesen zijn geleverd.

Trace · `PO-S4-MOM-01`, `PO-S7-SP-01`, T046/T047/T049 · uitvoering pending.
