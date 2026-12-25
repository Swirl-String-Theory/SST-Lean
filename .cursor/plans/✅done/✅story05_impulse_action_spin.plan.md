---
name: P5 Impulsen, symplectische structuur en spin
overview: Leg voor dezelfde drager de klassieke momenten en een controleerbare actie- of symplectische kandidaat vast.
todos:
  - id: moments
    content: Onderbouw welke momenten voor de vastgelegde drager bestaan en behouden zijn
    status: completed
  - id: action
    content: Formuleer één bruikbare symplectische of presymplectische structuur
    status: completed
  - id: spin
    content: Leg de resterende rotatie- en kwantisatievragen vast
    status: completed
isProject: true
---

# Story P5 · Impulsen, symplectische structuur en spin

[Epic](✅epic_rc10_ruban_dynamical_selection/✅epic.plan.md) · [Impulsintegralen](../../../SST/FiniteCore/BiotSavartMoments.lean) · [RC10 S7](✅epic_rc10_electron_closure_proof/✅story07_symplectic_action_spin.plan.md) · [Licentie- en bronaudit](../../../Integration/RC8_PROVENANCE_AUDIT.md)

## Doel

Scheid lineaire impuls, hydrodynamische impuls en angulaire grootheden in de concrete gekozen klasse. Bepaal precies welk klassiek generator- of actiestatement uit bewijs volgt. Gebruik P4 voor een koppeling aan een evenwicht. Het bestaande literatuurepic behandelt een aparte geregulariseerde filamentactie.

## Werk en acceptatie

- [x] Leg definities, eenheden, referentiepunt en oorsprongsafhankelijkheid vast. Hergebruik bestaand bewijs van integreerbaarheid van de compact gedragen momenten. Onderbouw eventuele absolute snelheidsmomenten met de benodigde sterkere vervalvoorwaarden. Een conform bewijs van behoud of een energie–impulsafleiding vraagt eigen compensatie- en randvoorwaarden.
- [x] Kies vóór uitvoering één faseruimte en actie- of presymplectische kandidaat. Specificieer de toegelaten variaties, herparametriseringsvrijheid, eventuele quotiëntruimte en symmetriegenerator. Begin met een begrensd Lean-doel, bijvoorbeeld het aantonen van een degeneratierichting of een variatie-identiteit. Bewijs geslotenheid, niet-degeneratie na reductie en Hamilton-dynamica alleen voor de gevallen waar die worden geclaimd.
- [x] Leg vast welke extra representatie, rotatieholonomie, actienormalisatie en kwantisatie nodig zijn voor spin-½ en statistiek. Gebruik de reële klassieke impulsen als invoer voor P6 alleen wanneer de mapping expliciet is. Iedere numerieke vergelijking met ħ of een elektrondoelwaarde komt na het bevriezen van de modelinvoer. Een klassiek moment, integer winding en een eventuele kwantumspinstelling krijgen elk een eigen bewijsstatus.

Acceptatie voor de eerste tranche is een controleerbaar momentum- of actielemma met een nauwkeurig afgebakende resterende reductie. Een onafhankelijke afleiding van spin-½ behoort pas tot de uitvoering wanneer de extra wiskundige en fysische hypothesen zijn geleverd.

Trace · `PO-S4-MOM-01`, `PO-S7-SP-01`, `PO-RC10-P5`, T009/T010/T047/T049/T058/T081 · `Verification/ImpulseActionSpin.lean` PASS (`-DwarningAsError=true`, SHA-256 `A682272F8CB1EB1135A0E2A7FB46B2B3AA406F611F51B3DA3506B6E4FA71DF2E`, 6 endpoints uitsluitend `[propext, Classical.choice, Quot.sound]`): oorsprongsverschuivingswetten voor `P_hd` en `J_hd`, scheefsymmetrie en `f • ω`-degeneratiekern van de KKS-2-vorm, en scheiding van klassieke impuls vs. kwantumspin-½. Quotiënt-niet-degeneratie en kwantisatie blijven open. [P5/P6-rapport](../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md)

Trace · `Verification/IsovorticalImpulse.lean` · De curl-identiteit, beide impulsvariaties en oorsprongsinvariantie van de lineaire hydrodynamische impuls volgen voor de compacte solenoïdale testklasse. Momentbehoud langs de Eulerbaan vraagt nog tijddifferentiatie en compensatie. [P5-rapport](../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#5-story-p5--isovortical-impulse-and-the-story-p4-derivative)

Trace · De impulsbijdrage in de eerste variatie uit P4 is de KKS-paring met de starre generator. De zwakke T064-druktest geeft een afzonderlijke nulparing met de relatieve snelheid. Toegelaten herparametrisering langs de vortexlijnen geeft een nulrichting van beide tangentbeschrijvingen. [Afgerond P4-plan](✅story04_variational_bridge.plan.md)

Trace · Gerichte build met `warningAsError`, kernelreplay en axiomaudit van zeven P5-stellingen geslaagd. Standaardverificatie G0–G6 `PASS`, G7–G9 `NOT_RUN`. De afbakening voor kwantisatie en de open voorwaarden voor reductie en een P6-momentmapping staan in het [P5-rapport](../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#rotation-quantization-and-handoff). [Validatie](../../../VALIDATION.md#rc10-p5--isovortical-impulse-and-rigid-generators)
