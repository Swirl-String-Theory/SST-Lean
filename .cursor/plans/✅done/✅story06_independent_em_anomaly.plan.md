---
name: P6 Onafhankelijke EM-koppeling en anomalie
overview: Test welke klassieke of fysische conclusies een onafhankelijk afgeleide stroom werkelijk draagt.
todos:
  - id: dependency
    content: Audit de complete afhankelijkheidsketen vóór iedere numerieke vergelijking
    status: completed
  - id: current
    content: Specificeer en bewijs de voorwaarden voor een kandidaat-correctiestroom
    status: completed
  - id: falsification
    content: Registreer een vooraf bepaalde toets voor anomalie en gezamenlijke sluiting
    status: completed
isProject: true
---

# Story P6 · Onafhankelijke EM-koppeling en anomalie

[Epic](✅epic_rc10_ruban_dynamical_selection/✅epic.plan.md) · [T058 stroommomenten](../../../SST/FiniteCore/CurrentMoment.lean) · [T059 geometrische respons](../../../SST/FiniteCore/TorusAnomalyCoefficients.lean) · [Onafhankelijke afleidingsroadmap](../../../Integration/RC9_INDEPENDENT_DERIVATION_ROADMAP.md)

## Doel

Herleid de herkomst van lading, stroom, impulsmoment, schaal en anomalie tot een auditeerbare afhankelijkheidsketen. Begin met de algebra die onafhankelijk van fysische identificaties kan worden getoetst. Gebruik dezelfde gecertificeerde toestand uit de andere stories voor een eventueel gezamenlijk observabelenresultaat.

## Werk en acceptatie

- [x] Bevries modelinvoer en audit de herkomst ervan op doelafhankelijkheid. Leg per massa-, ladings-, spin-, moment- en anomalieroute vast welke invoer metrologisch gemeten, geometrisch aangenomen, onafhankelijk afgeleid of aan het doel gekalibreerd is. Volg ook indirecte invoer in geometrie, normalisatie, brondata en correctietermen. Publiceer of vergelijk voorspellingen pas na die scheiding.
- [x] Hergebruik de precieze proportionaliteitshypothesen van het T058-`g=1`-resultaat. Specificeer voor een kandidaat-correctiestroom constitutieve koppeling, continuïteitsvergelijking, dimensies, absolute ladingsnormalisatie en convergente momentintegralen. De eerste tranche mag één onafhankelijk controleerbare correctie- of no-go-stelling opleveren terwijl fysieke identificatie openblijft. Gebruik behouds- of stabiliteitsuitspraken pas na hun eigen bewijs.
- [x] Behandel `b²=(9/5)(α/π)` uit T059 als opgegeven identificatie zolang de herkomst die relatie vereist. Voor een onafhankelijke anomalietoets moet de relatie wegvallen uit de invoer of zelfstandig uit vooraf gefixeerde gegevens worden afgeleid. Leg waarnemingen, onzekerheidsbudget, negatieve controles en acceptatiegrenzen vóór vergelijking vast. Rapporteer per tak `TARGET_DEPENDENT`, `UNRESOLVED` of de bewezen onafhankelijke reikwijdte. Een afzonderlijke dimensieloze g-test kan ook zinvol zijn wanneer absolute massa, lading of dichtheid openblijft.

Een definitieve Electron Closure vereist één gezamenlijke toestand met onafhankelijke normalisaties voor alle geclaimde observabelen. De uitvoerbare audits en begrensde falsificaties kunnen al eerder worden afgerond.

Trace · `PO-S6-G-01`, `PO-S8-AN-01`, `PO-RC10-P6`, T001/T007/T033/T037/T055/T058/T059 · `Verification/EmIndependenceAudit.lean` PASS (`-DwarningAsError=true`, SHA-256 `08551ED6EAB93A2FD8D5AB9E9B1C94C0FF85CF909432E261C7D7435ED599FCE6`, 4 endpoints uitsluitend `[propext, Classical.choice, Quot.sound]`): herkomstclassificatie (`T059` = `targetDependent`), `T058` `g = 1` no-go en `g = 2` correctiestroomcriterium, en kernel-geverifieerde `T059` tweede-orde falsificatiekloof (`> 0.376`, `> 114%` t.o.v. QED `C₂`). Onafhankelijke fysische afleiding van `b`, `Q`, `m_e` blijft open. [P5/P6-rapport](../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md)

Trace · De herkomstaudit onderscheidt de native P1/P4/P5-drager T(2,3) van de scalaire T059-test voor T(3,2). Het coëfficiëntvenster, de nulcontroles en de grenzen voor een toekomstige fysische vergelijking zijn vastgelegd. [Protocol](../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#6-story-p6--same-state-current-test-and-independent-anomaly-protocol)

Trace · `Verification/IsovorticalCurrent.lean` gebruikt de P4-raakrichting en de P5-curl- en impulsidentiteiten voor een compacte divergentievrije correctiestroom. De vectoriële T058-test en de (g=1)-nulcontrole zijn bewezen. De P4-energiebrug en materiële afgeleide, het P5-impulsbehoud en de fysieke stroom-, ladings- en momentnormalisaties blijven open. [P4](✅story04_variational_bridge.plan.md) · [P5](✅story05_impulse_action_spin.plan.md)

Trace · De ongewijzigde T059-coëfficiënt valt buiten het geregistreerde QED-venster. De proef legt een noodzakelijke intervalvoorwaarde op aan een hypothetische kwadratische geometriecorrectie. Negen publieke P6-stellingen doorstonden de gerichte build, kernelreplay en axiomaudit. Standaardverificatie G0–G6 `PASS`, G7–G9 `NOT_RUN`. Voor een fysische anomalietoets of gezamenlijke sluiting zijn de onafhankelijke invoer en foutbudgetten nog niet beschikbaar. [Validatie](../../../VALIDATION.md#rc10-p6--isovortical-correction-current-and-t059-coefficient-test)
