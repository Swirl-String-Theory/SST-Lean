---
name: P6 Onafhankelijke EM-koppeling en anomalie
overview: Test welke klassieke of fysische conclusies een onafhankelijk afgeleide stroom werkelijk draagt.
todos:
  - id: dependency
    content: Audit de complete afhankelijkheidsketen vóór iedere numerieke vergelijking
    status: pending
  - id: current
    content: Specificeer en bewijs de voorwaarden voor een kandidaat-correctiestroom
    status: pending
  - id: falsification
    content: Registreer een vooraf bepaalde toets voor anomalie en gezamenlijke sluiting
    status: pending
isProject: true
---

# Story P6 · Onafhankelijke EM-koppeling en anomalie

[Epic](epic.plan.md) · [T058 stroommomenten](../../../SST/FiniteCore/CurrentMoment.lean) · [T059 geometrische respons](../../../SST/FiniteCore/TorusAnomalyCoefficients.lean) · [Onafhankelijke afleidingsroadmap](../../../Integration/RC9_INDEPENDENT_DERIVATION_ROADMAP.md)

## Doel

Herleid de herkomst van lading, stroom, impulsmoment, schaal en anomalie tot een auditeerbare afhankelijkheidsketen. Begin met de algebra die onafhankelijk van fysische identificaties kan worden getoetst. Gebruik dezelfde gecertificeerde toestand uit de andere stories voor een eventueel gezamenlijk observabelenresultaat.

## Werk en acceptatie

- [ ] Bevries modelinvoer en audit de herkomst ervan op doelafhankelijkheid. Leg per massa-, ladings-, spin-, moment- en anomalieroute vast welke invoer metrologisch gemeten, geometrisch aangenomen, onafhankelijk afgeleid of aan het doel gekalibreerd is. Volg ook indirecte invoer in geometrie, normalisatie, brondata en correctietermen. Publiceer of vergelijk voorspellingen pas na die scheiding.
- [ ] Hergebruik de precieze proportionaliteitshypothesen van het T058-`g=1`-resultaat. Specificeer voor een kandidaat-correctiestroom constitutieve koppeling, continuïteitsvergelijking, dimensies, absolute ladingsnormalisatie en convergente momentintegralen. De eerste tranche mag één onafhankelijk controleerbare correctie- of no-go-stelling opleveren terwijl fysieke identificatie openblijft. Gebruik behouds- of stabiliteitsuitspraken pas na hun eigen bewijs.
- [ ] Behandel `b²=(9/5)(α/π)` uit T059 als opgegeven identificatie zolang de herkomst die relatie vereist. Voor een onafhankelijke anomalietoets moet de relatie wegvallen uit de invoer of zelfstandig uit vooraf gefixeerde gegevens worden afgeleid. Leg waarnemingen, onzekerheidsbudget, negatieve controles en acceptatiegrenzen vóór vergelijking vast. Rapporteer per tak `TARGET_DEPENDENT`, `UNRESOLVED` of de bewezen onafhankelijke reikwijdte. Een afzonderlijke dimensieloze g-test kan ook zinvol zijn wanneer absolute massa, lading of dichtheid openblijft.

Een definitieve Electron Closure vereist één gezamenlijke toestand met onafhankelijke normalisaties voor alle geclaimde observabelen. De uitvoerbare audits en begrensde falsificaties kunnen al eerder worden afgerond.

Trace · `PO-S6-G-01`, `PO-S8-AN-01`, T066–T080-contracten · uitvoering pending.
