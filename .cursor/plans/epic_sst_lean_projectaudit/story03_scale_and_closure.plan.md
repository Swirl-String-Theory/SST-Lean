---
name: Story 03 Onafhankelijke schaal en elektronobservabelen
overview: Audit one dimensionful scale-selection route before interpreting inertia, rest energy or joint electron closure as predictions.
todos:
  - id: route
    content: Select one T066 scale route and list all required independent inputs.
    status: pending
  - id: provenance
    content: Cross-check declared dependencies against source expressions and metrological provenance.
    status: pending
  - id: prediction
    content: Define prerequisites and a blind prediction test using T069 and T079-T080.
    status: pending
isProject: true
---

# Story 03 · Onafhankelijke schaal en elektronobservabelen

[Epic](epic.plan.md) · [Audit](AUDIT.md)

- [ ] Selecteer één route uit [T066](../../../SST/ElectronClosure/IndependentCirculation.lean). Kandidaten zijn fysisch gerechtvaardigde fasekwantisatie met herleidbare circulatie-eenheid en onafhankelijke lengtesluiting, of een volledig geïdentificeerd paar absolute observabelen uit `(E,H)`, `(E,P)` en `(E,J)` met de bijbehorende niet-degeneratie- en herkomstvoorwaarden. Leg vooraf vast waarom de invoer onafhankelijk is en welke schaalvrijheid nog overblijft. Geef bij ontbrekende invoer per grootheid aan welke afleiding nodig is.
- [ ] Volg de invoer terug tot bronexpressies, eenheden, meetafhankelijkheden, externe parameters en normalisaties. Gebruik de [afhankelijkheidsaudit](../../../Verification/DependencyAudit/audit.py) voor gedeclareerde relaties en vul die aan met broninspectie voor ontbrekende relaties. Test de klassieke herschaling als tegenvoorbeeld en controleer expliciet doelafhankelijkheden via afgeleide grootheden. Houd `m_e`, `α`, `e` en aangepaste momentdata in hun gedocumenteerde invoer- of toetsrol.
- [ ] Specificeer de doorgang naar [T069](../../../Integration/T069_INERTIAL_MASS.md), [T079](../../../Integration/T079_JOINT_ELECTRON_CLOSURE.md) en [T080](../../../Integration/T080_FALSIFIABLE_PREDICTIONS.md). Dynamische inertie vereist een drukcompatibele rusttak en momentumgevarieerde oplossingen met vastgestelde dichtheidsherkomst. Gezamenlijke sluiting vereist één drager en één vooraf vastgelegde parameterset voor de vier groepen, met vastgelegde kanalen, toleranties, foutbudgetten, invoerhashes en afgeschermde onthulling van toetsdata.

**Acceptatie.** Voor de onderzochte route bestaat een herleidbare, volledige afleiding of een concreet herkomst- of identificeerbaarheidsgat met een stopbesluit. Als een vooraf vastgelegde toets later wordt uitgevoerd, wordt per kanaal `PASS`, `FAIL` of `INCONCLUSIVE` vastgelegd op dezelfde drager en parameterset. `D9` en wetenschappelijke kwalificatie volgen de bestaande criteria.
