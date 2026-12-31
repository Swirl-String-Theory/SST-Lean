---
name: Story 01 Bewijsbasis en rapportage
overview: Align registry obligations, release provenance and app_07 evidence with the exact covered SST-Lean snapshot.
todos:
  - id: snapshot
    content: Identify the commit, covered source, certificate and accepted release separately.
    status: completed
  - id: reconcile
    content: Reconcile T036 obligations and RC10 documentation with exact proof and acceptance records.
    status: completed
  - id: report
    content: Define an app_07 provenance and status contract with negative cases.
    status: completed
  - id: verify
    content: Verify the affected records against the pinned source and record execution outcomes.
    status: completed
isProject: true
---

# Story 01 · Bewijsbasis en rapportage

[Epic](epic.plan.md) · [Audit](AUDIT.md)

- [x] Leg commit, registervingerafdruk, toolchain, certificaatdekking en geaccepteerde distributie naast elkaar. Controleer bestaande bron- en archiefhashes met de huidige verifier en rapporteer platform en uitgevoerde gates per bronidentiteit. Gebruik het laatste afgeronde Story 05-resultaat of een aantoonbaar opvolgend afgerond resultaat. Inventariseer lokaal werk apart.
- [x] Verzoen de T036-tekst over de as, concrete atlas en gladde inverse met `rubanTubularSmoothDiffeomorphism_exists` en het RC6.5.2-campagnerapport. Controleer aparte claims over de middellijn en de algemene quotientinterface tegen hun precieze statements. Leg meetkundige reach-ondergrens, exacte reach en discrete A008-correspondentie afzonderlijk vast. Laat historische RC6.5.1-statusdeclaraties als provenance herkenbaar. Verduidelijk in de README welke RC10-bronhash bij de Linux-distributie en welke bij de bewaarde Windows-mislukking hoort.
- [x] Specificeer voor app_07 de velden voor Git-commit, registerhash, certificaathash, gekoppelde bronhashes, exact ID-bereik met gereserveerde/gedeelde nummers en vier afzonderlijke statussen voor extractie, certificering, fysieke sluiting en empirische uitvoering. Maak bronverwisseling, verouderde aantallen en uitnodigende labels testbaar. Voor wijzigingen aan app_07 is een overdracht naar Workbench voldoende onder dit plan.
- [x] Valideer de bij deze tranche gewijzigde documenten en metadata. Gebruik de bestaande regressies voor register en export waar van toepassing. Bij een registerwijziging volgt de voorgeschreven `python -B Verification/certify.py` en een brongebonden validatievermelding. Gebruik de [releaseverpakkingstandaard](../../../Integration/RELEASE_PACKAGING_STANDARD.md) als later een distributie wordt voorbereid.

**Acceptatie.** Een lezer kan per getal en status het exacte bewijsstuk openen. De reporter herkent een verkeerd gekoppeld certificaat. Een gedeeltelijk afgedekte werkboom, een Linux-only package en een zelfstandig gemeten resultaat blijven herkenbaar.

## Trace

- Uitvoeringsbaseline `ff8035b5f92c278f7d53431d542390f35c8171e0`. De enige gewijzigde padinhoud in de 421 bronhashes van Story 08 is de T036-tekst in het register. De negatieve controle met het Story 08-certificaat detecteert die wijziging.
- [Workbench-overdracht](../../../Integration/APP07_SST_LEAN_EVIDENCE_CONTRACT.md) met negatieve acceptatiegevallen.
- `export_release.py --verify-only` accepteert RC6.5.2 en RC10 in hun eigen verificatiemodus. Voor de bewaarde mislukte Windows-poging meldt de verifier een verschil tussen exportindex en bron-ZIP.
- De [eerste certificeringspoging](../../../.lake/certification/projectaudit-story01-current/CERTIFICATE.json) is tijdens G2 afgebroken toen het toegewezen geheugen van de replay boven 70 GB uitkwam. De vervolgrun gebruikt `LEAN_NUM_THREADS=2` met dezelfde bron.

- Nieuwe Windows-certificering PASS op 421 geverifieerde bronhashes. G2 replayde 159 modules en G6 voerde 227 Python-tests uit. [Certificaat](../../../.lake/certification/projectaudit-story01-two-threads/CERTIFICATE.json). SHA-256 e6a8072370556e023bd5e716c8b2e311cfff5e83d8dfabcb8d4ac78df1b543c3.
