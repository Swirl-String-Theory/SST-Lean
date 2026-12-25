---
name: Historische releaseverificatie
overview: Herstel reproduceerbare verificatie van de bewaarde RC6.3, RC6.4, RC6.5.2, RC7, RC8 en RC10 evidence.
todos:
  - id: reproduce-original-verifier
    content: Verifieer iedere release met de eigen gepinde exporter en vergelijk met de huidige verifier
    status: completed
  - id: restore-verification
    content: Herstel historische schemaverificatie en bewijsbinding met regressietests
    status: completed
  - id: isolated-reverification
    content: Verifieer de zes mappen, manifesten en relevante SOURCE/REVIEW-archieven in isolatie
    status: completed
isProject: true
---

# Story 01 · Historische releaseverificatie

[Epic](✅epic.plan.md) · [Auditresultaten](AUDIT.md#historische-releaseverificatie) · [Uitvoerbewijs](../../../../Integration/STORY01_HISTORICAL_RELEASE_VERIFICATION.md) · [RC8 Story 11](../✅epic_rc8_itg_biot_savart_helicity/✅story11_rc8_release_certification.plan.md) · [RC10 S9](../✅epic_rc10_electron_closure_proof/✅story09_formal_certification_evidence.plan.md)

- [x] Herhaal het historische verificatiecommando vanuit de originele bron. Registreer voor RC6.3, RC6.4, RC6.5.2 en RC7 welk rapport de hertelling blokkeert. Vergelijk voor RC8 en RC10 de bestaande exportindex met de werkelijk geverifieerde SOURCE-manifesten. Reconcileer ook de drie afwijkende checksums in het verzegelde RC8-planpakket met de originele bron.
- [x] Voeg compatibiliteit toe voor aantoonbaar ondersteunde historische schema’s. Test ook afwijzing van gewijzigde archiefbytes en vervalste indexvelden. Houd de huidige verificatie-eisen voor nieuwe releases intact. Vereist een distributie een inhoudelijke verpakkingscorrectie, bereid dan een apart voorstel voor een verpakkingsrevisie voor.
- [x] Leg per map de actuele verifieruitkomst, archive CRC, bron- en manifestbinding en status van geïsoleerde tests vast. Controleer specifiek het RC10-REVIEW op de oorspronkelijke eisen voor zelfinspectie. Laat historische ZIP-bestanden, certificaten en vastgelegde acceptatie intact.

Acceptatie behaald: RC6.3, RC6.4, RC6.5.2 en RC7 slagen in standaardmodus (`0` restanten); RC8 slaagt in `historical_research_package_promoted` (`3` gedocumenteerde promotierestanten; 5/5 losse ZIP's en 161/161 geïsoleerde tests `PASS`); RC10 slaagt in `historical_research_package_linux_only` met `5` expliciet gerapporteerde verpakkingsrestanten (inclusief falende `RC10_REVIEW.zip`-zelfinspectie) en een afzonderlijk voorstel voor `v0.3.1-RC10-r1`. Originele archieven en certificaten onder `Releases/` zijn ongewijzigd. G7–G9 blijven `NOT_RUN`. [Volledig rapport](../../../../Integration/STORY01_HISTORICAL_RELEASE_VERIFICATION.md)
