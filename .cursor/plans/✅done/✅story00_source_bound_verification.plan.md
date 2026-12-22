---
name: P0 Bronbinding en actuele verificatie
overview: Herleid de PDF-waarschuwing tot de juiste bronversie en certificering.
todos:
  - id: identity
    content: Koppel rapport, archieven en werkboom aan exacte fingerprints
    status: completed
  - id: audit
    content: Verifieer G0–G6 en leg de afzonderlijke EulerBridge-evidence vast
    status: completed
  - id: reporting
    content: Specificeer controleerbare labels voor het volgende Visualizer-rapport
    status: completed
isProject: true
---

# Story P0 · Bronbinding en actuele verificatie

[Epic](../epic_rc10_ruban_dynamical_selection/epic.plan.md) · [RC10-bron](../../../Releases/v0.3.1/RC10/EXPORT_INDEX.json) · [Publicatiebeleid](../../../Integration/RELEASE_PACKAGING_STANDARD.md)

## Doel

Maak van iedere gate-status herleidbaar tegen welke bron die is uitgevoerd. Gebruik de recente T065-bewijzen als baseline voor de onderzoekstranches, mits de aangeboden bronbytes en locks overeenkomen. P0 verandert geen wiskundige claim.

## Werk en acceptatie

- [x] Vergelijk het Visualizer-inputcontract met de bewijsinventaris van het T064- en T065-checkpoint, de originele RC7/RC8/RC10-archieven, het mislukte RC10-pakket en `CURRENT_RELEASE.json`. Leg per object bronhash, wiskundige hash, toolchain, Mathlib-lock, certificaat-hash, uitvoeringstijd en status vast. Noteer afzonderlijk de HEAD-identiteit en eventuele lokale wijzigingen. Markeer de bron van de geïmporteerde G2-`FAIL` als ongetraceerd als de exacte ingang niet kan worden aangetoond.
- [x] Controleer voor de gekozen startsnapshot de archief- en certificaatbinding. Voer bij een gevraagde onafhankelijke hercontrole of bronwijziging G0–G6 uit op een schoon uitgepakt, gefixeerd bronarchief via `python -B Verification/certify.py`. Leg kernelreplay, bidirectionele registerdekking, axiomacontrole en exitcodes vast. Leg een afzonderlijke EulerBridge-run vast wanneer die voor een story wordt geclaimd. Bewaar een mislukte run met eigen fingerprint.
- [x] Maak een rapportagecontract met één controlevoorbeeld waarin een oud FAIL en een nieuwer PASS voor verschillende bronversies tegelijk zichtbaar zijn. Gebruik labels voor historisch, brongebonden, onbevestigd en niet uitgevoerd. Verifieer dat een pass van G5-audituitvoering de onopgeloste fysische toestand intact laat. Een wijziging aan de Visualizer in Workbench hoort bij een apart geautoriseerd werkstuk.

P1–P3 mogen de al gecontroleerde T065-bron gebruiken zolang hun exacte Lean-baseline met het checkpoint overeenkomt. Een actuele bronintegriteitsfout blokkeert acceptatie van afhankelijke resultaten. De PDF-waarschuwing op zichzelf blokkeert verder onderzoek niet.

## Trace

`PO-S9-CERT-01` · De bron-, wiskunde- en lockfingerprints zijn opnieuw berekend uit de T064- en T065-archieven. Het T065-archief is de gekozen baseline. G0–G6 en de aparte EulerBridge-evidence zijn geverifieerd via de bestaande verzegelde uitvoering. De herkomst van de PDF-import is op pad en inputhash vastgelegd, met de uitvoering erachter ongetraceerd. Het rapportagecontract bevat het FAIL/PASS-controlevoorbeeld. Een nieuwe certificeringsrun voor de afwijkende werkboom staat op `NOT_RUN`. [P0-bewijsregister](../../../Integration/RC10_RUBAN_P0_SOURCE_BINDING.md)
