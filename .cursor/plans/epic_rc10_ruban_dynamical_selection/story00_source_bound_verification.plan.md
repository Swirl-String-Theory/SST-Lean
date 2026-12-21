---
name: P0 Bronbinding en actuele verificatie
overview: Herleid de PDF-waarschuwing tot de juiste bronversie en certificering.
todos:
  - id: identity
    content: Koppel rapport, archieven en werkboom aan exacte fingerprints
    status: pending
  - id: audit
    content: Verifieer G0–G6 en leg de afzonderlijke EulerBridge-evidence vast
    status: pending
  - id: reporting
    content: Specificeer controleerbare labels voor het volgende Visualizer-rapport
    status: pending
isProject: true
---

# Story P0 · Bronbinding en actuele verificatie

[Epic](epic.plan.md) · [RC10-bron](../../../Releases/v0.3.1/RC10/EXPORT_INDEX.json) · [Publicatiebeleid](../../../Integration/RELEASE_PACKAGING_STANDARD.md)

## Doel

Maak van iedere gate-status herleidbaar tegen welke bron die is uitgevoerd. Gebruik de recente T065-bewijzen als baseline voor de onderzoekstranches, mits de aangeboden bronbytes en locks overeenkomen. P0 verandert geen wiskundige claim.

## Werk en acceptatie

- [ ] Vergelijk het Visualizer-inputcontract met de bewijsinventaris van het T064- en T065-checkpoint, de originele RC7/RC8/RC10-archieven, het mislukte RC10-pakket en `CURRENT_RELEASE.json`. Leg per object bronhash, wiskundige hash, toolchain, Mathlib-lock, certificaat-hash, uitvoeringstijd en status vast. Noteer afzonderlijk de HEAD-identiteit en eventuele lokale wijzigingen. Markeer de bron van de geïmporteerde G2-`FAIL` als ongetraceerd als de exacte ingang niet kan worden aangetoond.
- [ ] Controleer voor de gekozen startsnapshot de archief- en certificaatbinding. Voer bij een gevraagde onafhankelijke hercontrole of bronwijziging G0–G6 uit op een schoon uitgepakt, gefixeerd bronarchief via `python -B Verification/certify.py`. Leg kernelreplay, bidirectionele registerdekking, axiomacontrole en exitcodes vast. Leg een afzonderlijke EulerBridge-run vast wanneer die voor een story wordt geclaimd. Bewaar een mislukte run met eigen fingerprint.
- [ ] Maak een rapportagecontract met één controlevoorbeeld waarin een oud FAIL en een nieuwer PASS voor verschillende bronversies tegelijk zichtbaar zijn. Gebruik labels voor historisch, brongebonden, onbevestigd en niet uitgevoerd. Verifieer dat een pass van G5-audituitvoering de onopgeloste fysische toestand intact laat. Een wijziging aan de Visualizer in Workbench hoort bij een apart geautoriseerd werkstuk.

P1–P3 mogen de al gecontroleerde T065-bron gebruiken zolang hun exacte Lean-baseline met het checkpoint overeenkomt. Een actuele bronintegriteitsfout blokkeert acceptatie van afhankelijke resultaten. De PDF-waarschuwing op zichzelf blokkeert verder onderzoek niet.

Trace · `PO-S9-CERT-01` · bestaande T065-bronbinding reeds gecontroleerd bij het opstellen van de epic · uitvoering van deze story pending.
