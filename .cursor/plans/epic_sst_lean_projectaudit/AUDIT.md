# SST-Lean · bewijs- en projectaudit

## Bronnen en methode

De audit vergelijkt de twee aangeleverde bijlagen met de Git-bronnen, het theoremregister, een bestaand Windows-certificaat, de releasedossiers en de actieve plannen. Inhoudelijke steekproeven zijn teruggezocht tot Lean-declaraties en hun expliciete aannames. Het certificaat en de daarin opgenomen LF-bronhashes zijn opnieuw gelezen en gecontroleerd. De audit heeft geen Lean-build, kernelreplay, Python-regressies, externe bronacquisitie of ZIP-validatie uitgevoerd.

| Bron | Identiteit | Gebruik |
|---|---|---|
| [SST-Lean-visual-v0.3.5.pdf](/C:/Users/oscar/Downloads/SST-Lean-visual-v0.3.5.pdf) | 142 pagina's, SHA-256 `5749e728f532498004b27489d8a77114eba22e29e58260078dd4abc0623b3c6c` | Momentopname van `116cb383`. De rapportkop noemt app_07 v0.3.4 en het Lean-project v0.3.1. De aanduiding v0.3.5 in de bestandsnaam identificeert de bijlage. |
| [Auditing_Fluid_Dynamic_Models_of_Electrons.srt](/C:/Users/oscar/Downloads/Auditing_Fluid_Dynamic_Models_of_Electrons.srt) | 584 ondertitelblokken, tot 35:17, SHA-256 `d4f7e9e354d418f2885a2be1fc080bb5fa1d92d52e347355af40ca0ea2931aa8` | Reviewobservaties en tijdcodes. De telling in het gesprek correspondeert met een oudere stand. |
| Werkbasis | `ba682035f1a250deead616e085bbfe67398150a1`, Lean `4.34.0-rc2`, Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0` | Actuele gecommitteerde bron bij inspectie. |
| [Story 05-certificaat](../../../.lake/certification/extended-story05-windows/CERTIFICATE.json) | Bestand-SHA-256 `d4067e04601d5dc10185fbcf8ea28b3c97330f84d43a46c36c86798c5b33a069` | Bestaand uitvoeringsbewijs. Alle 409 LF-genormaliseerde bronhashes uit het certificaat komen overeen met de lokaal aanwezige, gedekte bestanden. |

## Vijf zichtbare standen

| Stand | Geobserveerd | Betekenis |
|---|---|---|
| Reviewgesprek, 03:13–03:36 | 78 families, 2.226 declaraties, vier als `PROVEN` aangeduide families | Ouder telmoment. De vier slaan op het label van families, met 2.226 als declaratieaantal. |
| PDF, pp. 1–2 en 132–137 | 86 families, 2.388 declaraties, 4 `PROVEN`, 81 `CONDITIONAL`, 1 `OPEN` | Geteld en gecontroleerd tegen het Git-register op `116cb383`. De rapportgenerator deed een statische broncontrole en meldt `INDEPENDENT_PROOF_RUN = NOT_EXECUTED`. |
| Actuele commit, T090–T091 | 88 families en 2.442 unieke declaraties, tegenover het PDF 54 declaraties erbij | T090 voegt 32 declaraties toe en T091 voegt er 22 toe. De 86 oudere registerrijen zijn gelijk. |
| Actuele werkmap, Story 06 | Lokale wijzigingen aan twee actieve planbestanden en een ongevolgd `SST/Quantum/HilbertStatesBornRule.lean` op het controlemoment | Bronwerk aan onder meer Born-normalisatie, Lüders en Robertson. Het bestand staat buiten `SST.lean`, het register en het Story 05-certificaat. T092–T093 zijn in bewerking. T094–T097 staan gepland. |
| Geaccepteerde distributie | `v0.3.1-RC6.5.2`, 1.205 declaraties, `WORKING_BASELINE_ACCEPTED = true`, `RELEASE_QUALIFIED = false` | Eigen historische bronidentiteit. Nieuwere ontwikkelcertificaten verplaatsen deze aanwijzer pas via het releaseproces. |

[Register](../../../THEOREM_REGISTRY.json) · [Lean-hoofdingang](../../../SST.lean) · [VALIDATION](../../../VALIDATION.md) · [Afgerond T082–T097-epic](../✅done/✅epic_extended_sst_t082_t097/✅epic.plan.md) · [CURRENT_RELEASE](../../../Releases/v0.3.1/CURRENT_RELEASE.json)

De tabel beschrijft het controlemoment van de oorspronkelijke audit. De uitvoeringsbaseline is inmiddels `ff8035b5`. T092–T097 zijn geregistreerd. De nieuwe bewijsstatus staat in [VALIDATION](../../../VALIDATION.md).

De geregistreerde reeksen zijn **T001–T059 en T063–T091**. T060 is een aanvullend diagnostisch dossier. T061 en T062 zijn onder oudere geregistreerde families verantwoord, onder meer T015. Dit zijn dus drie gaten in de ID-reeks, geen drie ontbrekende bewijsimplementaties. [Roadmap](../../../ROADMAP.md) · [T061](../../../Integration/T061_FINITE_CORE_REALIZATION.md) · [T062](../../../Integration/T062_WHOLE_SPACE_BIOT_SAVART.md)

## Wat het certificaat wel draagt

- **Formele uitvoering.** De Story 05-run is een opgenomen Windows-run met `execution_status = PASS`, 150 gereplayde modules en volgens het validatieverslag 215/215 Python-tests. G0–G4 en G6 hebben `PASS`. G5 heeft afzonderlijke velden. De audits zijn uitgevoerd met `PASS`, de canonieke routes zijn `TARGET_DEPENDENT` en de onderzochte onafhankelijke routes en fysieke sluiting zijn `UNRESOLVED`. G7–G9 staan op `NOT_RUN`.
- **Proof coverage.** 87 families hebben `PROOF_DECLARED` en zijn in het certificaat als kernelgecontroleerd geregistreerd. De resterende familie T037 heeft `UNRESOLVED`. De fysieke toepasbaarheid is bij 83 families `CONDITIONAL` en bij vijf `NOT_APPLICABLE`. Alle 88 families hebben empirisch `NOT_RUN`. Dit zijn verschillende dimensies van het register.
- **Samenstelling.** Het certificaat classificeert 1.506 declaraties als inhoudelijk bewijs, 322 als identiteit, 256 als definitie, 140 als conditionele reductie, 126 als metadata, 55 als alias, 25 als constructieve getuige en 12 als herformulering van een hypothese. Nul zijn ongeclassificeerd. T015 en T036 omvatten samen 1.005 geregistreerde declaraties. Telling is nuttig voor dekking en onderhoud, terwijl het exacte statement de bewijskracht bepaalt.
- **Open register.** 163 open vermeldingen verdeeld over 65 families. Sommige onderzoeksverplichtingen zijn gedeeld of historisch geformuleerd. Zie bij T036 het verschil tussen de reeds bewezen versie met concrete atlas en de ruimere of nog niet afgestemde formuleringen.
- **Distributie.** De gewone RC10-map vermeldt een Linux-only certificaat en bronvingerafdruk `023080bc…`. De afzonderlijke mislukte Windows-poging heeft `KERNEL_REPLAY = FAIL` en bronvingerafdruk `571f3215…`. De README koppelt de Windows-fout aan de gewone RC10-map. Beide dossiers moeten afzonderlijk herkenbaar zijn. Het v0.3.x-beleid verlangt voor een formeel gekwalificeerde distributie onder meer brongebonden Windows- én Linux-evidence. G7–G9 worden volgens dat beleid apart gerapporteerd.

[Story 05-certificaat](../../../.lake/certification/extended-story05-windows/CERTIFICATE.json) · [VALIDATION](../../../VALIDATION.md) · [README](../../../README.md) · [RC10 Linux](../../../Releases/v0.3.1/RC10/ACCEPTANCE.json) · [RC10 Windows-poging](../../../Releases/v0.3.1/RC10-BROKEN-CERTIFICATION_INCOMPLETE/ACCEPTANCE.json) · [Releasebeleid](../../../Integration/RELEASE_PACKAGING_STANDARD.md)

## Inhoudelijke controle van de review

| Onderwerp en bron | Wat de lokale bron draagt | Gevolg voor het vervolg |
|---|---|---|
| T001–T003, 05:02–14:05, PDF pp. 6–10 | Dimensiecontrole en modellen met expliciete kinematische invoer. De constante tangentiële baansnelheid en positieve radius zijn aannames van T002–T003. Mogelijke doelafhankelijkheid zit in de fysieke keuze van de invoer. | Rapporteer formule, modelaanname en gekalibreerde invulling apart. |
| T024, T034–T035, 15:02–19:15, PDF pp. 37–38 en 47–49 | Voor het contactvrije genormaliseerde Option B-model met `A = 1/(4π)` geeft T024 het minimum `1/(2π)`. Een bijkomende restterm kan het minimum verschuiven. Bij een bestaand stationair punt en `|G′(y)| ≤ ε` geldt afstand hoogstens `ε/π`. Voor een bestaande globale minimizer met `|R| ≤ δ` geldt hoogstens `2√(δ/π)`. Een verschuiving hoeft niet op te treden. | Verifieer de restterm en de relevante afgeleide voor een gekozen continuümprofiel voordat de bounds daar worden toegepast. Een radiusminimum is een modelresultaat. |
| T012–T016 en T036, 20:25–23:35, PDF pp. 23–28 en 51–56 | De analytische Ruban-referentielintstelling geeft de werkelijke Gauss-integraal `−6` voor de vastgelegde oriëntatie en `0 < ε < R₀(1−b)`. De gladde concrete atlas met inverse bestaat op de gecertificeerde buis. Voor `0.150 ≤ b ≤ 0.156` is ongeveer `0.140385 R₀` een gecertificeerde reach-ondergrens. | Registreer de concrete atlas als geleverd binnen haar domein. Houd exacte reach, de discrete A008-lift en de algemene T014-writhe/twist-restschatting expliciet open. |
| T061–T063, PDF pp. 84–89 | Er zijn een niet-triviale gladde compact gedragen solenoïdale vorticiteit, een werkelijk Biot–Savart-veld op heel ℝ³ en onder fase- en buisvoorwaarden heliciteit `Γ²(m−6)`. Kelvin, Cauchy-transport en het behoud van materiële linking vragen een passende stroming of materiële vervorming. | Gebruik deze resultaten als invoer voor T064. Een algemene uniciteit van het div–curl-probleem met verre-veldklasse en ruimere regulariteit blijft open. |
| T064–T065, PDF pp. 90–93 | T064 reduceert het bestaan van een gladde relatieve Eulerdruk tot geslotenheid van de drukvorm voor een voorgeschreven rigide beweging. T065 levert relatieve-energieschattingen op een eindig interval en linkingbehoud onder gecontroleerde positieafwijking. Eerdere intervalberekeningen rapporteren obstructies voor specifieke voorgeschreven profielen. | De grootste inhoudelijke hefboom is een expliciete niet-nul-drager met geverifieerde drukcompatibiliteit of een begrensde obstructie. Duurzame orbitale stabiliteit blijft een apart doel. |
| T037 en T066–T070, 23:50–27:08, PDF pp. 55–56 en 94–100 | Herschaling met twee vrije parameters laat binnen het onderzochte klassieke Euler-model de absolute schaal onbepaald. T066 bevat conditionele identificaties uit fasewinding of twee onafhankelijke absolute observabelen. T069–T070 hebben formele inertie- en energierelaties, met nog open drager, absolute normalisatie en dichtheidsherkomst. | Een berekening op hogere resolutie kan een drager scherper toetsen. De toegelaten schaalvrijheid vraagt een nieuwe onafhankelijke voorwaarde. Het auditprogramma bewandelt gedeclareerde afhankelijkheden, dus herkomstinspectie van aannames en normalisaties blijft nodig. |
| T071–T080, 27:37–32:14, PDF pp. 102–112 en 122–123 | Stroom-, spin- en magnetisch-momentcontracten maken uitsluitingen en gezamenlijke consistentie toetsbaar. T079 vereist één drager en één parameterset. T080 geeft falsificatieregels per kanaal en de voorwaarden voor een afgeschermde vergelijking. | De regels gelden voor de getoetste kandidaatklasse en vooraf vastgelegde kanalen. Een verworpen kandidaat sluit alleen de klasse uit waarvoor de hypotheses en het uitsluitingsbewijs gelden. De blinde vergelijking en G7–G9 staan open. |
| T090–T091, na de PDF | T090 bewijst lokale Berry- en ijkidentiteiten voor genormaliseerde eindige toestanden. T091 bewijst onder meer het spectrum van de vlakke producttorus met constante radii en een inverse-derdemachtslimiet. | Bewaar de expliciete modelgrenzen. Een fysieke toestandsbundel, interagerend ijkveld, het spectrum voor de ingebedde torus en de genoemde Workbench-pariteit vragen eigen bewijs. |

[Option B en resttermen](../../../SST/FiniteCore/TargetFreeRadius.lean) · [Ruban-linking](../../../SST/FiniteCore/RubanLinking.lean) · [Gladde atlas](../../../SST/FiniteCore/RubanTubularSmooth.lean) · [Reach](../../../SST/FiniteCore/RubanReach.lean) · [RC6.5.2-campagne](../../../Integration/RC6.5.2_CampaignReport.md) · [T064](../../../Integration/T064_RELATIVE_EQUILIBRIUM.md) · [T065](../../../Integration/T065_VORTEX_STABILITY.md) · [P1A-obstructies](../../../Integration/RC10_P1A_OBSTRUCTION_AUDIT.md) · [T066](../../../SST/ElectronClosure/IndependentCirculation.lean) · [Afhankelijkheidsaudit](../../../Verification/DependencyAudit/audit.py) · [T079](../../../Integration/T079_JOINT_ELECTRON_CLOSURE.md) · [T080](../../../Integration/T080_FALSIFIABLE_PREDICTIONS.md) · [T090](../../../Integration/T090_BERRY_HOLONOMY.md) · [T091](../../../Integration/T091_TOROIDAL_EIGENMODES.md)

## Risico en volgorde

De pijlen geven benodigde invoer voor het voorgestelde vervolgwerk aan.

```mermaid
flowchart LR
    geometry["T036, T061–T062: buis en Biot–Savart-veld"] --> pressure["T064: geverifieerde druk voor een concrete drager"]
    pressure --> material["T049, T063, T065: materieel transport en eindige-tijdsschatting"]
    pressure --> inertia["T069–T070: inertie en rustenergie"]
    scale["T066–T068: onafhankelijke absolute schaal"] --> inertia
    inertia --> joint["T079–T080: gezamenlijke sluiting en toets"]
    em["T071–T078: onafhankelijke stroom- en spinrealisatie"] --> joint
```

1. **Bron- en statusverwisseling, direct oplosbaar.** Pak RC10, de T036-obligaties en de app_07-uitvoer aan met controleerbare bronverwijzingen. Het PDF geeft zijn statische grens al aan. Maak dezelfde scheiding zichtbaar op de titelpagina en in de exportvelden, waar lezers de aantallen tegenkomen.
2. **Dragerprobleem, grootste inhoudelijke blokkade.** De keten loopt van buisgeometrie en vorticiteit via Biot–Savart naar drukcompatibiliteit, materieel transport en eindige-tijdsschattingen. De bestaande ringbenchmark maakt zichtbaar of het toetsgereedschap een positieve en een negatieve controle kan onderscheiden. Ga daarna pas naar een grotere Ruban-kandidaatruimte.
3. **Absolute schaal, onafhankelijke blokkade.** Ook een succesvolle dimensieloze Euler-kandidaat laat de vraag open welke fysische invoer de absolute circulatie, lengte en energienormalisatie bepaalt. Kies één route met een controleerbare herkomst. Scheid een algebraïsche reconstructie van een vooraf vastgelegde voorspelling.
4. **Breedteontwikkeling, bestaand traject.** T092–T097 blijven in hun actieve epic. Toets iedere nieuwe brug op het rijkste reeds aantoonbare resultaat en geef afzonderlijk aan welke fysische identificatie nodig blijft. De oplevering van nieuwe kwantumdeclaraties verandert de T064- of T066-bewijsverplichting alleen wanneer een expliciete brug die sluit.

De voorgestelde uitvoeringsgrenzen en stopcriteria staan in het [verbeterplan](epic.plan.md).
