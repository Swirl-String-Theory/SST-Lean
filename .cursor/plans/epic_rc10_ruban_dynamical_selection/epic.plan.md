---
name: RC10-vervolg voor dynamische selectie van de Ruban-vortex
overview: "P0 voltooid. Toets concrete, niet op elektronobservabelen afgestemde Euler-evenwichten vanaf de verzegelde T065-bron."
todos:
  - id: p0-evidence
    content: P0 Bronbinding, rapportactualiteit en formele verificatie
    status: completed
  - id: p1-residual
    content: P1 Concrete niet-nul Ruban-kandidaat toetsen met het T064-drukresidu
    status: completed
  - id: p2-tubes
    content: P2 Kwantitatieve tubulaire certificaten voor T(3,2) en T(2,5)
    status: pending
  - id: p3-energy
    content: P3 Werkelijke Biot–Savart-energie per windingssector
    status: pending
  - id: p4-variational
    content: P4 Energiekritieke punten, Euler-evenwicht en stabiliteitsvoorwaarden
    status: pending
  - id: p5-action
    content: P5 Hydrodynamische impulsen, symplectische structuur en spin
    status: pending
  - id: p6-independence
    content: P6 Onafhankelijke elektromagnetische koppeling en gezamenlijke falsificatie
    status: pending
isProject: true
---

# Epic · RC10-vervolg voor dynamische selectie van de Ruban-vortex

## Doel

Beantwoord voor één volledig gespecificeerd, niet-nul Ruban-veld of zijn voorgeschreven beweging voldoet aan T064. Een positieve uitkomst vereist een bewijs van globale geslotenheid van de drukvorm. Een negatieve uitkomst vereist een reproduceerbaar obstructiepunt met een bewezen foutgrens en afbakening van het uitgesloten parameterbereik. Gebruik dit resultaat en aparte energie- en geometriebewijzen om af te bakenen welke vormen van dynamische selectie nog te bewijzen zijn.

## Beoordeling van de analyse van 21 december

De hoofdlijn klopt. De repository bevat werkelijke driedimensionale Biot–Savart-velden, eindige-kernheliciteit, materiaaltransport en een Euler-drukcriterium. De analyse beschrijft de T064-snapshot. De huidige werkboom bevat ook T065. De aantallen hieronder zijn opnieuw geteld uit de originele SOURCE-archieven en de vastgelegde checkpoints. Een open verplichting is hier één registerregel.

| Bron | Families | Declaraties | Substantieve bewijzen | Open verplichtingen |
|---|---:|---:|---:|---:|
| RC7 SOURCE | 53 | 1.396 | 855 | 77 |
| RC8 SOURCE | 59 | 1.630 | 1.049 | 82 |
| RC10 SOURCE | 60 | 1.749 | 1.132 | 86 |
| T064-checkpoint, PDF-tussenstand | 62 | 1.852 | 1.204 | 94 |
| T065-checkpoint, huidige wiskundige werkboom | 63 | 1.861 | 1.211 | 98 |

- **Reikwijdte van het register.** De 63 families zijn T001–T059, T063–T065 en T081. T037 staat op `UNRESOLVED`. T061–T062 verwijzen naar hergebruikte Lean-resultaten in de bestaande families. Het ID-bereik tot T081 telt daarom geen 81 bewezen families. De groei meet de registerclassificatie. [Register](../../../THEOREM_REGISTRY.json)
- **T056.** De algemene Lean-stelling geldt voor positieve coprieme `p,q`, inclusief even `q`. De README-aanduiding over even `q` beschrijft een oudere bewijsroute. Er bestaat al een positieve veilige lintbreedte. De open vraag is een bruikbare kwantitatieve grens en een apart ingebed, injectief volledig buiscoördinatenstelsel met eindige-kernrealisatie. De algemene heliciteitsformule vereist een coherente gerealiseerde buis en een atoomloos profiel. [Algemene T056-stellingen](../../../SST/FiniteCore/TorusMeridionalLinking.lean)
- **T015 en T061–T065.** De kinetische energie en heliciteit hebben de beschreven schaalwetten. Bij vaste niet-nul circulatie en een coherente Ruban-realisatie bepaalt de heliciteitsformule de windingssector. T063 is materiaaltransport onder hypotheses. T064 geeft het exacte drukcriterium voor een voorgeschreven beweging. T065 voegt eindige-tijdsschattingen voor snelheids- en vorticiteitsfouten en robuustheid van strandlinking toe. Een concreet niet-nul evenwicht, uniforme orbitale stabiliteit en een energieordening over werkelijke twistsectoren blijven open. [Energie](../../../Integration/T062_WHOLE_SPACE_BIOT_SAVART.md) · [Transport](../../../Integration/T063_MATERIAL_TWIST_TRANSPORT.md) · [Evenwicht](../../../Integration/T064_RELATIVE_EQUILIBRIUM.md) · [Stabiliteit](../../../Integration/T065_VORTEX_STABILITY.md)
- **T058–T059 en T081.** De `g=1`-beperking heeft de hypothesen van de proportionele-stroomstelling. De geometrische anomalierelatie blijft afhankelijk van de gegeven identificatie met α. De 46 T081-declaraties omvatten de Lorentz- en rapiditeitsresultaten. De scalaire klokidentiteit levert op zichzelf geen model van eigentijd voor een Ruban-traject. [T058](../../../SST/FiniteCore/CurrentMoment.lean) · [T059](../../../SST/FiniteCore/TorusAnomalyCoefficients.lean) · [T081](../../../SST/Relativity/Rapidity.lean)
- **Certificering.** Pagina 2 van de PDF onderscheidt de geïmporteerde G2-`FAIL` van de eigen `NOT_EXECUTED`-status. De exacte herkomst van de geïmporteerde status blijft te traceren. Zowel het T064- als het T065-checkpoint heeft brongebonden G0–G6 `PASS`. Voor T065 zijn 119 modules en 167 regressies vastgelegd. G5-audituitvoering is `PASS`, de onafhankelijke fysische closure is `UNRESOLVED`. Het historische mislukte RC10-pakket, het succesvol gecertificeerde RC10-pakket en `CURRENT_RELEASE.json` hebben elk hun eigen identiteit. De huidige releaseverwijzing noemt RC6.5.2. [T065-certificaat](../../../.lake/rc10-checkpoints/t065-vortex-stability/linux/CERTIFICATE.json) · [Historische mislukte RC10-acceptatie](../../../Releases/v0.3.1/RC10-BROKEN-CERTIFICATION_INCOMPLETE/ACCEPTANCE.json) · [RC10-acceptatie](../../../Releases/v0.3.1/RC10/ACCEPTANCE.json) · [Huidige releaseverwijzing](../../../Releases/v0.3.1/CURRENT_RELEASE.json)

## Stories

- [x] P0 · [Bronbinding en actuele verificatie](../✅done/✅story00_source_bound_verification.plan.md). Rapport, checkpoints, werkboom en release zijn afzonderlijk geïdentificeerd. De verzegelde T065-bron is de baseline.
- [x] P1 · [Concreet Ruban-drukresidu](../✅done/✅story01_ruban_pressure_residual.plan.md). Native cirkelvormige-kern Ruban-kandidaat (`χ ≡ 0`, `Γ = 1`, `aStar = 28077/800000`) formeel + met gevalideerde intervalarithmetiek **geobstrueerd over alle `EulerRigidMotion` in `SE(3)`**. Gebruikt de baseline uit P0.
- [ ] P2 · [Tubulaire uitbreiding](story02_torus_tubular_certificates.plan.md). Kwantitatieve certificering van `T(3,2)` en `T(2,5)` met aparte stappen voor geometrie en vorticiteit. Gebruikt de baseline uit P0.
- [ ] P3 · [Biot–Savart-energie per windingssector](story03_winding_energy_comparison.plan.md). Zoek een exacte energierelatie en vergelijk sectoren met foutgrenzen. Gebruikt de baseline uit P0.
- [ ] P4 · [Variatie, evenwicht en stabiliteit](story04_variational_bridge.plan.md). Bewijs een Euler-implicatie voor toegelaten variaties en specificeer een afzonderlijk stabiliteitscriterium. De concrete toepassing gebruikt P1 en P3.
- [ ] P5 · [Impuls, symplectische structuur en spin](story05_impulse_action_spin.plan.md). Klassieke impulsen en actie onder bewezen hypotheses. Kwantisering krijgt een aparte bewijsverplichting. De inventaris gebruikt P0 en koppeling aan een evenwicht gebruikt P4.
- [ ] P6 · [EM-koppeling en falsificatie](story06_independent_em_anomaly.plan.md). Audit de onafhankelijkheid en stel een falsificatiecriterium voor de anomalie op. De audit gebruikt P0 en een fysische afsluitclaim gebruikt P1, P4 en P5.

P1 is de eerste onderzoekstranche. P2 en P3 kunnen doorgaan wanneer P1 op een kandidaat vastloopt. Een positief resultaat in een later stadium mag alleen worden toegepast op dezelfde toestand en dezelfde hypothesen. De hoofdvraag van het bestaande [RC10-plan](../✅done/✅epic_rc10_electron_closure_proof/✅epic.plan.md) en de [huidige queue](../../../Integration/RC10_PROOF_OBLIGATION_QUEUE.json) blijven leidend voor de al geautoriseerde campagne, inclusief `PO-T014-KERNEL-REMAINDER`. Het [literatuurepic](../✅done/✅epic_euler_vortex_literature/✅epic.plan.md) bezit de filamentbenadering, meridionale periode en de druk-Poisson-tegenproef. Deze epic hergebruikt de uitkomsten daarvan zodra ze beschikbaar zijn.

## Uitvoeringsgrens en acceptatie

De uitvoering is gestart met de P0-bronaudit. Het bestaande RC10-besluit beschrijft zijn eigen scope. Uitvoering van volgende tranches, publicatie, nieuwe T-ID’s en wijziging van de scheduler volgen de daarvoor geldende autorisatie. Voor elk uitgevoerd bewijs worden het statement, de hypotheses, de bronsnapshot, de gerichte Lean-build en de daadwerkelijke gate-uitkomsten vastgelegd. Numerieke studies pinnen de invoer, backend, resolutieladder, tolerantie en foutbegroting vóór uitvoering. Registreer een geblokkeerde of negatieve uitkomst met de precieze afhankelijkheid die geraakt wordt. Volg bij uitvoering de lokale plancheckoffs en trace. [RC10-besluit](../../../Integration/Decisions/RC10_EXECUTE.json) · [Releasebeleid](../../../Integration/RELEASE_PACKAGING_STANDARD.md) · [Planconventie](../../rules/plans.mdc)

`EXPLORATORY_NOT_CERTIFIED` en `RELEASE_QUALIFIED=false` blijven de status. Voor G7–G9 geldt het bestaande uitstel tot v0.4.0. Een nieuwe releasekandidaat komt pas in beeld na beoordeling van de onderzoeksuitkomst en van het bijbehorende brongebonden bewijs.

## Trace

- Controle uitgevoerd op de wiskundige werkboom bij HEAD `98a5984e`. T065-sourcefingerprint `5d2c3add8b81b6b29cdc5bce7adf4bec596024477fbe9155a2004f51f9c8d121`, wiskundige fingerprint `0151481c92fb498a890465a49127cf3cb9c935b801d1e4ca9d5e6260c603c848`, certificaat-SHA-256 `21ea3386eda0566a52a03c095d39e0d318f5fa29dcf53eb475880f4bcfeb4e32`. De Lean-bronnen en het register zijn met het archief vergeleken. [Bronreceipt](../../../.lake/rc10-checkpoints/t065-vortex-stability/SOURCE_RECEIPT.json) · [Validatie](../../../VALIDATION.md)
- Aangeleverde analyse-SHA-256 `f5cf7ae0c52df6bc331f4dd001d55af01db1a171624a71ffb77fa78c19ffb307`. Gecontroleerde rapportlocators zijn pagina 1–2. PDF-SHA-256 `183fb61102dcc5277617e359c5a006c6a21726c937952f19a04fc9daeea9073d`.
- P0 is uitgevoerd op HEAD `7b2799af`. De verzegelde T065-bron en certificaten zijn opnieuw gecontroleerd. De afwijkende werkboom heeft voor deze epic geen nieuwe G0–G6-run. P1–P6 staan open. [P0-bewijsregister](../../../Integration/RC10_RUBAN_P0_SOURCE_BINDING.md)
- P1 is **voltooid** (`OBSTRUCTED` over alle `EulerRigidMotion` in `SE(3)` voor de native-fase cirkelkern-drager): `lake env lean -DwarningAsError=true Verification/RubanPressureResidual.lean` PASS (SHA-256 `1FEE0A52DF8375D231E896037BB1013A039DC07C174AA24D6207D1EE82CF70A8`, 17 publieke stellingen uitsluitend `[propext, Classical.choice, Quot.sound]`, `SST/` ongewijzigd) + gevalideerde interval-witness `Integration/RC10_RUBAN_P1_INTERVAL_WITNESS.json` PASS (`SHA-256 0E378C05B712061A90AB15DD2D35B2055EEB1D0DA7A0E3657929829EBF6F5D0C`; twee onafhankelijke fijne `900k`-antipodale paren sluiten `0` uit met marges `> 0.0409` en `> 0.0302`). [P1-resultaat](../../../Integration/RC10_RUBAN_P1_PRESSURE_RESIDUAL.md) · [Afgerond P1-plan](../✅done/✅story01_ruban_pressure_residual.plan.md)
- SRT-factcheckbrief (2026-12-22): twee gesprekstranscripties en de analyse van 21 december getoetst aan de actuele registry (63 families, incl. T065). Geen P1-scopewijziging. [Brief](../../../Integration/SST_LEAN_V033_SRT_FACTCHECK.md)
- P1A + P2 + P3 + P4A + P4B autonome voortzetting (2026-12-22): drie nieuwe Lean-modules (`Verification/AntipodalObstruction.lean`, `Verification/FreeBoundaryCorrection.lean`, `Verification/VariationalEulerBridge.lean`) gecertificeerd met `-DwarningAsError=true` en uitsluitend `[propext, Classical.choice, Quot.sound]`; vergelijkende topologie-intervalwitness (8 topologieën: unknotted ring control en `T(2,3)` `OBSTRUCTED`, `T(3,2)` fijne run uitgevoerd, overige `INCONCLUSIVE`), 3-ensemble energievergelijking en `n=2` vrije-rand-scan (tekenwisseling op ring en `T(2,3)`) uitgevoerd. Bevroren `SST/`-baseline en `THEOREM_REGISTRY.json` ongewijzigd; scheduler bijgewerkt in `Integration/RC10_PROOF_OBLIGATION_QUEUE.json`. [P1A](../../../Integration/RC10_P1A_OBSTRUCTION_AUDIT.md) · [P2](../../../Integration/RC10_P2_COMPARATIVE_TOPOLOGY.md) · [P3](../../../Integration/RC10_P3_ENERGY_ORDERING.md) · [P4](../../../Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md)
