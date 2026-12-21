---
name: Euler vortex literature and SST-Lean
overview: Four independent preprint analyses with bounded Lean follow-up and falsification criteria against the current T001–T081 worktree.
todos:
  - id: geometric
    content: Prove the finite-filament refinement and meridional-period bridge
    status: completed
  - id: patches
    content: Formalize the dyadic Dini counterexample and delimit the planar continuation criterion
    status: completed
  - id: collapse
    content: Formalize deterministic three-point-vortex collapse and distinct outgoing continuations
    status: completed
  - id: draft-tube
    content: Verify the scope and evidence contract for the laminar draft-tube benchmark
    status: completed
isProject: true
---

# Epic · Vier vortexartikelen en SST-Lean T001–T081

## Conclusie

De vier preprints leveren geen rechtstreeks tegenvoorbeeld tegen een huidige Lean-declaratie met haar eigen hypothesen. Kivotides levert de beste uitbreiding binnen het bestaande Ruban-model, met een zwakke stroomlimiet van eindige verzamelingen gesloten filamenten en controleerbare meridionale circulatie. Soler en Grotto–Viviani leveren wiskundige tegenvoorbeelden tegen ruimere continuïteits- en uniciteitsclaims in afzonderlijke 2D-modellen. Gesla–Pitaval–Yim leveren een numerieke benchmark voor instabiliteit in een begrensd, viskeus stromingsmodel.

## Gecontroleerde baseline

De onderstaande inventaris beschrijft de oorspronkelijke gecombineerde werkboom. Deze branch levert uitsluitend het literatuurepic. T063–T065 blijven hier gekoppeld aan hun onderzoekscontract.

- HEAD `98a5984e7b2c806df8cdfb87e3aae8b7e098395a`, inclusief de aanwezige lokale wijzigingen. SHA-256 van het gelezen register `627a3be93c2e881b0b4579381861ad6a171646d2fc20c97aaa83c7601da5ffe4`. [Theorem register](../../../../THEOREM_REGISTRY.json)
- 63 live families: T001–T059, T063–T065 en T081. T037 staat op `UNRESOLVED`. `PROOF_DECLARED` geeft de geregistreerde formele status. Voor T063–T065 bevat de werkboom aanvullende Lean-code. De README groepeert ze nog onder het bredere kopje T060–T080. [Register](../../../../THEOREM_REGISTRY.json) · [README](../../../../README.md)
- T060 is een onderzoeksledger. T061–T062 hebben herbruikbare Lean-resultaten geregistreerd onder T015/T036, met hun afzonderlijke contracten. T066–T080 blijven ongealloceerde onderzoekscontracten. [T061](../../../../Integration/T061_FINITE_CORE_REALIZATION.md) · [T062](../../../../Integration/RC9_Story07_T061_T065.md) · [contractinventaris](../../../../Integration/RC9_CONTRACT_INVENTORY.json)
- De scope-screening vond directe aanknopingspunten bij T009–T018, T026/T029, T036, T047/T049–T050 en T061–T065. T080 kan modelgebonden falsificatiecriteria opnemen. T019–T024, T034–T035 en T056 krijgen alleen een afbakeningsnotitie over hun eigen energie-, regularisatie- of geometrische model. Voor de overige T001–T081-families en contracten is er geen voorgestelde wijziging. In het bijzonder leveren de bronnen geen onafhankelijke elektronschalen, massabepaling, elektromagnetische koppeling, spin, magnetisch moment of relativistische vortexdynamica. Galileï-covariantie uit artikel 3 heeft een klassiek toepassingsgebied. [Register](../../../../THEOREM_REGISTRY.json) · [Relativiteit](../../../../SST/Relativity/Minkowski.lean)

| Gescreende families of contracten | Relevantie en grens |
|---|---|
| T001–T008 | Circulatie uit een veldperiode geeft geen keuze voor de absolute SST-circulatieschaal, de Swirl Clock of massakalibraties. |
| T009–T018 | Bestaande Kelvin-, heliciteits-, linking- en energieresultaten leveren hypotheses en hergebruik. De aanvulling zit bij circulatie, stromen en regulariteit. Zwakke stroomconvergentie geeft op zichzelf geen heliciteitslimiet. |
| T019–T025, T034–T035 | De geregulariseerde filamentactie en de draft-tube-instabiliteit geven geen nieuw bewijs over de SST-radiusfunctionaal, de scherpe chord-cutoff, de restterm of de cavitatieboekhouding. |
| T026–T033 | T026 en T029 hebben een topologisch raakpunt. De artikelen bepalen geen BEM/DtN-normalisatie, GP/NLSE-healing length, matched energy of onafhankelijke inertiële schaal. |
| T036–T053 | T036 en T049 leveren de tube en ruimtelijke representatie, T047 geeft een aparte framerotatiesymmetrie en T050 krijgt een drukafleiding. De Route-B spectrale en fine-structureclaims, de oscillatorsectoren en de twistenergieminima krijgen geen nieuw bewijs. |
| T054–T060 | T056 kan als Ruban-linkingreferentie dienen bij de geometrische brug. Geen van de artikelen levert de ITG-reeks, een nieuwe afleiding van de T059-coëfficiënt of aanvullend bewijs voor de diagnostiek in T060. |
| T061–T065 | Primaire toepassingsreeks voor de filamentstroomlimiet, meridionale periode, drukcompatibiliteit en de begrenzing van stabiliteitsuitspraken. |
| T066–T081 | Alleen T080 krijgt een bruikbaar benchmarkpatroon. De vier bronnen leveren geen observabelen of onafhankelijke fysische ingangen waarmee de elektronschaal, lading, spin, gezamenlijke sluiting of T081-relativiteitsbrug kan worden beproefd. |

## Artikelen en uitvoering

De artikelnummers volgen de aangeleverde volgorde. De eerste uitvoerbare tranche per artikel is apart beschreven.

| Artikel | Uitkomst voor SST-Lean | Eerste Lean-tranche | Status |
|---|---|---|---|
| [1 · Soler](✅story01_soler.plan.md) | Scherpe grens voor de 2D-patchregulariteit. Relevantie voor de hypothesen van T065 en de smoothness-grens van T061/T062. | Dyadisch reeksvoorbeeld en voorwaardelijke restart-stap. | `COMPLETE` |
| [2 · Grotto–Viviani](✅story02_grotto_viviani.plan.md) | Singuliere 2D-tegenproef voor uitbreiding van T064/T065 voorbij botsing. | Expliciete deterministische collapse met twee verschillende botsingsvrije uitgaande takken. | `COMPLETE` |
| [3 · Kivotides](✅story03_kivotides.plan.md) | Directe aanvulling op T015/T026/T036 en T061–T063. Tweede route naar een meridionale circulatie-obstructie en aanknopingspunt voor T050. | Zwakke benadering en meridionale circulatie bewezen en gecertificeerd. | `COMPLETE` |
| [4 · Gesla–Pitaval–Yim](✅story04_gesla_pitaval_yim.plan.md) | Numerieke benchmark voor modelgebonden instabiliteit. Relevantie voor de reikwijdte van T017/T050/T065 en het T080-contract. | Benchmarkcontract, exacte Lean-checks en Windows-certificering. | `COMPLETE` |

- [x] Story 03 · geometrische brug
- [x] Story 01 · patchregulariteit
- [x] Story 02 · puntvortex-collapse
- [x] Story 04 · draft-tube-benchmark

## Verificatie en trace

Voor alle vier stories zijn de gerichte Lean-checks en online certificering G0–G6 geslaagd. De onafhankelijke CFD-herhaling uit het draft-tube-contract staat op `NOT_RUN`. [Axiomenbeleid](../../../../AXIOMS.md) · [Validatie](../../../../VALIDATION.md) · [Stories 01–02-certificaat](../../../../VALIDATION.md) · [Story 03-certificaat](../../../../VALIDATION.md) · [Story 04-certificaat](../../../../VALIDATION.md)

De vier stories pinnen de aangeleverde pdf-bytes en vermelden de v1-bronlocators. De preprintresultaten zijn inhoudelijk vergeleken met de repository. De publicatiebewijzen en numerieke campagnes zijn niet onafhankelijk gereproduceerd.
