---
name: P2 Kwantitatieve torusbuiscertificaten
overview: Gebruik de algemene T056-linking voor concrete T(3,2)- en T(2,5)-dragers.
todos:
  - id: width
    content: Maak de veilige lintbreedte effectief voor de twee voorbeeldknopen
    status: pending
  - id: chart
    content: Bewijs een injectief buiscoördinatenstelsel met gecontroleerde Jacobiaan
    status: pending
  - id: carrier
    content: Realiseer een eindige kern en verbind die met de bestaande heliciteitsstelling
    status: pending
isProject: true
---

# Story P2 · Kwantitatieve torusbuiscertificaten

[Epic](epic.plan.md) · [T056 algemene linking en heliciteit](../../../SST/FiniteCore/TorusMeridionalLinking.lean) · [Bestaande Ruban-buis](../../../SST/FiniteCore/RubanFiniteCoreGeometry.lean)

## Doel

Breng de bewezen linttopologie naar een kwantitatief gecontroleerde eindige kern. Begin met `T(3,2)` en bewijs vervolgens de overeenkomstige instantie voor `T(2,5)`. Gebruik de T036-Ruban-buis als controle. De wissel van `p,q` verandert de analytische geometrie en vereist verificatie van de gebruikte metrische grenzen.

## Werk en acceptatie

- [ ] Identificeer per knoop de regulariteit, labeloriëntatie, randnaad en de al bewezen T056-breedtehypotheses. Isoleer de onbekende factoren in de positieve breedtegrens. Maak op een expliciet parameterinterval een controleerbare ondergrens voor de veilige push-off en sluit aan op `SL=m−pq`. Registreer lintbreedte, steunradius en buisradius afzonderlijk.
- [ ] Bewijs een ondergrens voor een ingebed normaal buiscoördinatenstelsel. Controleer lokaal de Jacobiaan en globaal alle labels op de cirkel, ook het periodieke naadgebied. Geef, als de conclusie metrische reach heet, een apart bewijs van unieke dichtstbijzijnde punten binnen de beweerde grens. Hanteer anders de bewezen chart- of separatiegrens.
- [ ] Pas het bestaande T061/Piola-model toe waar de nieuwe chart dit draagt. Bewijs gladde compacte steun, divergentievrijheid en exacte meridionale flux. Gebruik voor de werkelijke heliciteit de coherente strengen, atoomloos profiel en realisatie die T056 eist. Voeg nulcirculatie en de nul-linkingsector `m=pq` als afzonderlijke controles toe. Een bewijs voor alleen het lint blijft een geometrisch deelresultaat.

Een algemeen certificaat of een aanscherping van alle knopen tegelijk is geen voorwaarde om een correcte concrete instantie te accepteren. P1 en P3 blijven uitvoerbaar voor de bestaande Ruban-trefoil wanneer deze uitbreiding nog openstaat.

Trace · `PO-S2-T056-WIDTH`, `PO-S2-T056-SL`, `PO-S3-H-GEN`, T036/T049 · bestaande topologie geverifieerd bij de analyse · implementatie pending.
