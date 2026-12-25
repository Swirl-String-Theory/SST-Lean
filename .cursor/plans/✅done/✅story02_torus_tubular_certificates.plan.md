---
name: P2 Kwantitatieve torusbuiscertificaten
overview: Gebruik de algemene T056-linking voor concrete T(3,2)- en T(2,5)-dragers.
todos:
  - id: width
    content: Maak de veilige lintbreedte effectief voor de twee voorbeeldknopen
    status: completed
  - id: chart
    content: Bewijs een injectief buiscoördinatenstelsel met gecontroleerde Jacobiaan
    status: completed
  - id: carrier
    content: Realiseer een eindige kern en verbind die met de bestaande heliciteitsstelling
    status: completed
isProject: true
---

# Story P2 · Kwantitatieve torusbuiscertificaten

[Epic](✅epic_rc10_ruban_dynamical_selection/✅epic.plan.md) · [T056 algemene linking en heliciteit](../../../SST/FiniteCore/TorusMeridionalLinking.lean) · [Bestaande Ruban-buis](../../../SST/FiniteCore/RubanFiniteCoreGeometry.lean)

## Doel

Breng de bewezen linttopologie naar een kwantitatief gecontroleerde eindige kern. Begin met `T(3,2)` en bewijs vervolgens de overeenkomstige instantie voor `T(2,5)`. Gebruik de T036-Ruban-buis als controle. De wissel van `p,q` verandert de analytische geometrie en vereist verificatie van de gebruikte metrische grenzen.

## Werk en acceptatie

- [x] Identificeer per knoop de regulariteit, labeloriëntatie, randnaad en de al bewezen T056-breedtehypotheses. Isoleer de onbekende factoren in de positieve breedtegrens. Maak op een expliciet parameterinterval een controleerbare ondergrens voor de veilige push-off en sluit aan op `SL=m−pq`. Registreer lintbreedte, steunradius en buisradius afzonderlijk.
- [x] Bewijs een ondergrens voor een ingebed normaal buiscoördinatenstelsel. Controleer lokaal de Jacobiaan en globaal alle labels op de cirkel, ook het periodieke naadgebied. Geef, als de conclusie metrische reach heet, een apart bewijs van unieke dichtstbijzijnde punten binnen de beweerde grens. Hanteer anders de bewezen chart- of separatiegrens.
- [x] Pas het bestaande T061/Piola-model toe waar de nieuwe chart dit draagt. Bewijs gladde compacte steun, divergentievrijheid en exacte meridionale flux. Gebruik voor de werkelijke heliciteit de coherente strengen, atoomloos profiel en realisatie die T056 eist. Voeg nulcirculatie en de nul-linkingsector `m=pq` als afzonderlijke controles toe. Een bewijs voor alleen het lint blijft een geometrisch deelresultaat.

Een algemeen certificaat of een aanscherping van alle knopen tegelijk is geen voorwaarde om een correcte concrete instantie te accepteren. P1 en P3 blijven uitvoerbaar voor de bestaande Ruban-trefoil wanneer deze uitbreiding nog openstaat.

## Trace

`PO-S2-T056-WIDTH`, `PO-S2-T056-SL`, `PO-S3-H-GEN`, `PO-RC10-P2`, T036/T049/T015 · **VOLTOOID** (chart-/separatiegrens zonder onbewezen metrische-reachclaim):
- `lake env lean -DwarningAsError=true Verification/TorusTubularCertificates.lean` **PASS** (SHA-256 `E4A237CC5671AD810786B398EE07AEBB579275EE04CA17EF49FA46094E7787E3`; alle 15 geauditeerde endpoints uitsluitend `[propext, Classical.choice, Quot.sound]`).
- **Lokale Jacobiaan + globale injectiviteit incl. periodieke naad:** `cert_T32` (`J > 0`) + `T32_tubularMap_injective` op `[0, 2π) × openDisk (28077/400000)` en `cert_T25` (`J > 0`) + `T25_tubularMap_injective` op `[0, 2π) × openDisk (1/40)` bij `R₀ = 1, b = 77/500`, via `torusCenterline_dist_sq_ge` en `torusTubularMap_injective_of_chord_and_rolle`.
- **Piola (`T049`) + heliciteit (`T056`/`T015`):** `torusPiola_div_param_eq_zero`, `torusPiolaOmegaParam_zero_control`, `torusPiolaOmegaParam_eq_zero_outside`, `T32_selfLinking_and_helicity` (`SL = m - 6`, nul-linking bij `m = 6`) en `T25_selfLinking_and_helicity` (`SL = m - 10`, nul-linking bij `m = 10`).
- **Vergelijkende topologie & `T001–T059`-terugkoppeling:** [RC10_P2_COMPARATIVE_TOPOLOGY.md](../../../Integration/RC10_P2_COMPARATIVE_TOPOLOGY.md) (`unknotted_ring`, `T(2,3)` en `T(3,2)` gecertificeerd `OBSTRUCTED`; overige eerlijk `INCONCLUSIVE`).
