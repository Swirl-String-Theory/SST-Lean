---
name: SST-Lean opvolging van gearchiveerde stories
overview: Herstel verifieerbaarheid van historische releases en plan het resterende werk aan Ruban-dynamica, algemene buisgeometrie, impulsen en EM.
todos:
  - id: historic-release-verification
    content: Herstel de brongebonden verificatie van de historische releasefolders
    status: completed
  - id: material-energy-pressure
    content: Koppel de bewezen energievariatie aan een materiële baan en sluit de zwakke druktest
    status: completed
  - id: general-tube-geometry
    content: Maak de breedte en het bereik van algemene torusbuizen kwantitatief
    status: completed
  - id: momentum-and-reduction
    content: Bewijs impulsbehoud en specificeer de symplectische reductie
    status: completed
  - id: independent-current-anomaly
    content: Sluit de onafhankelijke stroom-, spin- en anomalievoorwaarden op eenzelfde toestand
    status: completed
isProject: true
---

# Epic · Opvolging van gearchiveerde SST-Lean-stories

De audit controleerde de geplande acceptatiegrens, beschikbare bewijsstukken en actuele open verplichtingen. Historische afronding van een begrensde tranche blijft zichtbaar. Dit plan zet het resterende werk in uitvoervolgorde. [Archiefaudit](AUDIT.md) · [Bewijsregister](../../../../Integration/RC10_PROOF_OBLIGATION_QUEUE.json)

## Stories

- [x] 01 · [Historische releaseverificatie](✅story01_historische_releaseverificatie.plan.md). Hersteld met volledige bewijsmatrix en `v0.3.1-RC10-r1`-voorstel. [Rapport](../../../../Integration/STORY01_HISTORICAL_RELEASE_VERIFICATION.md)
- [x] 02 · [Materiële energievariatie en druk](✅story02_materiele_energievariatie_en_druk.plan.md). Materiële T049-afgeleide, zwakke drukomkering op ℝ³ en concrete kandidaattoets bewezen/gerapporteerd; evenwichtsexistentie blijft `OPEN`. [Rapport](../../../../Integration/STORY02_MATERIAL_ENERGY_PRESSURE.md)
- [x] 03 · [Kwantitatieve torusbuisgeometrie](✅story03_kwantitatieve_torusbuisgeometrie.plan.md). Voor `T(3, 2)` (even `q = 2`) zijn constructieve lintbreedte (`28077/400000`, `SL = m - 6`), Federer-bereik (`HasReachAtLeast` / `IsUniqueNearestPt`), buischart en concrete `CoherentRibbon`-buis voor T015 apart bewezen. [Rapport](../../../../Integration/STORY03_QUANTITATIVE_TORUS_GEOMETRY.md)
- [x] 04 · [Euler-impulsen en symplectische reductie](✅story04_euler_impulsen_en_reductie.plan.md). Gehele-ruimte behoud van `P_hd` en `J_hd`, vervalbarrière `‖x‖⁻³`, volledige KKS-kernel en quotiëntreductie (niet-degeneratie en Cartan-geslotenheid), dynamische Story 02-koppeling en `ActionInertiaReadiness`-contract bewezen; evenwichtsexistentie, onafhankelijke `ρ`/`m_e` en kwantumspin-½ blijven `OPEN`/`UNRESOLVED`. [Rapport](../../../../Integration/STORY04_EULER_IMPULSE_REDUCTION.md)
- [x] 05 · [Onafhankelijke stroom, spin en anomalie](✅story05_onafhankelijke_stroom_spin_anomalie.plan.md). Gehele-ruimte `L = ρ J_hd` en `P = ρ P_hd` met verdwijnende afsnijdrandtermen, `SameStateEmSystem` (`div j = 0`, volledige T058-vector- en driftprojectiewet, volledige KKS-kernelcontrole), KKS-rotatiemomentmap en behouden rotatieactie, `SO(3)` niet-spinoriële obstructie met aparte `SpinorialLiftObligation`/`ExchangeStatisticsObligation`, algemene `(p, q)`-expansie, `T(2, 3)`-tekenobstructie, universele uitsluiting van zuiver kwadratische `T(p, 2)`-modellen tegen het QED-venster en Fan et al. (2023)-onzekerheidsbudgetpoort bewezen; evenwichtsexistentie (`OPEN`), onafhankelijke normalisaties (`UNRESOLVED`) en gezamenlijke fysische vergelijking (`NOT_RUN`) expliciet vastgelegd. [Rapport](../../../../Integration/STORY05_SAME_STATE_EM_SPIN_ANOMALY.md)

T035 en de algemene T014-kernelrestterm hebben al een eigen plek in de actieve backlog. G7–G9 volgen de bestaande kwalificatievoorwaarden. [Bestaande prioriteiten](../../open_obligations_priority.plan.md) · [T014 en actuele status](../../../../Integration/RC10_PROOF_OBLIGATION_QUEUE.json)

## Acceptatie en trace

Leg per story de exacte oorspronkelijke verplichting, het gebruikte bewijs en de resterende randvoorwaarden vast. Verifieer wiskundige veranderingen op de gepinde Lean-versie en volg de bestaande releaseprocedure bij een geautoriseerde nieuwe distributie. [Verpakkingsbeleid](../../../../Integration/RELEASE_PACKAGING_STANDARD.md)

Planning gebaseerd op de lokale archiefaudit. Uitvoering, releases en publicatie volgen de bestaande autorisaties.

## Epic-afronding en trace

Alle vijf stories (`01` t/m `05`) zijn uitgevoerd, gecertificeerd (`G0–G6 PASS`, 64 ID's, 1,900 declaraties, 121 kernelmodules, 170/170 Python-tests) en gedocumenteerd met ongewijzigde historische releasearchieven (`Releases/`):

- Story 01: [✅story01_historische_releaseverificatie.plan.md](✅story01_historische_releaseverificatie.plan.md) · [Rapport](../../../../Integration/STORY01_HISTORICAL_RELEASE_VERIFICATION.md)
- Story 02: [✅story02_materiele_energievariatie_en_druk.plan.md](✅story02_materiele_energievariatie_en_druk.plan.md) · [Rapport](../../../../Integration/STORY02_MATERIAL_ENERGY_PRESSURE.md) · [Verification/MaterialEnergyPressure.lean](../../../../Verification/MaterialEnergyPressure.lean)
- Story 03: [✅story03_kwantitatieve_torusbuisgeometrie.plan.md](✅story03_kwantitatieve_torusbuisgeometrie.plan.md) · [Rapport](../../../../Integration/STORY03_QUANTITATIVE_TORUS_GEOMETRY.md) · [Verification/QuantitativeTorusGeometry.lean](../../../../Verification/QuantitativeTorusGeometry.lean)
- Story 04: [✅story04_euler_impulsen_en_reductie.plan.md](✅story04_euler_impulsen_en_reductie.plan.md) · [Rapport](../../../../Integration/STORY04_EULER_IMPULSE_REDUCTION.md) · [Verification/EulerImpulseReduction.lean](../../../../Verification/EulerImpulseReduction.lean)
- Story 05: [✅story05_onafhankelijke_stroom_spin_anomalie.plan.md](✅story05_onafhankelijke_stroom_spin_anomalie.plan.md) · [Rapport](../../../../Integration/STORY05_SAME_STATE_EM_SPIN_ANOMALY.md) · [Verification/SameStateEmSpinAnomaly.lean](../../../../Verification/SameStateEmSpinAnomaly.lean)

Niet-uitgevoerde en open vervolgpoorten blijven expliciet zichtbaar: bestaan van een drukadmissibel niet-nul evenwicht (`OPEN`), onafhankelijke fysische `ρ`/`m_e`/`Q`/`α`/`ħ` en spinor-/uitwisselingsrealisatie (`UNRESOLVED`), en `G7–G9` / Linux / fysieke `a_e`-vergelijking (`NOT_RUN`). [Validatie](../../../../VALIDATION.md)
