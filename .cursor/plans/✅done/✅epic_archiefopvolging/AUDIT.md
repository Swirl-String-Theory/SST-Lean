# Audit van de gearchiveerde SST-Lean-plannen

De inventaris omvat 98 planbestanden in ✅done, waarvan 67 storybestanden op naam en 31 epic- of themaplannen. Controle omvatte frontmatter, proef- en werkchecklists, acceptatieformuleringen, expliciete PARTIAL- en DEFERRED-uitkomsten en lokale bewijslinks. Afwijkende statussen zijn vergeleken met de latere verificatie, Lean-eindpunten en het actuele bewijsregister.

## Statuscorrecties in het archief

| Archiefpunt | Bevinding en afhandeling |
|---|---|
| RC6 Story 3, ingebedde buisgeometrie | Negen verouderde vinkjes gereconcilieerd met de Story 3-acceptatie in RC6.5.2. Het historische RC6.5-pakket houdt PARTIAL. De huidige exportverificatie is apart ingepland. [Story 3](../✅epic_rc6_3_to_rc6_5_ruban_geometry/✅story3_rc6_5_tubular_geometry.plan.md) · [RC6.5.2-bewijsledger](../../../../Integration/RC6.5.2_Story3.json) |
| RC6 Story 1, geannuleerde hLocal-route | De story aanvaardde een direct linkingbewijs als alternatief. De geannuleerde route was conditioneel vereist. De algemene T014-kernelrestterm heeft al een uitvoerpunt in het bewijsregister. [Story 1](../✅epic_rc6_3_to_rc6_5_ruban_geometry/✅story1_rc6_3_twisted_ribbon.plan.md) · [Bewijsregister](../../../../Integration/RC10_PROOF_OBLIGATION_QUEUE.json) |
| RC7 Story 4, Piola, uitbreiding en flux | De kop PARTIAL verwees naar de eerste poging. De latere ledger bevestigt de daadwerkelijke ruimtelijke Piola-identiteit, gladde uitbreiding en getekende flux. De kop is bijgewerkt. V6–V8 zijn apart aangetoond in Story 5. [Story 4](../✅epic_rc7_finite_core_ruban_vorticity/✅story4_v3_v5_piola_extension_flux.plan.md) · [V3–V5](../../../../Integration/RC7_Story4.json) · [V6–V8](../../../../Integration/RC7_Story5.json) |
| RC9 Story 05, RC8-overdracht | De twee historische pending-annotaties zijn gekoppeld aan de latere RC8-resultaten voor heliciteit, numeriek en Checkpoint B. De RC9-story leverde een overlapinventaris. [RC9 Story 05](../✅epic_rc9_electron_closure/✅story05_rc8_field_foundations_bridge.plan.md) |
| RC8 Story 3 en RC10 S2/S3 | De oude oneven-q-grens is achterhaald. De algemene meridiaan, wond-self-linking en heliciteit onder de expliciete buishypothesen staan in de latere T056-resultaten. Story 03 bewees voor `T(3, 2)` (even `q = 2`) de constructieve veilige lintbreedte (`28077/400000`), Federer-bereik met unieke dichtstbijzijnde punten en een concrete `CoherentRibbon`-buis voor T015 als gescheiden claims; uniforme `(p, q)`-grenzen en een volledige `T(3, 2)` Biot–Savart-`SelfRealization` blijven open. [T056-bron](../../../../SST/FiniteCore/TorusMeridionalLinking.lean) · [Story 03](✅story03_kwantitatieve_torusbuisgeometrie.plan.md) · [Rapport](../../../../Integration/STORY03_QUANTITATIVE_TORUS_GEOMETRY.md) |
| RC10 S5 en Ruban P4 | De geselecteerde native ronde kern heeft een gedocumenteerde drukobstructie. Vervolgens is de Biot–Savart-paring bewezen langs de affine testlijn. Story 02 sloot de materiële energie–impulsafgeleide en de zwakke drukomkering op ℝ³ en toetste concrete kandidaten; een drukadmissibele niet-nultoestand blijft open. [P1](../../../../Integration/RC10_RUBAN_P1_PRESSURE_RESIDUAL.md) · [P4](../../../../Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md) · [Story 02](✅story02_materiele_energievariatie_en_druk.plan.md) · [Rapport](../../../../Integration/STORY02_MATERIAL_ENERGY_PRESSURE.md) |
| RC10 S4/S7 en Ruban P5 | De klassieke impulsidentiteiten en degeneratierichting zijn bewezen. Story 04 bewees geheel-ruimte behoud van `P_hd` en `J_hd` met expliciete compacte-drager-randvoorwaarden, de `‖x‖⁻³`-vervalbarrière tegen absolute snelheidsmomenten, de volledige KKS-tangentkernel en quotiëntreductie (niet-degeneratie en Cartan-geslotenheid), dynamische Story 02-relatieve-evenwichtswetten en het `ActionInertiaReadiness`-contract; evenwichtsexistentie, onafhankelijke `ρ`/`m_e` en kwantumspin-½ blijven open. [P5-rapport](../../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#5-story-p5--isovortical-impulse-and-the-story-p4-derivative) · [Story 04](✅story04_euler_impulsen_en_reductie.plan.md) · [Rapport](../../../../Integration/STORY04_EULER_IMPULSE_REDUCTION.md) |
| RC10 S6/S8 en Ruban P6 | De voorwaardelijke stroomidentiteiten en het exacte coëfficiëntvenster zijn bewezen. Story 05 bewees gehele-ruimte `L = ρ J_hd` en `P = ρ P_hd` met verdwijnende afsnijdrandtermen, de volledige `SameStateEmSystem`-vector- en driftprojectiewetten met KKS-kernelcontrole, de KKS-rotatiemomentmap en `SO(3)` niet-spinoriële obstructie met aparte spinor-/uitwisselingsverplichtingen, de algemene `(p, q)`-geometrie-expansie met `T(2, 3)`-tekenobstructie en universele uitsluiting van zuiver kwadratische `T(p, 2)`-modellen uit het QED-venster, en de Fan et al. (2023)-onzekerheidsbudgetpoort; evenwichtsexistentie, onafhankelijke normalisaties, spinor/uitwisseling en gezamenlijke fysische sluiting blijven `OPEN`/`UNRESOLVED`/`NOT_RUN`. [P6-rapport](../../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#6-story-p6--same-state-current-test-and-independent-anomaly-protocol) · [Story 05](✅story05_onafhankelijke_stroom_spin_anomalie.plan.md) · [Rapport](../../../../Integration/STORY05_SAME_STATE_EM_SPIN_ANOMALY.md) |

De RC9-contractstories, RC7 ITG-planning en begrensde stopresultaten worden beoordeeld tegen hun oorspronkelijke acceptatiecriteria. Een afgerond contract of een geaccepteerd conditioneel lemma behoudt zijn eigen reikwijdte. T035 en de algemene T014-restterm staan al op de uitvoerlijst. [Bestaande open prioriteiten](../../open_obligations_priority.plan.md)

De 14 ontbrekende ✅-prefixen in de RC6- en RC7-archieven zijn hersteld. De linkcontrole repareerde 112 verwijzingen in het archief en de roadmap, inclusief de links naar hernoemde plannen. De zes historische Cursor-ID-verwijzingen zijn geregistreerd als applicatieverwijzingen zonder lokaal bestand. Het verzegelde RC8-planpakket houdt zijn oorspronkelijke relatieve links. Voor de 25 verouderde verwijzingen fungeren de bestaande live evidencepaden hieronder als ingang.

De eindcontrole van YAML en Markdown vond 91 plannen met geldige frontmatter, 435 voltooide todo's en de ene expliciet geannuleerde alternatieve bewijsroute. Er bleven nul ontbrekende checkoffs in het archief. Alle vijf opvolgstories (`01` t/m `05`) zijn inmiddels voltooid, gecertificeerd (`G0–G6 PASS`) en samen met het epic gearchiveerd onder `.cursor/plans/✅done/✅epic_archiefopvolging/`.

## Historische releaseverificatie

Uitgevoerd met `python -B Verification/export_release.py --verify-only Releases/v0.3.1/<release>`. De CRC van alle 30 ZIP-bestanden is gecontroleerd en de bijbehorende bestanden corresponderen met alle 83 entries uit de zes lokale SHA256-lijsten. De uitkomst van de inhoudelijke directoryverifier staat hieronder.

| Release | ZIP-CRC | SHA-lijst | Huidige verifier |
|---|---|---|---|
| [RC6.3](../../../../Releases/v0.3.1/RC6.3) | 5/5 | 14/14 | `Invalid formal integrity counts` |
| [RC6.4](../../../../Releases/v0.3.1/RC6.4) | 5/5 | 14/14 | `Invalid formal integrity counts` |
| [RC6.5.2](../../../../Releases/v0.3.1/RC6.5.2) | 5/5 | 14/14 | `Invalid formal integrity counts` |
| [RC7](../../../../Releases/v0.3.1/RC7) | 5/5 | 14/14 | `Invalid formal integrity counts` |
| [RC8](../../../../Releases/v0.3.1/RC8) | 5/5 | 15/15 | `Export index differs from SST-Lean_v0.3.1-RC8_SOURCE.zip` |
| [RC10](../../../../Releases/v0.3.1/RC10) | 5/5 | 12/12 | `Export index differs from SST-Lean_v0.3.1-RC10_SOURCE.zip` |

Het historische RC4-baselinerapport in RC6.3, RC6.4, RC6.5.2 en RC7 gebruikt `verified_theorem_families` en een oudere tellerset. Het wijkt af van de actuele herberekening. RC8 mist `manifest_sha256` in de SOURCE-indexvermelding. RC10 mist in die vermelding zowel `manifest_sha256` als `members`. De RC10-REVIEW bevat zeven metadatabestanden. De vervolgstory onderzoekt compatibiliteit met de oorspronkelijke verifier, de exacte bewijsbinding en actuele geïsoleerde reconstructie. [Ingepland](✅story01_historische_releaseverificatie.plan.md)

## Verzegeld RC8-planpakket

Drie bestanden in het aanwezige RC8-planpakket verschillen van de opgeslagen SHA256-lijst, zowel op exacte bytes als na LF-normalisatie. Het gaat om `README.md`, `✅epic.plan.md` en `✅story11_rc8_release_certification.plan.md`. Dit verschil was bij aanvang aanwezig en staat ingepland bij Story 01.

Voor de 25 oude paden zijn de volgende bestaande stukken de bruikbare ingangen.

- [RC8 KEEP-besluit](../../../../Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json) · [ITG PLAN_ONLY](../../../../Integration/Decisions/ITG_PLAN_ONLY.json) · [ITG uitvoerbesluit](../../../../Integration/Decisions/ITG_POST_RC7_EXECUTE.json) · [ITG-onderzoek](../../../../Integration/ITG_ResearchLedger.md) · [RC7 Story 6](../../../../Integration/RC7_Story6.json)
- [RC8 Story 6](../../../../Integration/RC8_Story6.md) · [Story 8](../../../../Integration/RC8_Story8.md) · [Story 9](../../../../Integration/RC8_Story9.md) · [Story 10](../../../../Integration/RC8_Story10.md) · [Story 11](../../../../Integration/RC8_Story11.md)
- [Ruban-lintbron](../../../../SST/FiniteCore/RubanTwistedRibbon.lean) · [Verificatiemap](../../../../Verification) · [Numerieke RC7-regressie](../../../../Verification/rc7_finite_core_vorticity_numerical.py)
- [RC7-release](../../../../Releases/v0.3.1/RC7) · [RC8-release](../../../../Releases/v0.3.1/RC8) · [RC8-bundel](../../../../Releases/v0.3.1/RC8.zip) · [Kandidaatrecord](../../../../Integration/ReleaseCandidates/RC8.json)
