# Story 01 · Historische releaseverificatie (RC6.3, RC6.4, RC6.5.2, RC7, RC8, RC10)

**Status:** COMPLETE (historische verificatie hersteld; originele archieven en certificaten ongewijzigd)  
**Plan:** [✅story01_historische_releaseverificatie.plan.md](../.cursor/plans/✅done/✅epic_archiefopvolging/✅story01_historische_releaseverificatie.plan.md) · [Epic](../.cursor/plans/✅done/✅epic_archiefopvolging/✅epic.plan.md) · [Archiefaudit](../.cursor/plans/✅done/✅epic_archiefopvolging/AUDIT.md)

## 1. Oorzaakanalyse: gepinde exporter vs. actuele verifier

Elke release is eerst geverifieerd met de eigen gepinde `Verification/export_release.py` uit zijn eigen `SOURCE.zip` (geëxtraheerd in een schone tijdelijke map) en vergeleken met de actuele verifier vóór herstel:

| Release | Eigen gepinde exporter | Actuele verifier (vóór herstel) | Blokkerend rapport / exacte oorzaak |
|---|---|---|---|
| `v0.3.1-RC6.3` | `PASS` (exit `0`) | `FAIL` (`Invalid formal integrity counts`) | `runs/Windows/CERTIFICATE.json` (schema 2): mist uitsluitend de later in RC10 toegevoegde sleutel `"definitions"` (`0` definities aanwezig). |
| `v0.3.1-RC6.4` | `PASS` (exit `0`) | `FAIL` (`Invalid formal integrity counts`) | `runs/Windows/CERTIFICATE.json` (schema 2): idem — mist uitsluitend `"definitions"` (bij `0` definities). |
| `v0.3.1-RC6.5.2` | `PASS` (exit `0`) | `FAIL` (`Invalid formal integrity counts`) | `runs/Windows/CERTIFICATE.json` en `runs/Linux/CERTIFICATE.json` (schema 2): idem — missen uitsluitend `"definitions"` (bij `0` definities). |
| `v0.3.1-RC7` | `PASS` (exit `0`) | `FAIL` (`Invalid formal integrity counts`) | `runs/Windows/CERTIFICATE.json` en `runs/Linux/CERTIFICATE.json` (schema 2): idem — missen uitsluitend `"definitions"` (bij `0` definities). |
| `v0.3.1-RC8` | `FAIL` (`Export index differs from …_SOURCE.zip`) | `FAIL` (`Export index differs from …_SOURCE.zip`) | Promotiepakket (`kind: "mathematical_research_package"`, `WORKING_BASELINE_ACCEPTED: false`) uit `v0.3.1-RC8-CHECKPOINT-B`. `EXPORT_INDEX.json` mist `manifest_sha256` op de 5 archieven en gebruikt het research-package-schema; alle 5 ZIP's hebben wél geldige `ARTIFACT_MANIFEST.json` (`v0.3.1-RC8-CHECKPOINT-B`). `SOURCE.zip` bevat 327 projectbestanden (fingerprint `8ed26bc8…`) plus `RC8_CHECKPOINT_B_SCOPE.json` (`ca3d3044…`); beide platformcertificaten binden exact alle 260 `local_sha256_lf`-hashes (`0` afwijkingen) en alle 7 CPU-suites slagen. |
| `v0.3.1-RC10` | `FAIL` (`Export index differs from …_SOURCE.zip`) | `FAIL` (`Export index differs from …_SOURCE.zip`) | Ad-hoc Linux-only researchpakket (`final_certificate: "LINUX_ONLY_ISSUED"`, `WORKING_BASELINE_ACCEPTED: false`, expliciet zonder `assemble()`/`publish()`). Alleen `SOURCE.zip` heeft een `ARTIFACT_MANIFEST.json`; de overige 4 ZIP's missen `ARTIFACT_MANIFEST.json`. `EXPORT_INDEX.json` mist `manifest_sha256` (5×) en `SOURCE.members`. `REVIEW.zip` is een 7-bestands metadatasidecar (3.847 bytes) zonder `SOURCE`-boom, tests of Linux-run. |

## 2. Herstel van de verifier (zonder verzwakking voor nieuwe releases)

- **[`Verification/certification_report.py`](../Verification/certification_report.py):** `_formal_integrity_counts_match` accepteert in `validate_report` een historisch schema-2 `formal_integrity_counts`-object zonder `"definitions"` **uitsluitend** wanneer de herberekende waarde `expected["definitions"] == 0` is en alle 15 overige sleutels exact overeenkomen. Nieuwe certificaten (`write_report`) blijven altijd `"definitions"` uitschrijven; elk gewijzigd getal of ontbrekende `"definitions"` bij `definitions > 0` wordt afgewezen.
- **[`Verification/release_publish.py`](../Verification/release_publish.py):**
  - Standaardreleases (`RC6.3`, `RC6.4`, `RC6.5.2`, `RC7` en alle toekomstige `publish()`-releases) blijven door het ongewijzigde strikte pad van `check_release` gaan. `check_publication_parent` weigert bovendien expliciet elke release met een historische `verification_mode` als geaccepteerde baseline.
  - Voor historische `mathematical_research_package`-distributies met `WORKING_BASELINE_ACCEPTED: false` en `RELEASE_QUALIFIED: false` zijn twee strikte, brongebonden verificatieroutes toegevoegd:
    1. `historical_research_package_promoted` (`RC8`): controleert `SHA256SUMS.txt`, `ALLOCATION.json`, `CHECKPOINT_B_RECEIPT.json`, alle 5 `ARTIFACT_MANIFEST.json`-archieven (`v0.3.1-RC8-CHECKPOINT-B`), exacte 327-bestands bronfingerprint (`8ed26bc8…`) en `RC8_CHECKPOINT_B_SCOPE.json`-digest (`ca3d3044…`), beide platformruns (`Windows` + `Linux`: `validate_report`, `kernel-replay.log`, `axiom-audit.json`, 107 modules, 260 LF-hashes, onderlinge gelijkheid), alle 7 CPU-suites via `verify_numerical`, byte-identieke `SOURCE`-bestanden in `REVIEW.zip`, byte-identieke core-ZIP's in `COMPLETE.zip` en de isolatiebewijzen (`161`/`161`).
    2. `historical_research_package_linux_only` (`RC10`): controleert `SHA256SUMS.txt`, `ALLOCATION.json`, `SOURCE.zip` via `verify_artifact` en `check_source`, `CANDIDATE.json`, volledige Linux-certificering via `verify_certification` (111 modules, `kernel-replay.log`, `axiom-audit.json`, alle LF-hashes, Lake-locks), byte-identieke `Integration/`-ledgers in `NUMERICAL_EVIDENCE.zip`, byte-identieke inbedding van alle 4 component-ZIP's in `COMPLETE.zip`, byte-identieke documenten, en rapporteert de 5 structurele verpakkingsrestanten expliciet in `packaging_residuals`.
  - Standalone `verify_zip` blijft voor elk los ZIP-bestand een geldige `ARTIFACT_MANIFEST.json` eisen (waardoor manifestloze RC10-deelarchieven bewust worden afgewezen).
- **Regressietests:** Toegevoegd aan [`Verification/test_certification.py`](../Verification/test_certification.py) en [`Verification/test_release_packaging.py`](../Verification/test_release_packaging.py) — testen geldige schema-2-telling zonder `definitions` (alleen bij `0`), afwijzing bij `definitions > 0` of vervalste tellingen, positieve verificatie van alle 6 mappen, en afwijzing van gewijzigde ZIP-bytes (ook na herberekende `SHA256SUMS.txt`), vervalste `EXPORT_INDEX`-hashes en vervalste `WORKING_BASELINE_ACCEPTED=true`-vlaggen.

## 3. Herverificatiematrix (alle 6 mappen, 30 ZIP's, 12 geïsoleerde tests)

Alle originele bestanden onder `Releases/` bleven ongewijzigd (`git diff --stat -- Releases/` is leeg).

| Release | ZIP-CRC | `SHA256SUMS` | Directory `--verify-only` | Losse ZIP `--verify-only` | `--test-isolated` `SOURCE` | `--test-isolated` `REVIEW` | Restanten |
|---|---|---|---|---|---|---|---|
| `RC6.3` | 5/5 `PASS` | 14/14 `PASS` | `PASS` (`standard`) | 5/5 `PASS` | `PASS` (135 tests) | `PASS` (135 tests) | Geen |
| `RC6.4` | 5/5 `PASS` | 14/14 `PASS` | `PASS` (`standard`) | 5/5 `PASS` | `PASS` (135 tests) | `PASS` (135 tests) | Geen |
| `RC6.5.2` | 5/5 `PASS` | 14/14 `PASS` | `PASS` (`standard`) | 5/5 `PASS` | `PASS` (136 tests) | `PASS` (136 tests) | Geen |
| `RC7` | 5/5 `PASS` | 14/14 `PASS` | `PASS` (`standard`) | 5/5 `PASS` | `PASS` (140 tests) | `PASS` (140 tests) | Geen |
| `RC8` | 5/5 `PASS` | 15/15 `PASS` | `PASS` (`historical_research_package_promoted`) | 5/5 `PASS` | `PASS` (161 tests) | `PASS` (161 tests) | 3 gedocumenteerde promotierestanten (geen inhoudelijke integriteitsfout) |
| `RC10` | 5/5 `PASS` | 12/12 `PASS` | `PASS` (`historical_research_package_linux_only`) | 1/5 `PASS` (`SOURCE`); 4/5 `FAIL` (geen `ARTIFACT_MANIFEST.json`) | `PASS` (167 tests) | `FAIL` (geen `ARTIFACT_MANIFEST.json`, metadata-only sidecar) | 5 structurele verpakkingsrestanten — zie voorstel `v0.3.1-RC10-r1` hieronder |

## 4. RC10-REVIEW zelfinspectie-audit en voorstel verpakkingsrevisie `v0.3.1-RC10-r1`

### Audit van `SST-Lean_v0.3.1-RC10_REVIEW.zip`

Volgens [`Integration/RELEASE_PACKAGING_STANDARD.md`](RELEASE_PACKAGING_STANDARD.md) moet een `REVIEW`-archief zelfinspecteerbaar zijn (`ARTIFACT_MANIFEST.json`, volledige bevroren `SOURCE`-boom met exacte en LF-hashes, geselecteerde certificeringsruns en uitvoerbare geïsoleerde Python-regressies via `--test-isolated`). Het bewaarde `SST-Lean_v0.3.1-RC10_REVIEW.zip` voldoet hier **niet** aan:

1. Bevat geen `ARTIFACT_MANIFEST.json` (zelfde tekort in `CERTIFICATION_EVIDENCE`, `NUMERICAL_EVIDENCE` en `COMPLETE`).
2. Bevat slechts 7 metadatabestanden (`3.847` bytes: `ACCEPTANCE.json`, `CANDIDATE.json`, `CHANGELOG.md`, `README.md`, `RELEASE_METADATA.json`, `REPRODUCE.md`, `REVIEW.md`), zonder `SOURCE`-boom, zonder `Verification/test_*.py` en zonder `runs/Linux/*`.
3. `EXPORT_INDEX.json` mist `manifest_sha256` op alle 5 archieven en `members` op `SOURCE`.
4. `ACCEPTANCE.json` vermeldt `NUMERICAL_VALIDATION: "PASS"` en `ISOLATED_PYTHON_REGRESSIONS: "PASS"`, terwijl `NUMERICAL_STATUS.json` eerlijk `PARTIAL_RESEARCH_LEDGERS_ONLY` rapporteert (geen nieuwe CPU-uitvoer in `NUMERICAL_EVIDENCE.zip`) en isolatiebewijzen (`ISOLATION_FINAL.json`, `isolation/{source,review}.json`) ontbreken.

### Voorstel voor afzonderlijke verpakkingsrevisie (`v0.3.1-RC10-r1`, niet uitgevoerd)

Omdat historische archieven en certificaten ongewijzigd blijven, vereist het oplossen van de vijf RC10-restanten een aparte geautoriseerde verpakkingsrevisie `v0.3.1-RC10-r1` (conform `RELEASE_PACKAGING_STANDARD.md`, `-r1` bij ongewijzigde wiskundige fingerprint):

1. Hergebruik **byte-identiek** `SST-Lean_v0.3.1-RC10_SOURCE.zip` (`3d5cd724…`) en de bestaande Linux G0–G6 certificering (`b5811666…`) zonder nieuwe Lean-claims.
2. Herpak `CERTIFICATION_EVIDENCE`, `NUMERICAL_EVIDENCE`, `REVIEW` en `COMPLETE` met volledige `ARTIFACT_MANIFEST.json`-dekking via `write_artifact`.
3. Bouw een volledige zelfinspecteerbare `REVIEW.zip` met de 414 `SOURCE`-bestanden, `runs/Linux/*`, en werkelijke geïsoleerde regressiebewijzen (`isolation/source.*`, `isolation/review.*`, `ISOLATION_FINAL.*`).
4. Laat `ACCEPTANCE.json` en `NUMERICAL_STATUS.json` exact overeenstemmen (of voer de CPU-regressies uit op de bevroren `RC10`-bron, of zet `NUMERICAL_VALIDATION` in `ACCEPTANCE.json` op de werkelijke partiële status).
5. Genereer een complete `EXPORT_INDEX.json` inclusief `members` en `manifest_sha256` op alle 5 archieven, met behoud van `WORKING_BASELINE_ACCEPTED: false`, `RELEASE_QUALIFIED: false` en ongewijzigde `CURRENT_RELEASE.json` (`v0.3.1-RC6.5.2`).

## 5. Reconciliatie van het verzegelde RC8-planpakket

In [`.cursor/plans/✅done/✅epic_rc8_itg_biot_savart_helicity/SHA256SUMS.txt`](../.cursor/plans/✅done/✅epic_rc8_itg_biot_savart_helicity/SHA256SUMS.txt) komen **13 van de 16 bestanden** exact byte-voor-byte overeen (waaronder `INPUT_PLAN_HASHES.json`, `REFERENCE_inventory_and_later_research.md` en Stories 0–10). De 3 afwijkende bestanden zijn gereconcilieerd tegen de git-historie:

| Bestand | `SHA256SUMS.txt` | Commit `de863aa3` (RC8-sluiting) | Huidige `HEAD` (na `de1e438e`) | Oorzaak |
|---|---|---|---|---|
| `README.md` | `5e1b4420…` | `f01bd536…` | `ca3e06b1…` | Bijgewerkt na aanmaak van `SHA256SUMS.txt` voor RC8-sluiting (`de863aa3`) en nogmaals in `de1e438e` (linkupdate `epic_rc9_electron_closure` → `✅epic_rc9_electron_closure`). |
| `✅epic.plan.md` | `cbb8b9d1…` | `143780ca…` | `0a6f023e…` | Idem: eindstatus Story 11 (`de863aa3`) en linkupdate naar gearchiveerde RC9-map (`de1e438e`). |
| `✅story11_rc8_release_certification.plan.md` | `1ef5ef1c…` | `5034a088…` | `5034a088…` | Bijgewerkt met Story 11-einduitkomst vóór commit `de863aa3`, zonder `SHA256SUMS.txt` opnieuw te draaien (daarna ongewijzigd). |

Geen van de drie voor-sluiting-hashes (`5e1b4420…`, `cbb8b9d1…`, `1ef5ef1c…`) is ooit in git gecommit (bevestigd via volledige `git ls-tree`-scan over alle commits onder `.cursor/plans`). Het verzegelde planpakket blijft ongewijzigd bewaard met deze gedocumenteerde reconciliatie.
