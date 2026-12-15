# SST-Lean provenance

The provisional Canon baseline is v0.8.36. The Main Canon and Research Track are pinned to `38fc8c3e39b2135d388b324b71fc56be491b9818`. The Workbench electron-closure provenance note for D0.1/D1.1 is pinned to `883f4d5aa1535795547f8626d44386b6c84b2607`. The JSON mappings record repository URLs, exact paths, SHA-256 digests and locators. Workbench C001 is listed as a reference for a future import. [Canon mapping](CANON_MAPPING.json) · [Workbench mapping](Integration/WorkbenchMapping.json)

The automated source gate retrieves each pinned file from its commit, normalizes CRLF and CR to LF, and hashes the resulting bytes. It checks line numbers and available TeX labels against the pinned text. It also checks the Workbench note's named locators and the source locations exported from the Lean constant inventory. A source location check establishes where a claim is recorded. Reviewing whether the Lean statement faithfully captures that claim is part of G7. [Validation](VALIDATION.md)

Each Lean inventory entry records the SI dimension and the status of the source quantity. Keep mathematical quantities, SI definitions, external measurements, Canon calibrations, conditional model inputs, open physical values and historical calculations distinguishable when adding or reviewing entries. For example, `rho_horn` is an electron-anchored envelope normalization, `rho_sub` denotes material substrate density, `rho_eff` is the open quasi-static response coefficient, and `rho_ref` is a historical reference benchmark with an invalidated generating expression. [Lean inventory](SST/Constants/CanonV0836.lean)

The algebraic horn reconstruction uses the measured electron mass explicitly through `rho_horn` and also through the calibrated radius. The dependency audit enumerates these paths and checks required edges against the separately reviewed route contract. The certification runner also compares target dependence of the speed, radius and density against the Lean inventory's reduced formulas. The contract detects omission of its listed edges even if other paths still reach the target. An audit can only assess declared inputs and reviewed requirements. Investigating unrecorded metrological dependencies requires separate evidence. [Dependency graph](Integration/ElectronMassDependencies.json) · [Route contract](Integration/ElectronMassRouteContract.json)

The G5 JSON fields distinguish the audit execution, the canonical route (`TARGET_DEPENDENT`), the independent route (`UNRESOLVED`) and physical closure (`UNRESOLVED`). `NO_DECLARED_TARGET_PATH` describes a graph property. An independent reconstruction still needs independent provenance for its physical inputs. The separate theorem status fields distinguish compiled proof, physical applicability, provenance independence and empirical evidence. [Theorem registry](THEOREM_REGISTRY.json) · [Validation](VALIDATION.md)

The finite-core recovery uses additional historical evidence kept outside the Canon pins. Its source manifest identifies exact archival bytes or LF-normalized Git blobs. The historical benchmark, normalized model, calibration routes and remaining physical obligations are recorded separately. [Legacy source manifest](Integration/LegacyTrefoilSources.json) · [Recovery audit](Integration/LegacyTrefoilRecovery.md)

For a source update, record a full commit and path, compute a digest on LF-normalized bytes, and check each changed locator against the pinned text. Update the Lean inventory, theorem registry and dependency entries that cite the changed material and record the evidence for the new version.

## Route B integration KEEP (2026-12-15)

Project-owner KEEP authorizes retention of three Route B results already present
in the certified `v0.3.1-RC6.5.2` SOURCE baseline:

- `SST.FiniteCore.RouteB.sphericalLaplaceConstantTrace_eq` (SST_T038)
- `SST.FiniteCore.RouteB.relativeRT_charpoly_congr` (SST_T039)
- `SST.FiniteCore.RouteB.pair_subtraction_summable_iff_leading_coeff_eq` (SST_T040)

Decision record: [Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json](Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json).  
Detailed Git vs SOURCE provenance: [Integration/RouteB_IntegrationProvenance.md](Integration/RouteB_IntegrationProvenance.md).  
Historical discrepancy / resolution note: [Integration/RouteB_PublicationBlocker.md](Integration/RouteB_PublicationBlocker.md).

This is prospective authorization of existing certified mathematics. It does not
fabricate earlier KEEP dates, does not expand Route B during RC7, and does not
alter G5 independence or promote physical / Electron Closure. Parent-SOURCE delta
review before future accepted publication is required by
[Integration/RELEASE_PACKAGING_STANDARD.md](Integration/RELEASE_PACKAGING_STANDARD.md).
