# RC8 Provenance Audit

**Issued:** 2026-12-17T00:48:55Z
**Baseline:** SST-Lean `v0.3.1-RC8` (Checkpoint B series package)
**Scientific status:** EXPLORATORY_NOT_CERTIFIED
**RELEASE_QUALIFIED:** false
**CURRENT_RELEASE:** unchanged (observed pointer remains `v0.3.1-RC6.5.2`)
**G7–G9:** NOT_RUN / deferred to v0.4.0 — this audit is not a G7-PASS

## Method

Separate columns: Lean formal status, mathematical content, physical applicability,
parameter provenance, target independence, empirical validation.
`INDEPENDENT_VERIFIED` is **not** assigned anywhere in this proposed set:
absence of a dependency path is insufficient.

## SOURCE fingerprint discrepancy

Two different SOURCE byte hashes appear in Checkpoint B receipt: source_archive_sha256=56e0899e… vs packaged_source_archive_sha256=09e8abcc…. The live Releases/v0.3.1/RC8/SST-Lean_v0.3.1-RC8_SOURCE.zip matches 09e8abcc… (EXPORT_INDEX, ACCEPTANCE, SHA256SUMS, packaged). The 56e0899e… hash is the pre-package/reconstructable SOURCE identity; delta_archive_sha256=c551a9e6… links the pair but the delta zip is not present in the allocated RC8 directory. Separately, exporter --verify-only remains OPEN because archive records lack manifest_sha256 (Integration/ROADMAP_PRESERVATION_AUDIT.md §6). Research SHA agreement with Checkpoint B component zips is PASS; do not invent exporter PASS.

- Live SOURCE zip SHA-256: `09e8abccccf98f8e7f99e3d8b7dad394008c4b452a806e10c09eeae54da0bdf7`
- Packaged / EXPORT archive SHA-256: `09e8abccccf98f8e7f99e3d8b7dad394008c4b452a806e10c09eeae54da0bdf7`
- Receipt `source_archive_sha256` (pre-package): `56e0899e37c9c70d9e4c91f4865ce4a81eb742dda0722baa53940ddbf03c2a8b`
- Delta SHA-256 (not in allocated dir): `c551a9e6ce9701e48f8620e112ebfad65d15bf9772c3d083e1ebe08071b5ccba`
- Content fingerprint: `8ed26bc877bcdd4a46b7d7895ed19269fdbebd1cf91358b8cc97c58c9959e84d`
- Mathematical fingerprint: `d2775cc753a7248293c92df3501edbcf431022a00a2e996b1aa298fa5795080e`

RC8 remains mathematical baseline for RC10. Before claiming new source-bound kernel certificates beyond RC8, either supply the missing delta archive to reconstruct 56e0→09e8 or pin proofs explicitly to packaged 09e8 / fingerprint 8ed26bc8.

## Registry class counts (live)

- `MIXED`: 2
- `NOT_APPLICABLE`: 5
- `NOT_ASSESSED`: 40
- `TARGET_DEPENDENT`: 2
- `UNRESOLVED`: 10

## Priority families

### SST_T007
- Formal: `PROOF_DECLARED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `TARGET_DEPENDENT`
- Proposed provenance: `TARGET_DEPENDENT`
- Empirical: `NOT_RUN`
- Rationale: Assumptions explicitly use v_*=αc/2 and r_c=αℏ/(2 m_e c) and recover measured electron mass in calibrated chain.
- Scope: Algebraic equivalence of the two written-out formulas, T006 on horn-normalized densities, and exact recovery of the electron mass in the calibrated chain

### SST_T015
- Formal: `PROOF_DECLARED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `NOT_ASSESSED`
- Proposed provenance: `INDEPENDENT_CANDIDATE`
- Empirical: `NOT_RUN`
- Rationale: Biot–Savart A1–A7 and exact finite-core helicity are kinematic/topological under stated hypotheses; no electron-mass/α calibration in core statements. Physical electron identification CONDITIONAL/NOT_ASSESSED→candidate only.
- Scope: Exact same-tube Gauss interaction and finite-width and thin-tube self-helicity for coherently framed realized tubes, with an absolute integrability criterion. RC8 Story 8 constructs the whole-space Biot–Savart velocity u(x)=(1/4π)∫ω(y)×(x−y

### SST_T024
- Formal: `PROOF_DECLARED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `UNRESOLVED`
- Proposed provenance: `UNRESOLVED`
- Empirical: `NOT_RUN`
- Rationale: Target-free y*=1/(2π) under Option B specialization; model-selection independence from known electron scales not fully evidenced → keep UNRESOLVED.
- Scope: Target-free dimensionless stationary radius y_* = 1/(2π) in the contact-free Option B asymptotic specialization (A = 1/(4π), B = 0) of the T019/T020 normalized energy, together with dimensional form, contact root shift, cutoff clipping, T02

### SST_T033
- Formal: `PROOF_DECLARED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `UNRESOLVED`
- Proposed provenance: `UNRESOLVED`
- Empirical: `NOT_RUN`
- Rationale: Independent mass route vocabulary exists but INDEPENDENT_PROVENANCE_VERIFIED reserved while Γ/v/E inventory missing.
- Scope: Independent mass-scale route via E/c^2 with provenance gates, contrast to calibrated T007, links to T024/T025/T027/T032; no measured electron mass input. Interval theorems are separate from provenance; physical SI conversion requires 0 < c.

### SST_T036
- Formal: `PROOF_DECLARED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `NOT_ASSESSED`
- Proposed provenance: `INDEPENDENT_CANDIDATE`
- Empirical: `NOT_RUN`
- Rationale: Ruban finite-core geometry/field certificate is geometric; seed/reference pins are research provenance, not electron-target fits. Physical promotion CONDITIONAL.
- Scope: RubanGeometryCertificate with expanded DiscreteToSmoothFilamentGap obligation fields; analytic A008 T(2,3) centerline X_b; scale roles and diameter-normalized L_cert; pinned SHA 127de915… seed; REFERENCE_NOT_PROMOTED. The analytic centerlin

### SST_T037
- Formal: `UNRESOLVED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `TARGET_DEPENDENT`
- Proposed provenance: `TARGET_DEPENDENT`
- Empirical: `NOT_RUN`
- Rationale: Fine-structure / Route-B audit family; alpha treated as external calibration target; formal_proof_status UNRESOLVED.
- Scope: Fine-structure and Route-B target-independence audits: FineStructureDependencies plus executable RouteBAlphaDependencies/RouteBAlphaRouteContract covering L_cert, N_soft, V_soft, M_max, DeltaF_pair, N_RT, overall factor 1/2, boundary geomet

### SST_T054
- Formal: `PROOF_DECLARED`
- Physical applicability: `NOT_APPLICABLE`
- Live provenance: `NOT_APPLICABLE`
- Proposed provenance: `NOT_APPLICABLE`
- Empirical: `NOT_RUN`
- Rationale: Pure geometric/topological torus/ribbon identities; no electron target in assumptions. N/A justified for physical-target independence. Formal opens (esp. T056) remain mathematical obligations, not circularity.
- Scope: The T054 scalar angular integral tends to -q as b tends to zero from above. TorusCenterline gives the regular closed embedding and oriented frame for coprime winding frequencies. TorusRibbon constructs the actual unit-interval native ribbon

### SST_T055
- Formal: `PROOF_DECLARED`
- Physical applicability: `NOT_APPLICABLE`
- Live provenance: `NOT_APPLICABLE`
- Proposed provenance: `NOT_APPLICABLE`
- Empirical: `NOT_RUN`
- Rationale: Pure geometric/topological torus/ribbon identities; no electron target in assumptions. N/A justified for physical-target independence. Formal opens (esp. T056) remain mathematical obligations, not circularity.
- Scope: Fourth-degree expansion of the T054 scalar torus twist, with an explicit uniform sixth-order remainder. The proof uses the actual sixth derivative, Lagrange Taylor remainder, angular half-turn symmetry and exact cosine moments.

### SST_T056
- Formal: `PROOF_DECLARED`
- Physical applicability: `NOT_APPLICABLE`
- Live provenance: `NOT_APPLICABLE`
- Proposed provenance: `NOT_APPLICABLE`
- Empirical: `NOT_RUN`
- Rationale: Pure geometric/topological torus/ribbon identities; no electron target in assumptions. N/A justified for physical-target independence. Formal opens (esp. T056) remain mathematical obligations, not circularity.
- Scope: Actual Gauss linking for the outward native torus ribbon. Distinct minor radii separate the curves, and a collapse followed by a covered Hopf integral gives signed self-linking -p*q. A punctured parameter neighborhood also avoids the whole 

### SST_T057
- Formal: `PROOF_DECLARED`
- Physical applicability: `NOT_APPLICABLE`
- Live provenance: `NOT_APPLICABLE`
- Proposed provenance: `NOT_APPLICABLE`
- Empirical: `NOT_RUN`
- Rationale: Pure geometric/topological torus/ribbon identities; no electron target in assumptions. N/A justified for physical-target independence. Formal opens (esp. T056) remain mathematical obligations, not circularity.
- Scope: Poloidal equivariance of the centerline and native frame, angular and arclength phase increments, exact sector compatibility for a cyclic profile stabilizer, and conditional quadratic minimizer characterization on the winding lattice.

### SST_T058
- Formal: `PROOF_DECLARED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `UNRESOLVED`
- Proposed provenance: `INDEPENDENT_CANDIDATE`
- Empirical: `NOT_RUN`
- Rationale: Classical moment algebra (g=1 no-go under proportional current) has no m_e/α fit in the statement. Physical EM/spin realization remains UNRESOLVED / PHYSICAL_UNRESOLVED.
- Scope: Classical three-dimensional Bochner cross moments of charge current and momentum density. Proportional current forces g = 1 in the signed collinear moment relation; the correction-current cross moment characterizes a general g under that re

### SST_T059
- Formal: `PROOF_DECLARED`
- Physical applicability: `CONDITIONAL`
- Live provenance: `UNRESOLVED`
- Proposed provenance: `MIXED`
- Empirical: `NOT_RUN`
- Rationale: Geometric twist expansion is mathematical; QED benchmark comparison and b²=(9/5)x hypothesis introduce target/comparator exposure. Do not claim independent anomaly prediction.
- Scope: Conditional scalar (3,2) geometric response from T055 and exact rational comparison with the QED benchmark supplied by the proof specification.

## N/A justification (T008, T054–T057)

T054–T057 are geometric torus/ribbon families without electron-target assumptions in the registry.
Keeping `NOT_APPLICABLE` for physical-target independence is justified.
T056 still has **mathematical** open obligations (width / meridian / SL_m) — those are proof gaps, not circularity.
T008 retained as N/A pending deeper alias audit.

## RC9 contract baseline

Status: `CONTRACT_BASELINE_ONLY` / completion annotation `CONTRACT_COMPLETE`.
Historical RC9 plans retained; do not claim missing Lean for RC8 B1–B5 / Story 10 / Checkpoint B results.

## Electron Closure reuse (without calibrated electron data)

| Result | Reuse for | Caveat |
|---|---|---|
| T015 Biot–Savart A1–A7 | EM kinematics, energy integrand | Not Euler stationarity; not electron model |
| T015 exact helicity Γ²(m−6) | topological constraint / winding | T(2,3)-family; do not transfer to general (p,q) |
| T036 Ruban field certificate | carrier geometry | Geometric, not dynamical Euler solution |
| T054–T057 ITG geometry | twist / linking / gear symmetry prep | N/A physically; T056 opens remain |
| T058 g=1 no-go + correction identity | magnetic moment algebra | Needs physical current realization |
| T059 geometric anomaly coeffs | diagnostic only | MIXED; QED comparator exposure |
| T007 calibrated mass chain | **do not reuse** as independent mass | TARGET_DEPENDENT |

## Deliverables

- `Integration/RC8_PROVENANCE_AUDIT.md` (this file)
- `Integration/RC8_THEOREM_PROVENANCE_MATRIX.csv`
- `Integration/RC8_PROVENANCE_REGISTRY_PROPOSED.json`
- `Integration/RC8_MULTI_TARGET_DEPENDENCY_GRAPH.json`
- `Integration/RC8_CIRCULARITY_FINDINGS.md`
- `Integration/RC9_INDEPENDENT_DERIVATION_ROADMAP.md`
- `Integration/RC8_OPEN_PROOF_OBLIGATIONS.json`
- `Integration/RC8_SOURCE_FINGERPRINT_REPORT.json`
- `Integration/RC9_CONTRACT_INVENTORY.json`
