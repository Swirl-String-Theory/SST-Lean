# RC6.3–RC6.5.2 Ruban Geometry Campaign Summary

Date: 2026-12-15 (RC7-P0 final reconciliation). Repo: SST-Lean.
Campaign epic: `.cursor/plans/✅epic_rc6_3_to_rc6_5_ruban_geometry/epic.plan.md`.

**Final mathematical baseline:** `v0.3.1-RC6.5.2` (Story 3 B5 smooth tubular
diffeomorphism **ACCEPTED**; independently reviewed).  
**Route B publication blocker:** **RESOLVED** by explicit KEEP on 2026-12-15
([Decisions/ROUTE_B_INTEGRATION_KEEP.json](Decisions/ROUTE_B_INTEGRATION_KEEP.json);
provenance [RouteB_IntegrationProvenance.md](RouteB_IntegrationProvenance.md)).  
Historical unresolved discrepancy narrative retained in
[RouteB_PublicationBlocker.md](RouteB_PublicationBlocker.md).  
Scientific status throughout: `EXPLORATORY_NOT_CERTIFIED`.  
`RELEASE_QUALIFIED: false` on every release.

Earlier Story 4 text that stopped at PARTIAL RC6.5 is retained only as a
historical compatibility narrative inside the RC6.5 / RC6.5.1 reports; this
summary is the authoritative campaign endpoint ledger through RC6.5.2.

## 1. Changes relative to RC6.2

Baseline `v0.3.1-RC6.2` (freeze: 675 decls / 232 substantive / 76 open
obligations / 60 kernel modules / 135 Python tests; SOURCE zip
`08883be42fdc52a39e02a8b814ee36a5a10e405415121b945c1ec5cfa76d1c9a`).

| Stage | Release | Parent | Outcome |
|---|---|---|---|
| Story 0 | RC6.2 locked + T038 preserved | RC6.1 | PASS |
| Story 1 | `v0.3.1-RC6.3` | RC6.2 | **ACCEPTED** (angular SL=m−6) |
| Story 1 rev | `v0.3.1-RC6.3.1` | RC6.3 | **ACCEPTED** (equal-arclength) |
| Story 2 | `v0.3.1-RC6.4` | RC6.3.1 | **ACCEPTED** (reach ≥ 0.140385 R0) |
| Story 3 | `v0.3.1-RC6.5` | RC6.4 | **PARTIAL** (coordinate-level tube; B5 open) |
| Story 3 rev | `v0.3.1-RC6.5.1` | RC6.5 | **PARTIAL** (B1–B4 closed; B5 open) |
| Story 3 close | `v0.3.1-RC6.5.2` | RC6.5.1 | **ACCEPTED** (smooth quotient diffeomorphism) |
| Story 4 / RC7-P0 | this summary | — | campaign reconciliation + review close |

Failed / invented stages: none. No fabricated acceptance.

## 2. Per-release reports

- [`Integration/RC6.3_CampaignReport.md`](RC6.3_CampaignReport.md)
- [`Integration/RC6.4_CampaignReport.md`](RC6.4_CampaignReport.md)
- [`Integration/RC6.5_CampaignReport.md`](RC6.5_CampaignReport.md) (historical PARTIAL)
- [`Integration/RC6.5.1_CampaignReport.md`](RC6.5.1_CampaignReport.md) (historical PARTIAL B5)
- [`Integration/RC6.5.2_CampaignReport.md`](RC6.5.2_CampaignReport.md) (accepted B5)
- Story ledgers: [`RC6.3.1_Story1.json`](RC6.3.1_Story1.json) ·
  [`RC6.4_Story2.json`](RC6.4_Story2.json) ·
  [`RC6.5_Story3_PARTIAL.json`](RC6.5_Story3_PARTIAL.json) ·
  [`RC6.5.1_Story3_PARTIAL.json`](RC6.5.1_Story3_PARTIAL.json) ·
  [`RC6.5.2_Story3.json`](RC6.5.2_Story3.json)

## 3. Accepted endpoints by release

### RC6.3 / RC6.3.1 (T036)

Self-linking / twist / meridian endpoints in `RC6.3.1_Story1.json`
(`SL = m − 6`, native + winding twist, meridian Lk=1; equal-arclength revision).

### RC6.4 (T036)

- `rubanReach_ge_certifiedRadius`
- `rubanNormal_all_nearest_point_certified`
- Amendment D curvature window certificate
- Scaling / dimensional notes

### RC6.5 (T036 / T049) — coordinate-level (historical PARTIAL)

- Curvature components + window bound
- Tubular map ContDiff / injectivity / unique nearest / inverse coords
- Amendment F Jacobian `h > 0.6875`
- Frame covariance scaffolding
- `RubanEmbeddedTubularCertificate` + deprecated adapter path

### RC6.5.1 — B1–B4 differential closure (historical PARTIAL B5)

Actual `HasFDerivAt` / determinant / full inverse / certificate witnesses;
B5 quotient diffeomorphism still open.

### RC6.5.2 — B5 smooth diffeomorphism (ACCEPTED)

Concrete short-window circle atlas; `ContinuousLinearEquiv` of `DΦ`;
local smooth inverses; ContDiff chart transitions; global smooth bijection
with smooth inverse onto the open metric tube, including core axis and seam.
Adapter endpoint:
`RubanEmbeddedTubularCertificate.smoothDiffeomorphism_exists`.

## 4. Remaining mathematical / publication obligations

### Route B inherited extras — KEEP authorized (2026-12-15)

Route B extras inherited outside Ruban scope — **KEEP AUTHORIZED**:

- `SST.FiniteCore.RouteB.sphericalLaplaceConstantTrace_eq` (since RC6.4 SOURCE)
- `SST.FiniteCore.RouteB.relativeRT_charpoly_congr` (since RC6.4 SOURCE)
- `SST.FiniteCore.RouteB.pair_subtraction_summable_iff_leading_coeff_eq` (since RC6.5.1 SOURCE)

Decision: [Decisions/ROUTE_B_INTEGRATION_KEEP.json](Decisions/ROUTE_B_INTEGRATION_KEEP.json).
Provenance: [RouteB_IntegrationProvenance.md](RouteB_IntegrationProvenance.md).
Results and evidence preserved unchanged. No Route B expansion in RC7.
Historical unresolved-blocker language is retained only as compatibility narrative.

### Still UNRESOLVED (scientific / physical — §33)

- Independent mass closure
- Independent fine-structure closure
- Independent physical twist closure
- Physical stability
- Physical finite-core realization (RC7 target: kinematic continuum only)

Exact geometric campaign results do **not** prove: that the electron is a
Ruban trefoil; that physical vortices select `m=9`; that C3 symmetry enforces
winding in `3ℤ`; that a vortex tube is dynamically stable; that the
fine-structure constant is derived; that Euler solutions remain globally
regular; that the SST core radius is independently determined.

### Other open items

- Exact metric reach value (only lower bound certified)
- EulerBridge optional verification (`NOT_RUN`)
- Global `dω=0` beyond concrete theorems; Biot–Savart; Euler PDE consistency;
  material transport; helicity; stability; independent radius / twist selection;
  Electron Closure quantities

## 5. Registry statistics

| Snapshot | Registered decls | Substantive | UNCLASSIFIED | Kernel modules | Python tests |
|---|---|---|---|---|---|
| RC6.2 freeze | 675 | 232 | 0 (policy) | 60 | 135 |
| RC6.4 certify | 1099 | 607 | 0 | ~73 | 135 |
| RC6.5 certify | 1134 | 641 | 0 | 76 | 135 |
| RC6.5.1 certify | 1183 | 684 | 0 | 82 | 135 |
| **RC6.5.2 certify** | **1205** | **698** | **0** | **82** | **136** |

Do not inflate substantive counts with identities / aliases / hypothesis echoes.

## 6. Certification outcomes

For packaging stages RC6.3 → RC6.5.2:

- `ARCHIVE_INTEGRITY`, `SOURCE_INTEGRITY`, `ISOLATED_PYTHON_REGRESSIONS`: PASS
  where executed for that release
- `LEAN_BUILD`, `KERNEL_REPLAY`, `AXIOM_AUDIT`, `REGISTRY_AUDIT`,
  `NUMERICAL_VALIDATION`: PASS on recorded platforms
- `EULERBRIDGE_VERIFICATION`: NOT_RUN
- G7–G9: independent review of RC6.5.2 archives confirmed for the RC7 brief;
  scientific qualification gates remain NOT_RUN / unresolved
- RC6.5.2: Windows **PASS**, Linux **PASS**, Darwin **NOT_RUN**

## 7. Archive inventory (SOURCE / COMPLETE)

| Release | SOURCE zip SHA-256 | COMPLETE zip SHA-256 |
|---|---|---|
| RC6.2 | `08883be42fdc52a39e02a8b814ee36a5a10e405415121b945c1ec5cfa76d1c9a` | `6ba67e04e325f9b4d9dffa2b977c982fc7e3772f65020e060cd3a5b8cfbaa208` |
| RC6.3 | `2fcda319c367247a49c9b3d2399647951e00b0fa5773c48a3c8bad85fea75e11` | `5f0112331b6d76e96dde5562a20e14066fd5d7796a81f27e25b60a2997235c1a` |
| RC6.3.1 | `32c490021fddd3396abf8c962214a6ad1048389553b5207b2166f7cd04bd9899` | `bce1b47e719dc9a54732172c17058e71f7f3d47d110b6f6757e4e0943150c735` |
| RC6.4 | `fcc0d1880f1e750abf398e7c498566d819504e8d10fcc7927cb8ba3d6a8ebf21` | `301aa484b31f305cd6098605775650c3ee87d0cb713cc129cb8704c2d6636151` |
| RC6.5 | `74fe0276f9255cc99f47130971c93bc986224d53dcce0987505e766a1f29890a` | `289bb6adc0f164949fa85468ee062071ff148326ee2f1442103362f92af91559` |
| RC6.5.1 | `3e0e5e6ce813046a39a8f700463b55debf3702652d80ae53020775b23e56c87f` | `6941fe9cc9ffa1911d700b7a904ec2508c1db3ab1afc751142b7899d8695cc77` |
| **RC6.5.2** | **`f9694adefd5a7ee439c87b746eed0e2ff94a159c1f08dc9934700c4b83eaa37c`** | **`bc0c99c535118d871592e01a727620ca395a69ddc9d0a5566ceeb00ec9563429`** |

RC6.5.2 certified source fingerprint:
`1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6`.

Each release directory also contains CERTIFICATION_EVIDENCE,
NUMERICAL_EVIDENCE, REVIEW, and the sidecar set required by
`Integration/RELEASE_PACKAGING_STANDARD.md`. Historical zips are immutable.

## 8. Current accepted working baseline

`Releases/v0.3.1/CURRENT_RELEASE.json` (after RC7-P0 reconciliation):

- `release`: `v0.3.1-RC6.5.2`
- `directory`: `RC6.5.2`
- `WORKING_BASELINE_ACCEPTED`: true
- `RELEASE_QUALIFIED`: false
- `scope`: Ruban Story 3 Smooth Tubular Diffeomorphism
- `source_sha256` (fingerprint): `1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6`
- `mathematical_sha256`: `bb84fa582caacefdfac214e27c67dea26d757bc8009ab8a6b2e91d2f91cf3c42`
- `parent`: `v0.3.1-RC6.5.1`
- `registered_declarations`: 1205

**Interpretation:** Ruban Story 3 mathematics is accepted through RC6.5.2.
Route B extras are KEEP-authorized as of 2026-12-15; pointer advance is not a
substitute for that decision (decision record is authoritative).

## 9. Recommended next RC7 proof obligations

Documented for execution under
`.cursor/plans/✅epic_rc7_finite_core_ruban_vorticity/`:

1. RC7-P1: geometric covariance of `G_χ` / rotated tubular maps (finish HasFDerivAt / chain rule)
2. RC7-P2: correct equal-arclength phase in tubular numerics
3. RC7-A…H / V0–V8: concrete finite-core vorticity via Piola on the certified tube
4. Retain KEEP-authorized Route B results unchanged; no Route B expansion
5. Do **not** promote physical closure, α fitting, or `RELEASE_QUALIFIED`
   without independent scientific gates

## 10. Restrictions checklist

- No A008 v0.3.0 / Coupled Twist Closure v0.1.2 edits
- No upstream Euler / NavierStokes source modifications
- No toolchain migration
- No unnecessary new theorem families
- No α / alpha fitting
- No GitHub push from this reconciliation
- No deletion of historical evidence
- No fabricated certification
- No physical closure promotion
- Historical RC6.5.2 artifacts unchanged

## Trace

| Field | Value |
|---|---|
| Summary path | `Integration/RC6_3_5_CampaignSummary.md` |
| Final baseline | `v0.3.1-RC6.5.2` |
| Stop reason (historical) | PARTIAL at RC6.5, then B5 closed at RC6.5.2 |
| Independent review | RC6.5.2 confirmed (RC7 brief) |
| Publication blocker | RESOLVED — KEEP 2026-12-15 |
| RC7 | opened under epic_rc7_finite_core_ruban_vorticity |
