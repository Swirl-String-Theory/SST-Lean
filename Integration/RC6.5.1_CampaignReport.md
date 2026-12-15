# RC6.5.1 — Tubular differential closure (Story 3 follow-up) — PARTIAL (B5)

Campaign Part E §34 follow-up. Release: `v0.3.1-RC6.5.1`. Parent: `v0.3.1-RC6.5`
(immutable historical PARTIAL packaging).

Scientific status: `EXPLORATORY_NOT_CERTIFIED`. `RELEASE_QUALIFIED: false`.

Ledger: [`Integration/RC6.5.1_Story3.json`](RC6.5.1_Story3.json) ·
[`Integration/RC6.5.1_Story3_PARTIAL.json`](RC6.5.1_Story3_PARTIAL.json).

## Mathematical content

### Discharged (B1–B4 + covariance / numerics)

- Actual `HasFDerivAt` / `fderiv` for the Ruban tubular map `Φ`
- Frame-matrix determinant identified with `rubanTubularJacobianAngular`,
  positive / `IsUnit`
- `AddCircle` injectivity; `range(Φ) = rubanMetricTube`; metric tube open
- Full inverse from spatial points with both inverse identities
- Concrete `RubanEmbeddedTubularCertificate` carrying B1–B4 witnesses
- Pathwise `χ(t)` frame covariance, winding frames, positive scale
- Strengthened finite-difference / full-inverse / multi-scale numerical suite

### Still PARTIAL at RC6.5.1 (B5)

- Continuous-linear-equivalence packaging of `DΦ`
- `ContDiffAt.to_localInverse` atlas gluing for a full smooth
  `S¹ × openDisk(a) ≃ Tube_a(C)` diffeomorphism
- `rubanTubularSmoothStatus` / claimed quotient diffeomorphism remained open

## Certification / archives

| Artifact | SHA-256 |
|---|---|
| COMPLETE | `6941fe9cc9ffa1911d700b7a904ec2508c1db3ab1afc751142b7899d8695cc77` |
| SOURCE zip | `3e0e5e6ce813046a39a8f700463b55debf3702652d80ae53020775b23e56c87f` |
| Certified source fingerprint | `5e1d28cc62a5f77cb1300c88246566c658403e1e8a5859bee0ac109e749b7899` |

Observed stats: **1183** registered declarations, **684** substantive proofs,
**82** kernel modules, **53** families, **79** open obligations, **0** UNCLASSIFIED.
Windows certification PASS; Linux/Darwin historically NOT_RUN for this packaging
record. Isolated Python 135/135.

## Route B note

`pair_subtraction_summable_iff_leading_coeff_eq` first appears in the frozen
RC6.5.1 SOURCE (absent from RC6.4 / RC6.5 SOURCE). Together with the RC6.4
Route B extras, authorization remains unresolved
([RouteB_PublicationBlocker.md](RouteB_PublicationBlocker.md)).

## Historical status marker

`WORKING_BASELINE_ACCEPTED=true` for RC6.5.1 records successful software
certification of a working snapshot. It is **not** Story 3 mathematical
acceptance of B5. The B5 diffeomorphism closes in `v0.3.1-RC6.5.2`.
