# RC6.5.2 — Smooth Ruban tubular diffeomorphism (Story 3 B5 closure)

Campaign Part E §34 completion of Story 3. Release: `v0.3.1-RC6.5.2`.
Parent: `v0.3.1-RC6.5.1`.

Scientific status: `EXPLORATORY_NOT_CERTIFIED`. `RELEASE_QUALIFIED: false`.
Mathematical Story 3 acceptance: **ACCEPTED**
([`Integration/RC6.5.2_Story3.json`](RC6.5.2_Story3.json)).

## Mathematical content

For `R0 > 0`, `3/20 ≤ b ≤ 39/250`, and `0 < a < 0.140385 R0`, the actual
Ruban tubular map is a smooth bijection with smooth inverse between
`AddCircle (2π) × openDisk(a)` and the open metric tube, including the
core axis and angular seam. Normal charts are Cartesian throughout the disk.

### Actual embedded tubular map / B1–B4 inputs

Inherited from RC6.5 / RC6.5.1: differential, determinant, image, inverse,
and the concrete `RubanEmbeddedTubularCertificate`.

### Global injectivity / positive Jacobian / inverse

Preserved B3–B4 endpoints (`rubanTubularMapCircle_injective`,
range = metric tube, positive invertible Jacobian, left/right inverse).

### Concrete tubular geometry certificate + B5 diffeomorphism

- Continuous linear equivalence of `DΦ`
- Actual local smooth inverses
- Global homeomorphism continuity
- Quotient-circle atlas with ContDiff transitions
- Endpoint: `rubanTubularSmoothDiffeomorphism_exists` /
  `RubanEmbeddedTubularCertificate.smoothDiffeomorphism_exists`

### Frame covariance

Pathwise passive frame rotations remain in
`RubanTubularCovariance.lean` (RC7-P1 extends the actual `G_χ` calculus).

### EulerBridge preparation

Optional EulerBridge verification remains `NOT_RUN` (outside Ruban Story 3).

## Certification / archives (immutable)

| Artifact | SHA-256 |
|---|---|
| COMPLETE | `bc0c99c535118d871592e01a727620ca395a69ddc9d0a5566ceeb00ec9563429` |
| SOURCE zip | `f9694adefd5a7ee439c87b746eed0e2ff94a159c1f08dc9934700c4b83eaa37c` |
| Certified source fingerprint | `1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6` |
| Mathematical freeze | `bb84fa582caacefdfac214e27c67dea26d757bc8009ab8a6b2e91d2f91cf3c42` |

Frozen SOURCE registry: **1205** decls, **698** substantive, **53** families,
**76** open obligations, **0** UNCLASSIFIED, **82** kernel modules.
Windows and Linux source-bound certification PASS. Isolated SOURCE/REVIEW
Python regressions 136/136. Tubular numerical gates 11/11. Official exporter
verify-only PASS. Independent review confirmed (RC7 brief).

## Outside scope / still open

- Exact metric reach value; discrete-to-smooth Ruban seed correspondence
- General T014 local remainder
- Route B extras KEEP-authorized 2026-12-15
  ([Decisions/ROUTE_B_INTEGRATION_KEEP.json](Decisions/ROUTE_B_INTEGRATION_KEEP.json));
  no Route B expansion in RC7
- RC7 continuum vorticity / Piola realization
- Physical finite-core / twist / mass / α / stability / Electron Closure

## Historical status markers

- Historical RC6.5 PARTIAL and RC6.5.1 PARTIAL(B5) packaging remain immutable
  compatibility records.
- Sidecar `Releases/v0.3.1/RC6.5.2/CHANGELOG.md` is a frozen packaging text;
  authoritative mathematical scope is this report + `RC6.5.2_Story3.json` +
  `ACCEPTANCE.json` (do not rewrite the frozen sidecar).
