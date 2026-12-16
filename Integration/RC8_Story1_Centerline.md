# RC8 Story 1 · General torus centerline

The [Lean module](../SST/FiniteCore/TorusCenterline.lean) completes the
`centerline-embed` obligation of Story 1. Its angular formula specializes
definitionally to the A008 Ruban `(2,3)` curve. It is smooth, and its derivative
has squared norm `R0² (p² (1 + b cos(qt))² + q² b²)`. Nonzero scale, amplitude,
and meridional frequency imply regularity.

For natural winding frequencies, the curve is periodic with period `2π`.
When the frequencies are coprime, the scale is positive, and
`0 < |b| < 1`, coincidence of points determines both angular phases modulo
`2π`. Bézout's identity recovers the original angle modulo `2π`.
This yields injectivity on one half-open period and a closed embedding of
`AddCircle (2π)` in Euclidean space.

The ten public theorems are registered under T054. The existing scalar
thin-limit theorem remains part of that family. The next obligation is the
oriented native frame and its pointwise connection density
`B · U' = -pq/v`. The unit-interval Ribbon, its twist integral identity and
the framing increment remain open. The subsequent
[frame tranche](RC8_Story1_NativeFrame.md) proves the angular connection
density. See the [Story 1 specification](../.cursor/plans/epic_rc8/✅story1_t054_general_ribbon_twist.plan.md).

## Validation

The focused Lean check with warnings treated as errors and the full Windows
certification with `LEAN_NUM_THREADS=4` passed on 2026-12-15. The kernel
replayed 93 modules, the registry and axiom audits covered 1,408 declarations,
and all 144 regressions passed. G0–G4 and G6 passed and the G5 dependency
audits executed successfully. G7–G9, Linux certification and GPU diagnostics
are `NOT_RUN` for this tranche.
[Certificate](../.lake/release-runs/rc8-story1-centerline-20261215/CERTIFICATE.json) ·
[Raw log](../.lake/release-runs/rc8-story1-centerline-20261215/certify.log)
