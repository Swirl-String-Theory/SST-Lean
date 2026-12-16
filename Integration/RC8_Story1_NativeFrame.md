# RC8 Story 1 · Oriented native frame

The [Lean module](../SST/FiniteCore/TorusCenterline.lean) completes the
`native-frame` obligation of Story 1 under T054. In the torus basis, with
`r = 1 + b cos(qt)` and `v = sqrt(p²r² + q²b²)`, the proofs give:

- The angular velocity `R0 (pr e_phi + qb H)`.
- The smooth native unit normal `U`, periodic for integer windings, and its
  derivative `U' = qH + p cos(qt) e_phi`.
- The unit tangent and oriented unit binormal for positive scale, nonzero
  amplitude, and nonzero meridional frequency. The binormal is
  `B = T × U = (qb e_phi - pr H)/v`.
- The angular connection density `⟪B,U'⟫ = -pq/v`, proved using the same scalar
  triple product as the existing Ribbon convention.

The next obligation is the actual `ThinTube.Ribbon` on the unit interval.
The density still needs transport along `t = 2πx`, after which the twist
integral and integer framing increment can be proved.
The [subsequent ribbon tranche](RC8_Story1_Ribbon.md) completes these proofs.

## Validation

The focused Lean check with warnings treated as errors and the full Windows
certification with `LEAN_NUM_THREADS=4` passed on 2026-12-15. The kernel
replayed 93 modules, the registry and axiom audits covered 1,419 declarations,
and all 144 regressions passed. G0–G4 and G6 passed and the G5 dependency
audits executed successfully. G7–G9, Linux certification and GPU diagnostics
are `NOT_RUN` for this tranche.
[Certificate](../.lake/release-runs/rc8-story1-native-frame-20261215/CERTIFICATE.json) ·
[Raw log](../.lake/release-runs/rc8-story1-native-frame-20261215/certify.log)
