# T011–T016 non-vacuity review (F8)

Date: 2026-12-12. Status: **reviewed; no vacuous `True := trivial` found**.

Scientific status remains EXPLORATORY / NOT CERTIFIED.

## Scope

Registry families SST_T011–SST_T016 and their Lean modules under `SST/Vorticity/`:

| ID | Module | Review result |
|---|---|---|
| T011 | `FilamentLinking.lean` | Substantive Gauss-kernel / mixed-term statements under explicit hypotheses |
| T012 | `GaussDegree.lean` | Regular-fiber degree from finite sheet data; general construction open (registry obligations) |
| T013 | `LinkingInvariance.lean` | Box cancellation + material specialization under T009/T011/T012 inputs |
| T014 | `Ribbon.lean` | Width/writhe statements; seam Taylor remainder open |
| T015 | `SelfHelicity.lean` | Same-tube / thin-tube formulas under realization hypotheses |
| T016 | `VortexLinkHelicity.lean` | Superposition split under pairwise T011 and component T015 |

## Anti-pattern scan

- No `:= trivial` / vacuous `True` proofs in the T011–T016 modules.
- Open obligations remain explicitly listed in `THEOREM_REGISTRY.json` (not silently closed).

## Nearby note (out of T011–T016)

Hypothesis-restating or string-witness identities elsewhere (e.g. T023 unit-circle witness obligation, T036 zero-gap echo) are tagged via `declaration_kinds` as `identity` / `alias` where applicable and are **not** counted as discharging physical obligations.
