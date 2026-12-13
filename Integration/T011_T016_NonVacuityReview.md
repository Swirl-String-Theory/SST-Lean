# T011–T016 non-vacuity review (F8)

Date: 2026-12-12. Status: **reviewed; no vacuous `True := trivial` found**.

Scientific status remains EXPLORATORY / NOT CERTIFIED.

## Scope

Registry families SST_T011–SST_T016 and their Lean modules under `SST/Vorticity/`:

| ID | Module | Review result |
|---|---|---|
| T011 | `FilamentLinking.lean` | Substantive Gauss-kernel / mixed-term statements under explicit hypotheses |
| T012 | `GaussDegree.lean` (+ RC4 `GaussDegreeWitness.lean`, `HopfCore.lean`) | Regular-fiber degree from finite sheet data; general construction open (registry obligations). RC4 statuses below |
| T013 | `LinkingInvariance.lean` | Box cancellation + material specialization under T009/T011/T012 inputs |
| T014 | `Ribbon.lean` | Width/writhe statements; seam Taylor remainder open |
| T015 | `SelfHelicity.lean` | Same-tube / thin-tube formulas under realization hypotheses |
| T016 | `VortexLinkHelicity.lean` | Superposition split under pairwise T011 and component T015 |

## Anti-pattern scan

- No `:= trivial` / vacuous `True` proofs in the T011–T016 modules.
- Open obligations remain explicitly listed in `THEOREM_REGISTRY.json` (not silently closed).

## RC4 T012 Hopf / witness update (v0.3.1-RC4)

Date: 2026-12-12. These are local review statuses. The RC4 kernel certificate (`rc4-t012-hopf-final.json`) is `NOT_RUN`, and G7 remains `NOT_RUN`. Scientific status remains EXPLORATORY / NOT CERTIFIED. [Declaration-level RC4 review](T012_HopfReview_v0.3.1-rc4.md)

| T012 non-vacuity item | Status | Scope limit |
|---|---|---|
| Degree-zero `GaussDegreeData` inhabitant (`GaussDegreeWitness.lean`) | PROVED | DEGREE_ZERO_ABSTRACT_INHABITANT. Area is 4π times a Dirac mass at the north pole, not spherical surface area. `n = 0` sheets, so the sheet fields hold vacuously. |
| Hopf `Core` instances (unshifted and +1/4 shifted) | PROVED | Explicit unit circles. |
| Positive separation (δ = 1) | PROVED | Both core pairs. |
| Exact Gauss Jacobian J = 4π² T / ‖D − C‖³ | PROVED | Closed form of the SST radial-derivative Jacobian. |
| Critical set characterization (zeros of J) | PROVED | J = 0 ⇔ cos θ (1 + cos φ) = cos φ. |
| Fold singularity type on J = 0 | NOT_PROVED | No claim is made. |
| Negative-x regular fiber (−e₀) | PROVED | One point. Interior for the shifted cores. |
| Positive-x regular fiber (+e₀) | PROVED | Three points. Interior for the shifted cores. |
| Signed / unsigned counts at the selected values | PROVED | Signed −1 at both values. Unsigned 1 and 3. |
| Noninjectivity of the Gauss map | PROVED | Explicit distinct points with equal image. |
| Conditional degree = −1 and `gaussLinking = −1` | PROVED | Only given `GaussDegreeData` for the shifted cores with regular value ±e₀. |
| Full nontrivial Hopf `GaussDegreeData` | UNRESOLVED | Requires the spherical area measure, a sheet decomposition, change of area and a.e. count constancy. Kept as registry obligations. |
| Unconditional global integral-degree identity | UNRESOLVED | `gaussLinking = −1` is not proved without assuming `GaussDegreeData`. The numerical ≈ −1 is resolution-limited. |

The RC4 additions remove the earlier concern that `GaussDegreeData` might be uninhabitable. They also give an analytically exact nontrivial benchmark for the Jacobian and the regular fibers. They do not discharge the general T012 construction. The table above therefore leaves the RC3 T012 row ("general construction open") in force.

## Nearby note (out of T011–T016)

Hypothesis-restating or string-witness identities elsewhere (e.g. T023 unit-circle witness obligation, T036 zero-gap echo) are tagged via `declaration_kinds` as `identity` / `alias` where applicable and are **not** counted as discharging physical obligations.
