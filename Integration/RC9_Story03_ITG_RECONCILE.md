# RC9 Story 03 · ITG T054–T059 KEEP_VERIFIED reconcile

**Issued:** 2026-12-17T00:20:34Z
**Decision retained:** KEEP_VERIFIED (`Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json`)

## Map: historical claim → Lean / OPEN

### T054 — RubanIntrinsicTwist
- Live ID: `SST_T054` (`PROOF_DECLARED`)
- Scope: The T054 scalar angular integral tends to -q as b tends to zero from above. TorusCenterline gives the regular closed embedding and oriented frame for coprime winding frequencies. TorusRibbon constructs the actual unit-interval native ribbon, proves its continuous integrable density and identifies its scale-invariant twist with the angular integral. A smooth frame rotation with endpoint increment 2*pi*m adds m to actual ribbon twist.
- Inventory: `SST/FiniteCore/RubanIntrinsicTwist.lean`, `SST/FiniteCore/TorusCenterline.lean`, `SST/FiniteCore/TorusRibbon.lean`
- OPEN obligations: none listed in reconciliation

### T055 — TorusTwistAsymptotics
- Live ID: `SST_T055` (`PROOF_DECLARED`)
- Scope: Fourth-degree expansion of the T054 scalar torus twist, with an explicit uniform sixth-order remainder. The proof uses the actual sixth derivative, Lagrange Taylor remainder, angular half-turn symmetry and exact cosine moments.
- Inventory: `SST/FiniteCore/TorusTwistAsymptotics.lean`
- OPEN obligations: none listed in reconciliation

### T056 — GeneralTorusLinking
- Live ID: `SST_T056` (`PROOF_DECLARED`)
- Scope: Actual Gauss linking for the outward native torus ribbon. Distinct minor radii separate the curves, and a collapse followed by a covered Hopf integral gives signed self-linking -p*q. A punctured parameter neighborhood also avoids the whole normal plane at each regular base point.
- Inventory: `SST/FiniteCore/TorusNativeLinking.lean`
- OPEN obligations:
  - Prove an explicit positive safe width for the actual rotated-normal push-offs over the full periodic parameter circle. Control the nearby chords uniformly in the base point and separate nonlocal pairs across the angular seam.
  - Prove actual oriented meridian linking +1 for the general torus centerline at a justified width and construct a disjoint winding homotopy or an equivalent Gauss-integral decomposition.
  - Deduce the actual twisted ribbon self-linking m - p*q at the certified width.

### T057 — PoloidalGearSelection
- Live ID: `SST_T057` (`PROOF_DECLARED`)
- Scope: Poloidal equivariance of the centerline and native frame, angular and arclength phase increments, exact sector compatibility for a cyclic profile stabilizer, and conditional quadratic minimizer characterization on the winding lattice.
- Inventory: `SST/FiniteCore/TorusPoloidalSymmetry.lean`
- OPEN obligations: none listed in reconciliation

### T058 — GyromagneticClosure
- Live ID: `SST_T058` (`PROOF_DECLARED`)
- Scope: Classical three-dimensional Bochner cross moments of charge current and momentum density. Proportional current forces g = 1 in the signed collinear moment relation; the correction-current cross moment characterizes a general g under that relation.
- Inventory: `SST/FiniteCore/CurrentMoment.lean`
- OPEN obligations:
  - Construct a physical charge current, full spin/angular momentum and electromagnetic realization with independently justified coupling and show the signed collinear relation for that realization.

### T059 — GeometricAlphaAnomaly
- Live ID: `SST_T059` (`PROOF_DECLARED`)
- Scope: Conditional scalar (3,2) geometric response from T055 and exact rational comparison with the QED benchmark supplied by the proof specification.
- Inventory: `SST/FiniteCore/TorusAnomalyCoefficients.lean`
- OPEN obligations:
  - Derive a radius or response law independently of the fine-structure or anomaly targets and justify any correspondence between the scalar geometry diagnostic and a physical g.

## Explicit non-claims

- No transfer of T(2,3) reach certificates to general T(p,q).
- T057 integer frequency ratios are not dynamical selection proofs.
- T058–T059 do not establish physical EM/spin realization or independent anomaly prediction.

## Acceptance

- Written map present
- T056 opens listed
- KEEP_VERIFIED retained
