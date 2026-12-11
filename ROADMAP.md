# SST-Lean roadmap

## Formal foundations and certification hardening

- Keep the SST T001–T011 foundation proofs reproducible under the pinned compiler and Mathlib.
- Maintain stable theorem IDs, explicit assumptions, Canon locators and the audit of the calibrated electron-mass route.
- Run the same automated certification gates through Windows scripts and GitHub Actions.
- Keep formal proof, physical applicability, provenance and empirical status separate. Review report digests and case definitions at v0.1.1. [Architecture](ARCHITECTURE.md)

## Topological proof obligations for v0.2.0

- **T012.** The Gauss-map Jacobian and its normalized integral are verified. The regular-fiber degree formula is verified from finite sheet data. Complete the general theorem by constructing suitable local degree and area data, proving a.e. constancy of signed multiplicity and extending the formula to general disjoint embedded closed curves.
- **T013.** Gauss integral invariance under disjoint smooth deformations is verified by cancellation on the parameter box. The material-loop specialization preserves the integer linking value when T012 identifies it, and preserves the T011 mutual term under Kelvin's hypotheses. [Lean proof](SST/Vorticity/LinkingInvariance.lean)
- **T014.** State a closed framed ribbon with a disjoint push-off, define twist and writhe with their signs and show `SL = Wr + Tw` under the necessary regularity and framing assumptions.
- **T015.** Build a single-tube vorticity realization and control the near-diagonal terms of the self-helicity limit. Explain where coherent framing identifies the limit as `Γ² SL`.
- **T016.** Extend the split to a finite family of pairwise separated tubes, handle the limit of each self term and group the symmetric mutual terms with the correct factor of two.

## Euler energy and independent closure research

- **T017–T018.** Derive smooth Euler energy conservation with the appropriate boundary flux and state conditions for helicity-constrained energy bounds.
- **T019–T022 and T025.** The Phase 1 legacy radius, contact and hollow-horn statements have explicit model assumptions. The Phase 2 specifications cover T023–T024 and T026–T033. [Recovery audit and specifications](Integration/LegacyTrefoilRecovery.md)

## Open evidence gates

- **G7.** Obtain independent review of the Lean statements, their hypotheses and the pinned Canon mappings. [Review packet](Verification/IndependentReview.md)
- **G8.** Execute the versioned Workbench cases and retain both results, units, tolerances and provenance. [Case definitions](Integration/WorkbenchParityCases.json)
- **G9.** Assess physical Swirl Clock response and independent electron closure against separately sourced evidence. For an independent horn reconstruction, resolve the sources of the horn-equivalent density, speed and radius and check their calibration paths.
