# SST-Lean roadmap

## Formal foundations and certification hardening

- Keep the SST T001–T011 foundation proofs reproducible under the pinned compiler and Mathlib.
- Maintain stable theorem IDs, explicit assumptions, Canon locators and the audit of the calibrated electron-mass route.
- Run the same automated certification gates through Windows scripts and GitHub Actions.
- Keep formal proof, physical applicability, provenance and empirical status separate. Review report digests and case definitions at v0.2.1. [Architecture](ARCHITECTURE.md)

## Topological proof obligations for v0.2.0

- **T012.** The Gauss-map Jacobian and its normalized integral are verified. The regular-fiber degree formula is verified from finite sheet data. Complete the general theorem by constructing suitable local degree and area data, proving a.e. constancy of signed multiplicity and extending the formula to general disjoint embedded closed curves.
- **T013.** Gauss integral invariance under disjoint smooth deformations is verified by cancellation on the parameter box. The material-loop specialization preserves the integer linking value when T012 identifies it, and preserves the T011 mutual term under Kelvin's hypotheses. [Lean proof](SST/Vorticity/LinkingInvariance.lean)
- **T014.** The framed ribbon and signed integrals, width invariance, the planar identity and the off-diagonal limit are verified. The exact local profile has mass two in the shrinking-width limit. The general identity requires integrability of the writhe kernel and a uniform Taylor remainder bound comparing the actual integral near the periodic diagonal with that local profile. The reduction uses disjointness on an explicit width interval. [Lean proof](SST/Vorticity/Ribbon.lean)
- **T015.** The same-tube representation, bounded-density integrability criterion, and finite-width and thin-tube formulas `Γ² SL` are verified under explicit realization and coherent-framing hypotheses. Construct these inputs for further classes of smooth vortex tubes and use the general T014 identity when available. [Lean proof](SST/Vorticity/SelfHelicity.lean)
- **T016.** The finite-superposition split and the thin-tube limit are verified under pairwise T011 and component-wise T015 realization hypotheses. The writhe–twist and integer form uses the applicable T014 identities and T012 degree data. T009 and T013 preserve the assembled weight under disjoint material transport. [Lean proof](SST/Vorticity/VortexLinkHelicity.lean)

For the T014 local estimate, use periodic smooth extensions to unwrap the seam. At a signed label offset `τ`, write `v = γ'(s)` and `q² = ‖v‖² τ² + ε²`. Expand the determinant against `q³` and retain both terms of order two. The even numerator is `ε² v · (N × N')`. The odd numerator is `−ε τ N · (v × γ'')` and integrates to zero on the symmetric band. A uniform bound on the remaining kernel makes its band integral vanish with the cutoff. The same remainder estimate at zero width can supply integrability of the Gauss self-kernel.

## Euler energy and independent closure research

- **T017.** Specific kinetic energy satisfies the local C¹ Euler balance. The compact-region and box theorems verify conservation with zero outward energy flux, including impermeable and periodic boxes. [Lean proof](SST/Vorticity/EulerEnergy.lean)
- **T018.** The energy–helicity–enstrophy inequality, conditional energy bounds, Beltrami identity, and fixed-cell periodic Euler examples are verified. The T016 link application requires a uniform upper curl scale and energy convergence. Establish these inputs for a concrete vortex geometry before applying the bound. [Lean proof](SST/Vorticity/HelicityEnergyBounds.lean)
- **T019.** The shell integrals derive the quadratic core term and the straight-annulus logarithm. The fitted exterior and contact domain reproduce the archived Trefoil Stability functional. T017 and T018 supply the physical energy and the conditional helicity comparison. A bound on the curved-trefoil exterior remainder and on the total radial reduction error remains open. [Lean proof](SST/FiniteCore/RadiusReduction.lean)
- **T020.** The contact-free functional has one positive stationary radius, a unique global minimum and a quadratic energy gap. Closed and open geometric cutoffs have separate attainment results, including the T019 shell domain. Physical application uses the stated T019 inputs. [Lean proof](SST/FiniteCore/EnergyFunctional.lean)
- **T021.** The v9.3 barrier has positive curvature on its admissible interval. The legacy minimum lies below the contact-free stationary radius, and the tangent-subtracted barrier retains strict convexity. Physical use requires a clearance for the embedded tube. [Lean proof](SST/FiniteCore/ContactBarrier.lean)
- **T022, T024 and T025.** The tangent-subtracted contact, target-free dimensionless radius (`y_* = 1/(2π)` in the contact-free Option B specialization) and hollow-horn statements have explicit model assumptions. T023 establishes the continuum log coefficient and a uniform remainder for the v9.3 distance cutoff.
- **T026.** Exterior harmonic velocity, pointwise and box Green identities, Neumann compatibility, cut-domain energy `(1/2) ρ Γ Φ_cut`, far-field decay, gauge invariance, cohomology period linearity and the obstruction to exact global potentials are verified. Constructing the smooth curved-tube exterior divergence theorem and cohomology basis for a concrete knot complement remains open. [Lean proof](SST/FiniteCore/ExteriorHarmonic.lean)
- **T027–T033.** BEM scale covariance, Steklov/DtN normalization (`N_RT` unresolved; T028 heat-kernel placeholder is `FORMAL_INTERFACE`), Madelung decomposition, radial GP/NLSE, matched energy and the independent mass-scale route are verified under explicit assumptions. [Recovery audit](Integration/LegacyTrefoilRecovery.md) · [Priority plan](.cursor/plans/open_obligations_priority.plan.md)
- **T034–T037 · Phase A (v0.2.1 hardened).** T034 admissible-set + oscillation + `a↔y`; T035 pointwise `|R'|` bridge (Ruban `δ≈2.30539` insufficient); T036 scale roles / Gilbert diameter / discrete-to-smooth obligation / bundled seed; T037 FineStructure + executable Route-B α audit. T038–T039 proof specs only ([PhaseB_T038_T039_ProofSpec.md](Integration/PhaseB_T038_T039_ProofSpec.md)); no Lean T038–T045. Scientific status stays EXPLORATORY / NOT CERTIFIED.

## Open obligations backlog (P0–P5)

Execute in this order; do not promote absolute radius, mass, `α` or `N_RT` claims ahead of the blocking step.

- **P0.** Independent provenance inventory for `Γ`, `v` and `E` (T033 / G9 blocker). Machine-readable inventory: [IndependentMassProvenance.json](Integration/IndependentMassProvenance.json) (paths/digests filled; `independent_route_ready=false` until independent `Γ`,`v`,`E` exist). No measured electron mass as an independent-route input.
- **P1 · executed (CPU reference).** Discrete trefoil / BEM campaign artifacts under [P1_DiscreteTrefoilCampaign_v0.1.0-outputs](Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/) (`A`-fit vs `1/(4π)`, remainder proxies, `L_cert`/`M_max`; `N_RT` not promoted). See [VALIDATION.md](VALIDATION.md).
- **P2 · mapped to T035 (partial).** Absolute `|R|` envelope and T034 minimizer route are verified; a concrete hard-cutoff `|R'|` bound remains conditional. [ContinuumRemainder.lean](SST/FiniteCore/ContinuumRemainder.lean)
- **T036 · Ruban geometry cert.** Pinned SHA `127de915…` numeric certificate + Lean hypothesis interface; discrete-to-smooth gap open. [RubanT023GeometryCertificate.json](Integration/RubanT023GeometryCertificate.json)
- **T037 · α-audit.** Dual G5 mass + fine-structure dependency audits; canonical α route `TARGET_DEPENDENT`, candidate `UNRESOLVED`. [FineStructureDependencies.json](Integration/FineStructureDependencies.json)
- **P3.** Tubular exterior divergence theorem and concrete knot-complement spectrum inputs for T026/T028 (after P1 data where needed). Phase B blocked until review.
- **P4.** Topological leftovers: general T012 regular-fiber degree; T014 uniform Taylor remainder at the periodic seam.
- **P5.** Evidence gates: keep G8 parity executable; obtain G7 independent review; run G9 only after P0+P1 supply independent inputs.

## Open evidence gates

- **G7 · P5.** Obtain independent review of the Lean statements, their hypotheses and the pinned Canon mappings. [Review packet](Verification/IndependentReview.md)
- **G8 · P5.** The versioned Workbench suite has a separate executable parity check against the pinned source. [Case definitions](Integration/WorkbenchParityCases.json) · [Runner](Verification/run_workbench_parity.py) · [Execution record](VALIDATION.md)
- **G9 · after P0+P1.** Assess physical Swirl Clock response and independent electron closure against separately sourced evidence. For an independent horn reconstruction, resolve the sources of the horn-equivalent density, speed and radius and check their calibration paths.
