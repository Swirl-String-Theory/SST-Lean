# G7 independent review packet

Status: `NOT_RUN`. This packet covers SST_T001–SST_T053 and the T012 additions in RC4 and RC5. Check the source archive against the certification report and use the exact registered declarations and hypotheses.

An independent reviewer checks out the source revision under review, records its commit, installs the workflow's NumPy test dependency, runs `python -B Verification/certify.py --bootstrap --report review-certification.json` and keeps the resulting JSON. The reviewer matches the report's local file digests and external source pins to the reviewed artifacts. A successful automated report supplies the input evidence for G7.

Review the exact Lean statement of each registered declaration, its explicit hypotheses and the mapped source passage. Compare the scope of any application, especially the scope of a calibration or externally supplied topology result. The theorem registry provides names, assumed inputs and locators. [Registry](../THEOREM_REGISTRY.json) · [Canon mapping](../CANON_MAPPING.json) · [Axiom policy](../AXIOMS.md)

- **T001.** Check the seven SI exponents, the distinction between source and reduced formulas, the status of the electron mass in both routes and the legacy density mismatch.
- **T002.** Check the oriented contour, positive radius, whole-turn interval and sign convention for tangential speed.
- **T003.** Check the differentiation of a fixed-center circle and the nonzero inputs in the separate Compton calibration.
- **T004.** Check the real domain of the clock bounds, the signed endpoints and the circular substitutions.
- **T005.** Check the signed remainder, uniform bound on the stated domain and the fixed-`c` small-speed limit.
- **T006.** Check the nonzero-speed-of-light condition for the equivalence and the local kinetic-model inputs of the clock corollaries.
- **T007.** Check the nonzero conditions for equivalence and follow the measured-electron-mass inputs of the calibrated closure.
- **T008.** Check the compensation powers, the fixed nonzero `c` in the invariant-product criterion and positivity and subluminality in the non-identifiability example.
- **T009.** Check the open domain, regularity and material-loop transport, the momentum equation, and cancellation at the common endpoint.
- **T010.** Check curl orientation, the sign of the outgoing flux, pressure normalization, and the zero-flux conditions on the fixed integration region.
- **T011.** Check ordered pair symmetry and the factor of two, separation, the current and Biot–Savart realization, and the external integer-linking identification and self-helicity limits.
- **T012–T016.** Check Gauss-map / linking degree data, ribbon and self-helicity hypotheses, and thin-tube assembly assumptions; record which general constructions remain open.
- **T017–T018.** Check Euler energy balance regions and energy–helicity–enstrophy hypotheses, including any uniform curl-scale requirements.
- **T019–T022.** Check shell / contact / barrier domains, clearance inputs, and the Option B log-coefficient specialization.
- **T023.** Check filament Lipschitz / Separated / cutoff hypotheses and the absolute remainder envelope; do not treat discrete fits as smooth filaments without an error model.
- **T024.** Check target-free root hypotheses and the `|R'| ≤ ε` stationarity-shift lemma; confirm absolute radius still needs independent `Γ`,`v`.
- **T025.** Check hollow-horn cavitation exclusion links to T001/T006–T008 and the nonnegative kinetic hypothesis.
- **T026.** Check exterior harmonic Green / cut-domain / cohomology hypotheses; note tubular-knot exterior obligations still open.
- **T027.** Check BEM scale-covariance statements and the distinction between certified normalizer and horn-effective scan mode.
- **T028.** Treat `heatKernel_normalizer_error` / abstract DtN as `FORMAL_INTERFACE`; do not promote `N_RT` physically.
- **T029–T032.** Check Madelung, radial GP, and matched-energy partition hypotheses; record nodal-set and concrete-modulus gaps.
- **T033.** Check independent mass-scale gates forbid measured electron mass; confirm P0 inventory remains incomplete for G9.
- **T034 (Phase A / v0.2.1).** Check admissible-set and oscillation minimizer shifts plus `a↔y` pullback; confirm no continuum-stationarity claim from `|R|` alone.
- **T035 (Phase A / v0.2.1).** Check pointwise `|R'|` bridge actually uses the local package; confirm Ruban `δ≈2.30539` insufficiency and hard-cutoff derivative still unresolved.
- **T036 (Phase A / v0.2.1).** Check Ruban SHA `127de915…` (bundled fixture), scale-role / Gilbert diameter identities, and nontrivial `DiscreteToSmoothFilamentGap`.
- **T037 (Phase A / v0.2.1).** Check FineStructure and Route-B α graphs: canonical `TARGET_DEPENDENT`, candidates `UNRESOLVED`; `NO_DECLARED_TARGET_PATH ≠` verified provenance; no α promotion.
- **T038–T043.** Review the finite and planar operators, the common-leading T040 cancellation and nonsummable witness, and the B001 soft coefficient. Confirm that these results leave curved spectral realisation open.
- **T044–T045.** Check all four interval slots, positivity at the interval lower endpoints, the typed C and L product, use of ΔF and N_RT, and the index-level disjointness. Compare the four separate provenance outcomes.
- **T046–T053.** Check affine twist, the derivative of the rotated normal frame, restricted Cartesian curl and box flux, and the necessary and sufficient nearest-lattice criterion, exactly-two midpoint tie and translated ranking. The Triple Gear physical locking bridge remains open.
- **T011–T016 local review.** Reassess the declaration-level notes and the limits of existing witnesses. [RC3 review record](../Integration/T011_T016_ProofReview_v0.3.1-rc3.md)
- **T012 RC5 Hopf integral.** Review the actual chart derivatives, the sign in rectangular Green, the outer and inner boundary orientations, the uniform error bounds and the unconditional exact values. Keep the general spherical degree obligations open. [RC5 Hopf integral review record](../Integration/T012_HopfIntegralReview_v0.3.1-rc5.md)
- **T012 RC4 Hopf non-vacuity (v0.3.1-RC4).** Review the 47 RC4 T012 declarations: the extracted coplanar Jacobian lemma, the degree-zero Dirac-area inhabitant, and the exact Hopf Jacobian, critical set, ±e₀ fibers, signed counts, noninjectivity and conditional degree −1. Confirm the limits. The inhabitant is not a spherical-area witness. No fold singularity type is claimed. Full nontrivial Hopf `GaussDegreeData` and the unconditional `gaussLinking = −1` remain `UNRESOLVED`. The 9 Hopf numerical regressions are resolution-limited evidence. [RC4 Hopf review record](../Integration/T012_HopfReview_v0.3.1-rc4.md)

For each family record the reviewed declaration names, the matched locators, the reviewed hypotheses, a verdict and any unresolved findings. Record the reviewer, date, revision and attached certification-report SHA-256. Enter a G7 verdict only after the independent reviewer has supplied that record for all listed families through T053. A local rehearsal or inspection of the earlier ZIP leaves G7 at `NOT_RUN`.

For a version 2 export, supply the review as `rc3-independent-review.json` in
the certification input directory. Use `schema_version: 1` and provide
`reviewer`, `revision`, `reviewed_on` (ISO date), `certificate_sha256` and
`source_manifest_sha256` (the `SOURCE.manifest_sha256` in the export index).
The `families` object keys are the certificate family IDs. Each value contains
`declarations` (the exact Lean names in the certificate), `status` (`PASS`
or `FAIL`) and `review` (locators, hypotheses, scope and findings). The
exporter checks coverage and binds the attestation to the reviewed artifacts.
The release reviewer attests to the mathematical scope and reviewer independence.

For the RC4 export (`Verification/export_rc4.py`, export schema 3), supply the
same attestation as `rc4-independent-review.json`. It must bind the RC4
certificate `rc4-t012-hopf-final.json` and the RC4 `SOURCE.manifest_sha256`.
An RC3 attestation does not carry over to RC4. G7 for RC4 is `NOT_RUN`.
