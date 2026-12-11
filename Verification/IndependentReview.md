# G7 independent review packet

Status: `NOT_RUN`. This packet covers SST_T001–SST_T033 at the pinned Canon v0.8.36 baseline, plus Phase A stubs SST_T034–SST_T037 (v0.2.0).

An independent reviewer checks out the source revision under review, records its commit, runs `python -B Verification/certify.py --bootstrap --report review-certification.json` and keeps the resulting JSON. The reviewer matches the report's local file digests and external source pins to the reviewed artifacts. A successful automated report supplies the input evidence for G7.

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
- **T038–T039.** Specs only in `Integration/PhaseB_T038_T039_ProofSpec.md` — no Lean proofs yet.

For each family record the reviewed declaration names, the matched locators, the reviewed hypotheses, a verdict and any unresolved findings. Record the reviewer, date, revision and attached certification-report SHA-256. Enter a G7 verdict only after the independent reviewer has supplied that record for all listed families through T033, with Phase A T034–T037 reviewed as stubs. A local rehearsal or inspection of the earlier ZIP leaves G7 at `NOT_RUN`.
