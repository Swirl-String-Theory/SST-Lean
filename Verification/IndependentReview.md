# G7 independent review packet

Status: `NOT_RUN`. This packet covers SST_T001–SST_T011 at the pinned Canon v0.8.36 baseline.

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

For each family record the reviewed declaration names, the matched locators, the reviewed hypotheses, a verdict and any unresolved findings. Record the reviewer, date, revision and attached certification-report SHA-256. Enter a G7 verdict only after the independent reviewer has supplied that record for all eleven families. A local rehearsal or inspection of the earlier ZIP leaves G7 at `NOT_RUN`.
