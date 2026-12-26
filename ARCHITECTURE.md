# SST-Lean architecture

`SST.lean` is the Lean library entry point. Lake builds it with the toolchain selected by `lean-toolchain`, the Mathlib revision and transitive dependencies locked in `lake-manifest.json`, and warnings treated as errors.

## Library

- `SST/Dimensions/` provides SI exponent arithmetic and typed mechanical quantities.
- `SST/Constants/CanonV0836.lean` defines the Canon inventory, its formula and dependency representation, and the associated dimension and provenance theorems.
- `SST/Vorticity/` builds from signed circular circulation and angular rate to Kelvin's material-loop theorem. The helicity module derives a local balance and integrates it with explicit boundary conditions. The filament and thin-tube modules handle separated Gauss interactions and their connection to Eulerian helicity.
- `SST/SwirlClock/` covers the square-root clock function, its domain, the weak-swirl remainder and circular substitutions.
- `SST/ElectronClosure/` covers the density conversions, calibrated horn mass and identifiability of the horn product.
- `SST/FiniteCore/` gives the legacy variational radius model, its normalization, and contact and tangent-subtraction results under explicit model assumptions.
- `SST/FiniteCore/TwistClosure/` covers affine twist energy/helicity (T046), circular tube frame invariance (T047), Schur complement spectral algebra (T048), conditional closed two-form / flux lemmas (T049), Euler pressure–chirality algebra (T050), B001 spherical-reduction identities (T051), and GP phase-gradient parity (T052). The integer-sector module contains the general affine-lattice results (T053).
- `SST/Particles/` defines torus-knot descriptors and Alexander polynomials, proves the conditional spinorial framing ladder, and formalizes calibrated mass ratios and additive boundary charge (T096–T097). Physical carrier assignments are recorded as open obligations in the register.

## Certification

`THEOREM_REGISTRY.json` assigns stable IDs to statement families and records declarations, assumptions, scope and source locators. Registry schema 3 uses `PROOF_DECLARED` for the inventory and tracks physical applicability, provenance independence and empirical evidence independently. Certificate schema 2 derives `KERNEL_CHECKED` from the observed G2–G4 checks. A kernel-checked family can have `CONDITIONAL` physical applicability and `NOT_RUN` empirical evidence. The report reader accepts the archived schema 1 spelling `VERIFIED`.

`CANON_MAPPING.json` supplies the source locator IDs and document pins. The existing Workbench mapping and electron-mass dependency graph live under `Integration/`. See the provenance rules for updating any of these records. [Provenance](PROVENANCE.md)

`Verification/certify.py` is the shared entry point for the Windows scripts and the Ubuntu and Windows GitHub Actions jobs. It checks metadata, builds Lean, compares the toolchain and Mathlib pins with the installed checkout, replays the SST modules in the kernel, audits axioms, exports the constant inventory, verifies pinned sources, audits electron-mass / FineStructure / Route-B / TwistedCore dependency routes and runs Lean and Python regressions. Use Python 3.11 or newer. A failed check returns a nonzero status. An offline run leaves source-content verification at `NOT_RUN`.

The runner writes `.lake/certification/report.json` by default. Use `--report PATH` for another destination. The report records execution outcomes, Lean and Mathlib versions, LF-normalized hashes, external pins, reviewed theorem metadata and measured axiom dependencies. Stable serialization and a sorted module inventory permit repeatability checks on the same inputs and mode. The workflow retains one JSON artifact per platform. Its hosted execution is separate from local command and workflow checks.

`Verification/AxiomAudit.lean` checks that all `SST/` modules are reachable from `SST.lean`, examines their compiled declarations for project axioms and disallowed transitive dependencies, and resolves registered entries to project theorems. The reverse check compares actual public theorems in the imported modules with registry membership and exact, justified exclusions in `Verification/PublicTheoremExclusions.json`. The same environment walk rejects unsafe constants. Explicit theorem kinds keep open obligations and unreviewed declarations out of proof-substance counts. `Verification/ConstantAudit.lean` exports source locators from the checked Lean inventory for the provenance gate. `Verification/BoundarySmoke.lean` checks the signed clock endpoints and selected density and horn-mass boundary cases.

G5 distinguishes audit execution from the statuses of the canonical route, the independent route and physical closure, and runs the mass, FineStructure, Route-B α, TwistedCore pressure-phase and T045 audits. T045 reports its geometry, B004 spectral, B001 finite-cell and optional twist branches separately without weakening earlier baselines. G7 exercises independent statement review. G8 compares declared quantities against versioned Workbench cases. Record the workstation, source commits, commands, observed values and comparison residuals for both sides before entering a case verdict. External review, Workbench comparisons and empirical validation are recorded as `NOT_RUN` by this automated release. [G7 review packet](Verification/IndependentReview.md) · [G8 case definitions](Integration/WorkbenchParityCases.json) · [Validation](VALIDATION.md)

The RC3 export binds a SOURCE archive to the certificate's normalized source digests, including the actual CI workflow. CERTIFICATION_EVIDENCE and NUMERICAL_EVIDENCE have distinct manifests and a verified shared export index. Release qualification remains separate from automated software certification. [Current acceptance policy](Integration/ReleaseAcceptance_v0.3.1.json)
