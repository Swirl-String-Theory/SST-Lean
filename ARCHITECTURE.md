# SST-Lean v0.1.0 architecture

`SST.lean` is the Lean library entry point. Lake builds it with the toolchain selected by `lean-toolchain`, the Mathlib revision and transitive dependencies locked in `lake-manifest.json`, and warnings treated as errors.

## Library

- `SST/Dimensions/` provides SI exponent arithmetic and typed mechanical quantities.
- `SST/Constants/CanonV0836.lean` defines the Canon inventory, its formula and dependency representation, and the associated dimension and provenance theorems.
- `SST/Vorticity/` covers a signed line integral on a circle and its relation to the angular rate of a time-parametrized circle.
- `SST/SwirlClock/` covers the square-root clock function, its domain, the weak-swirl remainder and circular substitutions.
- `SST/ElectronClosure/` covers the density conversions, calibrated horn mass and identifiability of the horn product.

## Certification

`THEOREM_REGISTRY.json` assigns stable IDs to statement families. Each implemented family records the exact Lean declarations, its scope and its Canon locators. `PROVEN` records checked mathematical statements such as the dimensional inventory. `CONDITIONAL` records checked statements whose application depends on the listed assumptions. `UNRESOLVED` names a future proof obligation.

`CANON_MAPPING.json` supplies the source locator IDs and document pins. The existing Workbench mapping and electron-mass dependency graph live under `Integration/`. See the provenance rules for updating any of these records. [Provenance](PROVENANCE.md)

`Verification/certify.py` is the shared entry point for the Windows scripts and GitHub Actions. It checks the metadata, builds Lean, runs the Lean axiom audit, exports the constant inventory, verifies the pinned sources, and traces the electron-mass inputs. A failed gate returns a nonzero process status. An explicit offline run leaves external source verification at `NOT_RUN`.

`Verification/AxiomAudit.lean` checks that all `SST/` modules are reachable from `SST.lean`, examines their compiled declarations for project axioms and disallowed transitive dependencies, and resolves registered entries to project theorems. `Verification/ConstantAudit.lean` exports source locators from the checked Lean inventory for the provenance gate. `Verification/BoundarySmoke.lean` checks the signed clock endpoints and selected density and horn-mass boundary cases.

The automated checks cover the contents and scope recorded here. External review, numerical parity and physical validation have their own gates. [Validation](VALIDATION.md)
