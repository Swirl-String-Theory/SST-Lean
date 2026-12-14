# Working on SST-Lean

- Keep `SST.lean` as the library entry point and import every production module under `SST/` through it. Keep verification runners under `Verification/`.
- Use the pinned Lean and Mathlib versions. Commit toolchain and lockfile updates together only when a dependency update is requested.
- Give each new statement family a stable `SST_T…` ID in `THEOREM_REGISTRY.json`. Record exact Lean names, scope, Canon locators and application assumptions. Leave unresolved obligations in the registry and roadmap until their proofs are available.
- Express model assumptions as explicit hypotheses. Follow the allowlist and proof policy in [AXIOMS.md](AXIOMS.md).
- Preserve source pins and historical provenance. A Canon revision needs its own commit, path, LF-normalized SHA-256 and reviewed locators. Update the inventory and the registry links together when the source changes.
- Apply the correct physical names and provenance to `rho_sub`, `rho_eff`, `rho_horn` and legacy `rho_ref`. Preserve the measured electron mass as an input in calibrated routes that use it.
- Run `python -B Verification/certify.py` or `scripts\certify.cmd` after changes. Record the observed results in `VALIDATION.md` and report unexecuted gates as `NOT_RUN`.

## Scheduled releases

Follow [Release Packaging Standard](Integration/RELEASE_PACKAGING_STANDARD.md).
Read the current accepted snapshot and validate its fingerprints before selecting the next
authorized proof obligation. Keep unsuccessful attempts separate and preserve the accepted
snapshot when a run fails. Use the exporter to allocate and publish a release under its
series lock.
