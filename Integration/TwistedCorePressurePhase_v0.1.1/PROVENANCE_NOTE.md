# Twisted-core / pressure-phase package provenance (v0.1.1)

Staged under `Integration/TwistedCorePressurePhase_v0.1.1/` from Workbench zip
`Coupled_Twisted_Core_Pressure_Phase_Closure_v0.1.1.zip`.

- Zip SHA-256: see `PACKAGE_PIN.json` (`zip_sha256`).
- Compact evidence only (README/spec/provenance/validation excerpts, status JSONs, proof obligations). Full `ideal.txt` / huge CSV/NPY are not imported as Lean axioms.
- Original Ruban seed for package runs that lacked the geometry: keep `G0_original_ruban BLOCKED` unless the fixture SHA `127de915…` under `Integration/fixtures/ruban_t23/` is used.
- Evidence classification (as-is): CPU numerics `DIAGNOSTIC_ONLY`; legacy BEM G2 `FAIL`; regularized discrete G2 `PASS_DIAGNOSTIC_ONLY`; continuous geometry / GP↔Euler `UNRESOLVED`; field refine `INCOMPLETE`; GPU parity `BLOCKED`; Fine Structure / G9 `BLOCKED_NO_OBSERVABLE_MAP`.
- No α, `N_RT`, or Electron Closure promotion in this tranche.
