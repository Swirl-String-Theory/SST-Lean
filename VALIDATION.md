# SST-Lean validation

## v0.1.0 certification run

On 2026-12-10, `scripts\bootstrap.cmd` and `scripts\certify.cmd` each exited with status 0 on Windows. The bootstrap used the existing pinned Mathlib cache. `scripts\certify.cmd --offline` also passed with remote source verification marked `NOT_RUN`. The Ubuntu workflow passed `actionlint` 1.7.12. Its GitHub-hosted run is `NOT_RUN`.

`lake env leanchecker SST --verbose` returned status 0 after replaying the 11 project modules with Lean's kernel. Isolated failure cases confirmed that the certification checks reject a duplicate theorem ID, an unknown Canon locator, an incorrect source digest, a missing registered theorem, an unimported Lean module, a project axiom and a proof that depends on `sorryAx`.

## Gate results

- **G0 · PASS FOR THE IMPLEMENTED FORMULAS.** `python -B Verification/certify.py` checked the three pinned sources, 13 Canon locators, 48 constant locators and five Workbench locators. The T008 source locators also matched the pinned local Canon with line endings normalized to LF. [Canon mapping](CANON_MAPPING.json) · [Workbench mapping](Integration/WorkbenchMapping.json)
- **G1 · PASS FOR T001 AND ITS T002–T008 LINKS.** The 48-entry inventory assigns seven SI exponents per entry and checks every recorded formula and reduction against them. The circulation product in T002 has SI dimensions `m² s⁻¹`. The quotient in T003 has dimension `s⁻¹`, as declared for the Compton angular frequency. Both powers `(v/c)²` and `(v/c)⁴` have the dimensionless unit of the Swirl Clock rate. T006 checks the conversion between `kg m⁻¹ s⁻²` and `kg m⁻³` in both directions. T007 checks `kg m⁻³` for the horn-density formula and `kg` for the mass-closure formula. T008 checks that the dimensionless scale factors preserve the units of the speed, radius and compensated density. Lean proves the dimensional mismatch between the VAM-7 generating expression and the reference density. [Canon constants](SST/Constants/CanonV0836.lean)
- **G2 · PASS.** `lake build` succeeded with `warningAsError = true` on Lean `v4.34.0-rc2` and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- **G3 · PASS.** The SST-Lean sources contain zero proof placeholders.
- **G4 · PASS.** The certification runner audited 11 SST modules and 49 registered declarations. The axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. The T008 dimension theorem is axiom-free. [Axiom audit](Verification/AxiomAudit.lean)
- **G5 · TARGET_DEPENDENT / UNRESOLVED.** The canonical reconstruction reaches the measured electron mass through three declared paths. The candidate reconstruction still needs a horn-equivalent density, a speed and a radius with independent provenance. The audit was also exercised with a missing node, a cycle and a graph without a declared target path. [Dependency graph](Integration/ElectronMassDependencies.json)
- **G6 · PASS FOR THE IMPLEMENTED STATEMENTS.** The automated examples cover the Swirl Clock at `v = 0` and `v = ±c`, the endpoint error in the weak-swirl approximation, horn rescaling and counterexamples at `c = 0`. The T002 circulation check used a translated circle of radius 2 and signed tangential speeds `+2` and `−2`, yielding `+8π` and `−8π`. [Automated examples](Verification/BoundarySmoke.lean) · [Circulation proof](SST/Vorticity/Circulation.lean)
- **G7 · NOT_RUN.** Independent review of the statements and proof evidence remains open.
- **G8 · NOT_RUN.** Numerical parity with Workbench evidence remains open.
- **G9 · NOT_RUN.** Physical clock response and a prediction of the electron mass remain open.

`lake env lean --run Verification/ConstantAudit.lean` exported the inventory with source locators, SI exponents, formulas, declared inputs and electron-mass status. The validation checked the two source hashes, the exported locations and the expected statuses for 18 entries spanning direct, inherited, cancelling, external, open and historical routes.

T003 was exercised at `t = 1` with angle `−t²` on a translated circle of radius 3. Lean checked `v_* = −6`, `ω_c = −2`, and the T002 corollary `Γ₀ = −36π` for a field with that constant signed speed around the loop. A nonzero rational instance of the Compton calibration identity also compiled. [Core-frequency proof](SST/Vorticity/CoreFrequency.lean)

T005 was exercised at `c = 5` and `v = −3`, where the clock equals `4/5` and the signed remainder is `−1/50`. At `v = −c`, the approximation error attains `1/2`. Lean also checked the Big-O statement at fixed `c = 5` and both circular substitutions on a radius-two circle with normalized speed `−3/5`. [Weak-swirl proof](SST/SwirlClock/WeakSwirl.lean) · [Circular substitutions](SST/SwirlClock/CircularKinematics.lean)

T006 was exercised in both directions with nonzero `c`, including a negative algebraic input, and with an explicit counterexample to the unrestricted equivalence at `c = 0`. Under the local model at `c = 5`, `v = −3` and `ρ_eff = 10`, Lean obtained `ρ_m = 9/5` and an exact signed error of `−1/5` relative to `ρ_eff (1 − S)`. The absolute error bound was also checked at `ρ_eff = −10`. [Conversion proof](SST/ElectronClosure/HornMass.lean) · [Clock identities](SST/ElectronClosure/SwirlEnergyDensity.lean)

T007 was exercised in both directions at `ρ_horn = 1/2`, `m_e = π`, `v_* = 2`, `r_c = 1` and `c = 2`. Lean also checked the T006 normalization, exact recovery for a nonzero calibrated example, and separate counterexamples for `v_* = 0`, `r_c = 0` and `c = 0`. The provenance audit reproduced the three declared paths to the measured electron mass. [Horn-mass proof](SST/ElectronClosure/HornMass.lean) · [Dependency graph](Integration/ElectronMassDependencies.json)

T008 was exercised with `(ρ_horn, v_*, r_c) = (6, 2, 1)` and `(3, 1, 2)` at `c = 3`. Lean verified the rescaling, equal products and masses, the compensating density and the T007 closure after rescaling. A `c = 0` example yielded equal masses for different products, checking the need for the nonzero condition in the identifiability statement. An initial Lean toolchain file read failed on Windows. The retry and the complete certification run succeeded. [Horn-mass proofs](SST/ElectronClosure/HornMass.lean)
