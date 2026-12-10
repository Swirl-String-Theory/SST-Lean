# SST-Lean

Lean 4 starter library for SST Formal Foundations and the Electron Closure provenance audit.
The provisional source baseline is SST Canon v0.8.36. The project pins Lean and Mathlib.

## Formal foundations

- **SST_T001.** SI dimensions and provenance for the Main Canon's foundational constant chain, its canonical normalization scales and their external inputs. The inventory includes defined quantities, open coefficients and historical benchmarks under their own source statuses. [Lean inventory](SST/Constants/CanonV0836.lean)
- **SST_T002.** The oriented velocity line integral over one circular turn at constant tangential speed equals `2π r_c v_*`. [Lean proof](SST/Vorticity/Circulation.lean)
- **SST_T003.** The signed angular rate of a time-parametrized circle is `ω_c = v_*/r_c`. With the T002 field assumption the circulation is `2π r_c² ω_c`. [Lean proof](SST/Vorticity/CoreFrequency.lean)
- **SST_T004.** Bounds for the Swirl Clock radicand and rate when `0 ≤ v ≤ c` and `0 < c`, including the two endpoints.
- **SST_T006.** Reversible conversion between energy density and mass-equivalent density for `c ≠ 0`.
- **SST_T007.** Equivalence of the horn-density and mass equations when `v`, `r` and `c` are nonzero. Substitution of the electron-anchored density recovers exactly the supplied mass.
- **SST_T008.** Rescaling speed by `a` and radius by `b`, with density divided by `a² b³`, leaves the mass expression invariant. In the positive domain, positive scales yield another admissible triple.

The Canon's `rho_horn` is a horn-envelope normalization. Local tube-material density and the effective response coefficient `rho_eff` have distinct physical meanings. The Swirl Clock proofs concern the defined square-root function. The physical clock response and an independent electron-mass closure remain open.

## Reproduce the checks

With Elan and Git available, run from the project root. The dependency audit uses Python 3 and its standard library.

```sh
lake exe cache get Mathlib.Data.Int.Basic Mathlib.Analysis.Real.Sqrt Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Analysis.InnerProductSpace.Basic Mathlib.MeasureTheory.Integral.CircleIntegral Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp
lake build
lake env lean Verification/AxiomAudit.lean
lake env lean --run Verification/ConstantAudit.lean
python -B Verification/DependencyAudit/audit.py
```

`lake build` checks the Lean library with warnings treated as errors.
The [Lean proof validation reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) describes the transitive axiom check.

## Canon constant provenance

T001 uses the primitive status sets and density ontology in Formal Foundations, the horn/Compton chain in Full Derivations, and the named normalization scales and external inputs used in the tension, atomic, clock and EM–gravity formulas. The Research Track supplies the historical VAM-7 trace. The inventory treats open densities and inertia coefficients as declared dimensions with unfixed values. SI inputs and external measured constants use the metrology conventions adopted by the Canon. [Canon mapping](Integration/CanonMapping.json) · [NIST SI definitions](https://www.nist.gov/pml/special-publication-330/sp-330-section-2) · [CODATA 2022](https://physics.nist.gov/cuu/pdf/wallet_2022.pdf)

The audit command prints JSON with one record per entry. Each record gives the formula and source locator, a provenance note, and the SI exponents in the order `kg, m, s, A, K, mol, cd`. `electronMassInSourceRoute` traces the original formula chain. `electronMassAfterReduction` traces the recorded reduced chain, treating external inputs as declared. Lean verifies the dimensions of the formulas and the dependency graph of the recorded reductions. Algebraic equivalence of the reductions is described in the provenance notes.

- `externalTarget` identifies the measured electron mass used as an input.
- `direct` and `inherited` identify explicit and transitive uses of that mass, respectively.
- `cancelsInReducedForm` identifies a source formula with an electron-mass input and a recorded reduced formula without that input. For example, the Compton–horn product for `v_*` reduces to `αc/2`.
- `absentFromDeclaredRoute` identifies a declared route with no electron-mass input. The metrology of external measurements remains a separate source question.
- `unfixedInput` identifies a still-open physical input or a quantity depending on one.
- `invalidatedHistoricalLineage` identifies `ρ_ref` and its legacy normalization branch. Lean also verifies that the historical expression dimension is `kg m⁻¹`, whereas the retained reference benchmark is labelled `kg m⁻³`.

## Circular circulation

T002 uses the planar circle `circleMap center r_c` with `r_c > 0` and one counterclockwise turn through angles `0` to `2π`. At every angle, the field velocity equals the same signed scalar `v_*` times the forward unit tangent. A positive `v_*` is motion with the orientation of the loop. A negative `v_*` describes the field pointing in the opposite direction.

The angular derivative of the circle has norm `r_c`. Lean verifies that the dot product in the line integral is therefore constant and equal to `r_c v_*`. Integrating over the full turn gives the Canon scale `Γ₀ = 2π r_c v_*` under these assumptions. The T001 specialization checks that the same factors give `m² s⁻¹`. The T001 provenance entry traces the Canon value through `r_c` to the electron-mass input. [Circulation proof](SST/Vorticity/Circulation.lean) · [T001 dimension check](SST/Constants/CanonV0836.lean) · [Canon mapping](Integration/CanonMapping.json)

## Core angular frequency

T003 uses the same fixed planar circle with `r_c > 0` and a time-dependent angle `θ(t)`. At a time where `θ′(t) = ω_c`, the chain rule gives the velocity as `ω_c r_c` times the forward unit tangent. When the observed path velocity is `v_*` times that tangent at the same time, uniqueness of the derivative gives `v_* = ω_c r_c`. The result holds locally at that time and uses signed rates. `ω_c` here denotes the angular rate of the path. The Canon uses a separate symbol for local fluid vorticity. [T003 proof](SST/Vorticity/CoreFrequency.lean) · [Canon mapping](Integration/CanonMapping.json)

T001 verifies that `[v_*/r_c] = s⁻¹`, the declared dimension of `ω_c`. The Compton identification uses the Canon inputs `v_* = αc/2` and `r_c = αℏ/(2m_e c)`. Lean checks that their quotient is `m_e c²/ℏ` when `α`, `c`, `m_e` and `ℏ` are nonzero. The source of that value is the electron calibration recorded in T001. With the additional T002 hypothesis of the same constant signed tangential speed around the entire circle, the line integral becomes `Γ₀ = 2π r_c² ω_c`. [T001 dimension and provenance](SST/Constants/CanonV0836.lean) · [T002 and T003 link](SST/Vorticity/CoreFrequency.lean)

## Integration

- [Theorem registry](Integration/TheoremRegistry.json) records assumptions, Canon references and open theorem IDs.
- [Canon mapping](Integration/CanonMapping.json) and [Workbench mapping](Integration/WorkbenchMapping.json) pin the checked source files. The Workbench C001 entry is a reference for a future registry import.
- [Electron-mass dependency graph](Integration/ElectronMassDependencies.json) declares inputs explicitly. The audit reports all declared paths to the measured mass and lists unresolved inputs. `NO_DECLARED_TARGET_PATH` describes the graph under review. Establishing physical independence requires checking the origin of its inputs, including any external calibration such as the source for `alpha`.
- [Validation record](VALIDATION.md) records the verification gates.
