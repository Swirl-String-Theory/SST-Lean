# SST-Lean

Lean 4 library and certification runner for SST formal foundations, the legacy finite-core radius model and Electron Closure provenance.
The provisional source baseline is SST Canon v0.8.36. The project pins Lean and Mathlib.

## Formal foundations

- **SST_T001.** SI dimensions and provenance for the Main Canon's foundational constant chain, its canonical normalization scales and their external inputs. The inventory includes defined quantities, open coefficients and historical benchmarks under their own source statuses. [Lean inventory](SST/Constants/CanonV0836.lean)
- **SST_T002.** The oriented velocity line integral over one circular turn at constant tangential speed equals `2π r_c v_*`. [Lean proof](SST/Vorticity/Circulation.lean)
- **SST_T003.** The signed angular rate of a time-parametrized circle is `ω_c = v_*/r_c`. With the T002 field assumption the circulation is `2π r_c² ω_c`. [Lean proof](SST/Vorticity/CoreFrequency.lean)
- **SST_T004.** The Swirl Clock rate lies in `[0, 1]` for `|v| ≤ c` and `c > 0`. Its value is 1 at rest and 0 at either signed luminal endpoint. [Lean proof](SST/SwirlClock/Bounds.lean)
- **SST_T005.** The weak-swirl approximation `1 − (v/c)²/2` has an exact quartic remainder and uniform two-sided error bounds. [Lean proof](SST/SwirlClock/WeakSwirl.lean)
- **SST_T006.** `ρ_m = ρ_E/c²` is equivalent to `ρ_E = ρ_m c²` for `c ≠ 0`, with a conditional link to the Swirl Clock in the local kinetic model. [Lean proof](SST/ElectronClosure/HornMass.lean)
- **SST_T007.** The horn-density equation and the mass-closure equation are equivalent when `v`, `r` and `c` are nonzero. The calibrated chain recovers exactly the supplied electron mass. [Lean proof](SST/ElectronClosure/HornMass.lean)
- **SST_T008.** Rescaling speed by `a` and radius by `b`, with density divided by `a² b³`, leaves the mass expression invariant. At fixed nonzero `c`, the mass determines the product `ρ_horn v_*² r_c³`. [Lean proof](SST/ElectronClosure/HornMass.lean)
- **SST_T009.** Kelvin circulation conservation for a smooth closed material loop in an unforced incompressible Euler flow. T002 supplies the conserved value for an initially circular loop. [Lean proof](SST/Vorticity/Kelvin.lean)
- **SST_T010.** Local balance of kinetic helicity and conservation of total helicity on a fixed Cartesian box with zero net outward helicity flux. [Lean proof](SST/Vorticity/Helicity.lean)
- **SST_T011.** The mutual helicity of two separated tubes in the thin-core limit is `2 Γ₁ Γ₂ L`, with `L` given by the Gauss linking integral. Any self-helicity limits contribute additively. [Lean proof](SST/Vorticity/ThinTubeHelicity.lean)
- **SST_T012.** The Gauss integral is the normalized signed area of the Gauss map. Finite regular-fiber and local area data imply equality with the integer degree. [Lean proof](SST/Vorticity/GaussDegree.lean)
- **SST_T013.** Smooth disjoint deformations preserve the Gauss linking integral and any integer value identified by T012. Kelvin also preserves the two circulation factors in the T011 mutual term. [Lean proof](SST/Vorticity/LinkingInvariance.lean)
- **SST_T014.** Closed framed ribbons, the planar self-linking identity, and a reduction of the general Călugăreanu–White–Fuller identity to two estimates near the periodic diagonal. [Lean proof](SST/Vorticity/Ribbon.lean)
- **SST_T015.** Finite-width and limiting self-helicity `Γ² SL` for a realized, coherently framed single tube. Bounded spatial density on bounded support gives absolute integrability of its same-tube kernel. [Lean proof](SST/Vorticity/SelfHelicity.lean)
- **SST_T016.** The finite-family thin-tube limit adds the single-tube self terms and one doubled mutual term per distinct pair. [Lean proof](SST/Vorticity/VortexLinkHelicity.lean)
- **SST_T017.** The local energy balance of C¹ unforced incompressible Euler and conservation on a fixed Cartesian box with zero net outward energy flux. [Lean proof](SST/Vorticity/EulerEnergy.lean)
- **SST_T018.** Kinetic-energy bounds from helicity with explicit enstrophy or curl control, and periodic Euler solutions with the same helicity and arbitrary positive energy. [Lean proof](SST/Vorticity/HelicityEnergyBounds.lean)
- **SST_T019.** The Trefoil Stability radius energy from cylindrical shell integrals, its fitted exterior and contact domain, and its conditional relation to Euler energy and helicity. [Radius reduction](SST/FiniteCore/RadiusReduction.lean)
- **SST_T020.** The unique contact-free stationary radius and global minimum, a quadratic energy gap and the effect of upper radius cutoffs. [Energy proof](SST/FiniteCore/EnergyFunctional.lean)
- **SST_T021.** Strict convexity of the v9.3 contact barrier, the physical contact energy and the comparison of the legacy minimum with the contact-free radius. [Contact proof](SST/FiniteCore/ContactBarrier.lean)
- **SST_T022.** The nonnegative tangent remainder and its zero value and derivative at the reference anchor. [Tangent subtraction](SST/FiniteCore/ContactBarrier.lean)
- **SST_T023.** The normalized continuum Biot–Savart energy has log coefficient `1/(4π)` for a periodic unit-speed filament with Lipschitz tangent and quantitative off-diagonal separation. The proof gives a uniform remainder for the v9.3 Euclidean cutoff. [Asymptotic proof](SST/FiniteCore/BiotSavartAsymptotics.lean)
- **SST_T024.** In the contact-free Option B asymptotic specialization (`A = 1/(4π)`), the unique positive stationary and minimizing dimensionless radius is `y_* = a v / |Γ| = 1/(2π)`, without electron-mass input, with explicit root-shift links to T020–T022. [Lean proof](SST/FiniteCore/TargetFreeRadius.lean)
- **SST_T025.** Full positive cavity work in the hollow-horn model gives an energy coefficient strictly above `2π` when the kinetic term is nonnegative, exceeding the T007 horn-envelope mass under T006 conversion and surviving T008 rescaling. [Lean proof](SST/ElectronClosure/HollowCoreNoGo.lean)
- **SST_T026.** Exterior harmonic velocities (`div u = 0`, `curl u = 0`), local and box Green identities, Neumann compatibility, cut-domain energy `(1/2) ρ Γ Φ_cut` with far-field decay, scalar gauge invariance, prescribed cohomology periods and the obstruction separating nonzero periods from exact global potentials. [Lean proof](SST/FiniteCore/ExteriorHarmonic.lean)
- **SST_T027.** Continuous BEM scale covariance under uniform dilation, Route-B roles `a_tube`, `L_cert` and `N_RT = M_max L_cert²`. [Lean proof](SST/FiniteCore/BEMScaleCovariance.lean)
- **SST_T028.** Abstract exterior DtN form (symmetry, nonnegativity, zero mode) with unresolved physical status of `N_RT`. [Lean proof](SST/FiniteCore/SteklovNormalization.lean)
- **SST_T029.** Madelung norm decomposition, hydrodynamic velocity, phase-patch compatibility and nonzero-winding obstruction. [Lean proof](SST/FiniteCore/MadelungDecomposition.lean)
- **SST_T030 / SST_T031.** Radial GP/NLSE energy, EL residual away from `r = 0`, healing length as a model input, and single-modulus winding term. [Lean proof](SST/FiniteCore/RadialGP.lean)
- **SST_T032.** Matched interior/exterior energy without double counting and surface independence. [Lean proof](SST/FiniteCore/MatchedEnergy.lean)
- **SST_T033.** Independent mass-scale route via `E/c²` with provenance gates; no measured electron-mass input. [Lean proof](SST/ElectronClosure/IndependentMassScale.lean)
- **SST_T034.** Uniform and oscillation remainder minimizer shifts on `(0, ∞)` or a common admissible set, with physical↔dimensionless radius pullback; does not claim continuum stationarity from `|R|` alone. [Lean proof](SST/FiniteCore/TargetFreeRadius.lean)
- **SST_T035.** Named T023 continuum log remainder and absolute envelope, with admissible/global `|R'|` packages feeding target-free continuum shifts; hard-cutoff Biot–Savart differentiability remains open. [Lean proof](SST/FiniteCore/ContinuumRemainder.lean)
- **SST_T036.** Ruban geometry certificate: analytic trefoil centerline, framing, native self-linking, tubular diffeomorphism and finite-core field obligations under explicit hypotheses. [Lean proof](SST/FiniteCore/RubanGeometry.lean)
- **SST_T037.** Fine-structure and Route-B target-independence audits for `L_cert`, soft-sector and pair-subtraction inputs; does not certify physical α closure. [Lean proof](SST/FiniteCore/RouteB/IndependentFineStructureClosure.lean)
- **SST_T038.** Concrete Laplace/Yukawa single-layer kernels, planar Fourier multipliers and tagged BEM/DtN operator kinds with a finite SPD diagonal witness. [Lean proof](SST/FiniteCore/RouteB/BoundaryOperators.lean)
- **SST_T039.** Finite relative R–T operator `A⁻¹B` with diagonal generalized-eigenvalue positivity and det/log-det identities. [Lean proof](SST/FiniteCore/RouteB/RelativeRTOperator.lean)
- **SST_T040.** Finite pair comparison and subtraction with separately summable remainders; harmonic witness for coefficient-matched cancellation. [Lean proof](SST/FiniteCore/RouteB/PairSubtraction.lean)
- **SST_T041.** Single-boundary planar Laplace/Yukawa relative symbol of order minus two with explicit remainder and scaling limits. [Lean proof](SST/FiniteCore/RouteB/PrincipalSymbolMinusTwo.lean)
- **SST_T042.** Abstract diagonal spectral counterexample excluding every constant-coefficient linear law `F_M = α M`. [Lean proof](SST/FiniteCore/RouteB/HeatKernelNormalizer.lean)
- **SST_T043.** Soft-sector / affine harmonic dimension `1+3=4`, distinct Laplace spectrum and B001 surface-variation lemmas. [Lean proof](SST/FiniteCore/RouteB/SoftSectorCoefficient.lean)
- **SST_T044.** Coordinate derivatives and simultaneous enclosure of the conditional fine-structure error budget over the signed `(C, ΔF, L, M)` box. [Lean proof](SST/FiniteCore/RouteB/FineStructureErrorBudget.lean)
- **SST_T045.** Unpromoted typed geometry length, B001 coefficient, B004 spectral numerator/normalizer and optional twist in the conditional two-term budget. [Lean proof](SST/FiniteCore/RouteB/IndependentFineStructureClosure.lean)
- **SST_T046.** Finite-dimensional affine twist model: kinetic quadratic expansion with nonnegative even part and helicity bilinear in the twist parameter. [Lean proof](SST/FiniteCore/TwistClosure/AffineTwistEnergy.lean)
- **SST_T047.** Circular-tube normal-frame angular translation leaves the geometric boundary set unchanged; tubular Jacobian and `A+k_tw` invariance under matched transforms. [Lean proof](SST/FiniteCore/TwistClosure/CircularTubeFrame.lean)
- **SST_T048.** Schur complement LDU identity, inverse compression, invertibility equivalence and determinant covariance for finite block matrices. [Lean proof](SST/FiniteCore/TwistClosure/SchurComplement.lean)
- **SST_T049.** Local flux normalization, restricted Cartesian divergence of a curl and closed-box zero flux; Ruban tubular atlas under the embedded certificate. [Lean proof](SST/FiniteCore/RubanFiniteCoreFlux.lean)
- **SST_T050.** Algebraic Euler pressure Poisson source homogeneity and kinetic/helicity parity under sign flip; physical pressure-phase Hessian identification remains open. [Lean proof](SST/FiniteCore/TwistClosure/EulerPressureChirality.lean)
- **SST_T051.** Conditional four-sector width, oscillator half-energy and unit-ball radial weight identities; does not promote `N_RT`/α. [Lean proof](SST/FiniteCore/TwistClosure/B001SphericalReduction.lean)
- **SST_T052.** GP longitudinal phase-gradient energy evenness in `k` with symmetric admissible-set infimum parity; `k` is not physical twist `q`. [Lean proof](SST/FiniteCore/TwistClosure/GPPhaseGradient.lean)
- **SST_T053.** Integer twist sector selection on lattices `q₀ + dℤ` with unique minimizer away from midpoints; `ℤ` and `3ℤ` specializations. [Lean proof](SST/FiniteCore/TwistClosure/IntegerTwistSector.lean)
- **SST_T054.** Scalar angular integral tends to `-q` as the aspect ratio `b → 0⁺`; torus centerline and framed ribbon for coprime windings. [Lean proof](SST/FiniteCore/RubanIntrinsicTwist.lean)
- **SST_T055.** Fourth-degree expansion of the T054 scalar torus twist with an explicit uniform sixth-order remainder. [Lean proof](SST/FiniteCore/TorusTwistAsymptotics.lean)
- **SST_T056.** Actual Gauss linking for the outward native torus ribbon; collapse plus Hopf gives signed self-linking `-p q`. RC10 adds odd-`q` framing increments `SL_m = m − p q` and self-helicity `H = Γ²(m − p q)` in [TorusSelfLinkingIncrement.lean](SST/FiniteCore/TorusSelfLinkingIncrement.lean); **even-`q` number theory remains open**. [Lean proof](SST/FiniteCore/TorusNativeLinking.lean)
- **SST_T057.** Poloidal equivariance of the centerline and native frame, phase increments and conditional quadratic minimizer characterization on cyclic profile stabilizers. [Lean proof](SST/FiniteCore/TorusPoloidalSymmetry.lean)
- **SST_T058.** Classical three-dimensional Bochner cross moments of charge current and momentum density; proportional current forces `g = 1` in the signed collinear relation. [Lean proof](SST/FiniteCore/CurrentMoment.lean) · [Moments](SST/FiniteCore/BiotSavartMoments.lean)
- **SST_T059.** Conditional scalar `(3,2)` geometric response from T055 and exact rational comparison with the QED benchmark supplied by the proof specification. [Lean proof](SST/FiniteCore/TorusAnomalyCoefficients.lean)
- **SST_T081.** Minkowski product on `ℝ⁴` with signature `(−,+,+,+)`, light-cone invariance, and collinear velocity boosts. Rapidity makes collinear boost composition additive and gives the `1+1` restriction. The scalar Swirl Clock formula equals the inverse Lorentz factor at `β=v/c`. [Minkowski proofs](SST/Relativity/Minkowski.lean) · [Rapidity proofs](SST/Relativity/Rapidity.lean)

### Electron Closure roadmap claims (T060–T080)

These IDs continue the Electron Closure continuum through the roadmap endpoint **T080**. They are **not** live `THEOREM_REGISTRY.json` families and are **not** Lean-proved endpoints. RC9 issued `CONTRACT_COMPLETE` research contracts; allocation into the registry requires a later authorized story. [Reconciliation](Integration/THEOREM_REGISTRY_RECONCILIATION.json) · [Contract inventory](Integration/RC9_CONTRACT_INVENTORY.json)

- **T060 · SupplementaryITGDiagnostics.** Supplementary ITG diagnostics ledger (`research_ledger` / `EXPLORATORY_NOT_CERTIFIED`); not a live registry family. [Research ledger](Integration/RC8_Story4_T060.json)
- **T061 · EulerVorticityRealization.** The kinematic Ruban realization, the nonzero-circulation energy criterion and the T056 helicity comparison reuse registered T015 and T036 proofs. A compatible Euler pressure and material dynamics remain open under this research contract. [Proof status and assumptions](Integration/T061_FINITE_CORE_REALIZATION.md)
- **T062 · FiniteCoreBiotSavart.** The whole-space construction, similarity covariance, energy scaling and total helicity are Lean-proved under the existing `SST_T015` family. T061 supplies the finite-core Ruban realization and T056 its ribbon linking. [Hypotheses and open obligations](Integration/T062_WHOLE_SPACE_BIOT_SAVART.md)
- **SST_T063 · MaterialTwistTransport.** Conditional transport of Ruban strand linking and meridional circulation, with a twist–writhe exchange theorem and a finite-horizon Cauchy adapter in EulerBridge. [Proofs and hypotheses](Integration/T063_MATERIAL_TWIST_TRANSPORT.md)
- **SST_T064 · VortexRelativeEquilibrium.** Whole-space Euler pressure criterion for a prescribed rigid orbit of the Ruban Biot–Savart field, with a pointwise obstruction and an optional T049 Cauchy adapter. [Proofs and hypotheses](Integration/T064_RELATIVE_EQUILIBRIUM.md)
- **SST_T065 · VortexStability.** Finite-time Euler relative-energy bounds, robustness of Ruban strand linking under small positional perturbations, and optional whole-space L² and T049 material comparisons. [Proofs and hypotheses](Integration/T065_VORTEX_STABILITY.md)
- **T066 · IndependentCirculation.** Independent circulation scale. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T066_T068_CONTRACTS.json)
- **T067 · IndependentCoreRadius.** Independent core-radius scale. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T066_T068_CONTRACTS.json)
- **T068 · IndependentSwirlSpeed.** Independent swirl-speed scale. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T066_T068_CONTRACTS.json)
- **T069 · InertialMass.** Inertial-mass identification contract. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contract](Integration/RC9_T069_CONTRACT.json)
- **T070 · ElectronRestEnergy.** Electron rest-energy contract. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contract](Integration/RC9_T070_CONTRACT.json)
- **T071 · EffectiveElectricCharge.** Effective electric charge. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T071_T074_CONTRACTS.json)
- **T072 · CoulombInteraction.** Coulomb interaction. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T071_T074_CONTRACTS.json)
- **T073 · ElectromagneticFieldBridge.** Electromagnetic field bridge. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T071_T074_CONTRACTS.json)
- **T074 · IndependentFineStructure.** Independent fine-structure route (distinct from registry T037/T045 audits). Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T071_T074_CONTRACTS.json)
- **T075 · SpinorConfigurationSpace.** Spinor configuration space. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T075_T077_CONTRACTS.json)
- **T076 · SpinHalf.** Spin-½ identification. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T075_T077_CONTRACTS.json)
- **T077 · FermionicExchange.** Fermionic exchange. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T075_T077_CONTRACTS.json)
- **T078 · ElectronMagneticMoment.** Electron magnetic moment (explicit non-claim from T059/T060 diagnostics alone). Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contract](Integration/RC9_T078_CONTRACT.json)
- **T079 · JointElectronClosure.** Joint electron-closure endpoint. Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T079_T080_CONTRACTS.json)
- **T080 · FalsifiablePredictions.** Falsifiable prediction ledger (roadmap endpoint). Status: `CONTRACT_COMPLETE` · `unallocated_candidate` · not Lean-proved. [Contracts](Integration/RC9_T079_T080_CONTRACTS.json)

### Release snapshot

Allocated series package `v0.3.1-RC10` is present under [Releases/v0.3.1/RC10/](Releases/v0.3.1/RC10/) with packaging status `BROKEN_CERTIFICATION_INCOMPLETE` and `final_certificate: NOT_ISSUED` (Windows G2 `leanchecker` failed on a shared Mathlib cache artifact after `lake build` PASS). CURRENT remains `v0.3.1-RC6.5.2`. Scientific status stays `EXPLORATORY_NOT_CERTIFIED`. [RC10 changelog](Releases/v0.3.1/RC10/CHANGELOG.md)

The Canon's `rho_horn` is a horn-envelope normalization. Local tube-material density and the effective response coefficient `rho_eff` have distinct physical meanings. The Swirl Clock proofs concern the defined square-root function. The physical clock response and an independent electron-mass closure remain open.

## Reproduce the checks

With Elan, Git and Python 3.11 or newer on `PATH`, run the bootstrap from the project root. It fetches the Mathlib cache required by the pinned imports, builds the library and runs the certification gates, including the Lean kernel replay.

```cmd
scripts\bootstrap.cmd
scripts\certify.cmd
```

Use `certify.cmd` for subsequent runs. On other platforms, run `python -B Verification/certify.py --bootstrap` for a fresh checkout and omit `--bootstrap` for subsequent runs. The full certification retrieves three pinned public sources. With the dependencies available locally, pass `--offline` to `certify.cmd` or the Python runner to leave remote source verification at `NOT_RUN`.

GitHub Actions uses the same runner on Ubuntu and Windows. The JSON report defaults to `.lake/certification/report.json` and `--report PATH` overrides the destination. G5 reports audit execution separately from the classification of the canonical route, the candidate route and physical closure. [Workflow](.github/workflows/certification.yml) · [Architecture](ARCHITECTURE.md) · [Validation](VALIDATION.md)

## Canon constant provenance

T001 uses the primitive status sets and density ontology in Formal Foundations, the horn/Compton chain in Full Derivations, and the named normalization scales and external inputs used in the tension, atomic, clock and EM–gravity formulas. The Research Track supplies the historical VAM-7 trace. The inventory treats open densities and inertia coefficients as declared dimensions with unfixed values. SI inputs and external measured constants use the metrology conventions adopted by the Canon. [Canon mapping](CANON_MAPPING.json) · [NIST SI definitions](https://www.nist.gov/pml/special-publication-330/sp-330-section-2) · [CODATA 2022](https://physics.nist.gov/cuu/pdf/wallet_2022.pdf)

The audit command prints JSON with one record per entry. Each record gives the formula and source locator, a provenance note, and the SI exponents in the order `kg, m, s, A, K, mol, cd`. `electronMassInSourceRoute` traces the original formula chain. `electronMassAfterReduction` traces the recorded reduced chain, treating external inputs as declared. Lean verifies the dimensions of the formulas and the dependency graph of the recorded reductions. Algebraic equivalence of the reductions is described in the provenance notes.

- `externalTarget` identifies the measured electron mass used as an input.
- `direct` and `inherited` identify explicit and transitive uses of that mass, respectively.
- `cancelsInReducedForm` identifies a source formula with an electron-mass input and a recorded reduced formula without that input. For example, the Compton–horn product for `v_*` reduces to `αc/2`.
- `absentFromDeclaredRoute` identifies a declared route with no electron-mass input. The metrology of external measurements remains a separate source question.
- `unfixedInput` identifies a still-open physical input or a quantity depending on one.
- `invalidatedHistoricalLineage` identifies `ρ_ref` and its legacy normalization branch. Lean also verifies that the historical expression dimension is `kg m⁻¹`, whereas the retained reference benchmark is labelled `kg m⁻³`.

## Circular circulation

T002 uses the planar circle `circleMap center r_c` with `r_c > 0` and one counterclockwise turn through angles `0` to `2π`. At every angle, the field velocity equals the same signed scalar `v_*` times the forward unit tangent. A positive `v_*` is motion with the orientation of the loop. A negative `v_*` describes the field pointing in the opposite direction.

The angular derivative of the circle has norm `r_c`. Lean verifies that the dot product in the line integral is therefore constant and equal to `r_c v_*`. Integrating over the full turn gives the Canon scale `Γ₀ = 2π r_c v_*` under these assumptions. The T001 specialization checks that the same factors give `m² s⁻¹`. The T001 provenance entry traces the Canon value through `r_c` to the electron-mass input. [Circulation proof](SST/Vorticity/Circulation.lean) · [T001 dimension check](SST/Constants/CanonV0836.lean) · [Canon mapping](CANON_MAPPING.json)

## Core angular frequency

T003 uses the same fixed planar circle with `r_c > 0` and a time-dependent angle `θ(t)`. At a time where `θ′(t) = ω_c`, the chain rule gives the velocity as `ω_c r_c` times the forward unit tangent. When the observed path velocity is `v_*` times that tangent at the same time, uniqueness of the derivative gives `v_* = ω_c r_c`. The result holds locally at that time and uses signed rates. `ω_c` here denotes the angular rate of the path. The Canon uses a separate symbol for local fluid vorticity. [T003 proof](SST/Vorticity/CoreFrequency.lean) · [Canon mapping](CANON_MAPPING.json)

T001 verifies that `[v_*/r_c] = s⁻¹`, the declared dimension of `ω_c`. The Compton identification uses the Canon inputs `v_* = αc/2` and `r_c = αℏ/(2m_e c)`. Lean checks that their quotient is `m_e c²/ℏ` when `α`, `c`, `m_e` and `ℏ` are nonzero. The source of that value is the electron calibration recorded in T001. With the additional T002 hypothesis of the same constant signed tangential speed around the entire circle, the line integral becomes `Γ₀ = 2π r_c² ω_c`. [T001 dimension and provenance](SST/Constants/CanonV0836.lean) · [T002 and T003 link](SST/Vorticity/CoreFrequency.lean)

## Swirl Clock and weak swirl

Write `β = v/c` and `S = √(1 − β²)` for the chosen clock input speed. T004 establishes a nonnegative radicand and `0 ≤ S ≤ 1` for `c > 0` and `|v| ≤ c`. The rate is even in a signed velocity component. T005 uses these bounds to rationalize the square root and proves the exact signed error

`S − (1 − β²/2) = −β⁴ / (2(1 + S)²)`.

The quadratic approximation overestimates `S` by an amount between `β⁴/8` and `β⁴/2` on this entire domain. For fixed `c > 0`, Lean also verifies the `IsBigO` statement as `v → 0` with constant `1/2`. [T004 bounds](SST/SwirlClock/Bounds.lean) · [T005 remainder](SST/SwirlClock/WeakSwirl.lean)

T001 checks that `β²` and `β⁴` have the dimensionless unit of the clock rate. For the Canon's internal-speed evaluation, the T003 assumptions identify `β` with `ω_c r_c/c` at the selected time. The T002 uniform tangential field assumption identifies it with `Γ₀/(2πr_c c)` on the same circle. The clock analysis uses the same internal speed in either substitution. The Canon's interpretation of that function as a physical clock response has its own derivation and evidence requirements. [T001 dimensions](SST/Constants/CanonV0836.lean) · [T002 and T003 substitutions](SST/SwirlClock/CircularKinematics.lean) · [Canon source locators](CANON_MAPPING.json)

## Mass-equivalent density and the Swirl Clock

T006 treats `ρ_m` and `ρ_E` as real scalars and uses `c ≠ 0` to multiply by or divide by `c²`. T001 checks both directions. Dividing `kg m⁻¹ s⁻²` by `m² s⁻²` gives `kg m⁻³`, and multiplying by `c²` recovers the energy-density dimension. [Conversion proof](SST/ElectronClosure/HornMass.lean) · [T001 dimension check](SST/Constants/CanonV0836.lean)

For the clock link, assume the Canon's local kinetic expression `ρ_E = ρ_eff v²/2`, with the same `v` in `S = √(1 − (v/c)²)`, `c > 0`, and `|v| ≤ c`. T004 gives `S² = 1 − (v/c)²` on that domain, yielding `ρ_m = ρ_eff (1 − S²)/2`. T005 then gives an exact signed remainder for approximating `ρ_m` by `ρ_eff (1 − S)`. The absolute error is at most `|ρ_eff| (v/c)⁴/2`. The effective response `ρ_eff` remains an input with an unfixed physical value. [Lean clock link](SST/ElectronClosure/SwirlEnergyDensity.lean) · [Canon source locators](CANON_MAPPING.json)

## Horn-envelope mass closure

T007 proves `ρ_horn = m_e c² / (2π v_*² r_c³)` if and only if `m_e = 2π ρ_horn v_*² r_c³ / c²`. The assumptions `v_* ≠ 0`, `r_c ≠ 0` and `c ≠ 0` allow cancellation of both denominators. T001 checks that the first right-hand side has units `kg m⁻³` and the second has units `kg`. [T007 proof](SST/ElectronClosure/HornMass.lean) · [T001 dimension check](SST/Constants/CanonV0836.lean)

For the T006 link, let `V_h = 2πr_c³` be the horn normalization factor with volume units. The mass equation is equivalent to `m_e/V_h = (ρ_horn v_*²)/c²`. The left-hand side is mass per normalization volume and `ρ_horn v_*²` is the energy-density factor in the horn closure. This is the T006 conversion for these two normalized quantities. [T006 link](SST/ElectronClosure/HornMass.lean)

In the calibrated chain, `ρ_horn` uses the electron mass explicitly and also inherits it through `r_c = αℏ/(2m_e c)`. The reduced swirl speed is `v_* = αc/2`. Lean proves that substituting these inputs and the calibrated `ρ_horn` into the mass equation recovers the supplied `m_e` exactly. The provenance audit records the paths back to the measured mass. Independent closure would require independently established inputs. [Lean calibration](SST/ElectronClosure/HornMass.lean) · [Lean provenance check](SST/Constants/CanonV0836.lean) · [Dependency graph](Integration/ElectronMassDependencies.json)

## Horn rescaling and identifiability

T008 keeps `c` fixed and sends `(ρ_horn, v_*, r_c)` to `(ρ_horn/(a² b³), a v_*, b r_c)` for nonzero scale factors `a` and `b`. T001 treats both factors as dimensionless and verifies that the three input units are preserved. When `v_*`, `r_c` and `c` are nonzero, T007 carries the mass invariance over to the horn-density equation for the same mass. Positive scales preserve positivity. A subluminal application also requires `a v_* < c`.

Lean proves that two triples give equal mass exactly when they have the same product `P = ρ_horn v_*² r_c³`, provided `c` is fixed and nonzero. For any proposed nonzero `v′` and `r′`, the unique compensating density is `P/(v′² r′³)`. The three separate inputs therefore require additional constraints. The theorem includes the explicit alternative `(ρ_horn/2, v_*/2, 2r_c)`, which changes all three inputs while keeping a positive subluminal triple and the same mass. The Canon's external calibration relations supply additional information about `v_*` and `r_c`. [T008 proofs](SST/ElectronClosure/HornMass.lean) · [T001 units](SST/Constants/CanonV0836.lean)

## Kelvin circulation on a material loop

T009 works in a finite-dimensional real inner-product space, including Euclidean three-space. The spatial domain is open and the times lie in an open preconnected set. The velocity and pressure per unit mass are jointly `C¹` and satisfy unforced constant-density Euler, with zero trace of the spatial velocity derivative. The prescribed loop parametrization `γ(t,s)` is jointly `C²` on an open neighborhood in its label coordinate. It stays in the spatial domain, its endpoints coincide, and `∂ₜγ(t,s) = u(t, γ(t,s))` along the integration interval.

Lean derives that the time derivative of the circulation integrand is the label derivative of `‖∂ₜγ‖²/2 − p(t, γ)`. It uses symmetry of the second derivative of `γ`, the Euler momentum equation, and a compact-interval bound to differentiate under the integral. The fundamental theorem of calculus reduces the result to the endpoint difference, which vanishes for the closed material loop. [Lean proof](SST/Vorticity/Kelvin.lean) · [Canon locators](CANON_MAPPING.json) · [Classical derivation](https://web.mit.edu/fluids-modules/www/potential_flows/LecturesHTML/lec07/kelvintheoproof/kelvintheoproof.html)

T001 verifies `m² s⁻¹` for circulation and `m² s⁻²` for its time derivative and pressure per unit mass. T002 uses the same oriented line integral. If the material loop is initially the T002 circle with radius `r_c` and constant signed tangential speed `v_*`, its circulation remains `2πr_c v_*` at later times in the interval, including when the loop deforms. [T001 units](SST/Constants/CanonV0836.lean) · [Material circulation and initial circle](SST/Vorticity/Kelvin.lean)

## Kinetic helicity in Euler flow

T010 uses the same unforced constant-density Euler hypothesis as T009 in right-handed Euclidean three-space. Velocity and pressure per unit mass are jointly `C²` on an open neighborhood of the integration region and times. Lean derives the local balance `∂ₜh + div J = 0` for `ω = curl u`, `h = u · ω` and `J = h u + (p − |u|²/2) ω`. It differentiates the volume integral of `h` on a fixed compact region and applies the divergence theorem on a Cartesian box. The two-time conservation theorem uses an open preconnected time set. [Lean proof](SST/Vorticity/Helicity.lean) · [Canon locators](CANON_MAPPING.json)

The boundary condition on a box is zero net outward helicity flux at each time. Lean proves cancellation on a periodic cell from spatial periodicity of velocity and pressure. At a wall, `u · n = 0` and `ω · n = 0` make the normal helicity flux zero pointwise. With only `u · n = 0`, the term `(p − |u|²/2)(ω · n)` remains in the flux. For a general compact region, the conservation theorem takes zero volume integral of `div J` as its hypothesis. [Conservation and boundary lemmas](SST/Vorticity/Helicity.lean)

T001 checks `s⁻¹` for vorticity, `m s⁻²` for helicity density, `m² s⁻³` for its flux and `m⁴ s⁻²` for total helicity. Total helicity has the dimension of circulation squared. T009 and T010 both use Euler momentum with the same pressure normalization. T009 integrates along a moving closed loop, while T010 integrates over a fixed volume and includes its boundary flux. [T001 units](SST/Constants/CanonV0836.lean) · [T009 hypotheses](SST/Vorticity/Kelvin.lean)

## Helicity in the thin vortex-tube limit

T011 uses two closed oriented `C¹` centerlines with disjoint compact traces. Each tube is a probability-weighted family of closed strands. Their transverse offsets and longitudinal offset derivatives are scaled by the tube thickness. The velocity from each tube on the other tube is given by the free-space Biot–Savart kernel. The Eulerian realization supplies the equality between the integral against vorticity and the integral against the oriented strand current, with signed strength `Γᵢ`. The finite-thickness helicity identity uses the same kinetic volume integral as T010. [Filament model](SST/Vorticity/FilamentLinking.lean) · [Eulerian realization](SST/Vorticity/ThinTubeHelicity.lean)

The proof obtains a positive separation from compactness and disjointness. It keeps the mixed kernel away from its singularity, derives a uniform bound on the compact sample sets and applies dominated convergence. Each ordered mixed term tends to `Γ₁ Γ₂ L`, where `L` is the normalized Gauss integral with the chosen orientations. Swapping the two tubes leaves the integral unchanged. The integer version takes as input an identification of that integral with a given signed linking integer. [Gauss kernel and convergence](SST/Vorticity/FilamentLinking.lean) · [Classical two-tube formula](https://www.damtp.cam.ac.uk/user/hkm2/PDFs/Moffatt_2014_PNAS_EarlyEdition_1.pdf)

If the two self terms tend to `S₁` and `S₂`, total helicity tends to `S₁ + S₂ + 2 Γ₁ Γ₂ L`. The pure linking formula for the total follows when both self limits vanish. The proof takes these limits as inputs. The pinned Canon's framed-tube `Γ² SL` formula supplies the source for the open self-helicity obligation. [Limit theorems](SST/Vorticity/ThinTubeHelicity.lean) · [Canon locators](CANON_MAPPING.json)

T002 supplies the signed strength `2πrv` for a circular circulation contour with constant signed tangential speed when that circulation is the tube's current strength. T009 preserves the two circulation values on material contours. The linkage term is then constant if the linking value is fixed. T010 preserves smooth helicity for each sufficiently thin Euler realization satisfying its zero-flux condition. Lean passes this equality to any existing helicity limits at the two times. [Circulation and Euler corollaries](SST/Vorticity/ThinTubeHelicity.lean)

T012 uses the Gauss map `(D(t) − C(s))/‖D(t) − C(s)‖` in the parameter order `(s,t)`, matching the sign of the kernel in T011. The closed axes identify opposite edges of the parameter square. Lean differentiates both slices, proves the signed Jacobian identity and divides the integral by the sphere area `4π`. A finite oriented sheet decomposition with local absolute-Jacobian transport and almost-everywhere constancy of the signed regular-fiber count yields the integer degree. For arbitrary disjoint embedded curves, obtaining those data or proving the corresponding general area and degree theorem remains open.

The degree identity supplies the integer in T011. T009 preserves the circulation factors when the degree is fixed. In the other direction, the T010 helicity limit forces equality of the two certified degrees when both nonzero strengths and both self terms agree at the two times. [Gauss map and couplings](SST/Vorticity/GaussDegree.lean)

### Linking invariance for moving loops

T013 takes two closed, consistently oriented cores on fixed label intervals `[0,1]`, jointly `C²` in time and label on open neighborhoods. Their traces are disjoint at every time in an open preconnected time set. On the box between two observation times, the pulled-back sphere area form has zero divergence in its three flux components. The differentiated unit-length condition makes all three derivatives tangent to the sphere, and the mixed second derivatives commute. The two pairs of side fluxes match because the opposite label edges agree, along with their derivatives tangent to the face. Pointwise disjointness and the stated smoothness suffice to apply the divergence theorem and equate the T012 signed area integrals on the two time faces. [T013 proof](SST/Vorticity/LinkingInvariance.lean)

The material version uses the T009 transport hypotheses for the same core parametrizations. Under the unforced incompressible Euler assumptions, Kelvin fixes both circulations and T013 fixes `L`, giving invariance of `2 Γ₁ Γ₂ L`. The two T011 cross terms converge to this initial value when the later tube realization has the transported axes and the corresponding circulation strengths. T012 data at the initial time identify the invariant integer. Data at both endpoints identify equal regular-fiber degrees. The general construction of the T012 data remains open. [Material and thin-tube corollaries](SST/Vorticity/LinkingInvariance.lean)

### Self-linking of a framed ribbon

T014 defines the push-off of a regular closed centerline along a periodic unit normal, with twist density `T · (N × N') / (2π)` for the unit tangent `T`. Self-linking uses the T011 Gauss kernel between the centerline and the push-off, with the same orientation. T012 recovers the integer from explicit degree data, and T013 preserves it across smooth disjoint changes of width. For horizontal planar ribbons, self-linking, writhe and twist all vanish. [Ribbon proofs](SST/Vorticity/Ribbon.lean) · [Dennis and Hannay](https://eprints.soton.ac.uk/29395/)

At any fixed positive cutoff from the periodic diagonal, dominated convergence gives the corresponding part of the writhe integral. On the diagonal, the finite-width kernel has the exact value `‖γ'‖ × twistDensity / (2ε)`. The straight-axis profile has limiting mass two. The general identity still requires integrability of the Gauss self-kernel and control of the error between the actual near-diagonal kernel and that local model, uniformly as width and then the cutoff go to zero. [Integral proofs and local estimate](SST/Vorticity/Ribbon.lean)

### Self-helicity of one vortex tube

T015 starts from the same signed vorticity current and free-space Biot–Savart kernel as T011. Its realization represents the Eulerian velocity on the sampled strands of the tube itself. The norm of the vector kernel is bounded by the tangent norm times a multiple of the inverse squared distance. In three space dimensions this singularity is locally integrable. The bounded-density criterion applies this estimate to the product spatial distribution of the samples and justifies Fubini. [Realization and integrability](SST/Vorticity/SelfHelicity.lean) · [Ricca and Moffatt, self-linking of a framed vortex filament](https://www.damtp.cam.ac.uk/user/hkm2/PDFs/Ricca_Moffatt_1992_Kluwer_Thoakvf_225.pdf)

The atomless transverse probability profile makes the coincident-label set null. For almost every pair of distinct strands, the coherent framing supplies a smooth disjoint deformation to the same reference ribbon. T013 identifies each pair's Gauss integral with that ribbon's `SL`. Averaging gives `H_self = Γ² SL` once at finite width, and the same value in the limit when the assumptions hold for all sufficiently small positive widths. The pair deformations and the Eulerian current realization are hypotheses to establish for a particular tube.

- **T001.** Self-linking is dimensionless, so `Γ² SL` has SI unit `m⁴ s⁻²`, in agreement with the T010 volume integral.
- **T002–T005.** When the current strength is the circulation on the chosen circle, the T015 weight can be written with either `2πrv_*` or `2πr²ω_c`. The same normalization expresses the Swirl Clock argument as `Γ/(2πrc)` and carries over the clock bounds and quartic error on their stated speed domain.
- **T006–T008.** The energy-to-mass density conversion and the horn-mass closure supply density normalizations upstream of a chosen realization. At fixed current strength and framing the helicity expression has the same value for any such density normalization. Lean also verifies that the T008 compensated horn rescaling preserves the mass and, under circular circulation normalization at fixed framing, scales the T015 weight by `(ab)²`.
- **T009–T010.** Kelvin preserves the circulation when it comes from the material core. With a disjoint material push-off, T013 also preserves its reference link. Separately, zero-flux Euler helicity conservation passes to the T015 limits when the realizations hold at both times.
- **T011–T014.** The two T015 self terms add to the existing T011 mutual term. T012 degree data identify the integer at the reference ribbon. T013 proves equality along the pair deformations. The applicable T014 identity rewrites the result as `Γ²(Wr + Tw)`. [Lean corollaries](SST/Vorticity/SelfHelicity.lean)

### Helicity of a finite vortex link

T016 expands the T010 volume helicity of a finite sum of fields on a fixed compact region. The diagonal terms are the helicities of the component fields. Each pair of distinct components contributes both orders of the mixed helicity. With pairwise disjoint compact axes and the T011 realizations, these two terms tend to `2 Γᵢ Γⱼ Lᵢⱼ`. T015 gives the limit `Γᵢ² SLᵢ` for each coherently framed component. All terms have the T001 total helicity unit. [Finite sum and limit proofs](SST/Vorticity/VortexLinkHelicity.lean) · [Classical decomposition for vortex links](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/helicity-spectra-and-topological-dynamics-of-vortex-links-at-high-reynolds-numbers/0AF26538592D965ABF1F81F3A8E61109)

For reference ribbons satisfying T014 and pairs with T012 degree data, the limit is `∑ᵢ Γᵢ² (Wrᵢ + Twᵢ) + 2 ∑ᵢ<ⱼ Γᵢ Γⱼ Lᵢⱼ` with integer `Lᵢⱼ`. Kelvin and T013 preserve this weight when the core curves and reference push-offs are disjoint material loops as required by the self and pair terms. The T010 zero-flux theorem also applies to the combined Eulerian field whenever it satisfies the existing Euler and boundary hypotheses. [Degree and transport corollaries](SST/Vorticity/VortexLinkHelicity.lean)

### Kinetic energy in incompressible Euler flow

T017 uses the unforced, constant-density Euler equations from T009 with joint `C¹` velocity and pressure per unit mass on an open spacetime product. Pairing momentum with velocity and using zero divergence gives `∂ₜe + div((e + p)u) = 0` for `e = |u|²/2`. The time derivative of the integral over a fixed compact region equals the negative integral of the flux divergence. On a Cartesian box this is the negative outward face flux. Impermeable walls cancel the flux pointwise through `u · n = 0`. Periodic velocity and pressure cancel the signed contributions of opposite faces. [Lean energy proof](SST/Vorticity/EulerEnergy.lean) · [Hunter, An Introduction to the Incompressible Euler Equations](https://www.math.ucdavis.edu/~hunter/notes/euler.pdf)

The T001 dimensional check gives `m² s⁻²` for `e`, `m³ s⁻³` for its flux, and joules for the normalized volume integral multiplied by the constant substrate mass density. T006 supplies the separate energy-to-mass density conversion. When a circular circulation input is available, T002–T003 supply its strength and angular-rate relation. The same Euler solution satisfies joint energy, helicity and circulation conservation under the material-loop and flux hypotheses of T009 and T010. T011–T016 supply helicity terms for realized vortex tubes as applications of the conserved helicity component. T018 concerns estimates that relate this energy to helicity under further geometric hypotheses. [Conservation and units](SST/Vorticity/EulerEnergy.lean) · [Vortex-link helicity](SST/Vorticity/VortexLinkHelicity.lean)

### Helicity-constrained kinetic energy

T018 uses the T017 normalization `E = ½∫|u|²`, T010 kinetic helicity `H = ∫u·curl u`, and enstrophy `Z = ½∫|curl u|²`. A fixed compact Cartesian region and joint C¹ velocity at the chosen slice suffice for the spatial estimate `H² ≤ 4EZ`. An enstrophy cap `0 < Zmax` with `Z ≤ Zmax` gives `E ≥ H²/(4 Zmax)`. An upper curl scale `Λ > 0` with `Z ≤ Λ² E` gives `E ≥ |H|/(2Λ)`. A lower curl scale `λ₀ > 0` with `λ₀² E ≤ Z` gives the enstrophy bound `Z ≥ λ₀|H|/2`. For a single Beltrami mode `curl u = λu` with `λ ≠ 0`, `E = |H|/(2|λ|)`. In the band `0 < λ₀ ≤ |λ| ≤ Λ`, the lower bound is `|H|/(2Λ)` and the upper bound is `|H|/(2λ₀)`. The T001 check gives units `m⁵ s⁻²` for `E`, `m⁴ s⁻²` for `H`, `m³ s⁻²` for `Z`, and `m⁻¹` for the curl scales. [Lean inequalities and dimensions](SST/Vorticity/HelicityEnergyBounds.lean)

The unit periodic cell admits smooth unforced Euler solutions of energy `E` for every `E > 0` at fixed helicity `H = 1`. The construction uses a helical Fourier mode transported by a constant longitudinal mean flow. The wavenumber can be arbitrarily large, so helicity alone gives neither a positive universal lower bound nor a finite universal upper bound on kinetic energy at this fixed helicity. Classical magnetic helicity instead pairs a divergence-free field with a vector potential. [Periodic Euler construction](SST/Vorticity/HelicityEnergyBounds.lean) · [Moffatt, Some topological aspects of fluid dynamics](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/some-topological-aspects-of-fluid-dynamics/E139B6426152FE1971F49427533A9301)

On a fixed Cartesian box and an open connected time interval, the T010 and T017 zero-net-flux conditions preserve the initial curl-based inequality through conservation of `H` and `E`. The upper curl scale is needed at the initial slice for this statement. In the thin-tube corollary it must hold uniformly for the sum of the tube fields as their width tends to zero, and their T017 energy must converge. The T016 helicity limit supplies the signed sum of the self terms `Γᵢ²(Wrᵢ + Twᵢ)` and mutual terms `2 Γᵢ Γⱼ Lᵢⱼ`. T011 supplies the mutual realizations, T012 the integer identifications, and T014–T015 the framed self terms under their realization hypotheses. With disjoint material transport, T009 and T013 preserve the circulations and linking data. T002 can supply a circulation when its circular-path assumptions hold. The energy bound uses the absolute value of the assembled sum, so signed terms can cancel. [Time and thin-tube bounds](SST/Vorticity/HelicityEnergyBounds.lean) · [Topological weight and transport](SST/Vorticity/VortexLinkHelicity.lean)

## Integration

- [Theorem registry](THEOREM_REGISTRY.json) records assumptions, Canon references and open theorem IDs.
- [Legacy trefoil recovery](Integration/LegacyTrefoilRecovery.md) records the source audit, the verification lanes and the remaining technical specifications.
- [Canon mapping](CANON_MAPPING.json) and [Workbench mapping](Integration/WorkbenchMapping.json) pin the checked source files. The Workbench C001 entry is a reference for a future registry import.
- [Electron-mass dependency graph](Integration/ElectronMassDependencies.json) declares inputs explicitly. The audit reports all declared paths to the measured mass and lists unresolved inputs. `NO_DECLARED_TARGET_PATH` describes the graph under review. Establishing physical independence requires checking the origin of its inputs, including any external calibration such as the source for `alpha`.
- [Validation record](VALIDATION.md) records the verification gates.
