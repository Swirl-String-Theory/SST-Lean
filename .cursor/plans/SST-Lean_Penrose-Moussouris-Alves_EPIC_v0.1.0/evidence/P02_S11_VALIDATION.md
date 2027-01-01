# P02-S11 · Paper 02 verification and register handoff

## Scope and pins

E9, **P02-S11**, `VERIFY_ONLY / NO_ALLOCATION`. The audit covers the local Paper 02 mathematical modules and their shared boundary on the working tree at `fd3924957a0b0664187f70b2772ec914e9b52389`. The Windows toolchain is Lean `4.34.0-rc2` (`6a10ac8c22beadecabdbb0919c2b50214762f91d`), Lake `5.0.0-src+6a10ac8`, Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0` and Python `3.14.3`. The root `SST` build and the standalone P02 research aggregate have separate receipts. [Epic order](../EPIC.plan.md) · [P01 handoff](P01_S09_VALIDATION.md)

The retained electronic copy of R. Penrose, *On the Nature of Quantum Geometry*, was checked again at 807,281 bytes, 29 pages and raw SHA-256 `dcfd340015f6c6b95caa8feae7bb6c5f1f62a85cf5b33420ef24472ae90eaf13`. The page references below refer to that copy. The Canon, Rosetta and registry pins remain those of the live audited tree and its production certificate. [Frozen source manifest](../SOURCE_MANIFEST.json) · [EG0 reconciliation](EG0_RECONCILIATION.md) · [Electronic P02 source](https://math.ucr.edu/home/baez/penrose/Penrose-OnTheNatureOfQuantumGeometry.pdf)

| Source locator | Reading retained in the audit |
| --- | --- |
| Eq. (1), p. 6 | The probability ratio places the vertex norm in the denominator, while its printed factorial expansion multiplies by that factor. The P01 doubled-label `(1,1)` witness gives `1/4, 3/4` by the guarded ratio and `1, 27` by the printed expansion. This page locates the probability discrepancy. The radar convention in the Lean work comes from T084. |
| Eq. (18), p. 22 | The equation displays the transformed spinor on both sides. A replacement transformation, including its indices and signs, is left unresolved. |
| Eq. (22), p. 23 | The text describes orthogonality and the display gives a nonzero inner product. The exact null-pair witness checks the linear-algebra boundary. A general curved-spacetime incidence theorem stays open. |

## Results forwarded from P02-S02–S10

Endpoints use `SST.Penrose.OperationalGeometry` except for the shared `SST.Penrose.CarrierBoundary` interface in S10. The formal theorem, its independent fixture and its physical interpretation retain their own scopes.

| Story | Principal Lean results or evidence | Scope retained in the handoff |
| --- | --- | --- |
| **P02-S02** independent readout | `radar_definition_identity`, `independent_speed_from_clock_rod`, `independent_speed_eq_iff`, `radar_rod_counterexample` | Positive lapse, rod scale, travel length and forward propagation for the physical example. The exact common timing yields radar speed 1 by the calibration convention and independent rod/clock speed 2. |
| **P02-S03** clock and rod freedom | `same_clock_different_spatial_scale`, `common_positive_scale_speed`, `isotropic_null_speed_iff` | A fixed clock gives different coordinate null speeds if the independent rod factor varies. Common positive rescaling preserves that speed in the static isotropic form. Absolute background time and elapsed proper time remain distinct. |
| **P02-S04** conformal ambiguity | `conformal_vector_cone`, `conformal_cometric_inverse`, `conformal_covector_cone`, `conformal_pregeodesic`, `conformal_scalar_counterexample` | Positive conformal factor, supplied metric inverse, and a smooth connection law for the pregeodesic implication. The exact curvature reference compares a flat metric with a conformally flat metric of nonzero scalar curvature. Affine parameters may change. The Lean implication uses the standard smooth connection formula as input. |
| **P02-S05** weak-field remainder | `ppn_index_weak_field_bound` and the T085 production deflection comparison | For the nonnegative optical index `q`, the squared-index relation and a positive uniform lower bound on `1 + 2 w` are hypotheses. The result bounds the remainder after the linear term in the static isotropic model. The clock-only factor of two is retained from the T085 proof, with its own scope. |
| **P02-S06** Jacobi and transfer | `symplectic_shear_of_symmetric_block`, `hamiltonian_generator_preserves_J`, `jacobi_wronskian_deriv_zero`, `trig_and_hyperbolic_jacobi` | Symmetric tidal matrices and the stated differentiability and evolution equations imply conservation of the Wronskian. Distinct shears preserve the same symplectic form. The analytic flat and tidal transfers have distinct focusing responses. Numerical values of the trigonometric ratio are diagnostics. |
| **P02-S07** regular ray reduction | `regular_hamiltonian_level_kernel`, `reduced_form_representative_independent`, `flat_flow_time_slice_unique` | On a regular Hamiltonian hyperplane with a transverse vector and nondegenerate ambient form, the kernel is the flow line. Representatives give the same reduced form. The flat slice fixture uses nonzero time generator component. A global quotient, contact construction and arbitrary curved ray incidence remain outside the checked scope. |
| **P02-S08** twistor algebra | `twistor_inner_hermitian`, `null_plane_iff_pair_orthogonal`, `twistor_phase_preserves_norm`, `nonorthogonal_null_pair_witness` | The Hermitian pairing has signature `(2,2)`. For individually null vectors, their span is totally null exactly when the cross pairing vanishes. The exact pair with cross pairing `2` gives a sum with norm-form value `4`. This checks the algebra behind the objection to Eq. (22). |
| **P02-S09** latent repeat probability | `latent_repeat_covariance`, `same_single_probability_different_joint_witness` | The variance identity uses a finite nonnegative normalized law. Its probability interpretation requires shared conditional plus rates in `[0,1]` and conditionally independent repeats. Equality is characterized on the support. Equal first rates `1/2` coexist with joint rates `1/4` and `1/2`. A physical state update requires its own instrument. |
| **P02-S10** causal metrology contract | `CarrierBoundary.PhysicalClockResponse`, `PhysicalRodResponse`, `TorsionalPropagationLaw`, `RayReductionComparison`, `RayReductionMatches`, `clock_alone_cannot_recover_isotropic_speed` | The candidate ray map carries separate Hamiltonian, pulled-back form and time comparisons. The actual representative map, independent material rod response, causal propagation law and tidal response are still missing. |

The EG6 ledger records the detailed derivations and distinguishes exact arithmetic from numerical diagnostics. Its massive P06 part has a separate owner. The E8 ledger covers the shared physical gap. [EG6 scoped evidence](EG6_VALIDATION.md) · [EG9 physical assessment](EG9_ASSESSMENT.md)

## Return to existing T-families

This cross-reference records the production handles for later integration and distinguishes exact kernel dependencies of P02 from comparison results. Existing certified scope and registry statuses are retained. The public P02 endpoints stay in the research namespace for this handoff. [Candidate ownership](../THEOREM_CANDIDATES.md)

| P02 scope | Existing T-family and declaration | Decision for this handoff |
| --- | --- | --- |
| Radar and independent rulers | T084 `SST.Relativity.radarDistance`, `SST.Relativity.twoWayRadarSpeed`, `SST.Relativity.operational_radar_monometricity_and_a009_falsifier` | Reuse the radar convention and preserve its definitional identity. The independent physical length and clock test requires separate calibration. The two definitions can give different answers with the same timing. |
| Clock, null direction and conformal geometry | T004 `SST.swirlClock_bounds`, T081 `SST.Relativity.preservesMinkowski_null`, T084 Lorentz/operational family | The conditional lapse and Lorentz null conventions are suitable references. A null cone preserves only conformal information in this comparison. The vector/covector and pregeodesic results do not supply a spatial constitutive law. |
| PPN, gravitational potential and response | T085 `SST.Relativity.ppn_lightDeflection_exact_integral_and_clockOnly_factor_two`, `SST.Relativity.ppn_shapiroDelay_exact_integral_and_farField`, `SST.Relativity.cassini_ppn_falsifies_clockOnly_gamma_zero` · T086 `SST.Gravity.newtonianGravField_grad_weakPoisson_and_clockBridge` · T087 equivalence-principle family | T085 supplies the production model comparison with its stated parameter and domain. The optical-index remainder adds a scoped estimate in research. T086/T087 are boundaries for weak-field potential and test-body interpretation. Spatial response and independent redshift/delay/focusing comparisons remain open. |
| Symplectic transfer and reduction | T082 `SST.Symplectic.symplecticJ`, `SST.Symplectic.IsSymplecticMatrix` · T083 `SST.Symplectic.kksQuotientForm_nondegenerate_and_cartan_closed` | The T082 symplectic form and matrix predicate are actual inputs to the Jacobi certificate. The T083 KKS quotient and the P02 regular Hamiltonian ray level have separate carriers and hypotheses. An equality of forms still requires a separately specified Hamiltonian and clock evolution. |
| Twistor linear algebra | T075 `SST.spinorToSO3_double_cover_kernel` · T090 `SST.GeometricPhase.berryHolonomy_gauge` | These are links for a later spinorial or phase comparison. The signature `(2,2)` null-plane lemma uses a different carrier. Real/imaginary pairing identities, complex phase and physical phase readout remain separate. |
| Latent probability and operational directions | T092 `SST.Quantum.ludersUpdate`, `SST.Quantum.projectiveBorn_normalized` · T095 `SST.Entanglement.classicalCHSH_integral` · P01 `SST.Penrose.directionGram_realizable_iff` | Use the checked E4 variance identity for the finite latent calculation. A sequential quantum instrument has its own update. The classical CHSH comparison and any common-set Gram inference have their own preparation and state hypotheses. |
| Scale, dynamics and joint closure | T066–T068 scale and Galilean obstructions · T088 `SST.Radiation.kelvinBendingDispersion` and `SST.Radiation.a044_dispersion_groupSpeed_and_threshold` · T079 `SST.partial_sector_pass_not_joint_closure` · T080 `SST.blind_prediction_no_target_reuse_tautology_guard` | Use the existing nonselection and blind-input boundaries. A conditional radiation model or bending dispersion supplies a comparison branch for a future causal law. An independently derived torsional carrier, material clock/rod response and blind optical/gravitational prediction remain missing. |

The unresolved physical obligation is one candidate material model with an independently fixed scale, a specified domain for its equations and linearization, and independently predicted clock, ruler, characteristic and tidal observables. A future validation can compare independent two-way propagation, redshift, light deflection/time delay and focusing on matched domains and with preregistered uncertainty. EG9 remains `BLOCKED` on the checked working tree. [EG9 sources and falsification contract](EG9_ASSESSMENT.md)

## Declaration and dependency evidence

The audit starts from `OperationalGeometry`, `GeodesicReduction`, `TwistorProbability` and the shared `CarrierBoundary`, with eleven further research modules in their import closure. It inventories 840 declarations over these 15 modules, including generated and private declarations. The direct `#print axioms` pass covers 221 public theorems and 272 public definitions. It agrees with `Lean.collectAxioms` on the public entries. The foundational axioms observed are `propext`, `Classical.choice` and `Quot.sound`.

The transitive declaration graph comprises 32,640 reachable declarations and 633,934 direct edges. Its inputs are the types, values and constructors in the checked Lean environment. It resolves every referenced declaration and contains zero unsafe declarations and zero axioms outside the allowlist. Lean's own axiom output is stored alongside that graph. For three shared boundary declarations, including the `CarrierState` alias, the graph reaches allowlisted foundational axioms through type dependencies while Lean reports an empty axiom set for the declaration itself. This is the same distinction recorded for the shared boundary in P01-S09.

| Actual registered dependency family | Where the checked research proof uses it |
| --- | --- |
| **T082** | `GeodesicReduction` uses `SST.Symplectic.symplecticJ` and `SST.Symplectic.IsSymplecticMatrix`. |
| **T084** | `OperationalGeometry` uses `SST.Relativity.radarDistance` and `SST.Relativity.twoWayRadarSpeed`. |
| **T036, T075, T076, T077** | The shared `CarrierBoundary` reaches finite-core coordinate projections, the spinor rotation and normalization, `SST.spinUp` and the triplet/swap control. |

The T085 results in the cross-reference are separately checked production comparisons. T083 is a comparison for a different symplectic reduction. The audited twistor and latent results reach shared research declarations, including the E4 variance identity, without invoking a physical state-update or spacetime interpretation from the registry. The per-endpoint inventory found no existing registration of these public research endpoints.

| Artifact under `.lake/certification/penrose-p02-s11/` | Raw SHA-256 |
| --- | --- |
| `research-sources.json` · module and import list and per-source hashes | `cef85272181bea97fea2666406afe3ba8f50f77b5a6ec6d804251b4f017c9e8d` |
| `P02_DECLARATIONS.json` · environment inventory and axiom lists | `7d9673f4b767922a58bf34be12dc21174de7c5b806f09b09c0b5453b787f80a2` |
| `P02_DEPENDENCIES.json` · direct edges of the transitive closure | `3a3406dbd34f69df36562ff8b52d83a848c1490c2103cc457489296f597d8336` |
| `P02_REGISTRY_LINKS.json` · reached T-endpoints per public declaration | `f029be810c871d8482381a77e1d7f2ff1ca3b2127a654ce9be17344606c115a4` |
| Live `THEOREM_REGISTRY.json` · checked tree bytes | `7836074e880439591fef87afd206680315c23e859e8de36927a3cee78c7ad540` |

## Gate outcomes to carry into E9

| Gate | Decision boundary |
| --- | --- |
| P02-G0 | `PASS`. Pinned PDF, formula locators, toolchain, live registry and frozen plan checked. |
| P02-G1 | `PASS` for the scoped radar identity and independent readout checks. |
| P02-G2 | `PASS` for the scoped clock/rod and conformal witness, with the geometric connection input retained. |
| P02-G3 | `PASS` for the scoped weak-field optical remainder and existing T085 production comparison. Physical closure `UNRESOLVED`. |
| P02-G4 | `PASS` for the scoped Jacobi, Wronskian and symplectic-transfer controls. |
| P02-G5 | `PASS` for the scoped regular level, local slice, twistor algebra and latent statistics. Global geometry and physical inference remain open. |
| P02-G6 | `PASS`. P02 compilation, kernel, declaration/axiom and regression checks completed. |
| P02-G7 | Independent reviewer sign-off `NOT_RUN`. |
| P02-G8 | Applicable Workbench parity `NOT_RUN`. The mathematical ray and matrix fixtures require no hardware backend study. |
| P02-G9 | Empirical checks with independent clock/rod scales, uncertainties and causal response `NOT_RUN`. |

This is the P02 contribution to the cross-paper EG10–EG12 sequence. The next story is P03-S11.

## Executed research and reference validation

- The 15 source modules compiled in dependency order with `lean -DwarningAsError=true` in the pinned `lake env`, with a clean object directory. The isolated import aggregate compiled under `Verification.PenroseP02Audit`. The actual import edges and source fingerprints are recorded in `research-sources.json`.
- `leanchecker Research.Penrose Verification.PenroseP02Audit --verbose` exited 0 with the isolated research path first in `LEAN_PATH`. The replay covers the 15 modules and the aggregate. The exact module list is in `research-kernel.log`.
- All 69 E1–E7 regression groups passed using `py -3.14 -B -m Verification.penrose_eg<n> -v` for `n=1…7`. The 12 E6 groups include the eight Paper 02 controls and the four neighbouring P06 kinematics checks. The independent E8 runner replayed five exact controls and five route audits and reproduced EG9 `BLOCKED`.
- The source transcript, build logs, printed axiom evidence, machine-readable T-links and reference logs are under `.lake/certification/penrose-p02-s11/`.

## Production and decision receipt

- `py -3.14 -B Verification/certify.py --report .lake/certification/penrose-p02-s11/CERTIFICATE.json --evidence-dir .lake/certification/penrose-p02-s11/production` exited 0 with production G0–G6 `PASS`. It replayed 159 production modules, audited 2,556 registrations and passed 237 regressions. All 445 production input fingerprints matched P01-S09. The certificate SHA-256 is `1f553798e09d841712a7905749bb75a77e5798642f3aad25f8911389ea23b44b`. G5 physical closure is `UNRESOLVED` and production G7–G9 were `NOT_RUN`.
- All 19 frozen bundle fingerprints matched. The contents of the 127 paths with existing local changes were retained, including the complete previous contents of `VALIDATION.md` before the P02 entry was appended.

**P02-S11 verification and handoff `PASS`.** This contributes the completed P02 audit to EG10. The full cross-paper review and decision gates remain in the subsequent verify-only sequence.
