# P01-S09 · Paper 01 verification and registry handoff

## Scope and pins

E9, **P01-S09**, `VERIFY_ONLY / NO_ALLOCATION`. The audited working tree is based on `main` at `fd3924957a0b0664187f70b2772ec914e9b52389` and includes the local E1–E8 research. The pinned Windows toolchain is Lean `4.34.0-rc2` (`6a10ac8c22beadecabdbb0919c2b50214762f91d`), Lake `5.0.0-src+6a10ac8`, Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0` and Python `3.14.3` for the reference check. Production uses the existing `SST.lean` target and `Verification/certify.py`. The P01 audit assembles a standalone research target in the certification directory, in dependency order. This dossier covers the P01 contribution to E9. [Epic order](../EPIC.plan.md)

The 32-page electronic source for R. Penrose, *Angular Momentum: An Approach to Combinatorial Space-Time*, matches the frozen manifest at 740,827 bytes and SHA-256 `bdf1625d531c2175912384a00f956d8786b6c140681b1ebaf24ad2e12b7c9ecd`. Its pp. 13–18 provide the doubled-label coupling context. Figure 23 on p. 23 and the ratio/expansion on p. 24 anchor the norm comparison and reciprocal discrepancy. Physical interpretations and direction protocols use the scope stated in the P01 plan. Canon and Rosetta stay on their recorded pins. [Electronic P01 source](https://math.ucr.edu/home/baez/penrose/Penrose-AngularMomentum.pdf) · [Frozen source manifest](../SOURCE_MANIFEST.json) · [EG0 reconciliation](EG0_RECONCILIATION.md)

## Results forwarded from P01-S02–S08

All Lean endpoints in this table use the `SST.Penrose` namespace, with `CarrierBoundary` explicitly noted where it is a subnamespace. The endpoints establish the scoped research claims below. Numerical or symbolic checks and physical applicability have separate statuses.

| Story | Principal Lean results or evidence | Scope retained in the handoff |
| --- | --- | --- |
| **P01-S02** doubled labels | `admissible_iff_strand_counts`, `strand_counts_unique`, `admissibleOutputs_eq_image`, `coupling_dim` | Natural doubled labels, triangle and parity, exact coupling dimension sum including the zero-label unit. |
| **P01-S03** signs and norms | `doubledNorm_nonneg`, `doubledNorm_relabel`, `doubledNorm_mul_disjoint`, `norm_unit_eq_dim`, `rawDoubleNorm_eq_factor_sq` | Signed evaluation and nonnegative doubled norm are distinct. The edge-factorial adapter uses its stated bar-count hypothesis. The general single-theta graph-to-component reduction has separate mathematical and exact-check evidence. |
| **P01-S04** probability | `probabilityFromNorms_eq_mixedProb`, `mixedProb_sum_one`, `printed_formula_counterexample` | Positive input and vertex norm and the graph-side norm identity are part of the guarded law. For doubled labels `(1,1)` the ratio gives `1/4, 3/4`. The expanded reciprocal position printed in the checked source gives `1, 27`. This is an exact control for that electronic edition. |
| **P01-S05** Hilbert comparison | `halfProjector_binor`, `halfProjector_traces`, `penrose_spinHalf_eq_born_rank_ratio`, `prepared_halfSinglet_born_weights` | Projectors of ranks 1 and 3 give the two-spin-half mixed-state comparison. A prepared singlet gives certainty in the singlet branch. The general graph-to-Hilbert identity is outside this endpoint. |
| **P01-S06** finite-spin direction | `probeUpper_dicke`, `probeUpper_bias_bound`, `probeUpper_tendsto`, `coherent_joint_error_bound` | A coherent probe with overlap probability `q` has finite bias `(1-q)/(n+1)` in the upper-branch probability relative to `q`. Inverting an angular statistic requires positive reference spin and the preparation assumptions. |
| **P01-S07** realizability and orientation | `directionGram_realizable_iff`, `directionGram_impossible_fourOrthogonal`, `directionGram_impossible_threeAntiparallel`, `reflectedTriple_det` | Exact Euclidean directions require a positive-semidefinite unit-diagonal Gram matrix of rank at most three. Pair statistics must come from comparable data. Handedness is separate from the Gram values. |
| **P01-S08** physical boundary | `CarrierBoundary.classical_rotation_has_two_lifts`, `CarrierBoundary.spin_half_tensor_allows_symmetric_exchange`, `CarrierBoundary.graph_evaluation_does_not_determine_edge_length`, `CarrierBoundary.action_unit_changes_under_Euler_similarity` | Equal classical rotations can have distinct lifts, the symmetric two-spin-half state excludes automatic antisymmetry, and the same abstract incidence can hide a change of length. Euler similarity changes the candidate SI action scale while dimensionless labels can be held fixed. The proposed physical interpretation remains open. |

The earlier evidence retains the independent exact reference calculations and their assumptions. [P01-S02](P01_S02_VALIDATION.md) · [EG1](EG1_VALIDATION.md) · [EG3](EG3_VALIDATION.md) · [EG9](EG9_ASSESSMENT.md)

## Return to the existing T001–T097 register

The live schema-3 registry has 94 entries through T097. This cross-reference identifies existing theorem owners and the scope of prospective reuse. It distinguishes declarations actually reached in Lean from references that constrain a later physical interpretation. The P01 research endpoints currently have local story and candidate labels. A future registry review can decide whether an endpoint extends an existing family or belongs in standalone research. [Candidate ownership and reuse](../THEOREM_CANDIDATES.md)

| P01 result | Existing T-family and registered reference | Decision for this handoff |
| --- | --- | --- |
| Doubled labels, positive dimension and signed loop | T075 `SST.spinorToSO3_double_cover_kernel`; T076 `SST.spinOp_su2_commutation_and_hermitian` | Use the established rotation and spin conventions. The all-label combinatorial admissibility/dimension proof and signed trace adapters are independently audited research results. Preserve positive dimension and signed evaluation as separate roles. |
| Two spin halves, projections and Born weights | T077 `SST.symProjector`, `SST.antisymProjector`; T092 `SST.Quantum.projectiveBorn_normalized` and `SST.Quantum.ludersUpdate` | Reuse the spin exchange operators and normalized density/projector semantics. Keep the P01 norm and mixed-weight comparison scoped to its exact construction. |
| Finite-spin direction and exact Gram test | T076 `SST.spinHalf_bloch_expectation_and_robertson_uncertainty`; T084 Lorentz/metrology family; T092 finite measurement semantics | Keep coherent preparation, calibration, rank and reflection hypotheses explicit. The Euclidean direction criterion supplies no independent physical distance, time or Lorentz metric. |
| Frame, signed lift and physical exchange | T075 and T077 `SST.twoCarrier_exchange_path_on_configuration_space`; T090 `SST.GeometricPhase.berryHolonomy_gauge`; T096 `SST.Particles.torusAlexander` | Reuse mathematical constraints on rotation and exchange. Separate observable relative phase, material carrier and topology-sensitive extraction. The specialised graph value and the Alexander invariant each have their own scope. |
| Action normalization and joint prediction | T001 `SST.CanonV0836.canonicalFormula_dimensions`; T066–T068 `SST.euler_circulation_not_selected_by_scale_invariance`, `SST.euler_coreRadius_not_selected_by_scale_invariance`, `SST.euler_swirlSpeed_not_selected_by_scale_invariance`; T079 `SST.partial_sector_pass_not_joint_closure`; T080 `SST.blind_prediction_no_target_reuse_tautology_guard` | Use the dimensional and nonselection checks. Leave independent action input and physical dynamics unresolved. Keep target-dependent calibration outside blind prediction. |
| Correlation and readout claims | T094 `SST.Entanglement.twoQubit_product_iff_det_zero`; T095 `SST.Entanglement.classicalCHSH_integral` and `SST.Entanglement.singletCHSH_violation` | Retain separate state and measurement assumptions. The classical comparison requires bounded factorized responses and a common setting-independent law. A graph or a two-spin norm fixture supplies no material Bell experiment. |

The unresolved P01 carrier includes an admissible material quotient and embedding, an observable spinorial phase, independent action normalization, a material exchange law, and a derived preparation/readout. EG9 remains `BLOCKED`, and P01 carrier closure is `EXPLORATORY_NOT_CERTIFIED`. The combined angular-momentum and topology evidence does not establish a physical spin/statistics or D6 result. [E8 assessment](EG9_ASSESSMENT.md)

## Declaration and dependency evidence

The audit starts from nine P01 research modules, their seven research dependencies and the existing `Verification.PenroseYoung` fixture. It inventories 929 declarations in these 17 modules, including generated and private declarations. The direct `#print axioms` pass covers 245 public theorems and 279 public definitions, including generated named declarations. Its answers agree with `Lean.collectAxioms`. The allowed foundational axioms observed are `propext`, `Classical.choice` and `Quot.sound`.

The separate kernel-expression graph contains 35,728 reachable declarations and 722,596 direct edges across the audit modules and their dependencies. It traverses types, values and constructor declarations in the imported checked environment. All constants in that graph resolved, all axiom vertices were on the same allowlist, and the graph had zero unsafe declarations. It is a dependency inventory, including dependencies reachable through types. Lean's `#print axioms` output is kept as a separate field. For example, the graph rooted at the `CarrierState` alias reaches Real constructor and order dependencies, while Lean reports an empty axiom set for the alias. This distinction also applies to two generated constructor-index definitions. The first audit diagnostic needed two corrections, one for line wrapping in printed axiom lists and one to record the two inventories separately. The original diagnostic output is retained with the successful results.

The declaration graph actually reaches registered declarations from **T036, T075, T076, T077, T084 and T092**. Examples include T036 coordinate projection lemmas, T075 `SST.spinorToSO3_double_cover_kernel`, T077 `SST.symProjector` and `SST.antisymProjector`, and T092 `SST.Quantum.bornWeight` and `SST.Quantum.projectiveBorn_normalized`. The additional provenance, phase, topology and empirical references in the return table apply to interpretation or future verification. The graph evidence also confirms that the public research endpoints are not registered under new IDs.

| Audit artifact under `.lake/certification/penrose-p01-s09/` | SHA-256 |
| --- | --- |
| `research-sources.json` · module and import list and per-source hashes | `f156756a513fc8f41ea83fe3d78c5f387ea796524c3cc3ae89ddf7426e0a83c0` |
| `P01_DECLARATIONS.json` · kernel environment inventory and axiom lists | `bb96d601529d34841ad312c15e977ba09f3ca9928801cadacb950d0675926179` |
| `P01_DEPENDENCIES.json` · direct edges of the transitive closure | `8569ffe0df42986cc9d9d6670973c9691c7e781ef187b3d846caf7bef7eebf18` |
| `P01_REGISTRY_LINKS.json` · reachable registered endpoints per public declaration | `24dd15e2999cd927bce2ed3d6a12dd28a5b7ee28d85a0393484a3da3967c449a` |
| Live `THEOREM_REGISTRY.json` · audited working-tree bytes | `7836074e880439591fef87afd206680315c23e859e8de36927a3cee78c7ad540` |

The machine-readable registry map and the final `print-axioms.log` allow a review to trace a candidate from theorem statement to actual dependencies. The inventory and graph comparison use the pinned Lean environment. They complement the separate kernel replay and production certification.

## Gate outcomes to carry into E9

| Gate | Decision boundary |
| --- | --- |
| P01-G0 | `PASS`. Source digest, frozen plan and toolchain/registry evidence reconciled with the audited checkout. |
| P01-G1 | `PASS`. Scoped parity, coupling and zero-unit checks. |
| P01-G2 | `PASS` for the scoped signed and positive norm checks, with the electronic-edition reciprocal control retained. |
| P01-G3 | `PASS` for the guarded independent-input and two-spin-half probability checks. |
| P01-G4 | `PASS` for coherent finite-spin bounds and exact Gram and reflection controls. |
| P01-G5 | Physical nonselection and provenance boundaries recorded. Independent scale and carrier remain `BLOCKED`. |
| P01-G6 | `PASS`. The scoped P01 build, kernel replay, assumptions and dependency audits and regression checks are complete. |
| P01-G7 | Independent reviewer sign-off `NOT_RUN`. |
| P01-G8 | Applicable physical Workbench parity `NOT_RUN`. The P01 finite mathematical checks have no backend requirement. |
| P01-G9 | Empirical carrier tests `NOT_RUN`. The blind route awaits independent inputs and a carrier. |

EG10–EG12 also cover P02–P07. The next story in order is P02-S11.

## Executed production and reference validation

- `py -3.14 -B Verification/certify.py --report .lake/certification/penrose-p01-s09/CERTIFICATE.json --evidence-dir .lake/certification/penrose-p01-s09/production` exited 0 with production G0–G6 `PASS`. It replayed 159 production modules, audited 2,556 registrations and passed all 237 regressions. All 445 production input fingerprints matched the E8 certificate. G5 physical closure is `UNRESOLVED`. Production G7–G9 were `NOT_RUN`.
- The E1–E7 runners (`py -3.14 -B -m Verification.penrose_eg<n> -v`) passed all 69 groups. The existing E8 runner (`py -3.14 -B Verification/penrose_eg9.py --out .lake/certification/penrose-p01-s09/EG9_RECHECK.json`) replayed five exact controls and five route audits and again recorded EG9 `BLOCKED`.
- The source and audit artifacts, production certificate and separate logs are under `.lake/certification/penrose-p01-s09/`. The source files and dependency order are recorded in `research-sources.json`. The isolated `Verification.PenroseP01Audit` aggregate was built through the pinned `lean -DwarningAsError=true` CLI in the same `lake env` as the 17 modules.
- `leanchecker` exited 0 after replaying all 17 modules and the aggregate from the isolated object root. The full command specifies the listed module names and `Verification.PenroseP01Audit --verbose`, and its result is in `research-kernel.log`. An auxiliary prefix invocation gave Lake's production object path priority over the research root and failed to locate the aggregate there. That invocation is retained in `research-kernel-prefix-path-first-attempt.log`. The completed replay had the isolated research path first.
- All 19 frozen bundle fingerprints matched. The contents of the 126 paths with existing local changes were retained, including the complete previous contents of `VALIDATION.md` before the P01 entry was appended.

**P01-S09 verification and handoff `PASS`.** This contributes the completed P01 audit to EG10. The full cross-paper gates and any registry or release decision remain in the subsequent verify-only sequence.
