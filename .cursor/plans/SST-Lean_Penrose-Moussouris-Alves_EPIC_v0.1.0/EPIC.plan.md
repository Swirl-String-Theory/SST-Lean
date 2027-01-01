---
title: "SST-Lean — Combinatorial Geometry, Recoupling and Knotted-Field Bridge"
epic_version: "v0.1.0"
date: "2026-12-30"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
target_repo: "Swirl-String-Theory/SST-Lean"
audited_head: "ff8035b5f92c278f7d53431d542390f35c8171e0"
registry_schema: 3
registry_entries: 94
---

# 0. Executive contract

This EPIC integrates seven original supplied source analyses and their complete versioned plans. It is an executable *research roadmap*, not a completed Lean release, new theorem registry, verified proof, or empirical validation. All individual plans are preserved byte-for-byte; Paper 03 v0.2.0 is active and its v0.1.0 predecessor is archived for audit only. Do not execute both P03 versions. This EPIC is a new orchestration document; it controls integration order and shared ownership, not mathematical statements inside original plans. If a parent statement disagrees with a later source correction, record the discrepancy and adopt the corrected candidate only after independent verification. Never edit frozen parents or reinterpret old evidence retroactively.

Start in VERIFY_ONLY. Read repository AGENTS.md / release protocol, git status, pinned Lean/Mathlib, current Canon/Rosetta and THEOREM_REGISTRY.json; compare to audited commit. Stop at unresolved mismatch, no silent migration. No commits, pushes, releases, theorem-number allocations or status promotion by this document alone; stop before ALLOCATE_PUBLISH. Candidate names and paths in plans are suggestions, reuse actual installed declarations. No automatic SST-Workbench implementation. Keep orthodox mathematical statements, conditional physical applicability, provenance independence and empirical executions distinct (registry has separate fields). Proof declarations in metadata are not fresh kernel validation. No sorry/admit or unjustified axioms; never encode outstanding physical bridge as an assumed conclusion and then call it derived.

# 1. Scope and ordered sources

| Paper | Focus | Primary integration output |
|---|---|---|
| 01 — Penrose, Angular Momentum | trivalent spin counts, graph norms, probability, direction | doubled spin labels, independent probabilities |
| 02 — Penrose, On the Nature of Quantum Geometry | radar / conformal / symplectic geometry | independently calibrated metric contract, no-go controls |
| 03 — Penrose, Negative Dimensional Tensors | signed trace, binors, permutation diagrams; Reidemeister update | typed diagram calculus, generic bracket vs A=-1 collapse |
| 04 — Penrose, Theory of Quantized Directions | positive norm, CG/tree, finite-spin directions | normalized recoupling trees, sharpness and Gram reconstruction |
| 05 — Penrose, Combinatorial Quantum Theory and Quantized Directions | concrete measurement instruments and joint direction reconstruction | transfer and sequential backaction; POVM witnesses |
| 06 — Moussouris, Quantum Models of Space-Time Based on Recoupling Theory | exact recoupling, fabric, state sums, Poincare comparison | 6j/pentagon, geometry/gauge obstructions and massive kinematics |
| 07 — Alves et al., Knotted solutions for linear and nonlinear theories | Maxwell/Bateman, helicity, Euler and null dust | finite-energy incompressible initial-data route; exact counterexamples against conflation |

See SOURCE_MANIFEST.json for source filenames, digests, plan digests and evidence caveats. Source PDFs are not embedded; the user already supplied them. Bibliographies in each plan are retained, including exact DOI/permalink when supplied. P04 supplied scan omits sections 5–6; no invention of missing proofs. P06 source OCR is chapter-level audit, targeted scan checks; resolve transcriptions before formalization. P07 longer companion is supplemental only.

# 2. Epic objective and exit criteria

Produce (A) shared exact mathematical library of signed tensors, positive Hilbert norms, CG recoupling and measurement; (B) operational Euclidean/Minkowski metric and state-sum obstruction contracts; (C) physical field bridge with topology, units, non-selection, exact initial data and Maxwell residuals. The target SST carrier model is a distinct, explicitly incomplete interface requiring independent dynamics, quantization and measurements. Do not claim that completion of any exact lane completes Electron Closure, spacetime emergence, quantum gravity or a photon model.

Exit from VERIFY_ONLY when:
- baseline current and all original source corrections tracked;
- required accepted mathematical stories compile in pinned toolchain and exact negative controls verified; unresolved a priori advanced analytic/continuum claims explicitly DEFERRED, never hidden;
- one mathematical implementation for each shared concept, import graph acyclic, no duplicated registry entries;
- proof, assumptions, provenance, numerical diagnostics, physical applicability and empirical status recorded separately;
- independent review actually recorded, with Workbench CPU/GPU parity if applicable and explicitly authorized; if not run say NOT_RUN;
- return decision packet to owner; no publish.

# 3. Execution sequence (one story at a time; stop on gate)

Use DEPENDENCY_GRAPH.md for story-level prerequisites. All Pxx-S01 source intake can be reviewed during EPIC-G0 without starting dependent implementations.

| tranche | canonical owner / stories | deliverable | gate |
|---|---|---|---|
| E0 | P01–P07 intake stories | frozen source+repo+toolchain manifests, correction ledger, scope; reconcile existing releases | EG0 |
| E1 | P01-S02–S05; P03-S02–S04/S09 with P01 adapter | common doubled labels, signed diagrams and positive norm, independent probability trace checks | EG1 |
| E2 | P03-S04a–d, S05–S08 | Temperley–Lieb, local Reidemeister, generic bracket, specialization and collapse; coloring/state sums scoped | EG2 |
| E3 | P04-S02–S08 and S10–S11; P01-S06–S07 | symmetric powers / orthogonal tree projectors and fixed-tree probability, finite-spin limits, Gram criteria | EG3 |
| E4 | P05-S02–S09; P04-S09 | exact transfer instrument, backaction, variance, coherent POVM and simultaneous direction/handedness contract | EG4 |
| E5 | P06-S02–S09 | corrected spin norm/rank, CG→6j/pentagon, tetrahedral realizability, fabric and gauge divergence, PR asymptotic scoped | EG5 |
| E6 | P02-S02–S09 (metric core can be earlier), P06-S10–S12 | operational radar/scale/no-go, symplectic/reduction, Lorentz and massive Poincare kinematics; continuum deferred unless proved | EG6 |
| E7 | P07-S02–S10 (independent math lane, may be done after EG0) | Euler potential map, null stress, Hopfion, finite-helicity incompressible initial fields, nonlinear/reduction controls | EG7–EG8 |
| E8 | P01-S08, P02-S10, P03-S10, P04-S12, P05-S10, P06-S13, P07-S11 | typed SST interface with explicit unsolved carrier/dynamics/scale/measurement obligations | EG9 |
| E9 | P01-S09, P02-S11, P03-S11, P04-S13, P05-S11, P06-S14, P07-S12 | verification packet, independent review, reproducibility, decision-only handoff | EG10–EG12 |

E1 execution avoid cycles: start P01-S02/S03 minimal reference definitions and explicit small fixtures then P03-S02–S04 foundational typed diagrams; P03-S09 normalization adapter reconciles them before P01-S04/S05 finalized. P04-S02–S04 import shared definitions; story acceptance means adapter complete rather than a second incompatible definition. Core P07 mathematical lane does not require spin networks and must not wait for physical speculations. P02 core measurement/metric lane also independent; P02-S09 uses P01 geometry, P06 massive lane reuses metric types but not speculative P02 physical closure. Advanced topology/PDE/state-sum results must be marked deferred where analytic infrastructure not available.

# 4. Shared interfaces and dedup decisions

1. **DoubledSpin** n=2j, n∈ℕ, dim n+1, parity and triangle admissibility. P01 owns. P03/P04/P05/P06 adapt; no negative Nat subtraction. Separate signed formal trace d=-2 from positive complex dimension and positive probability.
2. **DiagramType / evaluation**: P03 owns typed oriented boundaries, tensor wiring, cup/cap, sign conventions, quotient, Temperley–Lieb and generic bracket. Distinguish embedded/framed graph vs abstract combinatorial coupling network, crossings vs trivalent vertices; geometric linking lives separately.
3. **PositiveNorm & normalization adapter**: P01 reference count, P03 adapter (raw signed closed evaluation vs normalized positive tensor scalar), P04 owns complete orthogonal tree semantics, P05 owns normalized fixed wiring and instruments. Norm-square and factorial/coupling phase conversions explicit. No squaring a sign error into a probability proof.
4. **CGRecoupling**: P04 projectors and tree completeness, P06 exact overlaps/unitary 6j/pentagon and finite state sums. P05 transfer imports projectors; dimensionless L=J/ħ with hbar external. Avoid j_i j_k operator norm error; Casimir normalization adapter.
5. **DirectionReadout**: P04 mean/variance/Gram criterion, P05 actual joint witnesses and orientation. Single-pair expectation table not sufficient for jointly realized common 3D vectors; operator noncommutation and drift controlled.
6. **OperationalGeometry**: P02 independently calibrated clocks/rods/conformal metric & symplectic no-go; P06 massive kinematic Gram/relative helicity, mass-scale obstruction. Distinct from P07 light-cone time and from absolute SST flow time.
7. **FieldState**: P07 owns effective EM mapping, null stress, incompressible initial realization and topology boundary. Reuse SST_T073, T089, T010, T015, T083; no duplication of Maxwell, stress or helicity definitions. Never use null dust n as a solenoidal velocity; projection/initial-state proof separate.
8. **SSTCarrierBridgeObligation**: shared across all physical stories with explicitly missing obligations: material field and regularity, embedding/framing map, symplectic/quantum quantization, independent action/scale, Hamiltonian/evolution/interactions, preparation/measurement, causal propagation & SI normalization, independent empirical prediction. A record of missing inputs is not theorem evidence; no premise asserting desired conclusion. Each field tagged supplied/derived/calibrated/UNRESOLVED. Distinguish signed topology, flow helicity and quantum helicity.

# 5. Risk register and stop conditions

| risk | required negative control |
|---|---|
| signed trace mistaken for spatial dimension | d=-2 scalar vs dim V=2; specialized bracket collapse |
| accidental equality of norms | P01/P02 printed reciprocal discrepancy, P03/P05 raw vs fixed winding |
| finite-spin pair estimates assumed Euclidean | impossible Gram triples, reflection orientation, noncommutation |
| finite recoupling conflated with spacetime dynamics | admissible but forbidden tetrahedron, formal pentagon vs geometry |
| divergent spin state sum interpreted as probability | explicit 1→4 regulated divergence; no silent normalization |
| radar definition circularly called derived c | independent rods/lapse counterexamples; conformal nonuniqueness |
| massive Poincare formulas extended to massless | little group and measure domain; separate T088/T089 radiation |
| helicity as unique knot descriptor or spin | A=-1, integer and amplitude scaling, classical vs quantum |
| EM mapped to incompressible Euler by nullity | Hopfion div n=4τ/D, null plane wave, non-null counterexamples |
| source equations accepted unchecked | P07 eq36/38/43 audit; exact Maxwell check and branch |
| apparent solution but divergent physical helicity | H_dust(B_R)=16π(R−atan R); finite A0 projection route |
| automatic quantized constants from topology | T066–T068 scale freedom; no independent κ/ħ/mass/charge from labels |
| simulation or empirical claims without actual runs | NOT_RUN until separately authorized, actual run plus data/uncertainty |

# 6. Implementation policy and decision handoff

For each story: (i) inspect exact source and current known theorem owners; (ii) implement minimum typed result and negative fixtures; (iii) run targeted Lean check, #print axioms and assumptions; (iv) run independent reference, if appropriate, compare; (v) update evidence log with source, commit/toolchain, results, open obligations; (vi) gate review, stop if fail. Integration build includes root aggregate import only after dependencies accepted. Public registry changes need allocation/publish approval; historical evidence stays immutable.

Final packet: current commit and clean/dirty status, actual files and theorem names, targeted/full kernel logs, no-axiom audit, gate statuses and source evidence, numerical and physical validation records, reviewer identity/review result, remaining blocked obligations. Do not elevate physical applicability or empirical status based on Lean proof. See VALIDATION_GATES.md and THEOREM_CANDIDATES.md. This ZIP is a plan bundle usable in Cursor or other authorized implementation workflow, not a software release.
