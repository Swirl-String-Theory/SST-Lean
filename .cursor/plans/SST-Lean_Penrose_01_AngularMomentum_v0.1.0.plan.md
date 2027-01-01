---
title: "SST-Lean — Penrose 01: Angular Momentum & Combinatorial Spin"
plan_version: "v0.1.0"
date: "2026-12-26"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
source_commit: "ff8035b5f92c278f7d53431d542390f35c8171e0"
target_repo: "Swirl-String-Theory/SST-Lean"
local_root: 'C:\workspace\projects\SST-Lean'
---

# 0. Cursor execution contract

This is an implementation plan, not implemented Lean code or a new release. Execute one story at a time; stop at every acceptance gate. On opening a future Cursor implementation session, first inspect HEAD, git status, pinned Mathlib/Lean, existing release protocol and the live THEOREM_REGISTRY.json, declaration inventory, gate records and current Canon/Rosetta. Confirm the parent snapshot and dependencies are still valid. Preserve the active release's frozen-parent/decision-gate policy (including RC8/RC9 history where relevant); never rewrite old certificates or allocate a T-number merely because the plan names a candidate. If the current repo differs, produce a reconciliation before coding. No commit, push, publish, theorem allocation, or status promotion without explicit authorization. Use a research namespace and internal story IDs P01-S01 etc.; these are not registry IDs. VERIFY_ONLY is the default until an explicit ALLOCATE_PUBLISH decision.

**Objective:** integrate an independent combinatorial reference for the spin, statistics and measurement sectors of Electron Closure; prove the mathematical correspondences and counterexamples without assuming Ruban-trefoil identity, a target value of hbar, physical spinorial quantization, or the Born rule in the combinatorial definition. No mass, charge, fine-structure or electron-anomaly closure is claimed.

**Source:** R. Penrose, *Angular Momentum: An Approach to Combinatorial Space-Time*, in *Quantum Theory and Beyond*, Cambridge University Press, 1971, pp. 151–180. [Online edition](https://math.ucr.edu/home/baez/penrose/). Uploaded electronic edition, 32 PDF pages, SHA-256 (Secure Hash Algorithm, 256-bit): `bdf1625d531c2175912384a00f956d8786b6c140681b1ebaf24ad2e12b7c9ecd`. All page references below refer to that edition. Paper 02 repeats some results; reuse this implementation rather than fork it. Abbreviations: SST = Swirl-String Theory; CPU = central processing unit; GPU = graphics processing unit; CI = continuous integration; CHSH = Clauser–Horne–Shimony–Holt; KKS = Kirillov–Kostant–Souriau; RC = release candidate.

# 1. Evidence baseline and non-claims

The audit at the pinned commit found these live declarations. Registry metadata was PROOF_DECLARED / CONDITIONAL / NOT_RUN for the relevant families. Reading source is not kernel replay.

| Family | Actual source / reuse | Keep boundary |
|---|---|---|
| T075 | SST/ElectronClosure/SpinorConfigurationSpace.lean; spinorToSO3_double_cover_kernel, spinorRotAxis_holonomy_twoPi_vs_fourPi | Abstract double cover is not a physical carrier lift |
| T076 | SST/ElectronClosure/SpinHalf.lean; spinCasimir_eq_three_quarters_hbar_sq, spinProj_spectrum_and_su2_covariance | spinOp already takes hbar explicitly |
| T077 | SST/ElectronClosure/FermionicExchange.lean; twoSpin_dirac_exchange_identity_and_casimir; twoSpin_singlet_triplet_decomposition_and_SU2_invariance | Spin and exchange statistics are separate |
| T082/T083 | SST/Symplectic/CanonicalPoisson.lean; SST/Symplectic/VortexLiePoisson.lean | Symplectic reduction is not quantization |
| T084 | SST/Relativity/LorentzGroup.lean | Operation geometry, not substrate derivation |
| T090/T091 | Existing Berry holonomy / toroidal modes registry families | Auxiliary holonomy is not an observed phase |
| T092 | SST/Quantum/HilbertStatesBornRule.lean; projectiveBorn_normalized | Born rule is mathematically defined, not derived from fluid |
| T094/T095 | SST/Entanglement/BipartiteStates.lean; SST/Entanglement/BellCHSH.lean; singletCorrelation_eq, classicalCHSH_integral | Use already-proven quantum/classical discrimination |
| T056/T096 | Existing framing/linking and torus-knot classification families | Winding is not a spin-representation label |

**Proof taxonomy:** ORTHODOX = established mathematics/standard quantum referents; DERIVED = consequences of explicit assumptions; SPECULATIVE-RESEARCH-TRACK = SST physical bridge, not yet proved. Registry status must distinguish theorem proof, physical applicability, provenance and empirical execution. An exact finite computation is a mathematical witness, not an experiment.

# 2. Scope and deliverable layout

Suggested new research files (paths are proposals, confirm conventions before implementation):
- `SST/Research/Penrose/SpinLabels.lean`
- `SST/Research/Penrose/NetworkNorm.lean`
- `SST/Research/Penrose/RecouplingProbability.lean`
- `SST/Research/Penrose/SpinReference.lean`
- `SST/Research/Penrose/DirectionGram.lean`
- `SST/Research/Penrose/CarrierBoundary.lean`
- `SST/Research/Penrose/Paper01.lean` (aggregate)
- `Integration/Penrose/paper01_evidence.json` and `paper01_audit.md` (proposed placement, follow repo convention)

No changes to existing theorem statements unless a real defect is proven and explicitly reviewed. Import only needed modules; avoid cycles. If an existing module covers a result, add a reference/adapter and independent witness instead of duplicating it.

Dependency DAG:
```mermaid
flowchart TD
 S01[Registry and source audit] --> S02[Spin labels and combinatorial counts]
 S02 --> S03[Network norms and signs]
 S03 --> S04[Independent probability normalization]
 T077[T076 T077 T092 existing] --> S05[Reference equivalence]
 S04 --> S05
 S02 --> S06[Finite-spin direction limit]
 S06 --> S07[Gram geometry criterion]
 S05 --> S08[Carrier falsification boundary]
 S07 --> S08
 S08 --> S09[Review and evidence]
```

# 3. Stories

All Lean snippets below are candidate signatures/definitions, NOT compiled. Names and Mathlib signatures must be adapted to the pinned toolchain; no proof placeholders or unproved axioms may be merged.

## P01-S01 — frozen source and registry intake (P0)

- Read PDF pp. 1–32, verify figs. 23–24 and displayed norm formula; record page coordinates and hash; keep source read-only.
- Audit theorem declarations and dependencies by exact namespace/name. Record which links are source-verified vs registry descriptions. Re-run existing gates without editing them if the user later authorizes execution.
- Preserve declared, conditional and not-run statuses; determine whether new research modules can be built without registry allocation.
- Output manifest: commit, toolchain, Mathlib revision, source digest, candidate module paths, actual existing declarations.
- Acceptance: no unresolved name collision, missing parent or overwritten registry; unresolved dependencies explicitly BLOCKED.

## P01-S02 — admissible trivalent labels and dimensions (P1, ORTHODOX)

Source pp. 13–18. Use natural doubled spin labels a,b,c. Define admissibility via three triangle inequalities and even sum; use additive witnesses to avoid silently truncated Nat subtraction.

```lean
namespace SST.Penrose
def Admissible (a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ (a+b+c) % 2 = 0

def spinDim (n : ℕ) : ℕ := n + 1
-- Candidate: theorem admissible_iff_strand_counts (a b c : ℕ) :
--   Admissible a b c ↔ ∃ x y z : ℕ,
--     a = x+z ∧ b = x+y ∧ c = y+z
-- Candidate: theorem strand_counts_unique ... : ...
-- Candidate: theorem coupling_dim (a b : ℕ) :
--   ∑ c ∈ admissibleOutputs a b, spinDim c = spinDim a * spinDim b
end SST.Penrose
```
Implementation: explicit finite set c in [0,a+b] satisfying admissibility; prove equivalence with c = |a-b|+2k, 0≤k≤min(a,b). Derive arithmetic sum symbolically. For reverse witness, establish nonnegativity in integers, evenness/divisibility, unique Nat witnesses; alternatively construct by parity cases. No proof by bounded enumeration alone.

Acceptance: symmetry, 0-unit identity, (1,1) gives {0,2}, incompatible parity and triangle examples rejected; exact dimension identity for all a,b, independent Python exact check over a,b=0..19 (400 combinations, previously observed PASS; rerun if implementing). Test (0,0), (0,n), (1,1), (2,3).

## P01-S03 — combinatorial network norm, sign and reduction (P1, ORTHODOX)

Source pp. 16–24. Work with finite labelled trivalent multigraphs with half-edges, incidence, local cyclic order and matching, not embedded knot diagrams. Handle loops and parallel edges explicitly; invalid incidence gives structured error/zero only as defined by source. Define/verify unique connectivity; finite permutations with sign determined by crossings at vertices, not accidental screen crossings. For each strand pairing count closed cycles. Evaluation:

`value(G) = sum_pairings sign(pairing)*(-2)^numberOfLoops / product_edges (n!)`.

Represent exact intermediate arithmetic using integers/rationals; do not assume denominator divides unless proved. Define closed graph value separately from open network norm (take absolute of doubled/glued graph). Prove multiplicativity disjoint unions, invariance under vertex-compatible relabelling; zero if inadmissible vertex, zero-unit contraction where well-defined. Avoid claiming all admissible networks nonzero (paper explicitly gives counterexamples).

The theta/open single vertex norm for counts x,y,z is
`T = (x+y+z+1)! / (x! y! z!)`.
Use independent enumeration for small labels, then prove reduction identity (symmetrizer/permutation cancellation; no hardcoded formula as the only definition).
Candidate endpoints: `closedValue_mul_disjoint`, `norm_relabel_invariant`, `norm_inadmissible_zero`, `thetaNorm_eq_factorial_ratio`, `norm_unit_eq_dim`. Validate normalization convention/sign against PDF figs. 16, 23 and 24. General integrality of all graph evaluations is a separate theorem; if blocked, expose rational carrier and limit claims accordingly.

Acceptance: independently reproduce figure 16 value -6, triangle (1,1,0) theta norm=2, (1,1,2)=6, isolated n-unit norm=n+1; no accidental crossings from drawing influence value. Negative example: graph with valid local labels but zero value. Preserve distinct types for abstract graph vs spatial embedding/framed carrier.

## P01-S04 — probability normalization and source-error witness (P1, ORTHODOX)

For alpha an open state network, beta_c the coupled output, gamma_c the vertex, xi_c the isolated output; under norm(alpha)>0 and norm(gamma_c)>0:
`P_c = norm(beta_c)*norm(xi_c)/(norm(alpha)*norm(gamma_c))`.
Do NOT use the immediately-following expanded expression on electronic p.24: substituting figure 23 yields reciprocal factorial factor. Record both raw expressions, never silently repair source. For independent maximally mixed doubled labels a,b:
`P(c) = (c+1)/((a+1)*(b+1))` on admissible outputs, 0 otherwise.
Derive using separately evaluated graph norms; for general networks normalization requires a completeness/recoupling proof, not a renormalizing definition.

Candidate signatures (illustrative):
```lean
-- def mixedProb (a b c : ℕ) : ℚ := ...
-- theorem mixedProb_nonneg ...
-- theorem mixedProb_sum_one (a b : ℕ) : ...
-- theorem independent_spin_half_probs :
--   mixedProb 1 1 0 = 1/4 ∧ mixedProb 1 1 2 = 3/4 := ...
-- theorem printed_formula_counterexample : ... := ...
```
Explicit witness a=b=1: alpha norm=4; beta norm=gamma norm (2 or 6). Correct ratio gives 1/4 and 3/4; printed expanded formula gives 1 and 27 (sum=28). The electronic edition may contain a transcription error, not necessarily original printed text.

Acceptance: exact rational nonnegativity and normalization; denominator-zero handled explicitly; test disconnected, inadmissible and valid-but-zero networks. No use of T092 Born weights to define network norm or probability.

## P01-S05 — independent recoupling/Born correspondence (P1, DERIVED)

Reuse T076 spin projection, T077 singlet/triplet/Casimir and T092 projectiveBorn_normalized. Build the quantum route from tensor representation V_a ⊗ V_b, normalized maximally mixed density, and orthogonal projectors to allowed total spins. Prove projector ranks = c+1, spectral resolutions complete. For (a,b)=(1,1) first use existing exchange projectors and explicit trace computations. General arbitrary representation coupling may need new representation-theory infrastructure; defer full arbitrary-state equivalence until proved.

- Construct explicit graph-to-Hilbert map on generators; separate phase/sign conventions from norms.
- Prove `penrose_mixedProb_eq_born_rank_ratio`, then restricted general graph correspondence if inner products and recouplings independently validated.
- Never define graph probability using Born weights or the Hilbert projector as graph norm.
- First derive exact probabilities 1/4,3/4; contrast example of a prepared singlet (probability 1 for spin 0). Do not apply mixed distribution to arbitrary pure states.
- If general map not done, record VERIFIED only for limited mathematical case, not full network equivalence.

Acceptance: separate paths computationally and definitionally; no cross-import causing circular definition; verify orthogonal projectors sum to identity; demonstrate incorrect mixed-state probabilities for singlet preparation. Do not equate agreement of two reference formalisms with a physically derived SST spin.

## P01-S06 — finite-spin direction limit (P1, DERIVED)

Source pp. 5–13, with an explicit coherent-spin extension from audit. For N≥1, j=N/2, angular momentum J dimensionless in hbar units, Pauli probe, A=J·σ. Eigenvalues j and -(j+1) on total j±1/2. Orthogonal projector Π+=(A+(j+1)I)/(2j+1). For coherent polarization and probe separated by θ:
`p_N(θ) = (N+2+N*cos θ)/(2*(N+1))`.
Limit p∞=(1+cos θ)/2; exact residual (1-cos θ)/(2*(N+1)) and uniform ≤1/(N+1).

Lean candidates `finiteSpinProb`, `finiteSpinProb_from_projector`, `finiteSpinProb_bounds`, `finiteSpinProb_uniform_error`, `finiteSpinProb_tendsto`. First prove elementary formula/bound over real u∈[-1,1]; then independent higher-spin representation theorem. Keep N=0 out of angle interpretation (no polarization axis), although formula algebraically returns 1. At N=1 and θ=π, p=1/2, not zero. Previous matrix checks N=1,2,3,7,10,20 max error 1.11e-16; rerun on implementation. Use dimensionless quantities, not SST constants to fit curve.

Acceptance: exact endpoints, monotonicity in cos θ, bound sharp at π, genuine limit with certified finite remainder. No declaration that this describes arbitrary Penrose networks.

## P01-S07 — operational Gram matrix obstruction (P1, ORTHODOX)

Define for finite indexed unit vectors v_i in Euclidean R^3: G_ij = <v_i,v_j>. Prove symmetry, diagonal one, positive semidefinite by sum-of-squares, rank≤3 from factorization G=VᵀV. Converse via positive semidefinite spectral decomposition, rank≤3 and diagonal 1; optional second milestone (not needed for necessary test). Exact no-go witness I_4: every pairwise angle looks orthogonal but impossible to realize four independent unit directions in R^3. If finite noisy measured correlations, distinguish exact Gram certificate from uncertainty and estimation. Only interpret probability-derived cosines after direction well-defined gate; Paper 02 supplies ignorance witness.

Candidates `directionGram_psd_diag`, `directionGram_rank_le_three`, `four_orthogonal_directions_impossible`. Use existing T084 geometry utilities if appropriate. Acceptance: explicit valid orthonormal triple, impossible I4, valid tetrahedral Gram (off-diagonal -1/3, rank3), invalid negative-eigenvalue case. No preassigned R^3 as proof that geometry emerges; the theorem is a realizability test.

## P01-S08 — carrier boundary and no-go contracts (P2, SPECULATIVE-RESEARCH-TRACK)

Map to T075–T077/T090/T095/T096. A graph may forget embedding/chirality; a normal frame or integer twist may be chosen at will. Existing double-cover kernel/holonomy theorems do not construct the physical carrier state bundle. Define typed contracts for:
1. physical configuration quotient under relabelling/gauge, independent of target labels;
2. nontrivial spinorial lift plus physically observable relative phase, not merely auxiliary quaternion;
3. action scale and non-circular dimensionful spin operators, plus correct Casimir and commutators;
4. independent representation and coupling rules; two-carrier exchange path/antisymmetry distinct from one-carrier rotation;
5. preparation/readout derived dynamically, reproduce spin and Bell correlations or fail.

Candidate lemmas: `graphEvaluation_factors_through_abstract_graph`, `embedding_information_not_recovered_by_graph_value` (using explicit same abstract graph but different embeddings, no knot invariant claims unless independently certified), `classical_rotation_does_not_select_spinor_lift`. Use T075/T076/T077 existing no-go guards; avoid assuming the odd representation or hbar in the premise and claiming emergence. T095 classical Bell bound holds under its factorization/measurement independence assumptions; do not assert all classical fields violate quantum predictions without checking those assumptions.

A separate Workbench study is REQUIRED for physical closure: canonical Euler Trajectory Generator v0.4.0, Canonical Framework v1.1.2 and Ruban seed when applicable; otherwise record why not applicable. CPU reference vs independently executed GPU Intel Arc or NVIDIA CUDA (Compute Unified Device Architecture), per-backend config/provenance, spatial/temporal convergence separate, fixed physical horizon, controlled preparation/readout, blind targets, raw outputs. No GPU execution for pure Lean theorem obligations; physical lanes NOT_RUN until performed. No new Workbench catalog ID without live catalog/registry check.

Acceptance: all no-go witnesses executable/formal; carrier predicates are open contracts with no axiom-smuggling, named remaining obligations; no promotion of electron spin/statistics or D6 gate merely from reference equivalence.

## P01-S09 — audit and decision gate (P0)

Run the repo's existing locked-toolchain build, targeted build for the new aggregate and full regression suite; follow actual repository commands (discover, don't invent gate scripts). For all new declarations record #print axioms, transitive dependency inventory, no sorry/admit/unsafe proof substitutes, no unexplained project axioms. Record standard foundational axioms explicitly rather than claiming axiom-free. Distinguish kernel verified source vs declared vs empirical evidence. Independent review, Workbench parity and empirical validation remain separate G7–G9 (or current renamed gates). Attach failure logs, exact command versions and SHA-256. Status must default to EXPLORATORY_NOT_CERTIFIED for carrier closure. Stop before registry allocation; propose reuse of existing T families vs new IDs only after review.

# 4. Gate matrix

| Gate | Acceptance |
|---|---|
| P01-G0 | Parent/source hash/registry/toolchain reconciled |
| P01-G1 | Admissibility/dimension proofs and exact witnesses |
| P01-G2 | Norm definition/normalization and sign convention validated; printed error caught |
| P01-G3 | Independent probability routes, limited scope clearly stated |
| P01-G4 | Finite-spin bounds and Gram no-go proof |
| P01-G5 | No physical bridge circularity; explicitly unclosed action scale |
| P01-G6 | Kernel build, axiom audit, import/registry integrity, regression |
| P01-G7 | Independent reviewer record, not self-review |
| P01-G8 | Applicable Workbench parity on executed CPU/GPU lanes |
| P01-G9 | Empirical carrier tests and uncertainty budget, no target leakage |

Current evidence before implementation: P01-G0 source snapshot known, not re-audited on future branch; small numeric witnesses PASS in prior analysis only; new Lean proofs, GPU/Workbench, independent review and empirical NOT_RUN. Gate names are proposal-local, not existing repo IDs.

# 5. Cursor handoff checklist

- [ ] Execute P01-S01 only and report reconciliation.
- [ ] P01-S02 admissibility and dimensions, stop on green.
- [ ] P01-S03–S04 norm and probability validations; avoid expanding arbitrary graph scope prematurely.
- [ ] P01-S05 only after independent routes exist.
- [ ] P01-S06–S07 exact inequalities and constructive counterexamples.
- [ ] P01-S08 physical contract, no claims beyond evidence.
- [ ] P01-S09 record audit and request explicit decision before registry allocation.

# 6. References

```latex
\bibitem{Penrose1971AngularMomentum}
R. Penrose (1971), Angular Momentum: An Approach to
Combinatorial Space-Time, in Quantum Theory and Beyond,
T. Bastin (ed.), Cambridge University Press, pp. 151--180.
\url{https://math.ucr.edu/home/baez/penrose/}

\bibitem{Edmonds1957}
A. R. Edmonds (1957), Angular Momentum in Quantum Mechanics,
Princeton University Press.

\bibitem{Penrose1967TwistorAlgebra}
R. Penrose (1967), Twistor Algebra,
Journal of Mathematical Physics 8, 345--366.
doi:10.1063/1.1705200.
```

Cross-plan dependency: Paper 02 may import DirectionGram and the independent probability layer after acceptance. Do not block Paper 01 on twistor or general relativity proofs; the symplectic correspondence is explicitly deferred to Paper 02.
