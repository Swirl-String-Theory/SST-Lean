---
title: "SST-Lean — Penrose 03: Negative Dimensional Tensors, Binors & Signed Network Evaluation"
plan_version: "v0.2.0"
parent_version: "v0.1.0"
parent_sha256: "8b3a0a32997d04895e8a88b5844724f3e921ae5555aaa9cc8444cac83f3949ca"
date: "2026-12-27"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
source_commit: "ff8035b5f92c278f7d53431d542390f35c8171e0"
target_repo: "Swirl-String-Theory/SST-Lean"
local_root: 'C:\workspace\projects\SST-Lean'
---

# 0. Cursor execution contract and scope

This is a research analysis and implementation plan, not implemented Lean code or a new release. Follow the established Penrose 01/02 plans. Before implementation, inspect HEAD, git status, pinned Lean/Mathlib, actual build commands, current Canon/Rosetta, active release protocol, live theorem registry, gate records and declaration inventory. Reconcile any drift before changing files. Preserve frozen parents and historical certificates (including RC8/RC9 Story 20 and subsequent release decisions where applicable); no commits, push, publication, theorem-ID allocation or status promotion without explicit authorization. Internal P03-Sxx story IDs below are not theorem registry IDs. VERIFY_ONLY remains the default; stop before ALLOCATE_PUBLISH. No automatic implementation of new research families in SST-Workbench.

**v0.2.0:** mandatory Reidemeister and generic Kauffman-bracket tranche (§9); preserve v0.1.0 unchanged. See S04a–S04d and P03-R0–R5.

**Objective:** create an exact, independently evaluable tensor-diagram reference layer for Penrose 01 (spin couplings and graph norms) and the two-component spinor algebra in the electron spin/statistics sector. Prove algebraic invariants, construct explicit negative results, distinguish signed tensor evaluation from positive counts and physical probabilities, and test the interface with SST's continuum carrier without assuming the conclusion. Paper 02's twistor/metric results may reuse a typed spinor-pairing layer; they do not follow from binor algebra alone.

**Source:** Roger Penrose, *Applications of Negative Dimensional Tensors*, in D. J. A. Welsh (ed.), *Combinatorial Mathematics and its Applications*, Academic Press, 1971, pp. 221–244. The uploaded scan has 24 pages (PDF page k = printed page 220+k), SHA-256 (Secure Hash Algorithm, 256-bit) 9ac2c4784c09a78161305c013269f354bfbebc10b8f0508951602e5af05223bd. Scan has no searchable text layer; visually inspected relevant equations and diagrams, with optical character recognition for assisting page reading. Source is read-only. Source details must be rechecked in implementation, especially graphical conventions and the footnote formulas. No claim to have formally proved all of Penrose's classification theorems.

**Previous plans:** SST-Lean_Penrose_01_AngularMomentum_v0.1.0.plan.md and SST-Lean_Penrose_02_QuantumGeometry_v0.1.0.plan.md. Do not fork their definitions or duplicate proofs. If not yet implemented, build the shared typed diagram substrate first, then connect P01's spin-label/norm interface; do not make P01 and P03 import each other's aggregates.

Abbreviations: SST = Swirl-String Theory; ATS = abstract tensor system; CPU = central processing unit; GPU = graphics processing unit; RC = release candidate; DAG = directed acyclic graph; KKS = Kirillov–Kostant–Souriau; SU(2) = special unitary group of degree two; SO(3) = special orthogonal group of degree three; SI = International System of Units; CHSH = Clauser–Horne–Shimony–Holt.

# 1. High-resolution source analysis

| Printed page (PDF) | Actual source content | Lean opportunity / boundary |
|---|---|---|
| 221–224 (1–4) | Abstract labels, addition, outer product, contraction, index substitution; dimension as contracted identity | Typed boundary labels and renaming/contraction, not an ordinary dimension with negative cardinality |
| 225–228 (5–8) | Diagrammatic operations, identity strand, closed loop, permutation sums, normalized symmetrizers and skew-symmetrizers | Matching calculus, permutation algebra, exact trace polynomials, normalization |
| 229–231 (9–11) | Young tableau idempotents, weak regularity, regularity, completeness, rectangular partition relations, Cartesian systems with symmetric invertible pairing | Concrete algebra witnesses first; scoped quotient, general classification deferred |
| 232–233 (12–13) | Special formal dimension -2, three-pairing relation, negative-even/negative-odd distinction | Binor radical and explicit two-component model, not negative-dimensional Euclidean space |
| 233–236 (13–16) | Three-dimensional Levi-Civita tensor contraction, planar cubic graph color count, nonplanar cancellation, face reductions | Positive counting vs signed evaluations; constructive K3,3 and Petersen counterexamples |
| 236–239 (16–19) | Edge crossing state sum at 3 and -2, normalization (-1/4)^(V/2), binor embedding of vector tensor calculus | Independent exact graph solver plus proof of local identities and global restricted equivalence |
| 240–241 (20–21) | Directed circuit sum over vertex choices and alternative alternating-circuit sum | Third/fourth algorithm, parity proof, separate graph types |
| 241–243 (21–23) | Admissible spin networks, n-unit, time-ordering choice, closed norm, probability with factorials | Reconcile P01 normalized vs P03 raw skew-symmetrizers, separate physics |
| 243–244 (23–24) | Suggested polynomial color-count shortcut and angular-momentum recoupling; endnote about circuit-cover polynomial, references | Optional independent polynomial and 6-j route, not a proved theorem merely because suggested |

## 1.1 Negative dimension is a contraction value, not physical dimension

Penrose's dimension parameter is ν = δ^a_a. In ordinary finite-dimensional linear algebra over characteristic zero, trace(I_n)=n≥0. In the formal binor system a closed loop evaluates to ν=-2. A concrete two-dimensional vector-space model is possible with a modified symmetry: underlying V=Q² (or C²), crossing = minus ordinary swap, alternating bilinear form J and inverse C=-J.

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad C=J^{-1}=-J.
$$

The two snake compositions C J = J C = I hold, while the direct cup-cap contraction is

$$
\sum_{i,j=0}^{1} C_{ij}J_{ij}=-2.
$$

For two strands let P flip the two tensor factors, X=-P, and E have components C_ij J_kl. Then

$$
I+X+E=0,\qquad X^2=I,\qquad E^2=-2E.
$$

Also XE=EX=E. This is a concrete realization of the three-pairing relation on the restricted binor generators; it is not a proof of the entire ATS classification. In a modern graded-space interpretation the two basis elements are odd and the symmetry is the signed (Koszul) symmetry. Ordinary trace and formal diagrammatic trace must have different names. The Hermitian Hilbert inner product is separate from the alternating invariant bilinear form.

Another independent route: three formal pairings p1=(12)(34), p2=(13)(24), p3=(14)(23) of four ports. Gluing pairing i to j yields two circles if i=j, one otherwise. Hence

$$
G(\nu)=\begin{pmatrix}\nu^2&\nu&\nu\\\nu&\nu^2&\nu\\\nu&\nu&\nu^2\end{pmatrix},\qquad
G(-2)=\begin{pmatrix}4&-2&-2\\-2&4&-2\\-2&-2&4\end{pmatrix}.
$$

G(-2)(1,1,1)^T=0. Rank=2 over Q; eigenvalues 0,6,6; row sum ν(ν+2). Thus p1+p2+p3 is trace-radical in this finite pairing sector. It is not zero as a free linear combination of distinct pairings. Show it becomes zero in an explicitly defined radical quotient or in the concrete two-component representation with consistent boundary convention. Do not infer a general tensor relation solely from closing with the three pairings if arbitrary additional generators are allowed. The ungraded dimension-3 Gram has diagonal 9/off-diagonal 3 and row sum 15, a constructive contrast.

## 1.2 Spin labels and the sign of a formal trace

With permutation diagrams σ and c(σ) the number of cycles (including fixed points), define normalized symmetrizer S_n and skew-symmetrizer A_n as 1/n! times sums with weights 1 and sgn(σ), respectively. Trace of σ equals ν^c(σ). In characteristic zero:

$$
\operatorname{tr}_{\nu} S_n = \frac{\nu(\nu+1)\cdots(\nu+n-1)}{n!},
\qquad
\operatorname{tr}_{\nu} A_n = \frac{\nu(\nu-1)\cdots(\nu-n+1)}{n!}.
$$

Empty products give 1. Derive by inserting a new point into a cycle or making a new singleton, not by defining trace using these formulas. At ν=-2,

$$
\operatorname{tr}_{-2}A_n=(-1)^n(n+1),
\qquad \operatorname{tr}_{-2}S_n=0\quad(n\ge3).
$$

Under the signed permutation model A_n acts as ordinary symmetrization on V^⊗n, because the two parity signs cancel. Its ordinary image dimension is n+1; the diagrammatic trace carries (-1)^n. Establish the image dimension independently (basis of symmetric tensors with k copies of one basis vector, k=0..n, over characteristic zero). For n=2, A_2 ordinary rank 3; S_2 rank 1. This gives a concrete algebraic bridge to P01 spin label n=2j and to the one- and three-dimensional singlet/triplet reference in T077. Zero formal trace need not imply zero arbitrary linear map; the vanishing S_n in this concrete model has an exterior-power proof for n>2.

The three-dimensional vector carrier is represented by Sym²(V) (over C, spin-1 representation), not by three colors as three quark charges. The invariant bilinear form on this representation and the Hermitian inner product are not interchangeable. Use the existing Pauli matrices as an independent comparison: tr(σ_a σ_b)=2δ_ab, tr(σ_a σ_b σ_c)=2i ε_abc. Define V→Sym²(V) via a checked J-based intertwiner or build an adjoint/traceless-matrix route first. Show covariance, preservation of bilinear/contraction rules, then the antisymmetric trivalent tensor. The sign of each binor vertex and its normalizer (paper p.238: i/(4√2) for the depicted unnormalized object) are fixed by local identities, not fitted to one graph. Closed diagrams can be rational/integer without using √2 in the evaluator. Do not claim a group homomorphism SU(2)→physical fluid configurations merely from this intertwiner.

## 1.3 Planar cubic graphs: independent exact evaluation

For a finite trivalent graph with cyclic order at each vertex and a consistent planar embedding, define

$$
K_{\epsilon}(G)=\sum_{f:E\to\{1,2,3\}}\prod_{v\in V}i\,\epsilon_{f(e_1(v))f(e_2(v))f(e_3(v))}.
$$

The sum is an integer for closed cubic graphs since 3V=2E, V even. Improper edge colorings vanish. For a compatible planar rotation, each proper coloring contributes +1; Penrose gives the sign claim and an alternative face-reduction argument (p.235). Prove the sign rule rather than assume it. For a connected plane cubic graph, labeled face coloring with four colors is four times the labeled Tait edge-coloring count under the usual sphere embedding assumptions (use F2², three nonzero differences). The direct planar coloring theorem does NOT say all planar cubic graphs have K>0 without appropriate bridge conditions; the proof plan does not attempt a new four-color theorem.

For edge-subset A⊆E, replace each edge by two tracks, switch them if e∈A; connect adjacent slots according to vertex cyclic order; C(A) counts resulting circuits. Define

$$
P_G(\nu)=\sum_{A\subseteq E}(-1)^{|A|}\nu^{C(A)}.
$$

In the planar scope Penrose obtains (pp.237–238)

$$
K(G)=P_G(3)=(-4)^{-V/2}P_G(-2).
$$

These are independent algebraic evaluations once the binor conversion is proved. Third algorithm (p.240): choose signs s_v=±1, follow directed darts turning left/right at each vertex, let C'(s) be cycles of the resulting permutation, Y the number of negative signs. Then

$$
K(G)=2^{-V/2}\sum_s(-1)^Y2^{C'(s)}.
$$

The source also gives (-1/2)^(V/2) times the state sum with (-2)^C'. Parity of C' follows from the sign of the dart permutation (flipping a local rotation is an even 3-cycle), and for a planar embedding it agrees with V/2 mod 2 via Euler's formula for faces. Treat isolated vertex-free circles separately. The p.241 alternate undirected black/white circuit sum has normalization (1/2)^(V/2) and loop -2; implement only after transcribing its turn convention and independently checking it. The footnote pp.243–244 suggests a distinct circuit-cover coloring polynomial: do not confuse it with P_G above. Defer proof of the circuit-cover polynomial and Racah 6-j shortcut until foundational results accepted.

Theta example: 2 vertices, 3 parallel edges. P_θ(ν)=ν³−3ν²+2ν. Pθ(3)=6, Pθ(-2)=-24, normalized result 6. Alternative directed sum=(8−2−2+8)/2=6.

**Nonplanar obstruction** (p.235): K3,3 has 12 proper labeled 3-edge-colorings but signed evaluation 0 (six +1, six -1 under tested cyclic order). Petersen graph is uncolorable and signed value 0 for a different reason. Thus a vanishing signed evaluation cannot in general establish absence of legal colorings. A mere drawing with crossed lines does not prove nonplanarity, and the abstract graph, a ribbon rotation system, and an embedded knot are distinct carriers. Proof scope must encode planarity witness, not rely on filename or visual appearance. Avoid promoting K=nonnegative count for arbitrary rotation systems.

## 1.4 Probability normalization resolves a cross-paper convention issue

Paper 03 uses unnormalized skew-symmetrizer U_n=n! A_n on every edge (pp.228, 242–243). Paper 01 uses normalized factors in the diagrammatic evaluation. For a network κ with one such operator per labeled edge, the raw-to-normalized tensor scale is F(κ)=product_e n_e!. A doubled network norm has

$$
N_{\mathrm{raw}}(\kappa)=F(\kappa)^2 N_{\mathrm{norm}}(\kappa),
$$

including open boundary edges, under the explicit identical-copy gluing convention. Prove this from multilinearity and absolute value, not from probability normalization.

At coupling of a,b to c, alpha is original network, beta is network after connecting the coupling vertex, gamma is isolated coupling vertex. Edges a,b are each counted once in beta instead of twice across alpha and gamma. Thus F_beta=F_alpha F_gamma/(a! b!). Paper 03 p.243 gives

$$
p(c)=\frac{N_{\rm raw}(\beta)(c+1)(a!)^2(b!)^2}{N_{\rm raw}(\alpha)N_{\rm raw}(\gamma)}.
$$

Substitution cancels every raw factorial exactly, giving P01's norm-ratio with the normalized isolated c-unit norm c+1. Both denominators must be positive. If different boundary normalization or repeated edge symmetrizers are used, prove adapter first; never mix conventions. P01's previously flagged expanded printed formula remains separately audited; Paper 03 supports the norm-ratio route but is not proof of a historical erratum. The graph probability is not the signed closed graph value, and no general positivity of the abstract diagrammatic form follows.

For independent maximally mixed spin labels a,b, the normalized probabilities are (c+1)/((a+1)(b+1)) on admissible c. For a=b=1 this is 1/4 and 3/4; a=2,b=1 gives 1/3 and 2/3 (nontrivial factorial test); a=2,b=3 gives 1/6,1/3,1/2 for c=1,3,5. Reuse P01 complete proof obligations. Arbitrary prepared singlet differs from the mixed state; no physical Born-rule derivation merely from a finite trace.

## 1.5 What this does and does not provide for SST

ORTHODOX: typed diagrams, invariant pairings, projector algebra, signed evaluation, dimensions, trivalent reference identities; all dimensionless. DERIVED: exact implication of explicit representation assumptions, normalization conversion, graph state-sum equivalence under planar/rotation hypotheses. SPECULATIVE-RESEARCH-TRACK: a physically derived SST carrier from smooth incompressible inviscid unforced Euler flow, with spinorial lift, action, preparation/readout, and exchange rule. Binors establish a mathematical reference, not a model of negative spatial dimension, negative density/energy, antimatter, negative mass, observed charge, physical fermion exchange, or SU(3) gauge theory.

A single closed embedded centerline has degree two as a graph unless artificial vertices/extra data are added; Penrose networks have trivalent couplings and labeled legs. A three-crossing trefoil projection is not a trivalent network, and crossings in a knot diagram are not interactions or contraction vertices. Any reduction from a physical Ruban finite-core field to a spin network must preserve or explicitly account for embedding, chirality, framing, dynamics and boundary labels. A projection that forgets these data cannot reconstruct them. No topological integer or graph sign selects an action unit ħ. T066 already provides a continuous Euler similarity obstruction, and T075/T076/T077 distinguish configuration lift, spin Casimir and exchange. No use of alpha, m_e, ħ, canonical core radius or swirl speed to choose target labels; all P03 core quantities have SI dimension 1. The dimensional constants become relevant only at a separately derived physical action/measurement map, for which provenance is still open.

# 2. Live repository audit and reuse

Current remote main HEAD confirmed at ff8035b5f92c278f7d53431d542390f35c8171e0 on 2026-12-27. Registry schema v3 contains 94 entries (not an assertion that every ID from T001–T097 exists). Current relevant theorem families are PROOF_DECLARED / CONDITIONAL / NOT_RUN in their respective proof/applicability/empirical fields. This is a metadata/source audit, not a kernel replay. The named source declarations in T076, T077 and T096 were inspected at the pinned commit; remaining anchors below come from registry and prior plans and must be source-reconciled during P03-S01.

| Existing family | Reuse / guard |
|---|---|
| T036, T047, T054, T056 | Actual Ruban geometry, passive/active framing, twist and Gauss-linking are separate from typed diagrams |
| T066 | Similarity and absolute scale non-selection; disallow obtaining ħ from a dimensionless diagram |
| T075 | spinorToSO3_double_cover_kernel and configuration lift; carrier still conditional |
| T076 | pauli_hermitian_traceless_det_and_clifford; spinorToSU2_adjoint_matches_T075_spinorToSO3; spinCasimir_eq_three_quarters_hbar_sq; classical_kks_and_SO3_integer_reps_not_spin_half |
| T077 | symProjector, antisymProjector, twoSpin_dirac_exchange_identity_and_casimir; twoSpin_singlet_triplet_decomposition_and_SU2_invariance; physical exchange independent |
| T079/T080 | Joint Electron Closure, blind falsification and non-circularity; no partial-sector promotion |
| T083 | kksQuotientForm_nondegenerate_and_cartan_closed; symplectic structure alone does not choose a quantum representation |
| T084/T090 | Lorentz geometry and Berry/holonomy reference; not consequences of binors |
| T092 | Quantum.projectiveBorn_normalized; independent comparison only |
| T094/T095 | product vs entangled state and classical CHSH assumptions; do not infer entanglement from connected graph alone |
| T096 | torusAlexander_23 and related torus-knot algebra; no identification with Penrose graph polynomial |
| T097 | additive rational boundary charge and non-uniqueness; a three-color count does not derive charge or SU(3) |

Concrete source paths: SST/ElectronClosure/SpinHalf.lean, SST/ElectronClosure/FermionicExchange.lean, SST/Particles/TorusKnotClassification.lean, SST/Particles/MassSpectrumRatios.lean. Registry is THEOREM_REGISTRY.json. Check all names before using exact Lean imports. No new T ID reserved.

# 3. Proposed file layout and dependency graph

Use shared research namespace SST.Penrose. Proposals, not existing paths:

- SST/Research/Penrose/DiagramSyntax.lean — common P01/P03 boundary and gluing
- SST/Research/Penrose/DiagramEvaluation.lean — matching/circuit evaluation, trace, radical
- SST/Research/Penrose/PermutationProjectors.lean
- SST/Research/Penrose/BinorModel.lean
- SST/Research/Penrose/VectorBinorBridge.lean
- SST/Research/Penrose/CubicColoring.lean
- SST/Research/Penrose/CubicStateSums.lean
- SST/Research/Penrose/NetworkNormalization.lean — shared with P01
- SST/Research/Penrose/DiagramCarrierBoundary.lean
- SST/Research/Penrose/Paper03.lean — aggregate, no cycle to Paper01/Paper02 aggregate
- Integration/Penrose/paper03_evidence.json, paper03_audit.md — proposed, follow repository convention.

```mermaid
flowchart TD
  S1[Source and registry intake] --> S2[Typed diagrams]
  S2 --> S3[Trace and permutation projectors]
  S2 --> S4[Four-port radical and binor model]
  S3 --> S5[Spin-1 and Levi-Civita bridge]
  S4 --> S5
  S4 --> S4a[Temperley-Lieb planar matching]
  S4a --> S4b[Reidemeister local soundness]
  S4b --> S4c[Generic bracket and specialization]
  S4c --> S4d[Knot information loss]
  S4d --> S10
  T76[T076 and T077] --> S5
  S2 --> S6[Cubic coloring and planar sign]
  S5 --> S7[Edge state sums]
  S6 --> S7
  S6 --> S8[Directed cycles]
  S7 --> S8
  S3 --> S9[Raw-normalized network adapter]
  P01[Paper 01 shared norm and coupling labels] --> S9
  S5 --> S10[Physical carrier loss-of-information gates]
  S9 --> S10
  P02[Paper 02 twistor and metric boundaries] --> S10
  S8 --> S10
  S10 --> S11[Verify and decision gate]
```

# 4. Implementation stories

All Lean snippets are proposed signatures or definitions, NOT compiled. Exact Mathlib APIs and universe/finite-index choices must be aligned with pinned Lean; no sorry/admit or new unconditional project axioms. Prefer exact finite rational or integer witnesses over tactic-heavy approximate computations. Split general proofs from computable witnesses. Do not define a function by the equality it is meant to prove.

## P03-S01 — frozen source and registry intake (P0)

- Confirm parent SHA, registry count/statuses, active release constraints, tooling, source digest and predecessor plans.
- Transcribe all diagrams used in proof into port lists and wiring tables; record PDF page, printed page, local ordering, orientation, coefficients, raw/normalized projector choice and two-reader verification for ambiguous diagrams.
- Compare P01 names and actual implementation; reuse or produce one shared substrate, no duplicate norm.
- Search current source/imports for preexisting permutation, pairing, spin representation, graph and polynomial utilities. Record exact names and theorem registry coverage.
- Acceptance: source manifest and declaration inventory; no ID allocation, no silent edit to old certified theorem; any unreadable formula marked BLOCKED rather than guessed.

## P03-S02 — typed abstract tensor diagrams (P1, ORTHODOX)

Model labels as finite typed ports, input/output variance; for Cartesian sublanguage, pairings with undirected boundary ports and optional closed loops. Keep directed contractions distinct from undirected cups. Every port used exactly once, loops/parallel edges intentional, explicit finite equivalences for index relabel. For general tensor boxes use fixed signature; compose only type-compatible ports. Tensor product is disjoint union with canonical index embeddings; commutativity uses appropriate relabeling, not equality after untracked reordering. Addition has identical boundary. Composition joins external ports and counts newly closed connected components exactly. Allow empty diagram and zero ports.

Candidate types/endpoints:

```lean
-- structure Pairing (n : ℕ) where
--   partner : Equiv.Perm (Fin n)
--   involutive : Function.Involutive partner
--   fixedPointFree : ∀ i, partner i ≠ i
-- structure Diagram (m n : ℕ) where ...
-- def closePairings (p q : Pairing n) : ℕ := ...
-- def loopEval (ν : ℤ) (p q : Pairing n) : ℤ := ν ^ closePairings p q
-- theorem closePairings_relabel_invariant ... : ...
-- theorem compose_assoc ... : ...
-- theorem tensor_disjoint_eval_mul ... : ...
```

Implement connected components of union of matchings by orbit/equivalence relation or verified finite search, not arbitrary picture crossing count. Parallel matching edges count as one connected component (one circle) after gluing. Validate identity, associativity, relabel invariance, interchange, composition with a cup-cap, 0-boundary scalar, and type-error witnesses. Distinguish diagram equality from equality of evaluation. If abstract full ATS axioms too costly, formally certify restricted matching fragment, label full classification deferred.

## P03-S03 — permutation group algebra, projector trace polynomial and Young witness (P1, ORTHODOX)

For Fin n permutations, use rational group algebra with convolution or finite linear combinations; permutation multiplication convention and composition order explicit. Define raw sym/antisym sums and normalized forms with n! denominator (nonzero in Q). Prove raw squares equal n! times raw; normalized idempotence; symmetric/antisymmetric orthogonality for n≥2 by sign cancellation; n=0,1 equal identity, NOT orthogonal.

```lean
-- def cycleCount (σ : Equiv.Perm (Fin n)) : ℕ := ...
-- def diagramTrace (ν : ℚ) (x : PermAlgebra n) : ℚ := ...
-- theorem rawAlt_sq (n : ℕ) : rawAlt n * rawAlt n = (n.factorial : ℚ) • rawAlt n := ...
-- theorem normAlt_idempotent (n : ℕ) : normAlt n * normAlt n = normAlt n := ...
-- theorem trace_alt_eq_falling_product (ν : ℚ) (n : ℕ) : ... := ...
-- theorem minusTwo_alt_trace (n : ℕ) :
--   diagramTrace (-2) (normAlt n) = (-1 : ℚ)^n * (n+1) := ...
```

Prove cycle insertion bijection (new singleton vs insert after one old point), sign changes appropriately; derive trace recurrence unsigned (ν+n) and signed (ν−n). Use explicit trace linearity, not a formula-based definition. Verify exact n=0..6. At ν=3 recover ordinary symmetric/alternating traces; at ν=-2 do not mistake signed trace for positive rank.

Young shape (2,2), tableau rows (1,3),(2,4): row sym sum R=(1+(13))(1+(24)), column antisym C=(1−(12))(1−(34)). Choose order Y=RC; verify Y²=12Y, hence Y/12 idempotent, 16 nonzero group coefficients. If using CR, show correspondences rather than silently switching. Paper p.229 relates the operator to Riemann tensor symmetries; derive algebraic antisymmetry, pair exchange and first Bianchi identity only after choosing the appropriate output index order/convention. No metric connection or curvature dynamics follow. General Young-tableau classification and irreducibility are separate, deferrable theorems.

Acceptance: formal general trace identities + exact finite Young witness; independent Python enumeration and explicit edge cases.

## P03-S04 — trace radical, concrete binor representation (P1, ORTHODOX)

Four-port pairings form a 3-element basis. Compute Gram by gluing, prove G(ν), kernel at ν=-2 exactly span(1,1,1) over Q, and trivial kernel at ν=3. Explicit free vector v=(1,1,1)≠0. Prove contraction vanishes against all basis vectors, hence all linear combinations. For more general pairing diagrams define radical in each boundary Hom set via all compatible closing tests; prove stable under pre/post-composition and tensor where appropriate via gluing/cyclicity. Only then define a quotient category/diagram semantics with the relation. If general radical-ideal proof blocked, stay with four-port sector and constructive representation below.

Concrete V=Q², J and C as in §1.1. Implement arrays and matrix/tensor composition with cross=-swap. Prove both snakes, closed circle, crossing involution, cup-cap square, compatibility with crossing and the 16-component relation. Check parity conventions and drawing boundary layout before identifying abstract pairings with operators.

```lean
-- def binorCup : Fin 2 → Fin 2 → ℚ := ...
-- def binorCap : Fin 2 → Fin 2 → ℚ := ...
-- theorem binor_snake_left ... : ... := ...
-- theorem binor_loop : ∑ i : Fin 2, ∑ j : Fin 2, binorCup i j * binorCap i j = -2 := ...
-- theorem binor_four_port_relation (i j k l : Fin 2) :
--   (if i=k ∧ j=l then 1 else 0) -
--   (if i=l ∧ j=k then 1 else 0) + binorCup i j * binorCap k l = (0 : ℚ) := ...
-- theorem four_port_relation_not_free_zero : ... := ...
-- theorem ordinary_identity_trace_nonneg (n : ℕ) : 0 ≤ ... := ...
```

Use ordinary duality vs signed symmetry distinctly; ensure any claimed diagram rewrite sound for the concrete evaluation and does not rely on trace degeneracy alone. If proposing a categorical realization use correct graded braiding and odd coordinate parity, not a nonsymmetric arbitrary braiding. Acceptance: exact identities, radical no-go and ordinary trace nonnegative; negative dimension never a Nat or negative physical dimension.

**Required v0.2.0 extension:** execute S04a–S04d in §9 after S04 and before closing S10.

## P03-S05 — symmetric-pair spin-1 / vector-tensor bridge (P1, ORTHODOX/DERIVED)

Use S03/S04: signed permutation action on V^⊗n maps skew symmetrization to ordinary symmetrization. For finite n define binary basis by words Fin n→Fin 2; demonstrate orbit basis indexed by Hamming weight, n+1 dimensions. For n=2, compare A_2 to T077 symProjector (ordinary swap), S_2 to antisymProjector; show complementary ranks 3 vs 1 and explicitly exhibit normalized/Hermitian Hilbert projectors when appropriate. For n≥3 S_n acts as zero (ordinary exterior power of 2D zero). Distinguish two-strand representation from two physical particles.

Reuse T076 pauliX/Y/Z and Clifford theorem. Derive tr(σ_aσ_b), tr(σ_aσ_bσ_c) using concrete matrices/Clifford; define dimensionless adjoint vector basis σ_a, prove invariance under unitary conjugation. Construct explicit Sym² complex pair ↔ traceless matrix isomorphism with J: for symmetric M, M J or convention-adjusted J⁻¹ M is traceless and transforms by conjugation because UᵀJU=J. Derive bilinear pairings and fix sign; do not assume negative diagram trace equals Hermitian norm. Establish ε tensor and delta contraction rules (p.234) and Penrose depicted binor vertex normalizer, with a separate six-port wiring transcription and verification. Use exact Q(i) algebra where possible; isolate √2 in a real/complex field theorem, square factors only when legal, V even.

Candidate endpoints: signedPerm_eq_sign_times_perm, binorAlt_eq_ordinarySym, symmetricBinaryTensor_finrank, binorAltTwo_eq_tripletProjector, binorSymTwo_eq_singletProjector, binorSymAboveTwo_zero, pauliTrace_pair, pauliTrace_triple, symPair_traceless_equiv, symPair_SU2_equivariant, vectorBinor_localRelations. Do not derive spin-statistics from swap sign; compare spin labels/coupling separately.

Acceptance: both representation and diagram routes independently evaluated; one- and three-dimensional sectors verified; arbitrary label n supported or clearly scoped; P01 normalization adapter uses genuine projector not chosen to match target. No new physical ħ input or alteration to existing T076/T077 statements.

## P03-S06 — cubic graphs, Levi-Civita evaluator and planar positivity (P1, ORTHODOX)

Use a finite dart type, fixed-point-free involution α pairing darts into edges, vertex rotation permutation ρ with disjoint 3-cycles. A proper coloring is an edge→Fin 3 map with distinct colors at each vertex; count via Finset or Fintype.card. Handle multi-edges, self-loops (no proper coloring), disconnected components; graph without vertices with circle edges separate. Explicit orientable ribbon/planarity certificate: face orbits, per-component connectivity and Euler characteristic plus checked theorem that combinatorial rotation represents a sphere, or independent planar embedding witness. No reliance on a visualization.

Define signed epsilon tensor independent of coloring count; show nonproper assignments contribute zero and proper assignments ±1 by V even. Planar sign proof route: decompose edges colored 1 and 2 into disjoint even cycles; orient cycles. Product of ε signs around each 2m cycle is (-1)^m times sign given by parity of third-edge endpoints lying on one side. In planar embedding the side parity is even: internal complete other two-color cycles have even vertex counts and third-color edges contribute paired endpoints, with boundary attachments appropriately counted. Then product over cycles=(-1)^(V/2), canceled by i^V. Make Jordan separation/combinatorial cut proof explicit; include digons and nested cycles. If planarity/cut lemma beyond current Mathlib, use source p.235's local face reductions with certified planar reduction trace, prove on that restricted class rather than all cubic graphs. Empty and disconnected cases use component multiplicativity.

```lean
-- def properEdgeColor (G : CubicRotationGraph) (f : G.Edge → Fin 3) : Prop := ...
-- def colorCount (G : CubicRotationGraph) : ℕ := ...
-- def epsilonValue (G : CubicRotationGraph) : ℤ := ...
-- theorem epsilonValue_eq_colorCount_of_planar
--   (G : CubicRotationGraph) (h : CompatiblePlanarEmbedding G) :
--   epsilonValue G = (colorCount G : ℤ) := ...
-- theorem k33_count_and_cancellation :
--   colorCount K33 = 12 ∧ epsilonValue K33 = 0 := ...
-- theorem petersen_no_proper_coloring : colorCount Petersen = 0 := ...
```

Define concrete K3,3 as six vertices, edges between two sets of three; fix cyclic rotations. Prove K3,3 color count 12 (exact exhaustive witness or 3x3 Latin squares) and signed contributions cancel in pairs by swapping two vertices in one part; Petersen count zero via exhaustive checker with proof or perfect matching argument. Note K3,3 has zero evaluation independent of changing vertex cyclic orders (global sign changes cannot change zero). No implication from K=0 to graph invalidity outside planarity. Optional: face 4-color / edge 3-color bijection with a base-face color, F₂² difference on dual edges; require path independence on sphere, non-bridge preconditions where necessary. Do not claim four-color theorem proof.

Acceptance: theta 6, K4 6, prism 6, cube 24; bridge/no-color control; K3,3 12 vs 0; Petersen 0 vs 0; exact planar witness checked, unsupported arbitrary planarity theorem explicitly UNRESOLVED. Color labelling counts global permutations distinctly.

## P03-S07 — two edge-subset state sums and cancellation (P1, DERIVED)

Represent doubled tracks by dart × Bool, corner links at cyclic successors, edge gluing as two-track crossing or straight links. Define circuit count via finite equivalence classes of two involutions/adjacency. For all subsets A of edge set compute a polynomial of ν, not a particular numeric result. A straight edge pairs opposite local track indices under the chosen cyclic convention; crossed edge pairs equal; verify against planar theta and local diagrams. Use integer polynomial or coefficient table; never evaluate via floating point.

Prove P_G(3)=epsilonValue and P_G(-2)=(-4)^(V/2)*epsilonValue in compatible planar scope using source's vertex triangle expansion and edge two-vertex contraction, plus S05 binor conversion and all local tensor identities. Explicitly show V even so (-4)^(V/2) integer; prefer multiplication identity over division; derive integrality from identity. Require unnormalized skew projector vs normalized projector factors; trace norm signs fixed before using equivalence.

```lean
-- def edgeStatePolynomial (G : CubicRotationGraph) : ℤ[X] := ...
-- theorem theta_statePolynomial : edgeStatePolynomial theta = X^3 - 3*X^2 + 2*X := ...
-- theorem edgeState_eval_three (G : CubicRotationGraph) (h : CompatiblePlanarEmbedding G) :
--   (edgeStatePolynomial G).eval 3 = epsilonValue G := ...
-- theorem edgeState_eval_minus_two (G : CubicRotationGraph) (h : CompatiblePlanarEmbedding G) :
--   (edgeStatePolynomial G).eval (-2) = (-4 : ℤ)^(G.vertexCount / 2) * epsilonValue G := ...
```

Measure cancellation ratio Cν=Σ_A |ν^C(A)|/|P_G(ν)| only for nonzero polynomial evaluation, distinguish exact cancellation from numeric conditioning. General inequality that -2 always reduces cancellation is NOT established by the few examples; do not claim performance bound. Naive state space 2^E for both edge solvers. Optimize only after correctness. Graph polynomial P_G is not Alexander polynomial or a knot invariant.

Acceptance: independent edge-color enumeration, epsilon contraction and two edge-sum evaluations agree in planar fixtures; exact terms preserved; zeros and undefined ratio recorded. Any local relation that cannot be proved blocks general equivalence, not the finite checks.

## P03-S08 — vertex directed states / parity proof (P2, DERIVED)

Use explicit dart permutation next_s=ρ_s ∘ α (each vertex chooses ρ or ρ⁻¹). Define c' by cycle count, Y by negative choices. Switching one vertex composes next with a 3-cycle so permutation sign, hence c' parity, invariant. For all-positive rotation c'=face count; prove c'≡V/2 mod2 for sphere components by 3V=2E and V−E+F=2 per connected component. Thus two forms of p.240 sum agree; handle disconnected and loop-only components explicitly. Show equality to state sum K via S05/S07 local binor vertex expansion (p.239 relation unnormalized three skew bars = 4 times difference of two strand routings). Exact directed sum uses 2^V terms; this is fewer states than 2^E but not a complexity guarantee for whole solver.

Candidate endpoints: directedStep_perm, directedCycle_parity_invariant, planar_face_count_parity, directedState_sum_equiv_signed, directedState_eq_epsilon, theta_directed_state. The alternating black/white undirected sum p.241 and footnote polynomial pp.243–244 are optional followups, not required for initial tranche. Define them independently if requested; check p.241 sign/normalizer and p.244 circuit cover counting exactly, don't interpret a claim about a polynomial at ν=-2 as physical negative-color counting.

Acceptance: directed states match exact planar fixtures; parity proof for whole class, equality only on proved scope; cross-check independent solver and do not infer nonplanar graph positivity.

## P03-S09 — P01/P03 norm normalization adapter (P1, DERIVED)

Critical integration milestone; may run after S03/S04 and P01 norm substrate without waiting for S07/S08. Define raw edge operator U_n and normalized A_n; evaluate same typed network with exactly one designated operator per edge. Derive F product and doubled norm scaling as in §1.4. Boundary gluing may compose two projectors; verify normalized idempotence, raw multiplication factor n!, record simplification without losing factors. Explicitly count open edges a,b once after gluing; keep raw norm and closed signed evaluation distinct.

```lean
-- def edgeFactorialProduct (κ : SpinNetwork) : ℕ := ...
-- theorem rawEval_eq_scaledNormEval (κ : SpinNetwork) : ... := ...
-- theorem rawDoubleNorm_eq_factor_sq (κ : SpinNetwork) :
--   rawDoubleNorm κ = (edgeFactorialProduct κ : ℚ)^2 * normalizedDoubleNorm κ := ...
-- theorem coupling_edgeFactor_identity ... :
--   F β * a.factorial * b.factorial = F α * F γ := ...
-- theorem rawProbability_eq_P01_normalizedProbability
--   ... (hα : 0 < normalizedDoubleNorm α) (hγ : 0 < normalizedDoubleNorm γ) : ... := ...
```

P01 uses admissible (a,b,c), nonzero norms, rank-ratio and independent quantum route. Reuse rather than duplicate. Confirm a=b=1 control, a=2,b=1 nontrivial factorial example, a=2,b=3 independent spin reference, invalid triple and zero-norm rejection. Test that treating raw as normalized gives wrong probability for a>1 or b>1. Preserve P01 electronic p.24 discrepancy ledger and source provenance; no retroactive edit without user approval.

Acceptance: exact symbolic cancellation of all factorials on contract, numerical rational examples sum to one, denominator-zero failure, general probability normalization/recoupling theorem not claimed until P01 completeness proof exists. Construct explicit unphysical misuse witness; source does not derive Born rule from fluid.

## P03-S10 — physical carrier bridge and falsification boundary (P2, SPECULATIVE-RESEARCH-TRACK)

Use T036/T047/T054/T056/T066/T075–T077/T079/T080/T083/T090/T092/T094–T097. Define separate typed objects: embedded finite-core fluid state with framing, abstract labeled graph, ribbon rotation system, normalized spinor carrier, operational preparation/readout, and explicit reduction relation. It must not be a definition which sets n=1 because electron has spin half. Construct no-go examples:
- same abstract incidence under relabeling but distinct geometric realizations (e.g. differing edge lengths or embeddings); diagram evaluation unchanged by factorization, so cannot reconstruct metric/embedding data. If claiming differing knot chirality from a specific projection, certify the knots independently; do not assert all diagrams forget chirality.
- signed trace -2 coexists with ordinary dimension 2; no inference to negative physical mass/energy/density.
- graph swap sign and physical exchange sign distinct: T077 triplet counterexample with spin-half single-carrier Casimir but symmetric pair; no antisymmetry from one-carrier rotation.
- same combinatorial weights under rescaling of a physical configuration; T066's Euler similarity prevents dimensionless algebra alone selecting an action scale.
- color count 3 is a count of allowed colors, not SU(3), electric charge, or hyperbolic knot labels; T097 charge nonuniqueness guard.
- graph connectivity is not an entanglement witness without state/readout; use T094 determinant/product and T095 CHSH assumptions.

Required physical bridge contracts:
1. independently derive/justify carrier state space and quotient/gauge equivalence from smooth incompressible inviscid Euler and finite-core degrees of freedom;
2. construct physical spinorial lift, identify measurable relative phase/holonomy and representation without inserting spin target;
3. derive dimensionful action from independent inputs and prove correct spin commutators/Casimir with SI units, compare ħ only after freeze;
4. prove graph coupling/readout laws preserve appropriate probabilities and conservation, including independent preparations;
5. independently derive physical two-carrier exchange and statistics; do not use abstract Koszul sign as physical exchange premise;
6. independently validate spin, statistics and associated magnetic moment, charge and mass on one frozen parameter tuple in T079. No partial D6 result promotes D9 joint closure.

If user later authorizes a Workbench study: inspect live catalog_index.json and family_hierarchy.json; no new family ID guessed. Use Euler Trajectory Generator v0.4.0, Canonical Framework v1.1.2 and Ruban trefoil seed for applicable trefoil dynamics; record when a pure graph calculation makes those irrelevant. Compare ideal and Ruban embedding only as controlled geometries with provenance, not as identical carriers. Physical hypothesis preregistered and blind to α, m_e, electron spin labels and target ħ; freeze graph extraction rule and physical normalization before reveal. Independent CPU Python/C++ reference and actually executed GPU Intel Arc or NVIDIA CUDA (Compute Unified Device Architecture), per-backend seed, configuration, commands, results, spatial/temporal convergence separately, fixed physical horizon, conservation/perturbation, raw intermediates, uncertainty and falsification ledger. Never claim backend PASS without run. Pure Lean proof and exact diagram witnesses require no GPU; their physical validation is NOT_RUN.

Acceptance: named obligations, evidence ledger, explicit no-go witness proofs, not a new physics claim. No closure until all applicable gates actually pass.

## P03-S11 — verification and release decision (P0)

Discover actual Lean build/test commands; first targeted build, then aggregate and full regression. For every endpoint collect #print axioms, transitive dependency inventory, foundational assumptions, proof and provenance status. No sorry/admit/unsafe assumed theorem, no opaque assertion that supplies an unproved conclusion. Keep code declarations separate from computational witnesses and experimental evidence. Confirm frozen-parent statements/registry unchanged. Log commands, versions, hashes, expected and actual output, failures, exclusions and independent reviewer status. Reuse existing G7 (independent review), G8 (Workbench parity), G9 (empirical validation) rather than reporting them as passed from mathematical examples. If a parent dependency is BLOCKED, stop dependent story, do not axiomatize theorem to advance. Stop before ALLOCATE_PUBLISH.

# 5. Exact numerical / combinatorial checks performed in this analysis

Scratch Python independent enumerations used integer/rational arithmetic (not floating point for outcomes), per-graph explicit edge lists and cyclic rotations. Coordinates were used only to establish fixture rotations, not evaluation; general planarity proof is NOT_RUN. Color count is backtracking over edge assignments with distinct incident colors; signed value separately accumulates Levi-Civita signs. Edge sums use union-find of doubled tracks; directed sums use permutation cycles. These are exploratory exact checks, not Lean kernel proof or physical validation.

| Graph | V | E | Proper colors | Signed ε value | P(3) | P(-2)/(-4)^(V/2) | Directed sum |
|---|---:|---:|---:|---:|---:|---:|---:|
| theta (planar rotation) | 2 | 3 | 6 | 6 | 6 | 6 | 6 |
| K4 (planar rotation) | 4 | 6 | 6 | 6 | 6 | 6 | 6 |
| triangular prism (planar rotation) | 6 | 9 | 6 | 6 | 6 | 6 | 6 |
| cube (planar rotation) | 8 | 12 | 24 | 24 | 24 | 24 | 24 |
| K3,3 (one rotation, nonplanar) | 6 | 9 | 12 | 0 | 0 | 0 | 0 |
| Petersen (one rotation, nonplanar) | 10 | 15 | 0 | 0 | 0 | 0 | 0 |

Nonplanar state-sum matches above are fixture observations only, not a general equality theorem. Proper K3,3 terms: 6 positive, 6 negative. Theta coefficient table {3:1,2:-3,1:2}. Cancellation ratio for nonzero P:

| Graph | C3 | C-2 |
|---|---:|---:|
| theta | 11 | 7/6 |
| K4 | 101 | 5/2 |
| triangular prism | 971 | 11/2 |
| cube | 2139 | 23/8 |

Additional exact checks:
- G(3) row sums 15, G(-2) row sums 0.
- Cup/cap both snake identities, loop -2, all 16 components of id+cross+cupcap=0.
- Sym/antisym trace over all n! permutations for n=0..6: S_n = [1,-2,1,0,0,0,0]; A_n = [1,-2,3,-4,5,-6,7].
- Young (2,2) Y=RC: 16 nonzero terms, convolution Y²=12Y exactly.
- Paper 03 raw factorial convention reconciles Paper 01 ratio on (a,b)=(1,1),(2,1),(2,3): [1/4,3/4], [1/3,2/3], [1/6,1/3,1/2]. This is arithmetic validation under the stated norm-scaling relation, not an independently proven general network normalization theorem.

Reproduce in implementation via a committed test/evidence fixture with exact full edge/rotation tables and separate implementations. Minimal tables: theta edges (0,1)×3, rotations of darts [[0,2,4],[1,5,3]] (edge i has darts 2i and 2i+1). K3,3 edges lexicographic (i,j), i=0..2,j=3..5, vertex rotations in ascending dart order; Petersen vertices outer i=0..4, inner i+5, edges outer (i,i+1 mod 5), inner (i+5,5+(i+2 mod 5)), spokes (i,i+5), rotations ascending dart order. For K4 edges lexicographic all pairs, rotation derived by counterclockwise cyclic ordering of positions (0,0),(2,0),(1,2),(1,0.6); cube/prism use explicit planar nested square/triangle embeddings. The actual ordered edge and rotation tables used by the scratch checks follow, so the state sums can be reproduced without floating coordinates. Edges listed in order; dart 2e is at the first endpoint, dart 2e+1 at the second, rotations indexed by vertex.

```text
K4 edges: [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
K4 rho: [[0,4,2],[6,8,1],[3,10,7],[5,9,11]]
prism edges: [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
prism rho: [[0,12,5],[2,14,1],[4,16,3],[13,6,11],[15,8,7],[10,9,17]]
cube edges: [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(1,5),(2,6),(3,7)]
cube rho: [[0,16,7],[2,18,1],[20,3,4],[6,22,5],[17,8,15],[19,10,9],[11,21,12],[14,13,23]]
K3,3 rho: [[0,2,4],[6,8,10],[12,14,16],[1,7,13],[3,9,15],[5,11,17]]
Petersen rho: [[0,9,20],[1,2,22],[3,4,24],[5,6,26],[7,8,28],[10,17,21],[12,19,23],[11,14,25],[13,16,27],[15,18,29]]
```

The current scratch color-count and signed epsilon totals share the same backtracking enumeration; they are two different weights on one assignment stream, not two independently implemented enumerators. The doubled-edge and directed-dart algorithms are separate. A later validation should retain separate brute-force or independently written epsilon enumeration for small graphs, with checked fixture data. Exact values dimensionless; no SST constants applicable to pure diagram algebra.

# 6. Validation matrix and sequencing

| Gate | Acceptance |
|---|---|
| P03-G0 | Source digest, HEAD, registry, parent plans, sign/layout transcription and dependency reconciliation |
| P03-G1 | Typed diagrams, closure/circuit semantics, associative wiring and relabel invariants |
| P03-G2 | Projector algebra and trace polynomial proofs; Young witness; binor radical and representation |
| P03-G3 | Symmetric-pair vector/Pauli bridge, local contraction proofs, no physical promotion |
| P03-G4 | Planar coloring sign proof or explicit restricted certified class; K3,3 and Petersen counterexamples |
| P03-G5 | Edge and directed state-sum identities on proved scope, independent exact cases, raw/normalized P01 adapter |
| P03-G6 | Lean targeted and full build, axioms/dependency audit, reproducible witness fixtures, immutable prior evidence |
| P03-G7 | Independent reviewer actually signs scope and transitive assumption audit |
| P03-G8 | Applicable Workbench parity with actual independent CPU/GPU runs; pure algebra N/A |
| P03-G9 | Physical readout/closure validation with independently derived scales; NOT_RUN until evidence |

Recommended sequence: S01 → S02–S04 (one small tranche); S09 early if P01 norm prerequisites ready; S05–S06 after foundational review; S07–S08 only after proof of local relations and planarity scope; S10 open physical contracts; S11 verification and allocation decision. Optional later: abstract regular Cartesian system classification, general Young diagrams, alternating circuits, circuit-cover polynomial and exact recoupling 6-j identities. Do not attempt them as an implicit batch.

Current status: SOURCE_INSPECTED; EXACT_FIXTURES_CHECKED (scoped exploratory Python); LEAN_NOT_RUN; PHYSICAL_APPLICABILITY_UNRESOLVED; EMPIRICAL_NOT_RUN. No gate changed in repository. Prior theorem-family cross-references are reuse candidates, not certificates of P03. The strongest immediate contribution is a provenance-clean, independently calculable spinor/tensor reference plus explicit counterexamples and a cross-paper normalization theorem.

# 7. Bibliography (copy-ready LaTeX)

```latex
\bibitem{Penrose1971NegativeDimensionalTensors}
R. Penrose (1971), Applications of Negative Dimensional Tensors,
in Combinatorial Mathematics and its Applications,
D. J. A. Welsh (ed.), Academic Press, pp. 221--244.
% Uploaded 24-page scan; SHA-256 recorded in this plan.

\bibitem{Penrose1971AngularMomentum}
R. Penrose (1971), Angular Momentum: An Approach to
Combinatorial Space-Time, in Quantum Theory and Beyond,
T. Bastin (ed.), Cambridge University Press, pp. 151--180.
\url{https://math.ucr.edu/home/baez/penrose/}

\bibitem{Penrose1972QuantumGeometry}
R. Penrose (1972), On the Nature of Quantum Geometry,
in Magic Without Magic: John Archibald Wheeler,
J. R. Klauder (ed.), W. H. Freeman, pp. 333--354.

\bibitem{Aitken1958}
A. C. Aitken (1958), Determinants and Matrices,
Oliver and Boyd, Edinburgh.

\bibitem{Rutherford1948}
D. E. Rutherford (1948), Substitutional Analysis,
Edinburgh University Press.

\bibitem{vonNeumann1936RegularRings}
J. von Neumann (1936), On Regular Rings,
Proceedings of the National Academy of Sciences 22, 707--713.
doi:10.1073/pnas.22.12.707.
```

# 8. Handoff

- [ ] Verify source and current registry; no new T numbers.
- [ ] Shared typed diagram substrate, spinor representation, exact radical and projector dimension.
- [ ] Cross-paper probability normalization (including nontrivial factorials).
- [ ] Planar sign proof and independently evaluated state sums.
- [ ] Explicit nonplanar, negative-dimension and carrier counterexamples.
- [ ] Verify-only build, evidence and independent review plan.
- [ ] Keep physical Electron Closure unpromoted; stop for explicit allocation decision.

Paper 03 is a proposed mathematical infrastructure tranche, not approval to implement further papers or all future extensions. The mandatory v0.2.0 Reidemeister addendum below must be integrated; Paper 04 is analyzed separately.

# 9. v0.2.0 update — Reidemeister, skein and faithful knot information

**Status:** ORTHODOX / DERIVED mathematical bridge; exact scratch checks below; Lean NOT_RUN; physical applicability UNRESOLVED. This addendum is required for P03, not an optional future paper. It supersedes any earlier handoff that omitted Reidemeister coverage. Frozen v0.1.0 SHA-256: 8b3a0a32997d04895e8a88b5844724f3e921ae5555aaa9cc8444cac83f3949ca. The new stories P03-S04a–S04d are internal story IDs, not registry allocations. Reuse S02 and S04, and route results into S10/S11. Repository remains untouched.

## 9.1 Three objects, three equivalences

Distinguish (i) typed contraction/pairing diagrams, (ii) link/tangle diagrams with explicit over/under crossings, (iii) framed embedded swirl-strings in three-dimensional space. Reidemeister equivalence is ambient isotopy for **unframed** links; regular isotopy omits RI. Framed isotopy must track ribbon twist or equivalent framing, and RI on an unframed projection is not a license to discard physical twist. Crossing changes and reconnection are not Reidemeister moves; neither is the skein expansion an actual geometric move. A color network with trivalent vertices is not a link; do not extend results to it without a separate vertex calculus.

In the signed two-component model let I be the parallel strands, X=-P the signed swap, E the cup-cap (P03 §1.1 uses cup C=-J, cap J). The local relation is I+X+E=0. The loop value is δ=-2. With U_i=E on adjacent strands and identity elsewhere, the Temperley–Lieb relations are

$$
U_i^2=\delta U_i,\qquad U_iU_{i+1}U_i=U_i,\qquad U_{i+1}U_iU_{i+1}=U_{i+1},\qquad U_iU_j=U_jU_i\quad(|i-j|>1).
$$

The first follows from closing a cup and cap; the second and third follow from the snake identities; the fourth from disjoint tensor factors. These are relations in planar matching diagrams with loop removal, and hold in the concrete representation. Do not equate the free diagram vector space, the quotient and its representation; faithfulness is not assumed.

### Generic Kauffman bracket before specialization

Use Laurent polynomials R=Z[A,A^{-1}] (A a formal invertible indeterminate); δ(A)=-A²-A^{-2}. Build the planar matching algebra with gluing and one δ per closed loop. Its identity and cup-cap generators are denoted I,U. Positive and negative crossing conventions:

$$
B_i^+=A I+A^{-1}U_i,\qquad B_i^-=A^{-1}I+A U_i.
$$

Product is stacking with an explicit convention. The diagram evaluation of the empty link is 1 and a circle is δ; this is the *unnormalized* multiplicative bracket, unlike the usual Kauffman bracket with unknot 1. In a ring with A a unit,

$$
B_i^+B_i^-=I+(A^2+A^{-2}+\delta)U_i=I.
$$

The difference of the positive three-braid products has coefficient

$$
B_i^+B_{i+1}^+B_i^+-B_{i+1}^+B_i^+B_{i+1}^+
=(A+A^{-1}\delta+A^{-3})(U_i-U_{i+1})=0.
$$

Derive the inverse and mixed crossing variants using the braid group identities, and rotated/cup-cap variants via sound planar duality; do not call the positive braid relation alone a complete proof of all diagrammatic RIII moves. RI curl multipliers are -A³ and -A^{-3} (identify which curl with positive crossing by explicit diagram convention). For an oriented nonempty link with writhe w(D), the usual normalized polynomial can be written

$$
F_D(A)=(-A^3)^{-w(D)}\,\langle D\rangle_{\mathrm{mult}}/\delta(A).
$$

Define the normalized bracket by its own loop-count-minus-one state sum for nonempty link diagrams to avoid illegal division at δ=0 or treating δ as a Laurent unit. Prove multiplication by δ gives the unnormalized version. Then prove ambient-isotopy invariance of F, with only A inverted. Under mirror A→A^{-1}, writhe changes sign. No Jones polynomial completeness claim.

At A=-1, δ=-2 and B_i^+=B_i^-=-I-U_i=X_i in the binor representation. Both curl multipliers become +1. Thus the local scalar/linear evaluator respects RI, RII, RIII (with all variants verified) but **also identifies a crossing switch**. The first three are isotopy preserving; the last is not. Necessity of distinguishing geometric equality from evaluator equality is the principal new negative theorem.

For an unframed closed link D with c(D) components and no labels/vertices, the specialized multiplicative bracket is (-2)^c(D): crossing-switch invariance, then descending diagram unlinking by crossing switches, then isotopy invariance and disjoint circles. For conventional normalized bracket it is (-2)^(c(D)-1) when c≥1. At c=0 use multiplicative convention 1. A direct alternative uses signed permutation contractions; prove the reduction from an arbitrary diagram with caps/cups, not just braid closures, or certify the braid-closure scope first. Because crossing switches may change topology, neither this equality nor equality of the generic Jones polynomial proves isotopy. The specialized invariant has no chirality sensitivity and cannot distinguish even an unknot from a trefoil.

## 9.2 Exact witnesses and independent checks

Use braid closure of two strands, σ^k; positive generator B=A I+A^{-1}U. Closure functional tr(I)=δ², tr(U)=δ. For σ^k with k positive or negative, compute coefficients (u,v) of I,U by finite multiplication (u,v)*(a,b)=(ua,ub+va+δvb). Closure evaluation is uδ²+vδ. Writhe k with the chosen positive convention. The normalized polynomial below uses unknot 1; mirror k↦-k.

| k | Topological closure | Multiplicative value at A=-1 | Normalized F(A) |
|---:|---|---:|---|
| 0 | two-component unlink | 4 | -A²-A⁻² |
| ±1 | unknot | -2 | 1 |
| +2 | Hopf link | 4 | -A⁻²-A⁻¹⁰ |
| -2 | mirrored Hopf | 4 | -A²-A¹⁰ |
| +3 | trefoil | -2 | A⁻⁴+A⁻¹²-A⁻¹⁶ |
| -3 | mirror trefoil | -2 | A⁴+A¹²-A¹⁶ |

Exact scratch checks executed using SymPy integer matrices and symbolic Laurent algebra:
- X=-P=−I−E (all 16 entries); n=3 E₁E₂E₁=E₁ and E₂E₁E₂=E₂; X₁X₂X₁=X₂X₁X₂ (all 64 entries).
- Both curl contractions, (cap⊗I)(I⊗X)(cup⊗I) and (I⊗cap)(X⊗I)(I⊗cup), equal I.
- Laurent closure computation k=-3..3 produced every table row exactly (normalization after exact cancellation); this is ONE symbolic evaluator, not an independent generic state-sum implementation. Reproduce in Lean and compare against an independently enumerated smoothing state sum for each fixture. For n=2 strand closures at A=-1, parity k gives component count as gcd(2,|k|), with gcd(2,0)=2.
- Generic normalized trefoil F differs as a Laurent polynomial from 1 and from its mirror; at A=-1 all single-component rows are equal. Hopf versus unlink generic F also differs but same A=-1 value.
- Use T096 integral Alexander polynomial as an independent knot obstruction, subject to checking exact definition and normalization. For handedness use generic bracket witness (or other chirality-sensitive invariant), not ordinary Alexander polynomial alone. T096 does not establish Jones completeness.

No physical units or canonical constants apply to these dimensionless tests. No Lean compilation or physical validation has occurred.

## 9.3 Required implementation tranche

Proposed modules in existing shared tree (not new independent graph hierarchy):

- SST/Research/Penrose/TemperleyLieb.lean — planar matching algebra over loop weight, typed composition/interchange; abstract vs concrete model distinction.
- SST/Research/Penrose/KauffmanBracket.lean — signed crossings, Laurent state sum, writhe normalization, mirror and specialization.
- SST/Research/Penrose/Reidemeister.lean — explicit move certificates, local algebra and closure invariance; use a typed tangle syntax and contexts, not an equality-by-definition relation.
- SST/Research/Penrose/KnotInformationLoss.lean — switch invariance, exact nonfaithfulness witnesses and optional general collapse theorem.
- Extend Paper03 aggregate and evidence ledger; no separate release or registry family assumed.

### P03-S04a — Planar matchings and Temperley–Lieb (P1, ORTHODOX)

Dependencies S02/S04. Define planar noncrossing matching basis independently, introduce loop exponent under gluing and prove composition/tensor associativity. Work over an arbitrary commutative ring with chosen δ; prove U_i identities with admissible adjacent indices. Prove map to the signed binor tensor model at δ=-2; handle boundary arity and all snakes. Candidate signatures (schematic, not compiled):

```lean
-- def TL (R : Type*) [CommRing R] (δ : R) (n : ℕ) := ...
-- def TL.U (i : Fin (n-1)) : TL R δ n := ...
-- theorem tl_sq (i : Fin (n-1)) : U i * U i = δ • U i := ...
-- theorem tl_adjacent_left ... : U i * U j * U i = U i := ...
-- theorem tl_adjacent_right ... : U j * U i * U j = U j := ...
-- theorem tl_distant_commute ... (h : 1 < dist i j) : ... := ...
-- theorem binor_rep_preserves_comp ... : ... := ...
```

Acceptance: derive from wiring; exact n=0..4, including n<2 empty generator type; independent concrete 2D and planar-matching evaluators; no assumption of generic representation faithfulness.

### P03-S04b — Reidemeister local soundness (P1, ORTHODOX)

Dependencies S04a. Encode signed tangle generators (cross, cup, cap, identity); establish planar moves as typed local replacements in contexts. Generic coefficients require A a unit, δ=-A²-A⁻². Prove B⁺B⁻=I and B⁻B⁺=I, braid and inverse/mixed variants; RI both curls, then A=-1 specializes to identity. Check rotations and orientation/cup-cap variants through typed bending and locality. A full embedded-link theorem requires a verified diagram correspondence or a clearly scoped cited theorem; do not claim formal ambient-isotopy equivalence of arbitrary 3D embeddings from local matrix equality.

```lean
-- theorem reidemeisterII_pos_neg ... : Bpos i * Bneg i = 1 := ...
-- theorem reidemeisterII_neg_pos ... : Bneg i * Bpos i = 1 := ...
-- theorem reidemeisterIII_braid ... : ... := ...
-- theorem curl_pos_factor ... : eval (curlPos ...) = (-A^3) • ... := ...
-- theorem curl_neg_factor ... : eval (curlNeg ...) = (-A^(-3)) • ... := ...
-- theorem binor_all_local_R_moves_sound ... (h : RMove d e) :
--   binorEval d = binorEval e := ...
```

Actual Lean exponent types must be Int/group powers or Laurent monomials; schematic A^(-3) is not valid Nat exponent notation. Acceptance: explicit move table including mirror, rotation, both curls and inverse; contextual rewrite and closure soundness; no conflation with crossing change or framed equivalence.

### P03-S04c — Generic bracket, specialization and normalized knot witnesses (P1, DERIVED)

Dependencies S04b. Define state sum over crossing smoothing choices with loop count; independently define TL composition evaluator, prove agreement in common scope. Define normalized nonempty state sum and writhe correction, prove RI invariance by cancellation, RII/RIII from prior story. Prove coefficientwise specialization A=-1 respects operations; empty diagram separate. Construct k=-3..3 fixtures and compare polynomial coefficients and exact evaluations. Check actual named topology via standard braid closure presentation (cite or prove diagram equivalence); don't assert full knot identification from evaluator.

```lean
-- def multiplicativeBracket (D : LinkDiagram) : Laurent := ...
-- def usualBracket (D : NonemptyLinkDiagram) : Laurent := ...
-- theorem multiplicative_eq_delta_mul_usual ... : ... := ...
-- theorem bracket_RII_RIII_invariant ... : ... := ...
-- theorem normalized_RI_RII_RIII_invariant ... : ... := ...
-- theorem specialize_negOne_crossings_eq ... : ... := ...
-- theorem mirror_substitutes_inverse ... : ... := ...
-- theorem trefoil_mirror_brackets_ne : ... := ...
-- theorem trefoil_unknot_brackets_ne : ... := ...
```

Acceptance: no δ division in Laurent ring, no field-only accidental theorem, exact witnesses, independent smoothing enumeration, explicit failed equality test (generic B⁺≠B⁻ where represented distinctly). Report scope: tangle algebra/finite diagram calculus vs general 3D embeddings.

### P03-S04d — Topological information loss and physical guard (P1, DERIVED)

Dependencies S04c, connects S10. Define crossing-switch separately, prove specialized evaluation invariant in any context. Exhibit same evaluation for non-isotopic links (trefoil/unknot; linked Hopf/unlink; opposite trefoils). Supply distinguishing generic F and prove ambient isotopy implies same normalized F in certified scope. Optional general theorem using descending diagrams or verified braid representation; if blocked retain exact pair witnesses and label general formal result deferred, not as proved. Track framed diagram vs unframed centerline and twist/writhe separation; existing T047/T054 framing and T036/T056 Gauss linking relevant as references, not automatically implied by binors. For physical reduction R, prove/isolate necessary condition: if R(K) is only the specialized scalar, then no deterministic function of R(K) can distinguish two K with different knot/chirality labels but same scalar. It also cannot distinguish embedding, energy, radius, or circulation without adding data. Reject replacing physical twist with curl count or replacing physical exchange with signed crossing.

```lean
-- theorem crossing_switch_invariant_negOne ... : ... := ...
-- theorem binor_eval_trefoil_eq_unknot : ... := ...
-- theorem binor_eval_hopf_eq_unlink : ... := ...
-- theorem not_factor_through_binor {f : KnotCarrier → Label} ... : ... := ...
-- theorem negOne_eval_eq_component_power ... : ... := ... -- deferred if general scope blocked
```

Acceptance: actual counterexamples with unequal invariant or certified distinct topology, no assumption of an unproved target; separate from P03 color/vertex theorem. T079 remains unpromoted.

## 9.4 Additive verification gates and execution order

| Gate | Additional acceptance |
|---|---|
| P03-R0 | Intact v0.1.0 parent, P03-S02/S04 interfaces, signed crossing and framing convention documented |
| P03-R1 | TL relations and binor tensor map; exact local tables |
| P03-R2 | Generic RII/III, both RI factors, A=-1 local move suite; locality and variants |
| P03-R3 | Independent bracket evaluation and polynomial mirror/trefoil/Hopf fixtures; correct ring and normalization |
| P03-R4 | Explicit crossing-switch nonfaithfulness; formal scope and physical guard; no chirality promotion |
| P03-R5 | Targeted/full Lean builds, dependency/axiom audit, independent reviewer; P03-G6/G7 and release gate |

Order: S01 → S02 → S04 → S04a → S04b → S04c → S04d; S03/S05 and original coloring/normalization stories remain as before; S10 cannot complete the carrier-information contract until S04d acceptance. No G7/G8/G9 promotion, no new T numbers, no commits/push. No physical computation required for the purely combinatorial module; independent central processing unit (CPU)/graphics processing unit (GPU) physics validation remains NOT_RUN where applicable.

## 9.5 Additional bibliography

```latex
\bibitem{Kauffman1987}
L. H. Kauffman (1987), State Models and the Jones Polynomial,
Topology 26(3), 395--407.
doi:10.1016/0040-9383(87)90009-7.

\bibitem{Kauffman1992}
L. H. Kauffman (1992), Map Coloring, q-Deformed Spin Networks,
and Turaev--Viro Invariants for 3-Manifolds,
International Journal of Modern Physics B 6(11--12), 1765--1794.
\url{https://homepages.math.uic.edu/~kauffman/MapThree.pdf}
% Sec. 5 explicitly identifies negative-dimensional binor calculus with
% a bracket specialization; no physical knot-carrier mapping follows.
```
