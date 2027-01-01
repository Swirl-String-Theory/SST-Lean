---
title: "SST-Lean — Penrose 04: Theory of Quantized Directions"
plan_version: "v0.1.0"
date: "2026-12-27"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
source_commit: "ff8035b5f92c278f7d53431d542390f35c8171e0"
target_repo: "Swirl-String-Theory/SST-Lean"
local_root: 'C:\workspace\projects\SST-Lean'
---

# 0. Cursor execution contract and source provenance

Research analysis and implementation plan, not implemented Lean proofs, certificate, or release. Follow P01/P02 and P03 v0.2.0; preserve historical plans, RC8/RC9 and other release decisions. Before implementation inspect HEAD, git status, pinned Lean/Mathlib, actual build commands, Canon/Rosetta, active release protocol, registry and declaration inventory. Reconcile drift. No commits, push, publication, theorem-ID allocation or status promotion without authorization. P04-Sxx are local story IDs, not registry IDs. VERIFY_ONLY; stop before ALLOCATE_PUBLISH. No automatic transfer to SST-Workbench.

Primary source: Roger Penrose, *Theory of Quantized Directions*, handwritten manuscript, uploaded PDF 53 pages, SHA-256 54139f238423828ef91cd45fa9cd9bf4de52d0eeaa98b9a5a6354eaf91815072. Dated 1967 in Szabados (2022), title page undated; some online listings say 1971. Also in *Collected Works*, vol. 1, Oxford University Press (2010), pp. 769–800. The later edition was bibliographically identified, not separately inspected. Visually inspected the 53-page uploaded manuscript; handwritten revisions, dark cut corners and inconsistent handwritten pagination require individual equation checks. Use PDF page numbers below. **The available manuscript ends at §4, equation (4.35); announced §§5–6 are absent.** Do not insert missing sections or claim original operational theorem has a completed proof. Literature: Szabados (2022) explicitly distinguishes the incomplete original proof and other mathematical versions. The independently formulated results in §4 below are scoped alternatives, not quotations or reconstructions of the missing section.

Objectives: exact algebra and positive norm; complete fixed-tree spin projectors and source probability formula; quantitative directional limits; multi-direction consistency; conditional Swirl-String Theory (SST) boundaries. SU(2) = special unitary group of degree two; SO(3) = special orthogonal group of degree three; O(3) = orthogonal group of degree three; PSD = positive semidefinite; CG = Clebsch–Gordan; SI = International System of Units; ATS = abstract tensor system. Spin labels n=2j are natural numbers; j is a dimensionless half-integer. Use exact arithmetic in evaluators.

# 1. Source audit

| PDF pages | Actual manuscript material | Lean opportunity |
|---|---|---|
| 1–9 | Relational direction from spin; detach/attach spin-half probe; repeat comparisons; limits of direction-only geometry, distance, time, relative velocity, large-spin preparation | Protocol hypotheses; no geometry axiom |
| 10–13 | Trivalent networks, doubled norm, vanishing criterion (2.1), tree complement probability (2.2), Fig. 4 | Typed cut/gluing, nonzero hypotheses, fixed rooted tree |
| 14–19 | Strand expansion (2.3), signs/admissibility (2.8–2.11), isolated loop (2.12) | Exact evaluator, signed rotation, factorial convention |
| 20–24 | Binors; ignore accidental projection intersections (3.3), Fig. 8, counting (3.4), internal-edge factorial | Reuse P03 signed evaluator, distinguish crossing types |
| 25–30 | Pairing algebra, contraction (3.11–3.16), fundamental identity (3.17), norm (3.18–3.21), Fig. 13 | Explicit quotient and component model, real positive norm with parity |
| 31–36 | Signed permutation sums, vertex and strand-net representation (3.24–3.30), Figs. 14–18 | Raw symmetrizer vs normalized projector |
| 37–42 | Epsilon/delta calculus §4, two-dimensional components, identities, elementary deformations Figs. 20–21, positivity | Link to P03-S04a–d; local moves, scoped faithfulness |
| 43–44 | Pair indices dimension 3, determinant relations (4.14–4.16), symmetric n-index trace (4.17–4.19) | Spin-one bridge, orientation, rank/determinant |
| 45–46 | Approximate equalities, operator bounds, Schwarz inequality (4.20–4.28) | Quantitative estimates; no fixed-tolerance equivalence |
| 47–53 | Singlet preparation, fusion and split (4.29–4.31), tree projectors and idempotents (4.32–4.35), derivation of (2.2) | Born/projector bridge, completeness and normalization |
| Missing | Announced §5 (reductions, integrality, Regge/Racah calculus), §6 (direction theorem) | Independent restricted theorem, full proof deferred |

Equation number 3.22 is duplicated; disambiguate by PDF page/context. Handwritten (2.11) first exponent appears x-bc, but preceding prose says ab interchanges for ABC→BAC and the second exponent supports x-ab. Derive sign from actual permutation; record glyph/possible typo, do not silently correct source. At (4.16), coefficient κ=-1/4 is convention-dependent; verify exact depicted wiring.

# 2. Paper mathematics — exact algebra

## 2.1 Spin labels, signed evaluation, accidental crossings

For a trivalent vertex with labels a,b,c,

$$
x=(a+b-c)/2,\quad y=(b+c-a)/2,\quad z=(c+a-b)/2.
$$

Use integer subtraction before casting to natural numbers. Admissibility iff all three nonnegative integers (parity + triangle). Legal strand matchings pair ends from different bundles; x,y,z count AB, BC, CA pairs. A direct bijection count yields

$$
\# M(a,b,c)=\frac{a!b!c!}{x!y!z!}.
$$

Example (3,2,1) gives 6. With cyclic orientation at vertices and reversed strand numbering at opposite ends of each edge,

$$
V(G)=\left(\prod_e (n_e!)^{-1}\right)\sum_{m\in M(G)}\epsilon(m)(-2)^{\ell(m)} .
$$

Local strand permutation determines sign; same-bundle pairing forbidden. Loop count from components of two-matching multigraph. Cyclic rotation preserves sign; swap a,b changes sign by

$$
(-1)^{x-ab}=(-1)^{\binom a2+\binom b2+\binom c2}.
$$

Derive parity independently. All vertex reversals on a closed network leave value invariant: edge contributions counted twice. One reversal can negate a nonzero signed value. Source Fig. 8 (PDF 22), theta (2,1,1) with depicted cyclic orders:

$$
V=\tfrac12[-2-4-4-2]=-6.
$$

A normalized isolated s-loop evaluates to (-1)^s(s+1); isolated open s-unit has Penrose norm s+1. Label zero is the tensor unit. The theta sign is fixture-specific.

**Three distinct crossing meanings:** accidental projected graph crossing away from interaction does NOT enter the local sign count (3.3); algebraic binor crossing in §4 has signed two-spinor semantics; embedded knot projection retains over/under information. A projected crossing is not an interaction or physical reconnection.

## 2.2 Binor / signed spinor model and Reidemeister bridge

Import P03-S04 fundamental identity, S04a Temperley–Lieb, S04b Reidemeister I–III, S04c generic Kauffman bracket, S04d information-loss obstruction. V=Q², J=[[0,1],[-1,0]], C=-J, ordinary swap P, X=-P, E=C cup times J cap. Check

$$
CJ=JC=I,\quad \mathrm{loop}=-2,\quad I+X+E=0,\quad X^2=I,\quad E^2=-2E.
$$

Symmetry of formal S_ab means equality with signed crossing, not ordinary epsilon symmetry. Fig. 20 (PDF 40) directly treats elementary diagram deformations (bends, curls, crossing parity); Fig. 21 (PDF 41) identifies loop=-2 and three-pairing relation with epsilon/delta identities. Connect those exact conventions to P03 local-move certificates. The generic bracket has loop weight -A²-A^-²; at A=-1 both over/under crossing maps become X. Crossing-switch invariance is stronger than Reidemeister equivalence: loses knot type/chirality. Do not quotient an embedded SST carrier by binor equivalence. Diagram sign is not physical fermion exchange (T077).

Scoped completeness approach: for 2r ordered endpoints use free rational pairing span, spinor evaluation F into (Q²)^⊗(2r), local skein relation ideal. Verify closure under contraction/tensor product and soundness. Reduce crossings locally to noncrossing diagrams with decreasing crossing count. In the boundary epsilon tensor model each noncrossing pairing has distinct Dyck word as its lexicographically smallest basis monomial (0 at left endpoint, 1 at right); noncrossing matchings recoverable by stack pairing, so tensors independent via smallest leading monomial in any proposed relation. Prove all boundary conventions and signs, then kernel=relation ideal in the pairing-only scope. If general proof blocked, retain semantic quotient and soundness; never claim all ATS classification. Test 0,2,4,6 boundary-port ranks 1,1,2,5 as independent targets.

## 2.3 Positive form and factorial normalization

The paper defines signed bilinear contraction B(A,A) (3.18), not ordinary Hilbert norm. For rational/real coefficients and 2r exposed elementary indices, prove via the reflected epsilon/delta component model (3.20):

$$
(-1)^r B(A,A)=\sum_{w\in\{0,1\}^{2r}} F(A)_w^2\ge0.
$$

Zero iff component evaluation zero; equals zero in quotient after actual faithfulness proof. Do not equate free pairing sum and quotient. Complex states require conjugation/dagger; ordinary complex bilinear square sum of (1,i) is zero despite nonzero vector. Diagram loop -2 does not imply negative Hilbert dimension.

For end labels a,b,...,d, the manuscript (3.19) distinguishes its raw binor coefficients from Penrose norm N(K)=||K||_P (a **squared** norm convention):

$$
N(K)=\frac{|B(K,K)|}{a!b!\cdots d!}.
$$

Vertex binor = 1/(x!y!z!) times contracted signed permutation sums (3.25). U_n²=n!U_n, so redundant bar disappears after dividing internal edge by n! (3.26–3.28). Strand-net bars balance labels on both sides (3.29). Isolated n-unit uses raw U_n (3.30) with two free ends; doubled raw norm divided by (n!)² yields n+1. Extend shared P01/P03 normalization adapter by counting boundary/internal factorials. Track scale in gluing and derive cancellation in probability, not fit to a target. Source (2.2) corroborates P01 normalized norm-ratio, not automatic erratum of other printed formula.

## 2.4 Symmetric powers, spin-one and oriented volume

Define raw U_n=Σsgn(π)X_π and normalized projector A_n=U_n/n!. Since X_π=sgn(π)P_π, A_n becomes ordinary symmetrization. Its image V_n=Sym^n(C²) has dimension n+1 by Dicke/Hamming-weight orbit basis. Eq. (4.18–4.19):

$$
\mathrm{tr}_{\rm ordinary} U_n=(n+1)!,\qquad \mathrm{tr}_{\rm diagram} U_n=(-1)^n(n+1)!.
$$

Normalized traces n+1 and (-1)^n(n+1), n=0 gives 1. Reuse P03-S03/S05. Binor symmetric tensors in ≥3 elementary slots vanish in component representation (ordinary antisymmetric powers of 2D); ordinary symmetric tensors of rank n do not vanish.

n=2 V_2 has complex dimension 3. Real spin-one carrier via traceless Hermitian matrices in Pauli basis and SU(2) conjugation requires real structure; do not identify arbitrary C³ with R³. Reuse T075/T076/P03-S05, show covariance and inner product. Compare paired-index determinants (4.14–4.16), four alternating vectors vanish; triple tensor proportional to oriented Levi-Civita tensor. Source -1/4 coefficient separate exact wiring regression. This is representation dimension, not physical-space derivation.

## 2.5 Approximate binors — explicit quantitative estimates

Let H denote positive square-root norm after parity and factorial adapter. At fixed boundary and common scaling define H(A-B)≤εH(A), A≠0. Source (4.21) uses squared contraction so its tolerance δ corresponds to ε=√δ. At ε<1,

$$
H(B)\ge (1-\epsilon)H(A),\qquad H(B-A)\le \frac{\epsilon}{1-\epsilon}H(B).
$$

If H(B-C)≤ηH(B), H(A-C)≤(ε+η+εη)H(A). For approximate sums add absolute errors; require lower bound on H(A+C) relative to H(A)+H(C) for relative estimate. Fixed-tolerance relation not transitive: A=1,B=1.1,C=1.21; 10% steps yield 21%. Near cancellation A=1,C=-1 defeats relative sum bound without extra hypothesis.

For maps P,Q with operator norm of P≤M, H(PA-A)≤εH(A), H(QA-A)≤ηH(A):

$$
H(PQA-A)\le(M\eta+\epsilon)H(A).
$$

This formalizes (4.25–4.26) without unjustified norm bounds. Cauchy–Schwarz and near proportionality for unit vectors: choose phase maximizing real overlap, H(u-e^{i\theta}v)^2=2(1-|\langle v,u\rangle|). Equality iff dependent, zero case separated. These are standard Hilbert-space estimates.

# 3. Source probability law and complete recoupling trees

The manuscript §4 pp.47–53 uses singlet creation from spin zero, time-ordered merges/splits, amplitude proportional to epsilon/delta expression. A vanishing amplitude means zero probability in this kinematic intertwiner/instrument model, not arbitrary Hamiltonian or dynamical transition rates. Arbitrary initial state cannot silently be replaced by singlet-pair preparation; bending input into output is a linear identity or Choi-like representation, not physically equivalent preparation without conditioning/reduction proof.

Fix rooted binary tree T (fixed leaves and shape), admissible assignment λ of internal labels, root x; leaf Hilbert space H=⊗_i V_ai. Build normalized multiplicity-one CG maps at each vertex; composition yields isometric embedding i_λ:V_x→H. Alternatively nonzero raw map B_λ:H→V_x from the diagrams, B_λB_λ†=s_λ I_Vx, s_λ>0. Define

$$
\Pi_\lambda=B_\lambda^\dagger B_\lambda/s_\lambda=i_\lambda i_\lambda^\dagger .
$$

Hermitian, idempotent, rank x+1; cross-orthogonality via recursive CG sectors, not just root label (multiplicity possible). Completeness by induction on **fixed tree shape**, using actual CG decomposition. Do not assume ΣΠ=I as definition of admissibility or sum different tree shapes as one measurement. Source (4.32–4.34) raw scaling includes boundary factorial product, use verified adapter.

Known nonzero K on H⊗H_aux (κ may be disconnected); B_λ contraction yields ω leaving one output x and untouched auxiliary legs. Independently define Born projector probability

$$
p_\lambda=\frac{\|(B_\lambda\otimes I)K\|_H^2}{s_\lambda\|K\|_H^2}
=\frac{\langle K,(\Pi_\lambda\otimes I)K\rangle}{\|K\|_H^2}.
$$

Since Tr(B_λB_λ†)=s_λ(x+1), proved norm adapter yields Penrose (2.2):

$$
p_\lambda=\frac{(x+1)N(\omega)}{N(\kappa)N(\xi_\lambda)} .
$$

Require connected acyclic ξ, exactly one output not in κ, nonzero K and ξ and typed normalized gluing. A cycle or two uncovered outputs NOT in API. Prove probability range and sum one by projector completeness; null branch iff relevant contraction zero. Density version after positivity/trace proof. Conditional postmeasurement state requires p>0, not totalized division.

Controls: independent maximally mixed a,b weights p(c)=(c+1)/((a+1)(b+1)). a=b=1 gives 1/4,3/4; a=2,b=1 gives 1/3,2/3. Prepared singlet differs from mixed. Three n=1 leaves: couple first pair then third. Assignments (intermediate, root)=(0,1),(2,1),(2,3) have orthogonal ranks 2,2,4 and mixed weights 1/4,1/4,1/2. With first-pair ordinary flip P12 and full 3-factor symmetric projector P3:

$$
\Pi_{0,1}=(I-P_{12})/2,\quad
\Pi_{2,1}=(I+P_{12})/2-P_3,\quad
\Pi_{2,3}=P_3.
$$

Exact 8×8 matrices verified symmetry, idempotence, pairwise orthogonality and completeness. Two distinct branches with same total root label 1 cannot be replaced by one copy of V_1. Different tree shapes separately complete, not equal projector-by-projector. Recoupling unitary and more involved tree reductions deferred to P05/P06 if not already implemented.

# 4. Independent direction theorems (not attributed to missing §6)

## 4.1 Coherent reference and fresh spin-half probe

Restricted independent direction theorem using coherent states (Radcliffe 1971). Let normalized spinors u,v and reference |u>^⊗n with n≥1; fresh probe |v>. Dimensionless Bloch unit directions a,b satisfy q=|<u,v>|²=(1+a·b)/2 (T076). Upper total-spin channel is ordinary symmetric (n+1)-factor projector P+. Restricted to first n symmetric inputs, P+ is average of n+1 coset swaps with probe; each nonidentity swap expectation q. Independent route: rotate u to |0>, decompose v in {|0>,|1>}, project single excitation onto normalized one-excitation Dicke state, squared overlap 1/(n+1). Both give

$$
p_+(n,q)=\frac{1+nq}{n+1},\qquad p_-(n,q)=\frac{n(1-q)}{n+1}.
$$

Plus/minus final labels n+1,n-1; n=0 only upper. Sharp bias

$$
0\le p_+-q=\frac{1-q}{n+1}\le\frac1{n+1}.
$$

p+→q; estimator 2p+-1 differs from a·b by at most 2/(n+1). Calibrated coherent model n>0 permits inversion q=((n+1)p+-1)/n, not universal finite-spin angle. At n=0 p+=1 but no direction; parallel q=1 always gives p+=1, antiparallel q=0 gives 1/(n+1) (not zero at finite n). Model predicts p+ in [1/(n+1),1]; out-of-range data can reject model after accounting for sampling uncertainty. No silent clipping. Angular error is not uniformly O(1/n) near 0 and π because arccos derivative diverges; bound cosine or assume away from endpoints.

| n | q=0 | q=1/4 | q=1/2 | q=1 |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 |
| 1 | 1/2 | 5/8 | 3/4 | 1 |
| 2 | 1/3 | 1/2 | 2/3 | 1 |
| 8 | 1/9 | 1/3 | 5/9 | 1 |
| 32 | 1/33 | 3/11 | 17/33 | 1 |

Tested independently by Hamming orbit projection and rational expression. Verify global SU(2) and phase invariance. Negative control reference I/(n+1): p+=(n+2)/(2(n+1)), independent of pure probe orientation, from partial trace of P+ and SU(2) invariance. Thus arbitrarily large n alone does not produce direction; preparation determines polarization. This is not a full Penrose detach/reattach theorem.

## 4.2 Repeated comparisons are conditional instruments

The intro motivates repeated measurements with unchanged conditional probabilities. Specify quantum instrument with Kraus maps M_y, ΣM_y†M_y=I; define branch state using norm/trace for nonzero probability. Actual detachment/reattachment must include changes to reference, reduced states, fresh probes, conditioning and entanglement. Full operational proof deferred to P05/P06 after source audit.

Toy lemma only: stationary latent q∈[0,1] shared across trials, outcomes conditionally independent given q. μ=E q, v=Var(q). For 0<μ<1, Bayes gives

$$
P(Y_2=+\mid Y_1=+)=\mu+v/\mu,\qquad
P(Y_2=+\mid Y_1=-)=\mu-v/(1-\mu).
$$

Equality to μ entails v=0 under these assumptions, i.e. fixed q almost surely, **not** unique direction or pure quantum state. Different directions can share dot product. Counterexample resample q independently each trial from {1/4,3/4}: conditional equalities hold but q fluctuates. Stationary equally weighted q∈{1/4,3/4} gives μ=1/2, v=1/16, conditional values 5/8 and 3/8 (verified). At μ=0,1 zero-probability conditional branch undefined. Physical backaction is not covered.

## 4.3 Two large spins: SU(2)-invariant dot-product observable

Separately implement conventional route inspired by Szabados (2022), with coherent product hypothesis and a finite-size variance. Write dimensionless L_i=J_i/ħ and take j,k>0. Different subsystem operators commute, total spin squared eigenvalues ℓ(ℓ+1), ℓ=|j-k|,...,j+k. Define

$$
D=\sqrt{j(j+1)k(k+1)},\qquad C=\frac{\mathbf L_1\cdot\mathbf L_2}{D}.
$$

Hermitian and simultaneous SU(2)-rotation invariant. Spectrum from Casimir:

$$
c_\ell=\frac{\ell(\ell+1)-j(j+1)-k(k+1)}{2D}.
$$

Show spectrum in [-1,1] by extrema and positive denominators; do not identify one outcome with classical angle. Since [J]=[ħ]=J s (joule seconds), C has SI dimension 1. Can omit ħ from dimensionless representation.

For coherent product |a;j>⊗|b;k>, t=a·b, derive moments from Pauli algebra:

$$
\langle L_\alpha\rangle=j a_\alpha,\qquad
\langle L_\alpha L_\beta\rangle=
j^2a_\alpha a_\beta+\tfrac j2(\delta_{\alpha\beta}-a_\alpha a_\beta)
+\tfrac{ij}{2}\sum_\gamma\epsilon_{\alpha\beta\gamma}a_\gamma .
$$

Contract independently across product state. Imaginary antisymmetric×imaginary antisymmetric contributes -jk t/2 to unnormalized second moment, essential. Results:

$$
\mathbb E C=\sqrt{\frac{jk}{(j+1)(k+1)}}\,t,\qquad
\operatorname{Var}(C)=
\frac{\frac{j+k}{2}(1-t^2)+\frac14(1-t)^2}{(j+1)(k+1)}.
$$

Derive exact expressions, nonnegative variance and bounds

$$
|\mathbb E C-t|\le1-\sqrt{\frac{jk}{(j+1)(k+1)}},\qquad
0\le\operatorname{Var}(C)\le\frac{(j+k)/2+1}{(j+1)(k+1)}.
$$

Both tend zero when both j,k→∞, no assumption equal or proportional. Mean-square convergence E[(C-t)²]=Var(C)+(EC-t)²; optional concentration bound by Markov/Chebyshev for Born spectral distribution. One j fixed yields generally persistent bias/fluctuation. Parallel t=1 variance zero; antiparallel t=-1 variance 1/((j+1)(k+1)). Equal j, perpendicular t=0:

| j | Var(C) |
|---:|---:|
| 1/2 | 1/3 |
| 1 | 5/16 |
| 10 | 41/484 ≈0.08471074 |
| 100 | 401/40804 ≈0.00982747 |

Independently checked exact spin matrices with j,k=(1/2,1/2),(1,3/2),(2,5/2),(4,3), t=-1,-1/2,0,1 (16 cases). These are external regressions, not Lean proof yet.

Negative control: two independent maximally mixed positive-spin states yield mean C=0 and variance 1/3 exactly, arbitrary j,k, from normalized traces L_αL_β=j(j+1)δ_αβ/3 and similarly k. Large j alone cannot ensure convergence. Entangled states outside product-moment proof.

## 4.4 Multi-direction consistency and handedness

Reuse P01 Gram reconstruction (verify declaration names). For finite set of directions G_ij=2q_ij-1=a_i·a_j. A complete symmetric matrix of proposed pair data realizable by unit vectors in R³ iff G PSD, diagonal 1, rank≤3. Necessity Gram factorization/rank; sufficiency PSD factorization (eigenbasis or constructive Cholesky on range), not assuming input vectors to define test. Uniqueness up to common O(3) via span isometry and orthogonal extension. At rank<3 orientation of a full frame underdetermined; at rank 3 Gram alone cannot distinguish reflection: signed triple det(a,b,c) changes sign, square equals corresponding 3×3 Gram determinant. For noisy observations report residual and uncertainty to a rank≤3 PSD Gram, not claim exact rank with fitted tolerance.

Controls: four mutually orthogonal directions G=I₄, PSD but rank4; three mutually antiparallel directions G=2I₃-ones, eigenvalues -1,2,2. Individual pair probabilities in [0,1] do not suffice. Three orthogonal directions and their common mirror have same Gram but opposite oriented determinant. Verified exact rank/PSD counterexamples. Frame handedness is not embedded knot chirality.

Directional geometry only: probabilities, cosines, normalized norms, angles in radians dimensionless. No position, separation length, elapsed time, metric scale, spacetime signature, gravitational dynamics or action quantum follow. Source already identifies missing distance/time/velocity sectors. Szabados's later E(3) extension is separate and needs orbital angular momentum, not implemented here.

# 5. SST-specific mapping and no-go boundary

P03/P04 give algebraic correspondence between spin representations, graph amplitudes and conditional direction statistics. Whether a knotted vortex in the 3D incompressible, inviscid unforced SST carrier produces a coherent spin state and its couplings/readout remains conditional. Local swirl tangent need not define a global knot axis; a single loop does not naturally supply trivalent network; projected crossings are not interactions/reconnections. Smooth ideal flow material topology conservation is separate from diagram equivalence.

Separate typed objects: finite-core field plus oriented embedding/circulation/framing/boundaries; operational preparation/probe and instrument; abstract labeled graph with cyclic vertex orders; signed binor diagram and semantic quotient; embedded/ribbon knot data retaining crossing/framing; normalized Hilbert state with declared symmetry action; relative direction data with uncertainty and orientation metadata.

Require a candidate reduction R_phys to intertwine global rotations with observable covariance, respect pure redraws, preserve normalization/nonzero events, state finite preparation/readout errors. P03 trefoil/unknot and mirror collapse prove noninjectivity if reduction factors through specialized scalar; cannot recover topology/chirality. A reduction may still represent a particular independently validated probability observable, not entire carrier. T075 double cover ≠ proof of physical spin-half; T076 Pauli ≠ quantum dynamics; T077 exchange != crossing sign; T083 symplectic structure ≠ quantization; T092 conventional Born ≠ fluid Born derivation. T094/T095 graph connectivity alone not entanglement/nonclassical correlation. T066 continuous similarity obstruction: no choice of ħ or dimensional scale from these dimensionless graph data. T036/T047/T054/T056 framing/geometry/linking anchors and T096 knot algebra remain distinct. T079/T080 joint electron closure remains unpromoted.

No SST canonical constants enter P04 exact core formulas (SI dimension 1). Introducing swirl speed, core radius or either density absent a physical observable/action map is unjustified. Later R_phys requires exact Canon/Rosetta notation, dimensional analysis, frozen parameter tuple and out-of-sample tests.

Falsification ladder (research track, not implementation authorization):
1. Specify vortex state class, physical preparation/readout, symmetry and conservation. Freeze parameters independently.
2. Run algebra-only regressions P03 collapse, P04 projectors and coherent controls. No physical claim.
3. For explicit R_phys check covariance under global rotations, projection redraw, mirror and independent framing change; reject if pure redraw changes law or claimed chirality-sensitive quantity lost.
4. Predict p+ versus n and known angle under declared coherent analogue without fitting slopes; parallel/orthogonal/antiparallel and mixed preparations, finite-size bias and repeatability/backaction. Failure falsifies candidate map, not all SST.
5. Check multi-direction Gram rank and PSD within measured uncertainty; report residual, confidence and reflection ambiguity. No fitted projection counted as prediction.
6. Only independently established physical spin/statistics, action normalization, magnetic moment, charge, mass, and joint closure qualify for release review.

Analogy: matching up groups of identical arrows can reveal how their directions differ, without telling how far apart the groups are. Randomly pointing arrows can remain directionless no matter how many arrows there are.

# 6. Repository integration (proposals)

Remote main HEAD ff8035b5f92c278f7d53431d542390f35c8171e0 confirmed during P03 v0.2.0 intake; registry schema 3, 94 entries then. Refer to parent plan for actual source audit of T076/T077/T096 and declaration names; recheck all anchors. Existing source paths SST/ElectronClosure/SpinHalf.lean, SST/ElectronClosure/FermionicExchange.lean, SST/Particles/TorusKnotClassification.lean and THEOREM_REGISTRY.json unchanged. Below proposed modules under SST/Research/Penrose/; avoid paper aggregate import cycles.

| Module(s) | Responsibility |
|---|---|
| DiagramSyntax, DiagramEvaluation | Reuse P01/P03 matching, loops and trivalent types |
| PermutationProjectors, BinorModel, VectorBinorBridge | Reuse P03 signed spinor, symmetric powers, spin-one |
| TemperleyLieb, KauffmanBracket, Reidemeister, KnotInformationLoss | Reuse P03 v0.2.0; Fig.20/21 regression |
| NetworkNormalization | P04 boundary factorial conventions |
| BinorFaithfulness | Scoped quotient completeness/positive form if not already implemented |
| BinorApproximation | Quantitative norm bounds |
| RecouplingTree, TreeMeasurement | Fixed rooted tree CG, branch projectors, (2.2) |
| CoherentSpinProbe | First direction route |
| DirectionInstrument | Conditional branch instrument, toy-model lemma |
| SpinDotObservable | Spectrum, coherent moments and classical limit |
| DirectionGram | Reuse/extend P01 Gram theorem, orientation and negative controls |
| DirectionCarrierBoundary | Preparation/readout interfaces, no-go results |
| Paper04 | Research aggregate, no Canon or registry export |

Dependency ladder: intake → P01/P03 substrates → normalization+faithfulness → fixed-tree CG → tree probability → coherent probe route; in parallel after symmetric-power/Pauli substrate, coherent dot moments → limits → multi-direction Gram; operational and physical gates follow. Do not make orthodox algebra contingent on speculative physical closure.

# 7. Implementation stories and acceptance criteria

## P04-S01 — frozen source and registry intake (P0)

Read all prior plans/live repo, confirm P03 v0.2.0 and prior implementation state. Capture pinned compiler/library versions, existing test matrix and baseline gate logs. Create source ledger (page, formula, convention, assumptions, confidence, existing declaration, proposed target). Missing §§5–6 and duplicate/ambiguous equations recorded. Confirm Canon/Rosetta before SST-specific declarations. No baseline edits.
Acceptance: provenance and commit recorded, typed distinctions, no allocated IDs.

## P04-S02 — graph evaluation and local orientation (P1, ORTHODOX)

Reuse P01/P03 exact evaluator. Typed legal local matchings, decidable admissibility, signed pairings. Prove multiplicity count, invariance under cyclic rotation, reversal parity and all-vertex reversal. Verify zero label, inadmissible triple, isolated loop, Fig.8 −6, its one-vertex reversal +6. Distinguish redraw from algebraic crossing.
Candidate names: legalVertexMatchings_card, vertexReverse_sign, allVerticesReverse_eval, theta211_fig8_eval, isolatedLoop_eval.
Acceptance: independent enumerator agrees, loops/parallel edges/disconnected and vertex permutation controls; actual cyclic-order evidence.

## P04-S03 — binor sign, quotient, positive form (P1, ORTHODOX)

Import P03-S04/S04a–d; instantiate loop, signed crossing, fundamental relation and local moves with P04 (3.17),(4.9–4.10), Figs.20–21. Prove kernel soundness, noncrossing independence and normal form in pairing-only scope if implementable. Norm parity for real/rational model; zero iff component zero, quotient equality only after completeness proof. Complex uses dagger.
Candidate names: binorModel_respectsLocalRelation, binor_reduce_noncrossing, noncrossing_eval_linearIndependent, pairingQuotient_eval_injective, signedDoubleNorm_eq_sumSq.
Acceptance: free relation nonzero before quotient, complex false bilinear witness, exact rank fixtures 1,1,2,5 for 0/2/4/6 ports; if general completeness blocked use semantic quotient and mark open.

## P04-S04 — normalization and symmetric components (P1, DERIVED)

Adapter for free-end/internal-edge factors; raw bar idempotence and traces, rank=n+1 independent proof; compare (3.19),(3.25–3.30),(4.19). Verify raw/normalized gluing, disconnected isolated edge and cross-paper probability. Pair-index dimension 3/determinant constraints; reuse P03 spin-one proof, verify Fig.21 convention and (4.16) coefficient with exact pre-transcribed wiring.
Candidate names: rawBar_comp_self, rawBinorDoubleNorm_eq_boundaryFactor_mul, isolatedUnit_PenroseNorm, binorTrace_bar, strandNetToSpinNet_semantics, pairIndex_fourAlt_zero.
Acceptance: n=0,1,2,3 and mixed-label theta/tree n>1; all factors justified independently.

## P04-S05 — quantitative approximate binors (P1, DERIVED)

Positive norm from S03/S04; prove reciprocal, triangle, operator propagation, noncancellation sum, Schwarz equality/near proportionality. Separate sqrt from squared source contraction.
Candidate names: approx_reverse_bound, approx_trans_bound, approx_comp_bound, approx_add_of_nonCancellation, cauchySchwarz_near_phase.
Acceptance: zero reference, near-zero denominator, fixed-tolerance failure, unbounded operator and cancellation negative controls.

## P04-S06 — fixed-tree CG projectors (P1, ORTHODOX)

Inspect Mathlib representation infrastructure. Build concrete highest-weight/symmetric-power maps with integer labels and verified nonzero intertwiners; prove ranks, orthogonality, normalization, completeness by structural induction. Stage n=1 two/three leaves and coupling n⊗1 first, then general a⊗b, all fixed binary trees. If decomposition not implemented, parameterize with explicit hypothesis and mark CONDITIONAL; no axioms. Two-ended network zero for r≠s by intertwining, equal-label scalar by irreducibility/field assumptions.
Candidate names: cgEmbedding_isometry, cgSum_projector_eq_id, treeBranch_orthogonal, treeBranch_rank, treeProjectors_complete, rawTree_scalar_comp_adj.
Acceptance: complete fixed-tree sum I, shared-root multiplicity, three-leaf matrix test; no cross-tree projector conflation.

## P04-S07 — P04 probability formula (P1, DERIVED)

S04+S06; typed TreeComplement with connected/acyclic property, exactly one free output, boundary bijection, nonzero norms. Define branch measurement independently via Born projector. Prove (2.2), probability normalization over all legal assignments, zero-event criterion scoped to model. Model singlet generation, fusion, split of §4 as scalar multiples of intertwiners; density extension with trace.
Candidate names: treeBorn_eq_penroseNormRatio, treeBorn_nonneg, treeBorn_le_one, treeBorn_sum_one, treeBorn_zero_iff_branch_zero.
Acceptance: two/three leaf mixed and singlet controls, nontrivial factorial branch, zero denominator/cycle/multiple uncovered outputs rejected.

## P04-S08 — coherent reference probe (P1, DERIVED)

Coherent normalized tensor powers and Pauli Bloch vector, phase and SU(2) covariance; independent coset-swap and Dicke proof routes. n=0 separate; upper/lower channel completeness, exact p+ formula, finite errors, n→∞, calibrated inverse.
Candidate names: coherent_tensor_unit, probeUpper_eq, probeLower_eq, probeUpper_bias_bound, probeUpper_tendsto, probeInverse_of_pos, mixedRef_probeUpper_independent.
Acceptance: exact §4.1 table, q endpoints, n=0; mixed lack of direction. No certification of full detach protocol.

## P04-S09 — repeatability and backaction (P2, CONDITIONAL/DERIVED)

Typed instrument (finite matrices, Kraus completeness, branch update p>0) if not already T092 code; toy latent lemma finite expectation then general integrable if useful; prove Bayes identities, equality⇒zero variance under conditional-iid shared latent variable. Resampled counterexample, different directions same dot product, zero branches. Defer actual detach/attach equivalence to P05/P06.
Candidate names: instrument_branch_normalization, repeat_plus_eq_mean_add_var, repeat_minus_eq_mean_sub_var, repeat_equal_iff_zeroVar, repeat_resampled_counterexample.
Acceptance: explicit independence/backaction assumptions, both outcomes, equality does not imply axis generally.

## P04-S10 — spin-dot observable and limit (P1, DERIVED)

Reuse Pauli algebra, spin-j ladder or symmetric tensor generators. C positive j,k, Hermiticity, SU(2) invariance, Casimir spectrum/bounds. Derive moments from tensor powers, not assumed variance. Keep imaginary term; product factorization, variance, uniform bound, joint two-variable limit, mean-square convergence; mixed independent control.
Candidate names: spinDot_invariant, spinDot_eigenvalue_of_total, spinDot_spectrum_bound, coherent_firstMoment, coherent_secondMoment, spinDot_expectation_coherent, spinDot_variance_coherent, spinDot_meanSquare_tendsto, spinDot_mixed_variance_one_third.
Acceptance: 16 exact finite matrix cases; j=0 rejected; one-large-one-fixed negative; parallel/antiparallel/perpendicular and mixed variance=1/3. No unconditional large-label convergence.

## P04-S11 — Gram reconstruction and chirality (P1, DERIVED)

Extend P01 Gram work. Prove PSD/diag/rank iff, orthogonal uniqueness, oriented triple determinant relation/reflection ambiguity. Empirical direction data separate from observation vector; finite-bias removal only under S08 calibrated model.
Candidate names: directionGram_realizable_iff, directionGram_unique_upToO3, gramTriple_det_eq_volume_sq, directionGram_mirror_invariant, directionGram_impossible_fourOrthogonal, directionGram_impossible_threeAntiparallel.
Acceptance: exact PSD/rank, reflected triple, rank degeneracy and n=0; uncertainty; no forced rank fitting.

## P04-S12 — conditional SST interface & falsification (P2, SPECULATIVE)

Apply §5; reuse T036/T047/T054/T056/T066/T075–T077/T079/T080/T083/T092/T094–T096 and P03-S10/P03-S04d. Explicit operational/continuum assumptions or only interface if not supplied. Noninjectivity theorem when reduction factors through specialized scalar; no reconstructed topology, distance, time, action or parameter fit.
Candidate names: projectedCrossing_not_interaction, scalarBinorReduction_not_chiralityFaithful, directionalData_no_scale, directionCarrier_covariance_obligation.
Acceptance: no claimed physical joint closure; hypotheses visible/falsifiable.

## P04-S13 — verify-only release gate (P0)

Inspect actual build configuration before running targeted/integrated compile, lint, dependency/import cycle checks, grep for sorry/admit/new axioms, #print axioms of each proposed theorem versus baseline. Exact evaluator regression, cross-paper bridge and negative controls. Collect commands, exit codes, stdout, environment, commit/diff hashes, PASS/FAIL/BLOCKED/NOT_RUN with evidence. External algebra checks not kernel proofs. If Mathlib APIs unavailable, stage proofs without fake declarations. Stop for review without IDs, theorem registry edits, release promotion, frozen plan edits or Canon changes.

# 8. Verification gates

| Gate | Required evidence | Blocks |
|---|---|---|
| P04-G0 Intake | Pinned sources, scope, baseline | All |
| P04-G1 Exact diagram | Fig.8, orientation, P03 moves & collapse | Norm/tree |
| P04-G2 Semantic positive norm | Signed real sum, quotient status, factorial adapter | Probability |
| P04-G3 Quantitative | Error propagation and negative controls | Approximate claims |
| P04-G4 Tree projectors | Orthogonality, ranks, complete finite sums | (2.2) |
| P04-G5 Born | Cross-paper formula, mixed/pure, branch/denominator failure | Operational probability |
| P04-G6 Coherent probe | Exact law, uniform bias, mixed control | Restricted direction theorem |
| P04-G7 Repeatability | Instrument assumptions, toy negatives | Full operational claim (blocked) |
| P04-G8 Spin dot | Spectrum, mean, variance, joint limit & mixed | Alternative direction theorem |
| P04-G9 Gram | PSD/rank, orientation, impossible examples | Euclidean directions |
| P04-G10 Physical | Map or documented absence, noninjectivity & scale no-go | SST promotion (blocked) |
| P04-G11 Kernel | Real Lean build logs, axiom audit and review | Allocation/publication unauthorized |

# 9. External exact checks performed while drafting

Python exact rational arithmetic and SymPy symbolic matrices, not Lean. Scratch checker p4_checks.py was authored for this analysis; no repository changes. Reproduce independently in P04 tests, counts are not axioms.

- Fig.8 theta (2,1,1): legal local matching enumeration, reversed numbering within each edge, same block cyclic order at both vertices, terms [-2,-4,-4,-2]; divide by 2! → -6. Opposite block orientation changes sign.
- Three n=1 leaves: exact 8×8 matrices, Hermiticity, idempotence, orthogonality, traces (2,2,4), sum I.
- Coherent probe: Hamming-weight-zero/one projection, n=0,1,2,8,32 and q=0,1/4,1/2,1, exact fractions.
- Spin-dot moments: actual ladder matrices (not evaluating only proposed formula), coherent Dicke components; 16 exact tests over four pairs of spins and four angle choices.
- Latent probability and Gram obstructions exact.
- No local Lean/lake binary found; no kernel compilation, live repository edit or registry allocation.
- No physical measurement dataset available; no empirical validation of SST.

# 10. Decision and handoff to Paper 05

Highest priority new result: **normalization/positivity and recoupling-tree projector bridge**, since this supplies a typed probability layer for P01/P03. Quantitative direction limits useful independently of incomplete manuscript. Keep exact diagram proof, coherent theorem, full operational direction theorem and SST map as four distinct statuses. Paper 05 (*Combinatorial Quantum Theory and Quantized Directions*) next; Paper 06 Moussoris recoupling. Independently audit their directional hypotheses and distinguish from §4 restricted coherent statements. No automatic implementation authorized.

# 11. Bibliography (copy-ready LaTeX; standard commands)

\begin{thebibliography}{99}

\bibitem{PenroseQuantizedDirections1967}
R. Penrose (1967), \emph{Theory of Quantized Directions}, handwritten manuscript.
\url{https://math.ucr.edu/home/baez/penrose/Penrose-TheoryOfQuantizedDirections.pdf}.
Date as cited by Szabados (2022); uploaded scan ends after Section 4.

\bibitem{PenroseQuantizedDirections2010}
R. Penrose (2010), \emph{Theory of Quantized Directions},
in \emph{Collected Works}, vol. 1, Oxford University Press, pp. 769--800,
ISBN 978-0-19-921944-5.

\bibitem{PenroseAngularMomentum1971}
R. Penrose (1971), \emph{Angular Momentum: An Approach to Combinatorial Space-Time},
in T. Bastin (ed.), \emph{Quantum Theory and Beyond}, Cambridge University Press, pp. 151--180.

\bibitem{PenroseNegativeDimensions1971}
R. Penrose (1971), \emph{Applications of Negative Dimensional Tensors},
in D. J. A. Welsh (ed.), \emph{Combinatorial Mathematics and its Applications},
Academic Press, pp. 221--244 (uploaded edition).

\bibitem{PenroseCombinatorial1979}
R. Penrose (1979), \emph{Combinatorial Quantum Theory and Quantized Directions},
in L. P. Hughston and R. S. Ward (eds.), \emph{Advances in Twistor Theory},
Pitman, pp. 301--317. Next paper, not analyzed here.

\bibitem{SzabadosSpinGeometry2022}
L. B. Szabados (2022), \emph{A Note on Penrose's Spin-Geometry Theorem and the Geometry of Empirical Quantum Angles},
Foundations of Physics \textbf{52}, 96.
\url{https://doi.org/10.1007/s10701-022-00616-3}.

\bibitem{SzabadosThreeSpace2022}
L. B. Szabados (2022), \emph{Three-Space from Quantum Mechanics},
Foundations of Physics \textbf{52}, 102.
\url{https://doi.org/10.1007/s10701-022-00617-2}.

\bibitem{RadcliffeCoherentSpin1971}
J. M. Radcliffe (1971), \emph{Some Properties of Coherent Spin States},
Journal of Physics A: General Physics \textbf{4}, 313--323.
\url{https://doi.org/10.1088/0305-4470/4/3/009}.

\bibitem{KauffmanStateModels1987}
L. H. Kauffman (1987), \emph{State Models and the Jones Polynomial},
Topology \textbf{26}, 395--407.
\url{https://doi.org/10.1016/0040-9383(87)90009-7}.

\bibitem{VarshalovichAngular1988}
D. A. Varshalovich, A. N. Moskalev, V. K. Khersonskii (1988),
\emph{Quantum Theory of Angular Momentum}, World Scientific.
\url{https://doi.org/10.1142/0270}.

\bibitem{NielsenChuang2010}
M. A. Nielsen and I. L. Chuang (2010), \emph{Quantum Computation and Quantum Information},
10th anniversary edition, Cambridge University Press.
\url{https://doi.org/10.1017/CBO9780511976667}.

\end{thebibliography}

Use \usepackage{url} or \usepackage{hyperref} in the bibliography's LaTeX document. Candidate formulas in §4 are independently derived here under stated assumptions; cited background is not a claim that the missing manuscript contains them.
