---
title: "SST-Lean — Moussouris 06: Quantum Models of Space-Time Based on Recoupling Theory"
plan_version: "v0.1.0"
date: "2026-12-30"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
source_commit: "ff8035b5f92c278f7d53431d542390f35c8171e0"
target_repo: "Swirl-String-Theory/SST-Lean"
local_root: 'C:\workspace\projects\SST-Lean'
---

# 0. Contract, provenance and scientific boundaries

This is a research analysis and implementation design, not an implemented Lean proof, empirical validation, commit, release, or theorem-ID allocation. Preserve P01–P05, frozen release parents and existing registry. Stop before ALLOCATE_PUBLISH. No automatic SST-Workbench implementation. P06-Sxx/Gxx are local story/gate labels only.

Primary source: J. P. Moussouris, *Quantum Models of Space-Time Based on Recoupling Theory*, Oxford DPhil mathematics thesis, submitted Michaelmas 1983 (title page), archive publication date 1984, DOI https://doi.org/10.5287/ora-ovo4bykpp. Supplied scan file Moussoris-QuantumModelsSpaceTimeRecoupling.pdf (filename misspelling preserved), 12,502,326 bytes, 112 PDF pages, SHA-256 bd95ba5fcc09a6f14a5ee698897e44d07a3784b9b97ca853be2c7a743def2b23. No embedded readable text. Optical character recognition (OCR) run on all 112 pages; all chapters reviewed using OCR and selected original scans visually checked. This is a chapter-level and targeted equation/figure audit, not a proof-by-proof diplomatic transcription of all 112 image pages. In particular signs, prime marks, phase conventions and distributional measures must be checked against the scan when implementing.

Page mapping: PDF pages 1–4 are title/abstract, acknowledgements, errata, contents; printed p1–67 = PDF p+4; printed p68 omitted in numbering (errata); printed p69–109 = PDF p+3. Errata also correct p23 eq (2.2.9) t2=j3+j1-j2 and p75 Fig 4.11b missing dotted connectors (last sentence of errata truncated). Do not reconstruct missing wording; rederive typed tensor semantics. Chapter 5 p102 references (5.3.29), apparently intended (5.2.29); use exact displayed formulas not OCR/cross-reference labels alone.

Frozen parent file hashes: P03 v0.2.0 39e709292c6c76101575037470b74218d37d64374b7e078ba880a7b79e74a2dc; P04 v0.1.0 dcf57a930ae28f6565be4d040ddac685846ce604e937179139f6e44a4d8da7e9; P05 v0.1.0 1699914599721015deec2d09d5cb0f8010142c959283d97c4cdcd902f4ef8a69. Remote HEAD rechecked at ff8035b5f92c278f7d53431d542390f35c8171e0, THEOREM_REGISTRY.json schema 3 / 94 entries. Metadata is PROOF_DECLARED / CONDITIONAL / provenance UNRESOLVED / empirical NOT_RUN for inspected families; no kernel replay here. Recheck live HEAD, worktree, pinned Lean/Mathlib, Canon/Rosetta and registry before implementation.

Abbreviations: SST = Swirl-String Theory; SU(2) = special unitary group of degree two; SO(3) = special orthogonal group of degree three; SL(2,C) = special linear group of complex 2x2 matrices; CG = Clebsch–Gordan; PSD = positive semidefinite; PR = Ponzano–Regge; BE = Biedenharn–Elliott; SI = International System of Units; WKB = Wentzel–Kramers–Brillouin; CPU = central processing unit; GPU = graphics processing unit. Dimensionless spin generator L=J/ħ throughout Euclidean proofs. Use doubled labels n=2j in exact code and phase exponents.

Main thesis: recover relational geometry from recoupling invariants, not derive physics from unrestricted graph topology. Ch2 recovers Euclidean spin directions subject to sharpness; Ch3 reviews exact decomposition and semiclassical flat 3D Regge geometry; Ch4 proves a compact-group decomposition via crossing/excision and abstracts fabrics; Ch5 develops positive-energy massive Poincare recoupling and a scoped stationary-phase construction. In Ch5 the curvature-free condition is *not* generic 4D vacuum Einstein gravity; variation with respect to mass remains without a full geometric interpretation, and a model of curved spacetime is explicitly open (pp106–107). P06 must preserve this limitation.

# 1. Chapter/section map and original result boundaries

| Printed page | PDF pages | Main content / candidate scope |
|---|---|---|
| 1–15 §§1.1–1.3 | 5–19 | Relational Poincare invariants, mass Gram, nonrelativistic kinematic spin network, recoupling and fabric overview |
| 16–20 §2.1 | 20–24 | Spinor Hermitian-vector model, SL(2,C) and SU(2) double covers, symmetric powers, ladder |
| 21–29 §2.2 | 25–33 | Epsilon identity, admissible trivalent intertwiners, projectors, orthogonal coupling trees, recoupling |
| 30–36 §2.3 | 34–40 | Sign conventions, dot observables, Casimir spectrum, PSD/rank constraint and variance |
| 37–45 §2.4 | 41–49 | Product-expectation bound, antisymmetrization over four 3-vectors, approximate rank, Penrose transfer comparison, interior insertion and closure |
| 46–48 §3.1 | 50–52 | Racah vs 6j normalization, dual tetrahedron, asymptotic phase and forbidden domain |
| 49–54 §3.2 | 53–58 | State sum from two vs three tetrahedra, internal edge weight/sign, orientation branches and stationary deficit |
| 55–57 §3.3 | 59–61 | Regge action, Schläfli identity and flat 3D vacuum condition |
| 58–65 §4.1 | 62–69 | Compact-group invariant maps, Schur, duals, multiplicity, tree bases and orientation-dependent recoupling |
| 66–67,69–73 §4.2 | 70–76 | Cycle reduction proof, dual vector version, 3nj example, pentagon |
| 73–79 §4.3 | 76–82 | Fabrics, wefts, enclosure stronger than equal boundary, divergent 1→4, conjectural classification, DOF counting |
| 80–86 §5.1 | 83–89 | Massive future-energy representations, Pauli–Lubanski vector, Wigner rotations and little group |
| 87–95 §5.2 | 90–98 | Lorentz-invariant two-body measure, relative helicities, normalized CG kernels, expression (5.2.29) |
| 95–101 §5.3 | 98–104 | Six d-functions, angle and helicity invariants, transverse spin squared, allowed/forbidden asymptotic domains |
| 101–107 §5.4 | 104–110 | Phase differential, common-face matching, edge defects, unresolved mass stationarity, no curved model |
| 108–109 references | 111–112 | Primary bibliography and historical comparison |

# 2. Spin geometry: source audit and corrected quantitative proposition

## 2.1 Exact spin convention adapter (ORTHODOX / DERIVED)

Reuse P03 binor quotient, P04 symmetric powers/CG, P05 transfer. In source p30 the last tensor component in (2.3.1) appears to repeat the second carrier index on both factors: use L_i^z⊗L_k^z, as required by the dot and (2.3.2). The explicit norm assertion (2.3.11), p35, and p38 denominator j_i j_k with norm≤1 are incorrect for the operator norm including negative eigenvalues. On V_{2j_i}⊗V_{2j_k}, set D_ik=L_i·L_k; eigenvalues

$$
d(J)=\frac{J(J+1)-j_i(j_i+1)-j_k(j_k+1)}2,
\quad |j_i-j_k|\le J\le j_i+j_k.
$$

Writing a=min(j_i,j_k), b=max(j_i,j_k), the extremal eigenvalues are -a(b+1) and ab. Thus ||D_ik||=a(b+1), not ab when a>0. For two spin halves, singlet -3/4, triplet +1/4; norm=3/4. The p35 claim that small uncertainty implies large spins is only generic when oriented triple expectation stays appreciable; exact maximal-total-spin aligned states can be sharp at small spins. No projection onto the singlet subspace as a replacement for the state in p41: a spin-polarized product can have zero invariant vector projection. Correct state replacement for invariant observables is twirling the density by conjugation, not projecting a vector to its invariant part.

Use Casimir normalization, not P05 product normalization (adapt explicitly):

$$
s_i=\sqrt{j_i(j_i+1)},\quad A_i^a=L_i^a/s_i,\quad C_{ik}=\sum_{a=1}^3 A_i^a A_k^a,
\quad C_{ii}=I.
$$

For nonzero spins, operator row maps X_i ψ=(A_i^1ψ,A_i^2ψ,A_i^3ψ) are isometries, C_ik=X_i†X_k. Therefore ||C_ik||≤1. Exact spectral endpoints also prove this. C_ik=(j_i j_k)/(s_i s_k) T_ik(P05) for distinct carriers. No normalization for j=0; retain zero row in unnormalized Gram or exclude that reference. In common density ρ,

$$
g_{ik}=\operatorname{Tr}(\rho C_{ik}),\quad
x^T G x=\sum_a\operatorname{Tr}\rho(\sum_i x_i A_i^a)^2\ge0,
\quad g_{ii}=1.
$$

PSD holds at finite spin, rank need not≤3. E.g. four independently maximally mixed spin references yield G=I4; their variances do not vanish as j grows.

Source Fig 2.7b p31 has Wigner–Eckart coefficient k^j=sqrt[j(j+1)(2j+1)] for normalized 3j tensor; derive from trace sum L², not from half-cosine coefficient of P05 Fig I. With standard Hilbert–Schmidt norm Tr L_a L_b = j(j+1)(2j+1) δ_ab/3, the rotationally invariant normalized rank-one tensor has total contracted squared norm 1. Establish exact map to P05 insertion, including cyclic ordering and binor sign; P03 loss of knot information at A=-1 remains a separate hard guard.

## 2.2 Sign audit of (2.3.14)

Source p18 (2.1.7) gives [L_a,L_b]=i ε_abc L_c with ε_123=+1. With [A,B]=AB−BA, the p35 displayed commutator (2.3.14) has opposite sign from direct component expansion for its specific shared middle spin. For distinct sites:

$$
Q_{ijk}=\mathbf A_i\cdot(\mathbf A_j\times\mathbf A_k),\qquad
[C_{ij},C_{jk}]=-\frac{i}{s_j}Q_{ijk},
\qquad [C_{ij},C_{ik}]=\frac{i}{s_i}Q_{ijk}.
$$

Verified first sign exactly for three spin-half carriers with Pauli matrices (unscaled D version). The source uncertainty inequality uses absolute value, unaffected by that sign; orientation-sensitive bridge is affected. Preserve P05 Q convention, list discrepancy as source audit, not a claimed published erratum.

## 2.3 P06 alternative determinant proof, no coherent POVM needed (DERIVED)

Source §2.4 proves an uncertainty-only approximate rank result by a symmetrized determinant and reordering; it quotes a constant 20 sqrt(δ) for the four-volume at small δ after using the norm assumption. Do NOT import that numerical bound without fixing normalization and rigorously checking non-Hermitian products/ordering. We propose a simpler, conservative *joint large-spin and sharpness* theorem (weaker assumptions on technical machinery, stronger hypothesis than source's δ-only aim), independent of P05's coherent-measure route. Source Davies lemma p37–38: for ordered product of bounded Hermitian contractions B_l in a common density ρ, means b_l and variances σ_l²,

$$
|\langle B_1\cdots B_k\rangle-\prod_l b_l|\le\sum_l\sigma_l .
$$

Proof: telescope between product and scalar mean product with operator prefix and scalar suffix; use Cauchy–Schwarz for positive density (purify or Hilbert–Schmidt with ρ^{1/2}). No commutativity, no pure input assumption and no undefined variance for non-Hermitian products.

Let K be four distinct sites, Δ_K=Σ_{π∈S4} sgn(π) C_{1π1} C_{2π2} C_{3π3} C_{4π4} in fixed row order (indices restricted to K). δ=max_{i,k∈K} sqrt Var(C_ik). The lemma gives

$$
|\det G_K-\langle\Delta_K\rangle|\le 96\delta .
$$

Expand all four dots into 3^4 component choices. Move each term's four first factors A_i^{a_i} to the left (fixed site order); each site occurs exactly twice, so at most four same-site swaps, others commute. Each same-site swap contributes operator-norm error≤1/s_min, s_min=min_{i∈K}s_i, because [A_i^a,A_i^b]=i ε_abc A_i^c/s_i and all component factors are contractions. Reordered sum vanishes exactly: for a fixed component tuple (a_1,...,a_4) two values coincide, so swapping these two row assignments in π pairs terms of opposite sign with the same second-factor product, since its factors are on distinct sites. Therefore

$$
\|\Delta_K\|\le\frac{24\cdot81\cdot4}{s_{\min}},\qquad
0\le \det G_K\le \min\left(1,96\delta+\frac{7776}{s_{\min}}\right)=:b_K.
$$

This bound is intentionally loose. No reordered components on the same carrier are silently commuted; repetitions of the same axis cause no error. Do not equate exact operator determinant to zero in the noncommutative algebra. Large spin plus vanishing normalized variances suffices; not claim δ-only proof or optimized error. P05 independent coherent-state witness yields a different bound and should cross-check the limit.

As a quantitative rank diagnostic for fixed r≥4, let G have ordered eigenvalues λ1≥...≥λr≥0. Sum of principal 4-minors is elementary symmetric e4(λ), so λ4^4≤e4≤binom(r,4) max b_K. Truncated rank-3 matrix H is PSD; ||G−H||_F≤sqrt(r−3)λ4 and 0≤1−H_ii≤λ4. If λ4<1, renormalize H by diagonal positive sqrt to obtain an exactly diag-one rank≤3 Gram. For fixed r, Cauchy subsequences/compactness give rank≤3 limit for joint j→∞, all σ→0; no uniform growing-r claim. Need prove principal-minor criterion carefully; arbitrary row operations on principal minors in source p33 not used. If r≤3, rank holds trivially. Counterexample G=I4 excludes PSD alone.

## 2.4 Interior networks and geometry

On oriented trivalent invariant with signs s_e, Ward identity Σ s_e L_e^a acting on invariant tensor vanishes (derivative of rotational covariance). This implies closure of associated Gram rows when a compatible common carrier/state exists. Source Fig 2.9 p43–44 defines insertion ratios in closed networks: denominator amplitude nonzero, not automatically a positive expectation; complex weak-value-like ratios must not be silently treated as joint density expectations. Require actual cut/gluing to get a positive density or keep signed insertion as separate object. Source p43 degree count, 3E−E−3(V−1)=3 from 2E=3V, is a generic necessary count, not proof of finite configurations; use Jacobian rank modulo rotation and handle stabilizers and singularities. Connected graph with zero-spin bridge between two nontrivial components allows independent rotation, demonstrating count not universal. A pair of chiral mirror configurations can share all lengths. Multiple branches may destroy sharpness even if classical real configurations exist.

# 3. Exact recoupling and geometric tetrahedron

## 3.1 Recoupling is a basis transformation, not a physical event

For allowed j12=x, j23=y, and fixed external spins j1,j2,j3 plus total J, source (3.1.1) has

$$
F_{yx}=\langle j_1,(j_2j_3)y;J | (j_1j_2)x,j_3;J\rangle
=(-1)^{j_1+j_2+j_3+J}\sqrt{(2x+1)(2y+1)}
\begin{Bmatrix}j_1&j_2&x\\j_3&J&y\end{Bmatrix}.
$$

Build F from CG tree isometries into the *same* Hilbert space, with equal complete total-spin subspace. Show F†F=FF†=I from completeness. Do not use 6j alone as unitary transition matrix or probabilities: normalized |F_yx|², not unweighted |6j|². Define Wigner 6j canonical phase and source cyclic triples, separately signed binor evaluation. P05 zero fixture doubled labels (2,3,3;7,6,6) has locally admissible faces but zero 6j due to cancellation.

Four input spins: trees A=(((12)3)4), B=((12)(34)), C=(1(2(34))), D=(1((23)4)), E=((1(23))4). The two routes A→B→C and A→E→D→C agree as composed basis maps. With F_{Y←X}=U_Y†U_X, exact equality F_CB F_BA=F_CD F_DE F_EA. BE pentagon (two vs three recouplings, source pp49–50,73) then follows with explicit multiplicities, dimension and phase factors. Technically note tree embeddings include fixed total J and all multiplicity states; verify equality at fixed total magnetic index and full space. Do not confuse these moves with Reidemeister I–III for embedded knots; edge graph changes are algebraic regrouping.

Independent exact tests (Python/SymPy) build all CG tree states by successive tensor product and CG coefficients, using Wigner 6j only as comparison. Checked 421 F entries over doubled external labels 0..3, and 19 total-spin sectors over (1,1,1,1),(1,2,1,2),(2,2,2,1),(0,1,2,1),(2,2,2,2), all five tree bases orthonormal, both pentagon routes exact. For equal integral boundary j=0..4, special BE identity tested independently:

$$
\left\{\begin{matrix}j&j&j\\j&j&j\end{matrix}\right\}^{2}
=\sum_{x=0}^{2j} (-1)^{9j+x}(2x+1)
\left\{\begin{matrix}j&j&x\\j&j&j\end{matrix}\right\}^3 .
$$

j=1 both sides=1/36; j=2 =9/4900; j=3=1/196. No general formula inferred from fixtures alone.

## 3.2 Tetrahedral realizability is stronger than local CG admissibility

Figure 3.1: dual tetrahedron vertex labels 0,1,2,3 with edges 01=j1,12=j2,23=j3,02=x,13=y,03=J. For geometric edge lengths l_ik=j_ik+1/2 (semiclassical shift; dimensionless), reconstruct Gram of 3 vectors from vertex 0:

$$
B_{ab}=\frac{l_{0a}^2+l_{0b}^2-l_{ab}^2}{2},\quad a,b=1,2,3.
$$

Real Euclidean tetrahedron iff B PSD, nondegenerate iff B positive definite; 36V²=det B, 288V²=Cayley–Menger determinant of matrix [0,1^T;1,(l_ik²)]. Negative determinant is obstruction, but positivity of determinant without other principal minors/positive-definiteness not sufficient by itself in general. Coordinates via spectral or Cholesky factor, uniqueness up to orthogonal transformations and translation, orientation sign not inferred from lengths.

Adversarial fixture: base spins (12,12,12), apex spins (13/2,13/2,13/2). All four face triples locally admissible, even doubled sums, strict spin-triangle inequalities. Shifted base lengths L=25/2, radial length b=7. Equidistant apex requires h²=b²−L²/3=−37/12. Signed volume-square h² L^4/48 = −14453125/9216; Cayley–Menger determinant −14453125/32. Quantum 6j {12,12,12;13/2,13/2,13/2}=3 sqrt(7916594)/1040060 ≈0.00811581328804 (nonzero). Thus a nonvanishing quantum amplitude does not imply a real Euclidean tetrahedron. Do not evaluate real cosine/volume asymptotic in forbidden domain. Separate status INADMISSIBLE_QUANTUM, CANCELLED_AMPLITUDE, CLASSICAL_FORBIDDEN, DEGENERATE, ALLOWED.

# 4. Ponzano–Regge: exact state-sum vs asymptotic dynamics

## 4.1 Semiclassical formula and orientation

Source p48 (3.1.4) uses exterior dihedral θ_e (outward face-normal angle), l_e=j_e+1/2. For nondegenerate fixed-shape scaling, all lengths large with label admissibility/parity:

$$
\begin{Bmatrix}j_1&j_2&j_3\\j_4&j_5&j_6\end{Bmatrix}
\sim \frac{\cos(\sum_e l_e\theta_e+\pi/4)}{\sqrt{12\pi V}} .
$$

Use asymptotic *additive* error or scaled residual, not ratio when cosine crosses zero. Modern rigorous reference Roberts (1999); Schulten–Gordon (1975) for recursion/WKB. Separate exact Wigner, geometry, floating-point approximate, certified asymptotic theorem; no hard cutoff called proof; no near-zero V or caustic claims from formula. Cosine=(exp(iΦ)+exp(-iΦ))/2 gives two orientations of a tetrahedron; no selection of matter/antimatter.

Numerical diagnostic all equal spin j (V=l³/(6√2), θ=acos(-1/3)). Residual r=√(12πV)|exact−leading|, dimensionless:

| j | exact 6j | leading | scaled residual |
|---:|---:|---:|---:|
| 2 | -0.042857142857 | -0.046764223917 | 0.032553288708 |
| 5 | 0.019230769231 | 0.019735186349 | 0.013714067603 |
| 10 | -0.002919186781 | -0.002824519636 | 0.006789154058 |
| 20 | -0.005029406457 | -0.005034326761 | 0.000962620588 |
| 40 | 0.001828306974 | 0.001828852144 | 0.000296174288 |
| 80 | 0.000656835750 | 0.000656845362 | 0.000014632567 |

Exact reference evaluated symbolically; asymptotic values evaluated numerically, not interval-certified and no convergence rate fitted. Add asymmetric families, orientation and interference zeros plus forbidden/degenerate negative controls at implementation. Scaling j alone while some edges fixed is a different regime.

## 4.2 Decomposition and boundary terms

Source (3.2.1–3) for planar spin graph and dissection from allowed reductions uses weight Π_internal(2x+1), product 6j, phase (-1)^χ with χ=Σ_e(p_e−2)x_e+χ0; χ0=0 or 1/2 chosen for parity, p_e tetrahedral edge valence. Source explicitly restricts this sign choice to planar case. Define exact finite contractions using typed oriented maps; derive this scalar formula only after matching all orientations, Wigner normalization, internal edge/face multiplicities; keep spin label distinct from graph edge id. Don't claim arbitrary topology or all triangulations from equality for one boundary.

Source p55–56: interior deficit angle ε_e=2π−Σ_{t∋e} α_{te} using INTERNAL dihedral angles α=π−θ. For Euclidean flat simplices Schläfli:

$$
\sum_{e\subset t} l_e\,d\alpha_{te}=0 .
$$

Define dimensionless discrete phase/action I=Σ_internal l_e ε_e+Σ_boundary l_e ψ_e with boundary ψ_e=π−Σ_{t∋e}α_te for manifold boundary. For fixed boundary lengths (proper boundary term included), dI=Σ_internal ε_e dl_e. Prove geometry via area-weighted outward normals and differential closure, as source (3.3.2–6); include full boundary term before eliminating dα. Smooth variations only on nondegenerate simplex chamber. This is 3D Euclidean Regge geometry, not time evolution; physical scaling l_phys=ℓ* l requires independent unit ℓ*. If choose gravity convention physical action S=(c³/(8πG))Σ l_phys ε for three spacetime dimensions, G must be appropriate dimensionful 2+1 gravitational constant and boundary convention, NOT 3+1 Newton constant blindly. Prefer dimensionless phase here. In 4D hinges are triangular areas, dI4=Σ A_h derivative terms -> Σ ε_h ∂A_h/∂l_e=0, not independent zero of every ε_h. This explains why P06 flatness is a restriction rather than proof of 4D GR.

Stationary phase in discrete spin sums is modulo lattice phases; include signs and Poisson summation/branch restrictions. A positive/orientation-compatible branch with zero deficit means local flatness at interior edges; global embedding requires topology/holonomy, no global uniqueness; include folded orientation and finite boundary constraints.

# 5. Fabrics: typed graph reduction, not all equal-boundary interiors

## 5.1 Compact-group exact statements

Source §4.1 Schur, (4.1.3) duals, Figs 4.4–4.6: finite-dimensional unitary representation modules, orthonormal multiplicity-resolved maps Hom(V_a⊗V_b,V_c), complete direct sums, duals with evaluation/coevaluation. Do not extend complete reducibility to arbitrary unbounded nonunitary/infinite-dimensional representations without conditions. Distinguish vertex identity, edge identity, representation label and multiplicity index; same label may occur on many edges. Generic permutation of ordered trivalent legs is a *matrix* on multiplicity spaces, not necessarily sign. Generalize from SU(2) multiplicity-free model only with explicit finite decomposition witness. Compact group averaging normalized Haar on finite rep; phase/duality orientation explicit.

Source §4.2: shortest cycle reduction on finite connected closed cubic graph: 2-cycle via Schur (two vertices removed), 3-cycle via excision and multiplicity sum (two vertices removed), longer cycle via crossing (shorten cycle at same vertex count). Use well-founded lexicographic measure (vertex count, chosen cycle length) and graph normalization of tadpoles/zero-vertex loops, disconnected components and bridges before invoking cycle lemma. Do not claim theorem for unrestricted open graph; use boundary tensor basis or cap with typed witness. Derive local identities from actual contraction and completeness, then global evaluation via certificate type with constructors Schur/Crossing/Excision. Abstract valuation axioms only in a structure with explicit supplied fields, not new global Lean axioms. Show any valid certificate evaluates original graph and any two valid certificates agree by semantic transitivity. For planar dual relative to a fixed spherical embedding, record tetrahedral gluing and dimension factors. Nonplanar network algebra need not define a 3-manifold matching the physical embedding.

## 5.2 Weft enclosure and 1→4 obstruction

Source §4.3 pp73–77: fabric closed when each edge occurrence count=2; a weft is a product of tetrahedral kernels with internal face variables paired and internal edge variables summed/integrated. If F encloses w (constructive reduction witness), F equals its boundary. Converse fails. Fig4.12 p76 introduces an internal vertex, subdividing tetrahedron into four. Internal vertex position is gauge redundancy in flat geometry and the state sum can diverge.

Exact zero-boundary (all six external spins zero) control in standard signed PR convention: each internal radial spin equals x, n=2x. Tetrahedral kernel {0,0,0;x,x,x}=(-1)^n/sqrt(n+1); product of four kernels cancels phase. Four radial edge weights (n+1)^4 multiply kernel product (n+1)^(-2), leaving (n+1)^2. In source planar valence convention each radial edge meets 3 tetrahedra, combined exponent 4x=2n even. Hence, with cutoff n≤N,

$$
Z_{1\to4}(N)=\sum_{n=0}^N(n+1)^2
=\frac{(N+1)(N+2)(2N+3)}6\sim\frac{N^3}{3}.
$$

One tetrahedron with zero boundary has amplitude 1. Exact values N=0,2,4,10,20,100 -> 1,14,55,506,3311,348551. Verified tetrahedral identity for n=0..10 using exact Wigner values. This is a direct counterexample to unrestricted equal-boundary=equal-amplitude with unregularized interior sum. A regularized ratio by this exact cutoff dimension-sum equals 1 for this control; not proof of all gauge-fixings, all boundaries, all manifolds. Source p77 continuum cutoff volume 4πr³/3 uses a measure convention; do not identify r directly with N/2 or assert equal prefactors. Later rigorous treatments (Barrett–Naish-Guzman) specify gauge/cohomology and existence conditions. Turaev–Viro deformation is a separate model, not an automatic fix imported into ordinary binors.

Source p78 conjectures transitive closure of BE equivalence covers all enclosed wefts; do not promote to theorem for arbitrary fabrics. Topological Pachner moves require triangulation/manifold hypotheses; 2↔3 local recoupling, 1↔4 new vertex and regulator, distinct from Reidemeister moves on embedded loops. p78 dimensional count n=3k+2m from generic constraint counts only. Independence, regularity, stabilizer rank and actual completeness of invariants require proof.

# 6. Poincare extension (source Ch5) and independent exact kinematic route

## 6.1 Signature and mass Gram

The thesis uses η=diag(+1,−1,−1,−1); current T084 convention is (-,+,+,+), so explicitly switch η'=-η before imports. In SI, P=(E/c,p), P²=m²c². For sums of future timelike momenta P_i+P_k,

$$
g_{ik}=P_i\cdot P_k=\frac{c^2}{2}(m_{ik}^2-m_i^2-m_k^2).
$$

For P_i nonzero massive, real symmetric matrix g is realizable by four-vectors iff inertia n_+(g)≤1,n_-(g)≤3. If all diagonals>0 and all off-diagonals>0 they can simultaneously be future timelike after one time-orientation choice (prove reverse Cauchy–Schwarz; necessity/sufficiency with exact spectral factor). Negative signature convention swaps counts. Pairwise valid mass values alone insufficient for common geometry. Example five equal massive momenta with desired normalized matrix diag=1 offdiag=2: eigenvalues 9,−1×4; all two-body masses sqrt6 in common units satisfy threshold but no 3+1 realization. Signature/coplanarity are necessary for full fabric; position/angular momentum geometry further constraints.

Two-body center-of-momentum magnitude (SI) using λ_K(a,b,c)=a²+b²+c²−2ab−2ac−2bc:

$$
q_{12}=\frac{c}{2m_{12}}\sqrt{\lambda_K(m_{12}^2,m_1^2,m_2^2)}.
$$

Require m12≥m1+m2 for positive future-energy massive branch; λ_K≥0 alone also allows pseudo-threshold and is insufficient. q=0 at threshold, helicity direction undefined; denominators explicit. P_i·P_j=(kg m/s)^2; m kg; q kg m/s.

Exact dimensionless fixture factoring out arbitrary momentum p*=m*c: P1=(5,3,0,0), P2=(5,0,3,0), P3=(5,0,0,3). Mass labels 4m*, pair sqrt82 m*, total sqrt198 m*; Gram eigenvalues 66,−9,−9 times p*². q12=(3/√2)p*. No empirical mass or SST constant inserted into a dimensionless kinematic test.

## 6.2 Pauli–Lubanski and Wigner rotations

Source §5.1 restricted to massive positive-energy irreducible unitary representations and their tensor products. In (+---) with dimensional generators,

$$
W^\mu=\tfrac12\epsilon^{\mu\nu\rho\sigma}J_{\nu\rho}P_\sigma,
\quad W\cdot P=0,
\quad W^2=-m^2c^2\hbar^2 j(j+1).
$$

Choose exact epsilon orientation to agree with rest frame W=(0,mc J_spin) or its global negative depending index/order; derive rather than assume both. W has units J s times momentum. Decompose angular momentum into orbital and intrinsic parts for timelike P (source 5.1.10–11); define skew displacement from J P/P²; projection orthogonal to P, transformation under translations modulo worldline direction (check possible sign). No assertion that this is a physical SST vortex trajectory.

With section H(P) carrying rest vector to P, R(Λ,P)=H(ΛP)^(-1) Λ H(P) fixes rest vector; prove rotation little group for proper orthochronous Λ and cocycle R(Λ2Λ1,P)=R(Λ2,Λ1P)R(Λ1,P). For half-integer spin require compatible SL(2,C) lift, not SO(3) alone. Helicity basis rotation/boost convention carries phases; thresholds, P_rest and pole chart singularities require piecewise section. T084 exact Lorentz boosts and T075/T076 double cover are relevant; no physical derivation of covariance. Massless sector has no rest frame, not covered here. Photon-as-torsional-pulse remains outside P06 (needs separate massless little-group/helicity and Euler propagation bridge).

## 6.3 Exact invariant relative helicity, two projections and orientation

Source (5.3.1–7): for distinct noncollinear massive momenta, define d_kl=sqrt(g_kl²−g_kk g_ll)>0. Relative helicity in spin units

$$
\lambda_{k,l}=\frac{W_k\cdot P_l}{\hbar d_{kl}},\qquad
\cos\beta_{k,lm}=\frac{g_{kl}g_{km}-g_{kk}g_{lm}}{d_{kl}d_{km}} .
$$

In rest frame of k, β lies between momenta l,m, λ is negative of intrinsic spin projection onto P_l in source sign convention. Unit norm of rest-projected momenta ensures cos in [-1,1] under realizability; not clamp arbitrary invalid mass data. At oriented cubic vertex P1+P2+P3=0, J1+J2+J3=0 with all-outgoing signs (outgoing momentum may be past-directed bookkeeping), all d equal the wedge magnitude. Eq (5.3.10) gives four relations λ12+λ13=0, λ23+λ21=0, λ31+λ32=0, λ12+λ23+λ31=0. Derive via linearity, W_i·P_i=0 and wedge conservation, verify rank four; two independent helicities prior to quantum lattice and spin limits. Do not apply all-future conservation sum zero. Physical fusion P1+P2=P3 with covariant sign adapter and source (5.3.11).

Source (5.3.18) transverse spin squared is classical spin length j in the WKB approximation. For a classical spin vector of length s and two scalar projections λ,λ' onto axes separated by β, solve exactly for in-plane component using 2x2 Gram inverse:

$$
H^2=s^2-\frac{\lambda^2+\lambda'^2-2\lambda\lambda'\cos\beta}{\sin^2\beta}.
$$

Condition sinβ≠0; H²≥0 iff two-projection data realizable; H²>0 two orientation branches ±H, H²=0 unique planar vector, H²<0 no real vector. At sinβ=0 need λ'=±λ and |λ|≤s with circle/axis degeneracy. Source uses s=j (semiclassical), exact quantum Casimir length sqrt[j(j+1)] belongs to different context and cannot convert noncommuting projected spins into simultaneous eigenvalues. For classical s=2, λ=λ'=2, β=π/2 gives H²=-4; still quantum Wigner d^2_{2,2}(π/2)=1/4 (exact) — finite-spin amplitudes may be nonzero in classically forbidden domain. No probability clipping. Invariant fixture above gives cosβ=25/41, unchanged under all masses scaled by a.

## 6.4 Continuous recoupling kernel and measure boundary

Source §5.2 (5.2.12) uses mass-shell distribution δ^4(P1+P2−P3) times rotation-matrix factors, with N123=( (2j3+1)m3/(π q12) )^{1/2} in source natural-unit convention (prefactor visually checked against p89/PDF92; derive its measure normalization before coding). Equation (5.2.29) p95 (natural units) is normalized overlap

$$
\langle1(23)|(12)3\rangle
=\frac1{4m_6}\sqrt{\frac{m_4m_5}{q_{15}q_{23}q_{43}q_{12}}}
\sqrt{(2j_4+1)(2j_5+1)}
\; e^1_{64} e^2_{54}e^3_{56}e^4_{26}e^5_{63}e^6_{35},
$$

where each e^k_lm=d^j_k_{λ_{k,l},λ_{k,m}}(β_{k,lm}) per (5.2.30); ordered indices and q_{43} visually checked against p95/PDF98 (relative momentum symmetric in pair). This remains a source transcription to audit, not a certified formula. Symmetric product of six Wigner small-d functions is the Racah kernel; normalized recoupling coefficient also contains mass-dependent prefactor, measure and orientation/sign convention. It is not the same discrete 6j. Source uses invariant mass shell d³p/(2E) natural units and delta normalization; in SI use p0=E/c, dimensional factors explicit. Continuum direct integrals and distributional kernels; pointwise values of delta-normalized generalized eigenstates are not ordinary normalizable Hilbert states/probabilities. Derive coarea/Jacobian and unitarity against test functions, select mass measure (m or m² with Jacobian), endpoint behavior and integrability; do not replace δ by Kronecker or grid sample absolute square. Phase poles and singular q thresholds restrict oscillatory regime. Defer infinite-dimensional proof with explicit BLOCKED state if libraries unavailable; finite SU(2) Wigner d matrix algorithm and exact small fixtures are independent lane.

## 6.5 Mass-scaling obstruction: independent theorem candidate (DERIVED)

Source p106 notes redundancy under simultaneous mass scaling; p107 seeks curved-space model and scale-breaking/source term. All P_i↦aP_i, m_i↦a m_i with J fixed, a>0 gives g↦a²g, d↦a²d, W↦aW, q↦aq; hence relative helicities, β and H dimensionless are invariant. The six-d kernel invariant, but full coefficient in §6.4 has prefactor scaling a^(−2), requiring transformed continuous measure for physical comparison. Do not claim *all* amplitudes scale-free. Dimensionless semiclassical phase Φ(m,j,λ) depends only on ratios through invariant angles on a fixed allowed smooth branch. With all masses (including boundary) scaled together,

$$
\Phi(a\mathbf m,j,\lambda)=\Phi(\mathbf m,j,\lambda).
$$

Euler derivative for differentiable homogeneous degree zero Φ: Σ m_e ∂_eΦ=0. Differentiating when C² yields Hessian(Φ)m=−∇Φ, so at a full stationary point (including all varied mass labels) radial mass vector is null. For fixed boundary masses generally scaling is not an allowed internal variation; instead a relation includes boundary derivatives. Distinguish one missing global scale from local independent mass degeneracies, and phase invariance from full normalized probability. No absolute electron mass derivation from such dimensionless phase alone. Reuse SST_T066 independent circulation no-selection obstruction, SST_T079 transitive circularity and SST_T097 calibrated mass ratio; analogous obstruction not same mathematical statement. To break symmetry require independently justified dimensional input or genuine dynamics (not fit m_e or α then call output prediction).

# 7. Poincare stationary phase and curvature: limits stated by author

Source §5.3–5.4 applies WKB asymptotic of Wigner d on H²>0, 0<β<π, large spin/helicity with allowed fixed scaling. Six d cosines have 2^6 orientation-frequency branches, n kernels 2^(6n) before cancellations. Source phase differential (5.4.1)

$$
d\Phi=\theta\,dj+\phi\,d\lambda+\phi'\,d\lambda'+H\,d\beta
$$

is an identity under chosen oriented geometric branch; derive and check with invariant normals, derivatives and numerical finite-difference tests in smooth chamber, not assume all angles independent. Verify phase conventions in figures 5.5–5.7; lattice helicity/spin variations lead to phase stationarity modulo integer-period phases; continuous mass variations need separate treatment. For positive-frequency branch:

1. Source Proposition 1 (pp104–105): stationarity in internal face helicities corresponds to compatible joining of two generic Racah kernels in one Minkowski space. Prove local component compatibility including handedness, shared nonzero spin and noncollinear momenta; no indiscriminate global realization.
2. Source Proposition 2 (p106): stationary internal spin around hinge iff zero defect in spin-normal plane, in chosen phase branch modulo lattice winding. Prove local holonomy/defect relation, not all curvature components absent without assumptions.
3. Mass stationarity (5.4.8): Σ H^k_{rs} ∂β_{k,rs}/∂m0=0. Author explicitly unable to give comparably direct interpretation. This is open; do not supply unsupported equation for Einstein tensor or SST gravity.
4. Source p106–107: after helicity terms cancel, remaining phase resembles Regge angle-defect sum but spin weights differ from Einstein area weights, stationary spins demand zero curvature in this model's generic regime. Four-dimensional vacuum general relativity has non-flat solutions; this is not Einstein's field equations. Locally vanishing defect does not alone give globally Minkowski geometry with no holonomy. No automatic metric, causal dynamics, physical time evolution, distances, stress-energy, photon theory, cosmology or quantized gravity from rebranded recoupling.

Proposed scoped proof order: finite kinematic interface (§6.1–3), Wigner rotation and finite d, two-projection geometry, then continuous recoupling only after measure bridge, stationary phase only after nondegenerate phase derivation. Report Poincare continuum/phase gates as deferred, not passed by the finite tests.

# 8. SST bridge and falsification boundary

SST posits incompressible, inviscid, unforced background with absolute evolution t and a distinct operational clock τ; physical geometry inferred by clocks/rulers may differ from background coordinates. Penrose/Moussouris operational geometry is algebraic/kinematic and does not establish SST ontology. P06 may provide a stringent covariance/kinematics comparison reference and gauge-redundancy lesson. Three independent layers:

A. Exact math: representation data -> recoupling -> relative spin Gram/deficits.
B. Conditional physical applicability: show actual swirl-string state space, measured momentum/angular momentum, transfer instrument, equivariance and coarse-graining map -> A. Preserve topology/chirality/framing, circulation and underlying absolute t; map local measurements and operational τ separately. P03 A=-1 nonfaithfulness forbids claiming knot identity via scalar amplitude.
C. Independent dynamics/experiment: Euler evolution, Kelvin circulation, constitutive clock/ruler map, physical conservation, energy/mass calibration from independent resources, empirical comparisons. No derivation of ħ, c, characteristic swirl speed, density, electron mass, charge, g-factor, or gravity by choosing a length or spin label to reproduce target.

Mechanism challenge: independently derive carrier map with positive Hilbert-density semantics and Poincare/operational covariance, not simply assign j=1/2 to a trefoil or treat spin labels as geometric twist integers. Distinguish rotation-group SU(2) representation vs knot/braid embedding vs Wigner angular momentum. T083 continuum symplectic structure does not itself construct unitary quantum recoupling; T090 Berry holonomy does not itself derive Regge holonomy or relate them. State falsifier with blinded independent carrier selection, predicted thresholds and measured mass products/relative helicity, variance calibration P05; test non-collinear/degenerate, incompatible mass Gram, forbidden tetrahedron, mirrored direction and orientation, mixed states, unnormalized amplitudes, gauge cutoff drift, continuum limit. Require Python/C++ reference and genuinely executed GPU validation separately if/when physical simulator is requested. No such simulation executed here. Electron Closure joint gates remain open.

Minimal test regimes: (i) finite spins, prepare/reroute three and four systems with common CG channels; measure normalized |F|², branch outcomes and covariance. (ii) Hinge triangulation and orientation controls: exact numerical 2→3 equality and raw 1→4 divergence before regularization; compare alternate certified reduction paths. (iii) Fixed-shape large spin exact vs asymptotic residual, not relative error at zeros. (iv) fixed positive-energy massive Poincare labels test pairwise Gram, threshold and two-projection H² with invariant momentum configurations; check frame changes and common dilation. (v) physical SST: only after map derived, compare independent model predictions vs these kinematical relations and actual empirical data; if failed reject map within scope.

# 9. Integration and candidate Lean theorem signatures

Registry checked at specified HEAD: T066 IndependentCirculation; T075 SpinorConfigurationSpace; T076 SpinHalf; T077 FermionicExchange; T079 JointElectronClosure; T080 FalsifiablePredictions; T083 continuum Lie-Poisson/reduced symplectic; T084 full Lorentz/operational radar (negative time signature); T090 BerryHolonomy; T092 HilbertStatesBornRule; T094 partial trace; T095 POVM/local Bell; T096 TorusKnotClassification; T097 MassSpectrumRatios. All inspected metadata PROOF_DECLARED, CONDITIONAL, UNRESOLVED, NOT_RUN. T096/097 not to be repurposed. Existing P01–P05 research plans not yet assumed implemented. Reuse shared modules; avoid import cycles and duplicated 6j evaluator. No assigned new T0xx IDs.

Proposed modules under SST/Research/Penrose/ (or common research namespace selected after repository audit):
- SpinGeometryCasimir: dot norm, sign adapter, common density Gram.
- OrderedProductEstimate, DeterminantRankBound: P06 proof and rank diagnostic; P05 relational theorem remains independent comparison.
- CGRecoupling, RecouplingPentagon: shared P04/P05 normalized bases, Wigner 6j bridge.
- TetrahedronGeometry, ReggeVariation: length realizability, dihedral and Schläfli; separate geometry from spin.
- FabricSyntax, FabricContraction, FabricReduction, StateSumRegularization: finite semantic contraction, certified reduction, divergent control.
- PoincareMassGram, RelativeHelicity, WignerLittleGroup, PoincareScaleObstruction: finite algebraic sector.
- PoincareKernelMeasure, FabricStationaryPhase: optional research-only deferred continuum/asymptotic topics.
- Paper06: aggregate import (no parent aggregate imports). Use actual Mathlib types once inspected.

Proposed signatures (design contracts, not compiled identifiers; matrix/finite dimensions expressed schematically):
```lean
spinDot_operatorNorm_eq (a b : HalfSpin) (ha : 0 < a) (hb : 0 < b) :
  ‖spinDot a b‖ = min a b * (max a b + 1)
casimirDot_contraction (i k : Fin r) :
  ‖C i k‖ ≤ 1
commonStateGram_psd (ρ : DensityState H) (hspin : ∀ i, 0 < j i) :
  PosSemidef (gram ρ j)
orderedProduct_expectation_error_le ... :
  ‖expect ρ (orderedProd B) - prodMeans ρ B‖ ≤ sumSigmas ρ B
spinGram_minor4_bound ... :
  0 ≤ det (principalSubmatrix G K) ∧
  det (principalSubmatrix G K) ≤ 96 * δ + 7776 / sMin
fourthEigenvalue_le_minorBound ... :
  λ₄ ^ 4 ≤ sumPrincipal4Minors G
spinGram_rankThree_limit ... :
  PosSemidef Glim ∧ Matrix.rank Glim ≤ 3
middleSharedSpin_commutator ... :
  commutator (C i k) (C k l) = (-Complex.I / s k) • Q i k l
recoupling_unitary ... :
  Fᴴ * F = 1 ∧ F * Fᴴ = 1
recoupling_eq_wigner6j ... :
  F y x = parityPhase * sqrtDimProduct * wigner6j ...
recoupling_pentagon ... :
  F_CB * F_BA = F_CD * F_DE * F_EA
tetrahedron_realizable_iff_gramPSD ... :
  (∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3), realizedDistances x l) ↔
  PosSemidef (edgeGram l)
cayleyMenger_eq_volumeSq ... :
  CM l = 288 * volumeSq l
fabric_reduction_sound (cert : ReductionCertificate F w) :
  eval F = integrateInternal w
zeroBoundary_oneFour_sum_eq (N : ℕ) :
  regSum N zeroBoundary = ((N+1)*(N+2)*(2*N+3) : ℚ)/6
regge_firstVariation ... :
  derivAlong I l dl = ∑ e in internalEdges, deficit e * dl e
minkowskiGram_realizable_iff_inertia ... :
  (∃ p : Fin r → FourVector, lorentzGram p = g) ↔
  posInertia g ≤ 1 ∧ negInertia g ≤ 3
twoBody_relativeMomentum_sq ... :
  q^2 = c^2 * kallen ... / (4*m12^2)
relativeHelicity_scaleInvariant ... :
  relativeHelicity (scale a P) J = relativeHelicity P J
helicity_vertex_four_relations ... : ...
twoProjection_realizable_iff_heightNonneg ... : ...
wignerLittleGroup_cocycle ... : ...
massPhase_euler_homogeneity ... :
  ∑ e, m e * partial Φ m e = 0
massPhase_hessian_radial ... :
  hessian Φ m *ᵥ m = - gradient Φ m
```
Cannot assume desired rank, existence, completeness, phase, or kernel unitarity as hidden structure fields in a claimed unconditional theorem. In abstract fabric valuation, assumptions are explicitly named and only conditional consequences are proved; construct concrete compact instance separately.

# 10. Stories, dependencies, and gates

## P06-S01 — frozen source/registry baseline (P0)
Capture pages, errata, discrepancies, source signs, hashes, active branch, registry and actual Lean toolchain. Check prior P03–P05 theorem interfaces. Acceptance: source vs independent additions explicit; no allocation, source/parent immutable; P06 plan only.

## P06-S02 — spin dot and normalization (P1; depends P04/P05)
Build exact Casimir spectrum, true norm, row-map contraction, common-state Gram, shared-middle commutator sign and twirl instead of singlet projection. Regression spin halves/singlet, j=0 exclusion, four mixed spins, signed source figure adapter. Acceptance: no norm formula j_i j_k stated as operator norm; exact finite proof and normalized sign.

## P06-S03 — source spin-geometry proof and conservative rank (P1; S02)
Product lemma, ordered determinant permutation expansion, reorder certificate, derive 96δ+7776/smin, spectral minor bound and rank≤3 limit. Try source stronger δ-only theorem only after auditing all commutator/non-Hermitian estimates; keep separate if incomplete. P05 POVM comparison. Acceptance: no assumed rank, common density, fixed r, explicit errors and endpoints. Include Gram I4 counterexample and r≤3.

## P06-S04 — interior graph and phase adapter (P1; S02)
Ward identity, trivalent conservation with phases, unify Figs 2.7 and 2.9 with P05 I; denominator nonzero, no ratio interpreted as physical expectation without state positivity. Degree-count caveat and zero-bridge flex. Acceptance: source phase ledger and typed semantic proof; no knot fidelity claim.

## P06-S05 — exact CG recoupling and pentagon (P1; P04 tree/S02)
Complete coupled bases, matrix F, 6j equality, phases, inverse and pentagon. Independent CG overlaps and factorial 6j reference. Acceptance: 421 entries, 19 total-spin pentagon sectors, equal-j 2→3 tests 0..4, zero/forbidden controls and lifted symmetry; no unweighted 6j-as-probabilities.

## P06-S06 — tetrahedral geometry (P1; S05)
Explicit vertex/edge labelling, distance Gram and Cayley–Menger, PSD iff realizability, volume orientation and degeneracy. Acceptance: exact equilateral, negative-det admissible fixture, boundary degenerate triangles, 6j nonzero in forbidden domain; units dimensionless unless independent length scale.

## P06-S07 — compact fabric reduction semantics (P1; S05)
Finite typed graph syntax with distinct instance/labels/multiplicities/ports; prove local contraction identities; lexicographic descent and soundness; planar dual as scoped separate certificate. Acceptance: disconnected and zero-vertex parts, 2/3/n cycle, bridge and loops, nontrivial multiplicity or explicit abstract completion, equality from semantics not conjectural moves.

## P06-S08 — gauge obstruction and exact finite state sum (P1; S05/S07)
Full signed normalization, boundary enclosure, 1→4 zero-boundary closed sum and divergence. Distinct from Reidemeister and BE 2↔3. Acceptance: exact six cutoffs and n=0..10, regularized fixture only, arbitrary boundary/topology regularization not silently granted.

## P06-S09 — Regge variation and PR asymptotic comparison (P1/P2; S06/S08)
Formal Schläfli and boundary-inclusive derivative in Euclidean simplex chamber; orientation conventions; demonstrate flat local 3D limit conditional on phase law. Numerical residual tests independent of proof; rigorous stationary-phase import or explicit open gate. Acceptance: finite asymptotic cases, no relative division by cosine, forbidden and volume-zero rejected, no 4D Einstein identification.

## P06-S10 — Minkowski Gram and massive kinematics (P1; T084)
Signature adapter, inertia iff, future-timelike pair, mass-threshold and rest-frame projection; Pauli–Lubanski orthogonality/Casimir with explicit units and epsilon. Acceptance: exact fixture (66,−9,−9), five-body invalid signature despite pair thresholds, q=0, massless excluded; classical signed momenta vs oriented quantum carrier.

## P06-S11 — relative helicity, Wigner rotation, dilation (P1; S10)
Relative helicity and angle, four relations, projection reconstruction, Wigner section/lift/cocycle, invariance under positive scale and phase Hessian theorem including boundary qualification. Acceptance: H²<0 yet d nonzero, collinear threshold, cosβ 25/41 under scale, phase-only obstruction; no target fit or claim full amplitude scale-free.

## P06-S12 — continuous Poincare fabric and stationary phase (P2; S07/S09/S10/S11)
Distribution/test-function and measure gate before kernel, prove normalization of source 5.2.29, six Wigner d, derivative, helicity and spin hinge stations. Mass variation explicitly open unless derived; curved model not attributed to thesis. Acceptance: precise allowed sector and sign, continuous measure/regularity, no claims outside validity. BLOCKED/DEFERRED until infrastructure and proof ready.

## P06-S13 — SST interface, independent falsification (P2; mathematical lanes)
Typed physical carrier/operational geometry map, compare independent measurements and Euler-derived dynamics; distinguish field units, action scale, topology, chirality and source of parameters. Acceptance: falsifiable protocol, no circularity, joint electron gates not promoted, no actual simulation unless separately requested.

## P06-S14 — verify-only release handoff (P0)
Run targeted and integrated pinned Lean checks, lint, sorry/admit/new axioms audit (#print axioms and dependency graph), exact fixtures and provenance; compare parent plans and status ledger. Record command/exit code, logs, hashes and unresolved gates. Stop before registry allocation, commit or push, publication. Do not conflate empirical validation or independent physical applicability with proof replay.

Run order: S01→S02→S03/S04/S05; S05→S06/S07; S07→S08; S06+S08→S09; S01+T084→S10→S11; S07+S09+S10+S11→S12; only independent bridge S13 after relevant mathematical results; S14 mandatory. Maximize finite foundation before P2 distributional machinery.

| Gate | Mandatory evidence | Current status |
|---|---|---|
| P06-G0 | Source digest / chapter map / registry baseline | Source+metadata checked; Lean baseline NOT_RUN |
| P06-G1 | Normalization and commutator corrections | Spin-half exact reference PASS; general Lean NOT_RUN |
| P06-G2 | Determinant rank & P05 parity | Proposed proof; Lean NOT_RUN |
| P06-G3 | CG overlap, exact 6j & pentagon | Finite reference PASS; Lean NOT_RUN |
| P06-G4 | Tetrahedral allowed/forbidden geometry | Exact numerical/algebraic fixture PASS; Lean NOT_RUN |
| P06-G5 | Compact fabric reduction | Proposed; NOT_RUN |
| P06-G6 | 1→4 gauge counterexample | Exact fixture PASS; general regulator NOT_RUN |
| P06-G7 | PR asymptotic and Schläfli | Numerical diagnostic run; no certified error or Lean verification |
| P06-G8 | Minkowski Gram, helicity and dilation | Finite fixture PASS; general Lean NOT_RUN |
| P06-G9 | Poincare continuum kernel/measure & stationary phase | BLOCKED/DEFERRED; source mass-stationarity interpretation OPEN |
| P06-G10 | SST carrier, independent physical closure | BLOCKED; no physical data/CPU/GPU run |
| P06-G11 | Full proof build, axiom and reviewer audit | NOT_RUN; no ALLOCATE_PUBLISH |

# 11. Reproduction and status of exact checks

Scratch Python/SymPy checker p6ocr/checks.py used direct CG coupling tree vectors and independent canonical Wigner symbolic routines; tested 421 F matrix elements, 19 four-carrier fixed-total-spin sectors, j=0..4 equal-spin BE fixture, n=0..10 1→4 fixture, 2-spin norm / 3-spin commutator, tetrahedron CM including negative volume example, Wigner d forbidden fixture, Minkowski Gram and angle. Equilateral asymptotic computed numerically and is diagnostic only. External reference script is not a Lean theorem and was not committed to repository. No compiler/lake available in scratch. Reimplement independent fixtures under tests after explicit authorization and add negative/metric-sign controls. New quantitative determinant estimate above mathematically proposed, not executed kernel proof or exhaustive numerical test. Source phase and distributions not verified by those tests.

# 12. Bibliography (copy-ready LaTeX)

\begin{thebibliography}{99}

\bibitem{Moussouris1984}
J. P. Moussouris (1984), \emph{Quantum Models of Space-Time Based on Recoupling Theory},
DPhil thesis, University of Oxford (submitted Michaelmas 1983),
\url{https://doi.org/10.5287/ora-ovo4bykpp}.

\bibitem{Penrose1979}
R. Penrose (1979), \emph{Combinatorial Quantum Theory and Quantized Directions},
in L. P. Hughston and R. S. Ward (eds.), Advances in Twistor Theory, Pitman, pp. 301--307,
\url{https://math.ucr.edu/home/baez/penrose/Penrose-CombinatorialQuantumTheoryAndQuantizedDirections.pdf}.

\bibitem{Szabados2022}
L. B. Szabados (2022), \emph{A Note on Penrose's Spin-Geometry Theorem and the Geometry of Empirical Quantum Angles},
Foundations of Physics 52, 96. \url{https://doi.org/10.1007/s10701-022-00616-3}.

\bibitem{PonzanoRegge1968}
G. Ponzano and T. Regge (1968), \emph{Semiclassical Limit of Racah Coefficients},
in F. Bloch (ed.), Spectroscopic and Group Theoretical Methods in Physics, North-Holland, pp. 1--58.
\url{https://faculty.bard.edu/hhaggard/qgsummer/resources/PonzanoReggeSemiclassicalLimitRacahCoefficients.pdf}.

\bibitem{Regge1961}
T. Regge (1961), \emph{General Relativity without Coordinates},
Il Nuovo Cimento 19, 558--571. \url{https://doi.org/10.1007/BF02733251}.

\bibitem{Roberts1999}
J. Roberts (1999), \emph{Classical 6j-symbols and the tetrahedron},
Geometry and Topology 3, 21--66. \url{https://doi.org/10.2140/gt.1999.3.21}.

\bibitem{SchultenGordon1975}
K. Schulten and R. G. Gordon (1975),
\emph{Semiclassical approximations to 3j- and 6j-coefficients for quantum-mechanical coupling of angular momenta},
Journal of Mathematical Physics 16, 1971--1988.

\bibitem{BarrettNaishGuzman2009}
J. W. Barrett and I. Naish-Guzman (2009), \emph{The Ponzano--Regge model},
Classical and Quantum Gravity 26, 155014. \url{https://arxiv.org/abs/0803.3319}.

\bibitem{Wick1962}
G. C. Wick (1962), \emph{Angular Momentum States for Three Relativistic Particles},
Annals of Physics 18, 65--80. \url{https://doi.org/10.1016/0003-4916(62)90059-3}.

\bibitem{Varshalovich1988}
D. A. Varshalovich, A. N. Moskalev, V. K. Khersonskii (1988),
\emph{Quantum Theory of Angular Momentum}, World Scientific.
\url{https://doi.org/10.1142/0270}.

\end{thebibliography}

Requires url/hyperref for \url. No new SST constants used; all purely algebraic or geometric dimensionless checks require no empirical physical scale. Numerical examples refer to abstract units or an arbitrary explicitly factored momentum scale. The phase/determinant improvements and exact negative controls assembled above are independent derived proposals, not verbatim results of Moussouris.

# Appendix A. Independent finite reference checker (not SST-Lean implementation)

Reproduce the finite reference results with Python and SymPy. This code is intentionally an independent small algebraic diagnostic, not proposed production Lean code or a physical simulator.

```python
from sympy import *
from sympy.physics.wigner import wigner_6j,clebsch_gordan,wigner_d_small
from itertools import product, permutations
from functools import lru_cache
h=Rational
@lru_cache(None)
def six(*n):return wigner_6j(*[h(x,2) for x in n])
@lru_cache(None)
def cg(a,b,c,m,n,k):return clebsch_gordan(h(a,2),h(b,2),h(c,2),h(m,2),h(n,2),h(k,2))
def allowed(a,b):return range(abs(a-b),a+b+1,2)
@lru_cache(None)
def bases(tree,ns):
 if isinstance(tree,int):
  n=ns[tree];return {n:[{m:Matrix([int(i==m) for i in range(-n,n+1,2)]) for m in range(-n,n+1,2)}]}
 left,right=bases(tree[0],ns),bases(tree[1],ns)
 out={}
 for a,As in left.items():
  for b,Bs in right.items():
   for c in allowed(a,b):
    for A,B in product(As,Bs):
     out.setdefault(c,[]).append({k:sum((cg(a,b,c,m,k-m,k)*kronecker_product(A[m],B[k-m]) for m in A if k-m in B),zeros(len(next(iter(A.values())))*len(next(iter(B.values()))),1)).applyfunc(simplify) for k in range(-c,c+1,2)})
 return out
def mat(t,ns,c):
 vs=bases(t,ns)[c];return Matrix.hstack(*[v[c] for v in vs])
A=(((0,1),2),3);B=((0,1),(2,3));C=(0,(1,(2,3)));D=(0,((1,2),3));E=((0,(1,2)),3)
cnt=0
for ns in [(1,1,1,1),(1,2,1,2),(2,2,2,1),(0,1,2,1),(2,2,2,2)]:
 for c in bases(A,ns):
  a,b,c_,d,e=[mat(t,ns,c) for t in (A,B,C,D,E)]
  for q in (a,b,c_,d,e):assert (q.T*q-eye(q.cols)).applyfunc(simplify)==zeros(q.cols)
  route1=c_.T*b*b.T*a;route2=c_.T*d*d.T*e*e.T*a
  assert (route1-route2).applyfunc(simplify)==zeros(c_.cols,a.cols)
  cnt+=1
print("pentagon sectors",cnt)
# 3-spin F entries direct CG overlaps versus Wigner
cnt=0
for ns in product(range(4),repeat=3):
 for J in bases(((0,1),2),ns):
  left=mat(((0,1),2),ns,J);right=mat((0,(1,2)),ns,J)
  xs=[x for x in allowed(ns[0],ns[1]) if J in allowed(x,ns[2])]
  ys=[y for y in allowed(ns[1],ns[2]) if J in allowed(ns[0],y)]
  for ix,x in enumerate(xs):
   for iy,y in enumerate(ys):
    expected=(-1)**((sum(ns)+J)//2)*sqrt((x+1)*(y+1))*six(ns[0],ns[1],x,ns[2],J,y)
    assert simplify((right[:,iy].T*left[:,ix])[0]-expected)==0
    cnt+=1
print("CG comparison F entries",cnt)
for j in range(5):
 n=2*j;lhs=six(n,n,n,n,n,n)**2
 rhs=sum((-1)**(9*j+x)*(2*x+1)*six(n,n,2*x,n,n,n)**3 for x in range(2*j+1))
 assert simplify(lhs-rhs)==0
 print("2-3 all equal j",j,lhs)
for n in range(11):
 a=six(0,0,0,n,n,n)
 assert simplify((n+1)**4*a**4-(n+1)**2)==0
print("1-4 trivial boundary n=0..10",[(N,sum((n+1)**2 for n in range(N+1))) for N in [0,2,4,10,20,100]])
# full norm and commutator sign exactly
X=Matrix([[0,1],[1,0]])/2;Y=Matrix([[0,-I],[I,0]])/2;Z=diag(1,-1)/2;spin=[X,Y,Z];Id=eye(2)
T12=sum((kronecker_product(a,a,Id) for a in spin),zeros(8))
T23=sum((kronecker_product(Id,a,a) for a in spin),zeros(8))
Q=sum((LeviCivita(a,b,c)*kronecker_product(spin[a],spin[b],spin[c]) for a,b,c in permutations(range(3))),zeros(8))
assert T12*T23-T23*T12==-I*Q
print("spin-half dot eigenvalues",T12.eigenvals())
# tetrahedron base edges A; apex radial B; Cayley-Menger and exact inadmissible classical geometry
def CM(A,B):
 d=Matrix([[0,A*A,A*A,B*B],[A*A,0,A*A,B*B],[A*A,A*A,0,B*B],[B*B,B*B,B*B,0]])
 return Matrix.vstack(Matrix([[0,1,1,1,1]]),Matrix.hstack(ones(4,1),d)).det()
for A,B in [(h(5,2),h(5,2)),(h(25,2),7)]:
 print("CM",A,B,CM(A,B),"V2",CM(A,B)/288)
print("locally admissible negative volume 6j",six(24,24,24,13,13,13),N(six(24,24,24,13,13,13),12))
print("Wigner d classically forbidden",wigner_d_small(2,pi/2)[0,0])
for j in [1,2,5,10,20,40,80]:
 L=h(2*j+1,2);V=L**3/(6*sqrt(2));theta=acos(-h(1,3));ref=six(2*j,2*j,2*j,2*j,2*j,2*j)
 est=cos(6*L*theta+pi/4)/sqrt(12*pi*V)
 print("PR equilateral",j,float(ref),float(est),float(abs(ref-est)*sqrt(12*pi*V)))
g=Matrix([[16,25,25],[25,16,25],[25,25,16]])
print("Minkowski Gram eigenvalues",g.eigenvals(),"cos beta",(g[0,1]*g[0,2]-g[0,0]*g[1,2])/(g[0,1]**2-g[0,0]*g[1,1]))
print("all passed")

```
