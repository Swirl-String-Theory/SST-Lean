---
title: "SST-Lean — Penrose 05: Operational Spin Geometry, Transfer Instruments and Relational Directions"
plan_version: "v0.1.0"
date: "2026-12-27"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
source_commit: "ff8035b5f92c278f7d53431d542390f35c8171e0"
target_repo: "Swirl-String-Theory/SST-Lean"
local_root: 'C:\workspace\projects\SST-Lean'
---

# 0. Execution contract and source provenance

Research analysis and proposed Lean 4 implementation plan, not implemented formal proofs, empirical certification, or release. Preserve Paper 01–04 plans, P03 v0.2.0 and P04 v0.1.0, frozen release parents and existing theorem-registry state. No commits, push, publication, theorem-ID allocation or promotion. VERIFY_ONLY; stop before ALLOCATE_PUBLISH. No automatic transfer to SST-Workbench. Before implementation recheck live HEAD, worktree, pinned Lean/Mathlib, actual build commands, active Canon/Rosetta, registry, release protocols and available declarations. P05-Sxx are local story identifiers only.

Primary source: R. Penrose, *Combinatorial Quantum Theory and Quantized Directions*, in L. P. Hughston and R. S. Ward (eds.), *Advances in Twistor Theory*, Pitman (1979), section 5.14, pp. 301–307 in the supplied scan. All seven PDF pages were visually inspected against the text layer. PDF page k corresponds to printed page 300+k. SHA-256 (256-bit Secure Hash Algorithm) of the uploaded file: 1c88c5ab52fba62b08db4b771afbac9689ab1ae2e73881512a8f6819326fdc32. It refers back to the 1971 angular-momentum and negative-dimensional tensor papers. Do not equate P05's concise argument with a full original proof; Szabados (2022) explicitly notes the incompleteness of the original proof and distinguishes the later version by Moussouris. Paper 06 (Moussouris thesis) remains next, not analyzed here.

Parent plans P03 v0.2.0 SHA-256 39e709292c6c76101575037470b74218d37d64374b7e078ba880a7b79e74a2dc; P04 v0.1.0 SHA-256 dcf57a930ae28f6565be4d040ddac685846ce604e937179139f6e44a4d8da7e9. P01/P02 preserved. Current remote latest commit independently rechecked: ff8035b5f92c278f7d53431d542390f35c8171e0, registry schema 3, 94 entries. Registry entries remain metadata, not kernel replay.

Abbreviations: SST = Swirl-String Theory; SU(2) = special unitary group of degree two; SO(3) = special orthogonal group of degree three; O(3) = orthogonal group of degree three; CG = Clebsch–Gordan; PSD = positive semidefinite; POVM = positive operator-valued measure; SI = International System of Units. All spin labels are natural numbers n=2j, not spin magnitude in SI units. Dimensionless generators L=J/ħ, so J²=ħ²j(j+1), not ħ²j². Preserve explicit carrier, sign, norm, state and instrument distinctions.

Objectives:
- Reconcile P05's fixed vertex contraction and signed norm with P01/P03/P04.
- Formalize actual ordered F→G→H transfer using explicit CG intertwiners.
- Derive finite-spin repeatability correction and observable variance for arbitrary joint state.
- Construct and verify Fig. I spin-one exchange normalization, separate phase.
- Prove a multi-reference directional realization theorem with explicit finite errors, not an assumed Gram rank.
- Delimit physical hypotheses and independent validation, preserving SST absolute space/time vs operational geometry distinction.

# 1. Page-by-page audit

| Printed page (PDF) | Source content | Lean opportunity |
|---|---|---|
| 301 (1) | Discrete spin-label coupling; angle via probability of spin transfer; binor construction from delta | Define labels and operational experiment, no metric or clock premise |
| 302 (2) | Formal δ_aa=-2 and three-pairing relation; rational coefficient algebra; signed double contraction; Fig. A labeled trivalent network | Reuse P03/P04 quotient and exact semantics, not negative vector dimension |
| 303 (3) | n=2j, nonrelativistic approximation; normalized determinant edge; one legal pairing per vertex, unique up to sign | New normalization adapter; explicit phase and local admissibility |
| 304 (4) | Figs. B–E and product of norm-ratios for fusion m,n→p | Verify that signs/factorials cancel, probability from normalized CG |
| 305 (5) | Signed isolated-edge and theta norm formulas; F–I diagrams | Exact theta check, projection/instrument; recoupling and exchange insertion |
| 306 (6) | Two transfers, conditional repeatability as test of well-defined angle; Fig. I approximately half cosine times Fig. F; Euclidean directions; rational vs complex issue | Main new theorem obligations; quantitative finite-size correction, arbitrary joint state |
| 307 (7) | Relational geometry distinct from assumed background; no time/distances, relativistic/orbital extension remains unresolved | Distinguish SST background time t and operational τ from diagram ordering; no spacetime derivation |

Source explicitly contains approximate reasoning, not a fully quantified convergence theorem. It does NOT supply the finite correction below, exact variance identity, or POVM-based multi-direction bound. Those are independent derivations under explicit assumptions. Keep original statements and additions separately tagged.

# 2. Cross-paper normalization and source checks (ORTHODOX / DERIVED)

## 2.1 Signed quotient and orientation

Reuse P03-S04a–d and P04-S02–S04. Rational formal symmetric δ with loop=-2 and relation δ_abδ_cd+δ_acδ_db+δ_adδ_bc=0, concrete spinor realization J=[[0,1],[-1,0]], cap/cup inverses, signed crossing X=-ordinary swap. Do not confuse P05 signed norm B(A,A) with positive doubled Penrose norm from P01/P04. If open boundary contains 2r elementary indices then (-1)^r B(A,A) = sum of real spinor component squares after reflecting with consistent boundary convention. For complex extension use Hermitian conjugation. Source p302 norm-zero iff semantic quotient zero, not arbitrary free pairing algebra or complex bilinear form. Topology: crossings in plane drawing, signed binor crossings, and physical embedded knot crossings are distinct. P03 generic Kauffman bracket before A=-1 specialization and knot-information loss remain mandatory regression.

## 2.2 P05 normalized fixed wiring differs from P01/P04 vertex sum

Let m,n,p be admissible via even total and triangle inequalities; x=(m+n-p)/2, y=(n+p-m)/2, z=(p+m-n)/2; s=x+y+z. Use integer arithmetic before converting to natural. P05 edge is A_n=U_n/n!, raw signed sum U_n, not U_n by itself. After signed spinor model A_n becomes ordinary orthogonal symmetrizer. At each vertex choose ONE legal pairing, with designated cyclic order and phase, instead of summing every legal matching; symmetrizers make all such choices equal up to sign. Use P04's independent counting theorem #legal pairings=m!n!p!/(x!y!z!).

P05 p305 gives

$$
B_E=(-1)^p(p+1),\qquad
B_D=(-1)^s\frac{x!y!z!(s+1)!}{m!n!p!}.
$$

With positive squared norm N_5=|B|, the theta fixture is

$$
N_5(D)=\frac{x!y!z!(s+1)!}{m!n!p!}.
$$

Derive via normalized symmetric projection of epsilon tensor from fixed wiring. Independent computational route: expand x+y+z epsilon pairs as binary words with signs; group by down-spin counts h_m,h_n,h_p in three bundles. If S_h is signed sum for a weight triple, the coefficient per word after projection is S_h/[binom(m,h_m)binom(n,h_n)binom(p,h_p)], so squared norm is sum S_h² divided by that product. Establish general factorial formula by factorial/binomial identity, not merely copying source. An analytic route via polynomial intertwiner and coherent-state integral is optional. Exact independent enumeration tested 106 admissible triples with labels each 0..6.

P04 raw bar per vertex from eq (3.25) is product U_m U_n U_p applied to fixed wiring divided by x!y!z!, up to sign. Internal repeated U factors reduce by U_n²=n!U_n and division by internal edge factorial. For graph G with each edge represented once, define F=product over all edges n_e!, and H=product over vertices x_v! y_v! z_v!. Under that convention raw P04 binor B4=(±F/H)B5, isolated zero-vertex n-unit raw U_n=n!A_n. P04 positive norm divides raw doubled contraction by product of factorials per exposed end (each endpoint once). Hence target adapter (prove using multilinearity and gluing, including isolated/disconnected units):

$$
N_4(G)=\frac{F(G)^2}{H(G)^2\prod_{\text{free ends }e}n_e!}\,N_5(G).
$$

For isolated trivalent vertex D, ratio N4/N5=m!n!p!/(x!y!z!)² and P01 Fig.23 positive norm N1=(s+1)!/(x!y!z!) equals N4 in this fixture. P04 Fig.8 theta (2,1,1) value -6 with its cyclic order; P05 D norm magnitude 3 (source signed +3 under its double-contraction convention). Not a contradiction: sign and normalization differ. Do not infer general adapter equality from one fixture. Verify all boundaries, all graphs in scoped convention; if P01 evaluator differs, introduce a separately proved adapter, not retrospective silent edit.

| (m,n,p) | N5 fixed | N4/P01 single-vertex positive |
|---|---:|---:|
| (1,1,0) | 2 | 2 |
| (1,1,2) | 3 | 6 |
| (2,2,2) | 3 | 24 |
| (2,3,3) | 10/3 | 60 |
| (4,4,4) | 35/12 | 630 |

The P05 norm is rational, not always integer. P01/P04 integer claim not transferable without normalization. Verify the table directly and retain precise signs for source D/E.

## 2.3 Figs. B,C,D,E probability

P05 source printed probability = (B_C/B_B)(B_E/B_D), where each B denotes signed self-contraction, not amplitude. Under the concrete positive norm adapter,

$$
p(p\mid B)=\frac{N_5(C)(p+1)}{N_5(B) N_5(D)}.
$$

B nonzero; D admissible nonzero. Sign calculation: if B has 2r elementary boundary indices then C has 2(r-x), D has 2s, E has 2p, ratio parity exponent (r-x-r)+(p-s)=-2x. Thus signs cancel; numerator may vanish. Prove from typed normalized CG projector, not define Born probability by source ratio. See P04-S06/S07 for full tree; single fusion is its special case. Prove normalization independent by completeness; test pure singlet/triplet vs maximally mixed outcomes. Cross-paper vertex/edge rescaling cancels in branch ratio only after boundary adapters and gluing proven.

P01 electronic p24 explicit expanded formula appears factorial inverse wrong relative to p23 Fig.23: for (a,b,x)=(1,1,2), N1(D)=6, N_E=3, correct ratio N_E/N_D=1/2, printed multiplier 18. P05 corroborates original norm-ratio structure and a **different** theta normalization. Record P01 discrepancy as source audit, not a historical erratum or edit.

Admissibility is local and not sufficient for nonzero amplitude of full network; exact conventional Wigner 6j regression with doubled labels (2,3,3;7,6,6), i.e. valid vertex triples (2,3,3),(2,6,6),(7,3,6),(7,6,3), value zero. Confirm diagram phase and nonzero normalization before connecting the tetrahedral binor evaluation. P06 recoupling may supply full proof. No assertion about arbitrary dynamical transition rates.

# 3. F→G: explicit transfer instrument (new independently derived theorem)

## 3.1 Typed physical/kinematic assumptions

Fig. F two bodies spin labels M,N, joint state ρ on V_M⊗V_N (possibly entangled with environment; take reduced state). V_n=Sym^n(C²), dimension n+1, with usual dimensionless spin generators L. Require normal trace-one density. F→G removes a spin-half from M through the maximal-channel splitting M→(M-1,1), then couples probe to N into N±1. This is the unique prescribed CG route up to phases in multiplicity-one couplings, not an assertion that a large-spin carrier literally consists of M physical electrons or that the transfer has a derived Hamiltonian. For exact F→G→H require M≥2,N≥1. For one transfer M≥1; receiving N=0 has only upper channel. Optional comparison with another instrument must not reuse formulas without intertwining/normalization.

Define canonical symmetric isometry S_M: V_M→V_{M-1}⊗V_1. In normalized Dicke basis indexed by h (number of down spins),

$$
S_M|h\rangle=
\sqrt{\frac{M-h}{M}}|h\rangle|0\rangle+
\sqrt{\frac hM}|h-1\rangle|1\rangle.
$$

Terms with zero coefficient at endpoints omitted by dependent types, no invalid indices. The receiver upper channel C_{N,+}=S_{N+1}†. Lower channel adjoint of embedding V_{N-1} into V_N⊗V_1:

$$
R_{N,-}|h\rangle=
\sqrt{\frac{h+1}{N+1}}|h+1\rangle|0\rangle-
\sqrt{\frac{N-h}{N+1}}|h\rangle|1\rangle .
$$

Check isometries, orthogonality and completeness. K_s = (I⊗C_{N,s}) after swap/reindexing and S_M; codomain V_{M-1}⊗V_{N+s}. K_+†K_+ +K_-†K_-=I, but these effects generally not projectors on initial carrier. Use T092 projective on split receiver+probe, induced instrument on initial state; not incorrectly apply Lüders repeatability to K_s. K_s intertwines total SU(2), so total coupled spin ℓ preserved, while individual labels change. State update ρ_s=K_sρK_s†/p_s when p_s>0, otherwise branch undefined. Formalize phase insensitivity.

## 3.2 Exact effect and spectrum

On V_N⊗V_1, upper projector from Casimir or explicit ladder:

$$
P_{N,+}=\frac{(N/2+1)I+\mathbf L_N\cdot\boldsymbol{\sigma}}{N+1}.
$$

Pullback through maximal split S_M†(I⊗σ_a)S_M=2 L_{M,a}/M, by symmetric permutation of constituent factors. Thus for arbitrary input joint state, define

$$
T_{MN}=\frac{4\mathbf L_M\cdot\mathbf L_N}{MN},\quad
E=K_+^\dagger K_+=\frac{(N+2)I+NT_{MN}}{2(N+1)},\quad
\mu=\operatorname{Tr}(\rho E).
$$

P04-S10 used C=dot/sqrt[j(j+1)k(k+1)]; do NOT silently substitute its normalization for T=dot/(jk). They differ by known scalar tending to one as both labels grow. On total doubled label R=|M-N|,|M-N|+2,...,M+N, Casimir gives exact eigenvalue

$$
e_{MN}(R)=\frac{R(R+2)-(M-N)(M-N-2)}{4M(N+1)} .
$$

Derive as operator identity from dot product, not define E spectrally and call transfer proved. Positivity 0≤E≤I by Kraus completeness. For j=M/2,k=N/2, T spectral interval [-1-1/max(j,k),1]. Finite t=TrρT can be <−1; do not silently clamp to cosine. Define operational calibrated estimate t=[2(N+1)μ-(N+2)]/N only when N>0. Raw estimate 2μ−1 differs by (1−t)/(N+1). Classical angle requires limit and global realizability.

Check coherent product from P04: t=a·b=cos θ; μ=(1+N cos²(θ/2))/(N+1). No assumption of coherence in new exact operator theorem. Maximal total label R=M+N gives e=1; singlet M=N,R=0 gives e=0 while local states maximally mixed. Thus pair can have sharp relational anti-alignment in limit with NO locally definite individual axis. Independent maximally mixed states: μ=(N+2)/(2(N+1)), Var(T)=(j+1)(k+1)/(3jk), tending to 1/3, hence never automatically sharp.

# 4. F→H: exact finite-size repeatability theorem (DERIVED)

## 4.1 Key observation: labels change between measurements

After first outcome s=+1 or -1, labels are M-1,N+s; total R conserved by intertwiner. Even if R is sharply fixed, second probability generally differs. Affine relation at fixed R (prove polynomial cancellation in above exact eigenvalue; require M≥2,N≥1):

$$
a_+=\frac{M(N+1)}{(M-1)(N+2)},\qquad
a_-=\frac{M(N+1)}{(M-1)N},
$$

$$
e_{M-1,N+1}(R)=a_+ e_{MN}(R)+1-a_+,\qquad
e_{M-1,N-1}(R)=a_- e_{MN}(R).
$$

For N=1 and first minus, receiver N'=0 has only upper branch; equality holds on allowed R of that branch, do not evaluate normalized T at N'=0. Branch-incompatible R carries zero first weight. These slopes approach 1 as both M,N→∞, independently; a_+ may be <1 or >1. For N'=0 use Casimir/effect directly.

Let v=Var_ρ(E)=TrρE²−μ². From intertwining and completeness, SECOND joint outcome probabilities are exact operators:

$$
P_{++}=\operatorname{Tr}\rho E(a_+E+(1-a_+)I),
\quad
P_{-+}=\operatorname{Tr}\rho (I-E)a_-E .
$$

Derive directly K_s† E'_s K_s, with E'_s second-stage effect on changed carrier; no conditional independence assumption, no classical hidden direction or resetting the first state. Other branches P_{+-}=μ−P_{++}, P_{--}=1−μ−P_{-+}. Each nonnegative (actual sequential Born instrument) and all four sum to one. The two corrected moment estimators

$$
\boxed{v=\frac{P_{++}-(1-a_+)\mu}{a_+}-\mu^2
=\mu(1-\mu)-\frac{P_{-+}}{a_-}.}
$$

This holds also μ=0,1 (zero branch probability, conditional values undefined). It is a useful exact test of the assumed instrument: two variance estimates must agree and lie in [0,μ(1−μ)]. Var(T)=[2(N+1)/N]² v, and v=0 iff ρ supported in one eigenspace of E (e(R) strictly increasing → definite total R); not iff individual spin axes pure. For mixed density use Trρ(E−μI)² and positive square root factorization. For pure initial K, sqrt(v)=||(E−μI)K||/||K||.

For 0<μ<1 set r_+=P(++ )/μ and r_-=P(-+)/(1−μ). Calibrate second measurement to first carrier:

$$
g_+=\frac{r_+-(1-a_+)}{a_+}=\mu+\frac v\mu,\qquad
g_-=\frac{r_-}{a_-}=\mu-\frac v{1-\mu}.
$$

Then g_+−g_-=v/[μ(1−μ)]≥0; equality iff v=0. This generalizes P04-S09 toy conditional-iid result but does NOT depend on latent q; derives from actual quantum split/merge and total-spin preservation. At finite M,N raw conditional equality not the same test. If |r_+−μ|≤δ_+, then

$$
v\le\frac{\mu}{a_+}\bigl(\delta_++|1-a_+|(1-\mu)\bigr).
$$

Analogous bound from minus; use unconditional identities for near-zero branches and finite statistical intervals, no division by small estimated conditionals. Hence in joint large-spin limit with raw approx repeatability and valid common instrument, v→0, Var(T)→0. Endpoint branches handled by v≤μ(1−μ). Do not use empirical thresholds without uncertainty budgets and independent parameter freeze.

## 4.2 Exact controls, mathematically meaningful negative test

For M=N=2, sharp total R=2, e=1/3, a_+=3/2, a_-=3. Then r_+=0, r_-=1 even though v=0; calibrated g_+=g_-=1/3. Raw repeatability alone fails at small spin. For equal mixture of R=2 and R=4, μ=2/3, v=1/9, raw r_+=3/4, r_-=1; calibrated g_+=5/6,g_-=1/3, gap=1/2. Test same μ with distinct v if useful, near endpoints and zero-probability branches.

Independent exact matrix checker authored during plan drafting, using actual Dicke splitting and CG receiver maps, not just spectral formulas. Cases (M,N)=(2,1),(2,2),(3,2),(2,3),(3,3),(4,2),(4,3). Verified K+†K+=E; K-†K-=I−E; 14 joint plus-second branch identities and total generator intertwining in all three components. No physical transfer or Lean kernel verification claimed.

# 5. Fig. I: spin-one bridge and directional eigenstate approximation

Printed claim p306: Fig. I approximately half cosine times Fig. F. Need EXACT operator normalization before limit, not assume proportionality. In ordinary two-component spinor representation use symmetric matrices B (spin-one label 2), J alternating form, mapping Φ(B)=BJ (traceless operator). Pairing g(B,C)=−tr(Φ(B)Φ(C)) with chosen epsilon convention; prove nondegenerate. A one-slot insertion into V_M,

$$
\mathcal I_M(B)=S_M^\dagger (I\otimes\Phi(B))S_M,
$$

equals averaged single-factor action. In Pauli basis trace form tr(σ_aσ_b)=2δ_ab, inverse pairing gives coefficient -1/2 with this orientation at both vertices. Verify by contracting concrete g^{-1} in basis B00,B01+B10,B11, not fitting a known classical limit:

$$
\sum_{b,c}g^{bc}\mathcal I_M(B_b)\otimes\mathcal I_N(B_c)=-T_{MN}/2 .
$$

Reversal at one vertex gives +T/2. Need reproduce source Fig. I cyclic order and edge orientations to fix + sign in actual diagram; independent component test established both-convention factor −1/2, and algebraic flip changes sign. P05 source expected + sign; do NOT assert exact equality of source drawing until transcription and phase adapter complete. P04-S04 paired-index vector bridge is required. Four independent exact matrix pair fixtures (M,N)=(1,1),(2,2),(2,3),(3,4) verify component convention. Trace and invariant form here are bilinear, not a positive state norm.

Given pure K with t=⟨T⟩ and positive norm, for source sign fixed to +,

$$
\|(\mathcal I-tI/2)K\|^2/\|K\|^2 = \mathrm{Var}(T)/4 .
$$

With either sign choose corresponding coefficient. Mixed case Hilbert-Schmidt norm of operator acting on sqrtρ, squared equals Var(T)/4. From §4, sharp repeatability with finite correction implies exact proportionality on support, approximate repeatability bounds error. This gives a precise interpretation of source Fig. I in the explicitly chosen model; not a claim that source supplied complete proof. No assumption of coherence, no direction vector defined a priori in input state.

# 6. Reconstruct common 3D directional geometry (independent proof route)

## 6.1 Problem and necessity

We need show many pairwise sharp probabilities are **jointly** compatible with one finite family of unit directions, not assume a PSD rank-3 Gram matrix. All comparisons must refer to the same input multi-body state/ensemble, stable preparation and same calibrated transfer rules; different pairs can be measured on independent copies. Pair operators sharing a body do not commute in general. Source F–H is a pair protocol; independent pairing data without common state can be inconsistent. P04 Gram theorem supplies only "if and only if realizability", not proof that arbitrary measured Gram satisfies it.

For fixed r bodies, spin j_i>0. Let A_i^α=L_i^α/j_i, T_ij=Σ_α A_i^αA_j^α. Each ∥A_i^α∥≤1; different bodies commute. t_ij=Trρ T_ij, with Var_ρ(T_ij) from transfer. For real v_i establish Gram PSD for matrix G̃ with offdiag t_ij and diagonal 1+1/j_i via sum of positive operator squares Σ_α ⟨(Σ_i v_i A_i^α)²⟩. This gives PSD after large-spin diagonal correction but **not** rank≤3 by itself. A limit of correlated quantum expectations may have rank greater than 3 if pair variances do not vanish.

## 6.2 Coherent directional POVM route (not a premise of coherent input)

Introduce a mathematical witness using standard spin-coherent states and resolution of identity (Radcliffe 1971), not assume input ρ is coherent. On each V_{2j}, define normalized coherent projector density over unit sphere u∈S²,

$$
dE_j(u)=(2j+1)|u;j\rangle\langle u;j|\,d\Omega/(4\pi).
$$

This is a POVM; covariance and Schur lemma or direct Dicke basis beta integrals give normalization. Product POVM gives a joint probability distribution over r hypothetical directions for *any* density ρ (including entangled); not a hidden-variable model for arbitrary measurements or a physical claim that these are preexisting axes. This is a mathematical existence proof using the SU(2) representation; not a proof of emergence without algebraic SU(2) structure.

First and second moments:

$$
\int u_\alpha\,dE_j=\frac{L_\alpha}{j+1},\qquad
Q_j^{\alpha\beta}:=\int u_\alpha u_\beta\,dE_j
=\frac{L_\alpha L_\beta+L_\beta L_\alpha+(j+1)\delta_{\alpha\beta}I}{(j+1)(2j+3)} .
$$

Prove independently by axial covariance: for basis spin component m=j-h, beta density proportional to x^{2j-h}(1-x)^h with x=(1+u_z)/2. Moments E x=(2j-h+1)/(2j+2), E x²=(2j-h+1)(2j-h+2)/[(2j+2)(2j+3)]. Gives diagonal z,z first/second; rotations and polarization identity yield all entries. Normalization by integer binomial beta integral plus azimuthal phase cancellation; no undefined sphere integration API. Tested 230 exact z-basis cases n=1..20. j=0 may define uniform directions but is not operational spin direction and excluded.

Put r_j=j/(j+1), α_j=2j²/[(j+1)(2j+3)], and

$$
\varepsilon_j=1-\alpha_j+\frac1{2j+3}+\frac1{2j}.
$$

Use commutator [A_α,A_β]=i ε_αβγ A_γ/j, sym product norm≤1, and positive POVM moments ∥Q_j^{αβ}∥≤1:

$$
\|Q_j^{\alpha\beta}-A_\alpha A_\beta\|\le\varepsilon_j .
$$

Both ε_j→0 and r_j→1. For random classical unit directions u_i from product POVM, Z_ij=u_i·u_j,

$$
\mathbb E Z_{ij}=r_{j_i}r_{j_j}t_{ij},\quad
|\mathbb E Z_{ij}^2-\operatorname{Tr}\rho T_{ij}^2|
\le9(\varepsilon_{j_i}+\varepsilon_{j_j}).
$$

Second bound via nine ordered products, norm telescoping and product POVM factorization of local moments; **does not require state factorization**. Since |t_ij|≤3 (use sharper spectrum optional),

$$
\mathbb E(Z_{ij}-t_{ij})^2
\le
\mathrm{Var}(T_{ij})+9(\varepsilon_{j_i}+\varepsilon_{j_j})
+18(1-r_{j_i}r_{j_j})=:B_{ij}.
$$

Conservative bound, not tight. Sum over pairs. Compactness of (S²)^r and expectation ≥ min ensures there exists a simultaneous deterministic set of unit directions with

$$
\sum_{i<j}(u_i\cdot u_j-t_{ij})^2\le\sum_{i<j}B_{ij}.
$$

Thus Gram offdiagonal approximation in Frobenius norm ≤sqrt(2ΣB), diagonal set to 1. For fixed r, if all j_i→∞ and every pair has calibrated repeatability variance→0 then distance of data to PSD diag-one rank≤3 Gram set tends zero. Any converging subsequence of pair data has a jointly realizable limit by compactness, not necessarily a unique limit. No uniform claim for growing r unless sum error controlled. This is the stronger proposed P05 operational theorem, with exact finite-size correction and quantitative witness. Independent modern proof route, not attributed to Penrose's missing proof. If Mathlib does not support spherical integration easily, first formalize abstract finite POVM moments with explicit hypotheses, then construct exact moment cubature or beta integral; label conditional until construction proved. Do NOT impose rank≤3 as a hypothesis disguised as a theorem.

## 6.3 Chirality and relational observables

Gram determines finite direction configuration up to O(3), not orientation. Preserve P03 knot information-loss result and P04 rank/PSD witnesses. For distinct i,j,k, triple observable

$$
Q_{ijk}=\sum_{\alpha\beta\gamma}\epsilon_{\alpha\beta\gamma}
A_i^\alpha A_j^\beta A_k^\gamma,\qquad
[T_{ij},T_{ik}]=i Q_{ijk}/j_i.
$$

Derive sign from commutator (cyclic epsilon). It is Hermitian since factors act on distinct carriers. For coherent product triads expectation signed determinant; inversion of all axes leaves pair spectra/probabilities but flips triple orientation (use global antiunitary spin time reversal). Triple uncertainty bound |⟨Q⟩|≤2j_i sqrt[Var(T_ij)Var(T_ik)] by Robertson. Finite exact common eigenstate implies triple expectation zero; approximate sharpness in limit can still yield nonzero triple due to j_i factor. No finite commuting-eigenstate assumption. Independent mixed/entangled tests, rank<3 and zero determinant. Pair geometry or triple orientation is not a complete embedded knot invariant. SST matter/antimatter time-orientation hypothesis remains separate; do not identify representation time reversal with physical knot chirality by definition.

# 7. SST mapping and falsification boundary

Penrose reconstructs relational directions rather than an externally prescribed arena. SST posits an underlying incompressible, inviscid unforced fluid with absolute background evolution parameter t and Euclidean background geometry. Local operational clocks τ and ruler measurements may differ (SST hypotheses). P05 supports a precise mathematical distinction between relational and background geometry; does not prove or disprove SST ontology, derive τ, universal swirl speed, quantization from stiffness, ħ, distance, energy, gravity or electron closure. A spin-number label alone does not establish a physical spin state. Source p307 time absence means static diagram identities not a physical assertion that all successive instruments commute. Order matters for F→G→H and overlapping-body measurements (construct finite noncommuting projectors on three spin-half carriers).

Proposed carrier interfaces:
- physical swirl-string state with topology, oriented framing, circulation, dynamics and boundary conditions;
- operational reference, split/transfer/recombine maps and readout with actual physical conservation/provenance;
- abstract graph and spinor representation;
- density operator/instrument and empirical direction estimates with error bounds;
- background embedding and separate operational distance/clock map.

Require proposed physical map to intertwine global rotations, preserve probabilities, respect topology/framing data, and predict spin transfer instrument without labeling target electron as n=1 by fiat. A reduction that factors through A=-1 scalar cannot be faithful to knot type or chirality (P03-S04d). P05 exact transfer formula can falsify **specific map**, not all SST. T066 continuous scale invariance prevents deriving an action unit from these dimensionless kinematics. All core P05 quantities have SI dimension 1; angular momentum dimensions supplied only by ħ (J s), never select it from dimensionless integers. Canonical swirl-speed/density/radius parameters irrelevant to exact formula validation; no spurious constants injected.

Minimal experimental/falsification plan (not execution request):
1. Freeze independently prepared donor/receiver spin labels, transfer protocol and initial state ensemble. Test exact one-transfer probabilities across sharp total spin and mixed states, including M=N=2 calibration example.
2. Collect four joint outcome frequencies on same initial ensemble, estimate μ, P++, P-+ and uncertainty; compute two independent variance estimates; reject instrument if confidence intervals cannot overlap physical bounds or each other. Do not claim a sharp angle from raw equal probabilities. Conditioning near μ=0,1 use unconditional formulas.
3. For many-body state use independent copies, fixed labels and same calibration, compare all pairs, propagate predicted B_ij and statistical errors; compare PSD/rank witness; no fitting post-hoc vectors as proof.
4. Include coherent and global-singlet correlated preparations, independently mixed reference, wrong transfer protocol and mirrored-orientation controls. Coherent axes are sufficient not necessary for relative sharpness.
5. For future SST physical transfer map derive from Euler/constitutive dynamics independently before fitting, preserve topology and frame, use reproducible numerical reference plus separate GPU (graphics processing unit) lane where applicable. If physical transfer violates ideal kinematic map, report scope not redefine labels. No physical dataset or backend run in P05 planning.
6. Electron Closure mass/inertia, charge, spin/statistics, magnetic moment and empirical bounds remain joint independent gates T079/T080, not passed by conventional spin network proof.

Analogy: two groups of spinning objects exchange one tiny spin at a time. The second exchange changes the groups themselves, so the odds must be adjusted before deciding whether their relative direction was stable.

# 8. Repository integration and proposed declarations

Exact registry snapshot rechecked (schema 3, 94 entries). T066 IndependentCirculation; T075 SpinorConfigurationSpace; T076 SpinHalf provides SST.pauli_hermitian_traceless_det_and_clifford, SST.spinOp_su2_commutation_and_hermitian, SST.spinorToSU2_adjoint_matches_T075_spinorToSO3, SST.spinHalf_bloch_expectation_and_robertson_uncertainty; T077 FermionicExchange provides SST.symProjector, SST.antisymProjector, SST.twoSpin_dirac_exchange_identity_and_casimir; T092 SST/Quantum/HilbertStatesBornRule.lean provides SST.Quantum.projectiveBorn_normalized, SST.Quantum.ludersUpdate, SST.Quantum.luders_repeat, SST.Quantum.robertson_uncertainty; T094 partial trace; T095 local POVM marginals and Bell/CHSH; T079/T080 joint closure and falsifiers; T083 continuum symplectic structure; T084 Lorentz/operational radar geometry; T090 Berry/holonomy; T096 knot algebra. Recheck declarations before actual imports. All these registry entries PROOF_DECLARED / CONDITIONAL / empirical NOT_RUN at snapshot, not independent kernel replay. P05 no fresh theorem IDs; proposed shared modules under SST/Research/Penrose/ without aggregate cycles.

| Proposed module | Reuse / new responsibility |
|---|---|
| NetworkNormalization | P01/P03/P04 adapters; P05 fixed vertex and signed ratio |
| RecouplingTree, TreeMeasurement | P04 projector and fusion normalization |
| SpinTransferInstrument | canonical donor split, receiver merge, exact effects, covariance |
| TransferRepeatability | affine branch update, corrected variance, sharpness |
| SpinOneExchangeInsertion | P04 vector bridge; F→I concrete normalization |
| CoherentDirectionMeasure | finite moment proof/POVM |
| RelationalDirectionLimit | simultaneous Gram distance bound, compactness |
| DirectionGram | reuse P01/P04, orientation and commutator extension |
| DirectionCarrierBoundary | P03/P04 physical distinctions, operational SST falsifiers |
| Paper05 | research aggregate only |

Implementation dependency: S01→S02→S03; S04 after symmetric powers/CG; S05 after S04; S06 after S04 and vector bridge; S07 after symmetric representation and state infrastructure; S08 after S05+S07+P04 Gram; S09 orientation; S10 SST interface; S11 review. No paper aggregate imports another aggregate.

Candidate Lean signatures below are design contracts (not compiled identifiers; adapt exact types/imports), keep explicit assumptions:
- transferEffect_eq (M N : Nat) (hM : 0 < M) (hN : 0 < N) : Kplus† * Kplus = (scalar coefficients) • I + (scalar coefficients) • spinDotMN M N
- transfer_complete (M N) (hM : 0 < M) : sum of branch effects = I
- transfer_intertwines_total (M N) (s : Outcome) : totalGenOut s * K_s = K_s * totalGenIn
- transfer_second_effect_plus (hM : 2 ≤ M) (hN : 1 ≤ N) : Kplus† * EoutPlus * Kplus = E * (aPlus • E + (1-aPlus) • I)
- transfer_second_effect_minus ... : Kminus† * EoutMinus * Kminus = (I - E) * (aMinus • E)
- transfer_variance_eq_joint_plus / transfer_variance_eq_joint_minus (ρ : DensityState ...) ... : variance ρ E = respective algebraic estimator
- calibrated_repeatability_iff_sharp ... (hμ0 : 0 < μ) (hμ1 : μ < 1) : gPlus = gMinus ↔ variance ρ E = 0
- exchangeInsertion_eq_half_spinDot ... : semantic eval of convention-fixed Fig I = signed (1/2) • T
- coherentMeasure_firstMoment / coherentMeasure_secondMoment ... : integrated operator equalities
- exists_directionGram_near (ρ : DensityState ...) (hj : ∀ i, 0 < j i) : ∃ u : Fin r → EuclideanSpace ℝ (Fin 3), (∀ i, ‖u i‖ = 1) ∧ sumPairSqError u t ≤ sumPairBounds
- relationalDirection_limit ... : distance to realizable Gram set → 0 under joint large labels and pair variances→0.

No signature may state desired conclusion as a field/hypothesis. If general libraries unavailable, prove concrete finite version first and label conditional abstraction honestly.

# 9. Implementation stories and acceptance criteria

## P05-S01 — frozen intake and source ledger (P0)
Recheck live metadata and prior plans, transcribe p303 edge and p305 theta/exact Fig F–I adjacency, vertex cyclic orientation and signed convention; log source limitations. Verify compiler and baseline gates. No mutation.
Acceptance: page map, hashes, proof/applicability boundaries, no IDs.

## P05-S02 — fixed wiring and theta normalization (P1, ORTHODOX)
Reuse shared pairing quotient/projectors. Prove normalized determinant edge and vertex uniqueness up to sign. Independent orbit sum formula and analytic factorial sum proof; P04/P05 graph adapter counting all edges and free ports. Test P05 rational noninteger norm, P04 theta -6 vs P05 magnitude 3, P01 Fig23/p24 discrepancy. Candidate names thetaFixed_norm, fixedVertex_swap_sign, rawVertex_eq_factor_smul_fixed, paper04_norm_eq_paper05_scaled.
Acceptance: exact 106 fixtures, disconnected isolated & zero-label, no sign conflation. General adapter only if proved, not from example.

## P05-S03 — B–E probability bridge (P1, DERIVED)
Prove signed cancellation and positive ratio; reuse P04 CG tree theorem and T092 Born, local nonzero denominator; signed ratio independent of phases and vertex rescalings after gluing. Wigner 6j zero locally admissible as negative target; do not claim source implies general dynamics.
Acceptance: label (1,1,0)/(1,1,2), nontrivial m,n,p>1, mixed/pure, inadmissible and zero input.

## P05-S04 — actual F→G instrument (P1, ORTHODOX/DERIVED)
Typed normalized Dicke basis S_M, R_N,-, receiver completeness, K_s, generator intertwining, exact E and spectrum. M=1 allowed for one transfer, M=0 invalid, N=0 upper only. Partial trace environment, general prepared arbitrary state, not just coherent products.
Acceptance: exact matrix reference and total SU(2) covariance; e min/max and pure singlet/mixed controls; no projector assumption on E.

## P05-S05 — actual F→H and calibration (P1, DERIVED)
Prove affine spectral relation, branch intertwining and both exact moment identities; use unconditional joint outcomes before conditional. Endpoints, changing dimensions, N'=0. Derive bounds and joint limit, sharp support criterion, relation to P04 latent toy with no hidden independence assumption.
Acceptance: M=N=2 sharp R=2 raw (0,1), corrected equality; mixture variance 1/9; 14 exact branch checks; moment estimators agree, physical range. Quantify raw finite-size correction.

## P05-S06 — Fig. I exchange insertion (P1, DERIVED)
Use P04 vector bridge and normalized fixed wiring. Translate g inverse and spin-one slot insertion semantics, verify 1/2 and orientation sign; no fitting. Derive vector/weighted Hilbert-Schmidt relative error from Var(T). Candidate names figI_spinor_semantics, figI_eq_signed_half_spinDot, figI_proportional_error.
Acceptance: four exact pair matrix checks and actual diagram orientation ledger; if source sign unresolved mark as scoped component theorem only.

## P05-S07 — coherent POVM construction (P1/P2, ORTHODOX)
Reuse representation, conditional finite moment interface first if necessary. Prove normalization, covariance, beta first/second moments, norm bounds. Exact beta controls. Distinguish auxiliary measurement from simultaneous readout of noncommuting observables.
Acceptance: proper positive identity resolution, 230 basis cases, j=0 handled, proof not assume coherent input; no physical joint hidden-variable claim.

## P05-S08 — multi-direction theorem (P1/P2, DERIVED)
Combine calibrated Var(T) and product POVM moment proof; common state; fixed finite r. Quantitative existence witness, compactness, rank≤3 and positivity after limiting. Verify negative example independently valid pairs incompatible / independent mixed spin no variance collapse; do not assume rank. Separate partial result (PSD Gram only) if rank proof incomplete.
Acceptance: finite error ledger and convergence, common state explicit; rejecting absent common state and growing-r uncontrolled.

## P05-S09 — triple orientation and noncommutation (P1, DERIVED)
Prove overlapping-pair commutator and Robertson bound, sign determinant coherent product; mirror/time reversal controls; relate to P03 collapse without identifying triple orientation with knot chirality/antimatter. Show static diagram order vs actual sequential measurement order.
Acceptance: three orthogonal coherent directions vs reflection, pair data invariant, triple flips; noncommuting projectors and rank-deficient cases.

## P05-S10 — conditional SST bridge (P2, SPECULATIVE-RESEARCH-TRACK)
Follow §7, explicit carrier assumptions and blind falsification. No new parameter fit or physical electron labeling. Preserve operational vs absolute space/time distinction, no claim of deriving distance/time. T066/T075–T077/T079/T080/T083/T084/T090/T092/T094–T096 plus P03 knot topology constraints.
Acceptance: defined measurement map or documented absence; dimensional check, no circularity, model-specific falsifiers, no SST promotion.

## P05-S11 — verification-only gate and handoff (P0)
Run targeted/integrated Lean build, lint, dependency/import cycle checks, inspect #print axioms and review sorry/admit/new axioms against allowed baseline. Record commands, exit codes, hashes, exact fixtures, proof vs applicability vs empirical separately. No registry or release changes. Parent P03/P04 not silently edited; evidence links to them.
Acceptance: independent exact checker and actual kernel results separated; PASS only if run; all blocked/conditional statuses explicit. Handoff Paper 06 only after analysis authorization.

# 10. Verification gates

| Gate | Required evidence | Status in this draft |
|---|---|---|
| P05-G0 | Source digest, pages, current registry snapshot, no allocation | Source/metadata checked; local kernel baseline NOT_RUN |
| P05-G1 | Fixed theta norms, correct sign & graph normalization | External theta fixtures pass; Lean NOT_RUN |
| P05-G2 | B–E signed ratio and tree Born proof | Proposed; NOT_RUN |
| P05-G3 | F–G isometries, transfer complete, spectrum | External finite checks pass; Lean NOT_RUN |
| P05-G4 | F–H affine identity and variance, two independent estimators | External finite checks pass; Lean NOT_RUN |
| P05-G5 | Fig I 1/2 coefficient and exact depicted orientation | Component checks pass; source phase formalization open |
| P05-G6 | Coherent POVM exact moments and positive measure construction | Exact beta controls pass; full Lean NOT_RUN |
| P05-G7 | Joint Gram approximation, limit, PSD/rank | Mathematical derivation proposed; Lean NOT_RUN |
| P05-G8 | Triple direction, reflection, order negative controls | Proposed; NOT_RUN |
| P05-G9 | Physical map and independent experimental validation | BLOCKED — not supplied |
| P05-G10 | Complete kernel, lint, axiom & release review | NOT_RUN; no ALLOCATE_PUBLISH |

# 11. External checks, reproduction notes, and next paper

Exact Python Fraction and SymPy finite matrices (scratch checker p5_checks.py; no code committed). All external checks are only independent algebraic regressions:
- Fixed epsilon-pair binary expansion grouped by Hamming counts, 106 admissible triples 0..6; rational source theta formula.
- Actual normalized split/merge matrices (Dicke basis), seven (M,N) pairs; branch effect and both second-stage identities plus all three generator intertwining, 14 cases.
- Fig I inverse bilinear pairing in three symmetric-matrix basis, one-slot insertion, four label pairs exact negative half convention; sign flip as independent orientation.
- Exact beta first and second z moments 230 basis cases, n=1..20.
- Exact sharp and mixed repeatability examples and Wigner 6j zero (SymPy conventional comparison; tetrahedron diagram adapter outstanding).
- No local Lean/lake run, no reference physical dataset, no GPU or CPU (central processing unit) physical simulation executed, no registry changes.
- P05 source is concise and omits detailed proof; proposed operational theorem under explicit maximal-channel CG model. Full Penrose/Moussouris comparison pending.

Next source P06: J. Moussouris, *Quantum Models of Space-Time Based on Recoupling Theory*, Oxford doctoral thesis (1983 copyright, Oxford archive 1984 publication). It provides a different proof of the spin-geometry theorem and Regge–Ponzano decomposition, and explores Poincaré group recoupling; inspect actual thesis before importing results. Preserve P05 as independent quantitative operational route; distinguish proof of spin geometry from full relativistic spacetime. No automatic implementation or publication.

# 12. Bibliography (copy-ready LaTeX; standard commands only)

\begin{thebibliography}{99}

\bibitem{PenroseCombinatorial1979}
R. Penrose (1979), \emph{Combinatorial Quantum Theory and Quantized Directions},
in L. P. Hughston and R. S. Ward (eds.), \emph{Advances in Twistor Theory},
Pitman, pp. 301--307 in the uploaded scan.
\url{https://math.ucr.edu/home/baez/penrose/Penrose-CombinatorialQuantumTheoryAndQuantizedDirections.pdf}.

\bibitem{PenroseAngularMomentum1971}
R. Penrose (1971), \emph{Angular Momentum: An Approach to Combinatorial Space-Time},
in T. Bastin (ed.), \emph{Quantum Theory and Beyond}, Cambridge University Press, pp.151--180.
\url{https://math.ucr.edu/home/baez/penrose/Penrose-AngularMomentum.pdf}.

\bibitem{PenroseNegativeDimensions1971}
R. Penrose (1971), \emph{Applications of Negative Dimensional Tensors},
in D. J. A. Welsh (ed.), \emph{Combinatorial Mathematics and its Applications},
Academic Press, pp.221--244 (uploaded edition).

\bibitem{PenroseQuantizedDirections1967}
R. Penrose (1967), \emph{Theory of Quantized Directions}, handwritten manuscript.
\url{https://math.ucr.edu/home/baez/penrose/Penrose-TheoryOfQuantizedDirections.pdf}.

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

\bibitem{VarshalovichAngular1988}
D. A. Varshalovich, A. N. Moskalev, V. K. Khersonskii (1988),
\emph{Quantum Theory of Angular Momentum}, World Scientific.
\url{https://doi.org/10.1142/0270}.

\bibitem{NielsenChuang2010}
M. A. Nielsen and I. L. Chuang (2010), \emph{Quantum Computation and Quantum Information},
10th anniversary edition, Cambridge University Press.
\url{https://doi.org/10.1017/CBO9780511976667}.

\bibitem{Moussouris1984}
J. P. Moussouris (1984), \emph{Quantum Models of Space-Time Based on Recoupling Theory},
DPhil thesis, University of Oxford (copyright 1983; archive date 1984).
\url{https://doi.org/10.5287/ora-ovo4bykpp}.

\end{thebibliography}

Use \usepackage{url} or \usepackage{hyperref}. Sections 3–6 are independent mathematical derivations/proposed formalizations using standard spin representation and measurement background; citations do not imply their explicit formulas occur in the supplied seven-page source.
