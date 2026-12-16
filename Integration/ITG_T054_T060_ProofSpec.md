# RC7 → Intrinsic Torus Geometry: research proof specification

Status: ANALYTIC_DERIVATION + CPU_DIAGNOSTICS; NEW LEAN CERTIFICATION NOT_RUN.
Historical RC6.5.2 overlay receipts are separate from new RC7 proof evidence.
The original T036 proof body is in `proof_candidates/NativeRubanTwistRecovered.lean` (historical Probe); the complete certified overlay file has not been recovered byte-for-byte. The original T054 module is not present in the supplied archive. Do not claim recovered source solely from a certificate.

## T054 — actual general native ribbon

For positive coprime natural numbers p,q, R0>0, 0<b<1, define

C(t) = R0[(1+b cos(qt)) e_r(pt) + b sin(qt)e_z].

Use c=cos(qt), s=sin(qt), r=1+bc, U=c e_r+s e_z, H=-s e_r+c e_z.

C'/R0 = p r e_phi + qb H,

v=sqrt(p²r²+q²b²)>0, T=C'/(R0 v), B=T×U=(qb e_phi-pr H)/v.

U'=q H+pc e_phi. In the ordered positively oriented cylindrical basis the numerator of T·(U×U') is -pq (see candidate scalar identity). Hence B·U'=-pq/v. Positivity follows from r≥1-b>0. To prove embedding, equality of C(t) and C(s) yields both p(t-s) and q(t-s) in 2πZ by recovering azimuth from nonzero r and recovering poloidal sine/cosine from b>0. Bezout for coprime p,q then gives t-s in 2πZ. Explicitly build an actual ThinTube.Ribbon with parameter x in [0,1], t=2πx; T is unchanged by the positive reparametrization, U_x'=2π U_t', and actual Ribbon.twistDensity(x)=-pq/v(2πx). The unit-interval measure adapter gives:

Tw0 = -pq/(2π) ∫_0^(2π) [p²(1+b cos(qt))²+q²b²]^(-1/2) dt.

This is native framing-dependent, not a centerline-only invariant. It is independent of R0. Apply actual T047 connection and winding-increment proof to obtain Tw_m=Tw0+m. Scalar thin limit Tw0→-q does not imply an embedded ribbon at b=0 when p>1. The native proof for T(2,3) is already present in the historical Probe and should be integrated first. The exact general Ribbon constructor and integral identity are OPEN until kernel-checked.

## T055 — genuine sixth-order remainder

Let k=q/p and define f(b,c)=[1+2bc+(c²+k²)b²]^(-1/2), c=cos(qt). The normalized integral is -q times the angular mean of f. For any fixed 0≤β<1 and |b|≤β, c∈[-1,1], let d=c²+k², P(b)=1+2bc+d b², D=1+k², L=1-β, H=2(1+Dβ). Then P≥L², |P'|≤H, 0≤d≤D. The real function is smooth on an open neighborhood of the compact window. The sixth derivative follows by expanding P(b+h)=P(b)+P'(b)h+d h² and differentiating the outer x^(-1/2):

f^(6)(b,c)/6! = sum_{j=0}^3 [(-1)^(6-j) (1/2)_(6-j) (P')^(6-2j) d^j / ((6-2j)! j! P^(6-j+1/2))].

Here (1/2)_n=∏_{i=0}^{n-1}(i+1/2). Therefore

C(k,β) = sum_{j=0}^3 (1/2)_(6-j) H^(6-2j) D^j / ((6-2j)! j! L^(2(6-j)+1))

bounds |f^(6)|/6! uniformly. Taylor through degree 5 has |R_6|≤C(k,β)|b|^6. The odd coefficients integrate to zero by the shift t→t+π/q (q positive integer); prove exact interval-periodic integral invariance. The second coefficient is c²−k²/2. Fourth is c⁴−3k²c²+3k⁴/8. Using the exact angular moments 1/2 and 3/8 yields

Tw0 = −q[1 + (1−k²)b²/2 + 3(1−4k²+k⁴)b⁴/8] + R,

|R| ≤ q C(k,β)|b|⁶.

This is conservative, explicit, and valid on every fixed real compact window β<1; not a claim of a sharp remainder. If Lean's derivative API is difficult, first prove continuity of the sixth derivative jointly on the compact (b,c) domain and derive an existential finite uniform constant, then the explicit bound. Do not replace the integral/Taylor theorem by the candidate ring algebra.

Numerical controls: `Verification/itg_twist_numerical.py` independently calculates the scalar integral and Cartesian determinant from velocity/normal/normal derivative; 70 cases, N=2048,4096, b∈{0,.001,.02,.05,.15,.152,.154,.156,.35,.7}, seven coprime pairs. Negative b only tests analytic evenness, not geometry certificates. All six numerical checks passed. Binary64 tests are not rigorous quadrature error bounds or Lean proofs.

## T056 — native and added Gauss linking

Prove the general native outward offset C+epsilon U equals the same torus parametrization with b replaced by b+epsilon/R0, under 0<epsilon<R0(1-b). Prove disjointness using distinct poloidal radii, not the RC6.4 T(2,3) reach. For the native linking, adapt the actual T036 homotopy to collapse the inner core to a p-covered circle and compute oriented linking of the outer q-meridional winding through T012/T013. Preserve the actual sign convention; target -pq. Use actual periodic covering identities and Gauss integrals. For rotated normals separately establish a positive safe width (general compact embedded smooth centerline admits a tube, but RC6.5.2 concrete certification is not universal). Establish meridian +1 and actual winding homotopy, then SL_m=m-pq. Do not close this from a symbolic label or invoke hLocal unproved.

## T057 — Poloidal Gear without physical selection

C(t+2π/q)=R_z(2πp/q) C(t), with the corresponding native frame equivariance. The speed is periodic with shift 2π/q, so angular and normalized arclength phases each gain 2πm/q. An oriented material frame is invariant under that symmetry iff q divides m. For an exact profile rotational stabilizer C_ell, it is invariant iff q divides ell*m, equivalently m in (q/gcd(q,ell))Z. If C_ell is only a subgroup, sufficiency but not necessity follows; for axisymmetric profile, no discrete restriction. Only after establishing admissibility lattice and actual fixed quadratic energy coefficients E0,A,B, B>0, reuse T053 general_lattice_unique_minimizer_iff and general_lattice_midpoint_minimizers_iff. No claim that symmetry of the centerline forces physical admissibility or that ideal Euler transitions can change helicity.

## T058 — actual classical current-moment no-go

For integrable localized charge current j_Q and mechanical momentum density p_mech with integrable first moments, define μ=(1/2)∫ x×j_Q dV and L=∫x×p_mech dV. M>0, Q!=0, L!=0. If j_Q=(Q/M)p_mech almost everywhere then μ=(Q/2M)L, by linearity of the actual integral. With signed collinear relation μ=gQ/(2M)L, g=1. If using magnitude g=2M|μ|/(|Q||S|), require S=L (the full angular momentum in the definition) or a proven equivalent norm. Spin/field angular momentum cannot be omitted. For δj=j_Q−(Q/M)p_mech, μ=(Q/2M)L+(1/2)∫x×δj; under signed collinearity the condition for g is ∫x×δj=(Q/M)(g−1)L. Units: μ A m², L kg m²/s, Q/M C/kg, g dimensionless. RC7 vorticity alone does not provide j_Q, M, S or their coupling. No physical g=|Tw0| claim.

## T059 — conditional geometric response and anomaly

For (p,q)=(3,2), define candidate a_geom=(|Tw0|−2)/2. T055 yields a_geom=(5/18)b²−(47/216)b⁴+O(b⁶). Leading-order identification with α/(2π) implies b²=(9/5)(α/π); substituting gives a_geom=α/(2π)−(141/200)(α/π)²+O(α³). This coefficient −0.705 differs from the mass-independent QED second-order coefficient about −0.328478965579. It is a conditional model comparison, not a derivation of α or physical g. Calibrating b or a subleading coefficient to α or anomaly cannot establish independence. No geometry/radius fit performed. T(3,2) is not the same framed geometry as T(2,3) and inherits no RC6 reach/finite-core proof.

## T060 — dependency audit

The supplementary Python audit traverses the actual five RC7 graphs using the existing single-target audit and adds per-target paths (α, mass, charge, g, anomaly, Bohr radius, classical radius, Compton). It includes selection edges and retrospective exposure fields, rejects missing dependencies, cycles and omitted required edges; synthetic regressions pass. Explicit aliases are diagnostic names, not inferred physical equivalences. Existing graph omissions remain UNRESOLVED. A lack of a declared target path is never a certificate of independent provenance. The actual ITG routes, target contracts, parameter/model selection histories and G5 schema integration remain open.

## Required release acceptance

1. Verify parent RC7 fingerprints and all protected mathematics; recover exact local originals or compile a clearly labeled replacement without borrowing old proof status.
2. Merge only the two authorized historical results first. Preserve 1396 existing declarations; expected minimal merge 54 families, 1398 registered declarations if no extra public declarations. Recheck actual reverse coverage, no guessing counts after new work.
3. Complete T054, then T055; compile each lemma and register exact actual names only. T056–60 may be PARTIAL; mark exact obligations, do not claim new family verified without actual evidence.
4. Freeze source, run full `Verification/certify.py` with existing supported flags on Windows and Linux when available, preserve rejected runs; audit source binding and endpoint axioms. Run existing Python and new independent numerical suites. GPU NOT_RUN unless actually executed.
5. Export separately hashed local overlay artifacts (original/proposed files, old and new hashes, registry delta, source and cert manifests, commands, actual evidence). No historical RC7 rewrite, no release pointer advance from partial work, no commits/pushes.

## References (external comparisons only)

- J. H. White (1969), Self-linking and the Gauss integral in higher dimensions, American Journal of Mathematics 91, 693–728, doi:10.2307/2373348.
- M. R. Dennis and J. H. Hannay (2005), Geometry of Călugăreanu's theorem, Proceedings of the Royal Society A 461, 3245–3254, doi:10.1098/rspa.2005.1527.
- T. Aoyama, T. Kinoshita and M. Nio (2019), Theory of the anomalous magnetic moment of the electron, Atoms 7, 28, doi:10.3390/atoms7010028.
- J. Schwinger (1948), On quantum-electrodynamics and the magnetic moment of the electron, Physical Review 73, 416–417, doi:10.1103/PhysRev.73.416.
