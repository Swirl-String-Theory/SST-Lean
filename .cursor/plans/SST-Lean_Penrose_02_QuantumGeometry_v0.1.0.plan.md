---
title: "SST-Lean — Penrose 02: Operational Quantum Geometry & Symplectic Reduction"
plan_version: "v0.1.0"
date: "2026-12-26"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
source_commit: "ff8035b5f92c278f7d53431d542390f35c8171e0"
target_repo: "Swirl-String-Theory/SST-Lean"
local_root: 'C:\workspace\projects\SST-Lean'
---

# 0. Cursor execution contract and scientific objective

Plan only; no implementation, commit, push, publish, theorem allocation or certification promotion authorized by this document. Use VERIFY_ONLY and one story per tranche. Before implementation inspect live HEAD, git status, pinned Lean/Mathlib toolchain, THEOREM_REGISTRY.json, proof/axiom records, existing release protocol and newest Canon/Rosetta. Reconcile against the audited commit; do not silently overwrite frozen parents (including historical RC8/RC9 decision gates). Any live version mismatch must be resolved before coding. Internal IDs P02-Sxx are not registry IDs. Reuse existing families where possible; reserve no T0xx identifiers without a live registry check and explicit decision.

**Objective:** separate operational clock and rod scaling, prove conformal and symplectic non-uniqueness/no-go results, then define the independent dynamical obligations needed to recover an effective metric from SST. The paper does not prove a continuous substrate, universal absolute time, local light-speed invariance from Euler, electron mass, or quantum gravity. Keep SST's distinctive hypotheses explicit on the SPECULATIVE-RESEARCH-TRACK.

**Source:** R. Penrose (1972), *On the Nature of Quantum Geometry*, in J. R. Klauder (ed.), *Magic Without Magic: John Archibald Wheeler*, W. H. Freeman, pp. 333–354. Uploaded electronic edition, 29 PDF pages, SHA-256 (Secure Hash Algorithm, 256-bit): `dcfd340015f6c6b95caa8feae7bb6c5f1f62a85cf5b33420ef24472ae90eaf13`. Page/figure references are electronic-edition pagination. Abbreviations: SST = Swirl-String Theory; PPN = parametrized post-Newtonian; GR = general relativity; KKS = Kirillov–Kostant–Souriau; CPU = central processing unit; GPU = graphics processing unit; RC = release candidate.

**Cross-plan:** Paper 01 (Angular Momentum) defines direction Gram and combinatorial probabilities. Reuse rather than duplicate. This plan can run its metric/no-go core independently; only the network-direction extension requires accepted Paper 01 lemmas.

# 1. Baseline audit and gap table

At commit ff8035b5f92c278f7d53431d542390f35c8171e0 the relevant registry entries were PROOF_DECLARED / CONDITIONAL / NOT_RUN. The original analysis inspected source and registry, not a fresh Lean kernel replay.

| Family | Actual source / theorem anchors | Gap |
|---|---|---|
| T075 | SST/ElectronClosure/SpinorConfigurationSpace.lean | Abstract spinor lift ≠ physical carrier |
| T080 | SST/ElectronClosure/FalsifiablePredictions.lean | Add metric closure/falsifier obligations (after review) |
| T082 | SST/Symplectic/CanonicalPoisson.lean; symplecticJ_skew_sq_and_group_closure, poissonBracket_jacobi | Reduction and ray transport, not metric determined |
| T083 | SST/Symplectic/VortexLiePoisson.lean; kksQuotientForm_nondegenerate_and_cartan_closed | Finite-dimensional carrier/ray reduction not supplied by quotient alone |
| T084 | SST/Relativity/LorentzGroup.lean: radarTime, radarDistance, twoWayRadarSpeed, operational_radar_monometricity_and_a009_falsifier | Radar speed identity uses c in distance definition; conformal cone statement does not determine metric |
| T085 | SST/Relativity/OpticalMetricPPN.lean; opticalIndexFromClock, canonical_bernoulli_swirlClock_optical_locking, ppn_lightDeflection_exact_integral_and_clockOnly_factor_two | Already has PPN factor-of-two no-go; independent spatial response still required |
| T086 | SST/Gravity/SwirlGradientPotential.lean; opticalActionLagrangian, newtonianGravField_grad_weakPoisson_and_clockBridge | Physical potential and spatial metric not identified from optical action alone |
| T087 | SST/Gravity/EquivalencePrinciple.lean | Universality of clocks/rods and weak equivalence must remain conditional |
| T088 | SST/Radiation/WavePropagation.lean | Wave equations/radiation models not a proof of torsional light mechanism in unforced Euler |
| T090/T091 | Existing Berry holonomy/topological eigenmode modules | Phase gauge not identical to spacetime geometry |
| T092/T095 | SST/Quantum/HilbertStatesBornRule.lean; SST/Entanglement/BellCHSH.lean | Measurement disturbance vs classical latent uncertainty |

T084 source (lines 508–531 in pinned snapshot) defines radarDistance(c,τe,τr) = c(τr−τe)/2, then explicitly proves twoWayRadarSpeed(...)=c. This is a true definitional identity, not a source-code error. Do not delete, change truth status or retroactively mark it FAIL. Record a separate physical-calibration gap. T085 already proves γ_PPN=0 gives half the standard weak-field deflection for the assumed metric; do not rebrand existing theorem as new proof.

# 2. Scope and proposed research file layout

- `SST/Research/Penrose/MeasurementScale.lean`
- `SST/Research/Penrose/ConformalGeometry.lean`
- `SST/Research/Penrose/JacobiTransport.lean`
- `SST/Research/Penrose/GeodesicReduction.lean`
- `SST/Research/Penrose/TwistorLinearAlgebra.lean`
- `SST/Research/Penrose/OperationalClosure.lean`
- `SST/Research/Penrose/Paper02.lean`
- `Integration/Penrose/paper02_evidence.json` and `paper02_audit.md`

Proposals, not existing paths. Verify imports, naming, release layout; reuse existing definitions where mathematically equivalent without overwriting. Paper 01 probability/Gram modules are optional imports at first.

```mermaid
flowchart TD
 A[P02-S01 source and registry] --> B[P02-S02 independent radar contract]
 B --> C[P02-S03 clock rod no-go]
 C --> D[P02-S04 conformal metric nonuniqueness]
 D --> E[P02-S05 PPN closure audit]
 A --> F[P02-S06 Jacobi and symplectic witness]
 F --> G[P02-S07 geodesic reduction]
 G --> H[P02-S08 twistor linear algebra]
 P[Paper01 direction Gram] --> I[P02-S09 ignorance witness]
 C --> J[P02-S10 physical bridge contracts]
 E --> J
 F --> J
 H --> J
 I --> J
 J --> K[P02-S11 audit decision gate]
```

# 3. Implementation stories

All snippets are candidate signatures/definitions for Cursor; not compiled source. Adapt Mathlib names to installed version. No sorry/admit/physical claims from axioms added solely for convenience.

## P02-S01 — intake, provenance, source errata (P0)

- Verify PDF/pagination and exact formulas pp. 6, 10–18, 22–26; capture electronic edition erratum evidence separate from corrected candidate definitions.
- Equation (1) p.6 repeats norm-reciprocal discrepancy from Paper 01; reuse P01-S04 witness.
- Eq. (18), p.22, transformed spinor on RHS suggests transcription typo; flag, do not implement a guessed corrected transform without independently sourced sign/index convention.
- Eq. (22), p.23, text says orthogonal but displays nonzero inner product. Formalize counterexample in P02-S08.
- Verify current registry/dependencies and classify ORTHODOX, DERIVED, SPECULATIVE-RESEARCH-TRACK. Never change experimental gates on mathematical evidence alone.
- Acceptance: pinned source/commit and all discrepancies reproducibly documented, no silent patching of paper or registry.

## P02-S02 — radar identity vs independent readout (P1, DERIVED)

Reuse T084 radarTime, radarDistance, twoWayRadarSpeed. Separate types/definitions for RadarLength computed using assumed c and an independently determined MaterialRodLength. Do not equate t (absolute substrate parameter) and τ (local operational time) or global rods and local rods without proof.

For static homogeneous patch with absolute length L>0, absolute propagation speed u>0, lapse A>0 and rod factor B>0:
`Δt=2L/u`, `Δτ=AΔt`, `L_rod=B L`.
Then measured two-way speed using independent rods is
`c_meas=2 L_rod/Δτ=B*u/A`.
Derive iff `c_meas=c ↔ u=c*A/B` for positive A,B,L,u,c. Contrast tautological T084 result using radar length defined from c. The rod factor must be physically or independently calibrated, not defined to force c. Static homogeneous test excludes advection/time-dependence, changing rod states, source-memory effects and anisotropy; generalization is separate.

```lean
namespace SST.Penrose.OperationalGeometry
def independentTwoWaySpeed (A B u : ℝ) : ℝ := B*u/A
def coordinateLightSpeed (c A B : ℝ) : ℝ := c*A/B
-- theorem independent_speed_eq_iff
--   (hA : 0 < A) (hB : 0 < B) :
--   independentTwoWaySpeed A B u = c ↔
--     u = coordinateLightSpeed c A B := ...
-- theorem radar_definition_identity ... := -- reuse T084
end SST.Penrose.OperationalGeometry
```

Acceptance: exact algebra, typed calibration separation, constructive counterexample with arbitrary positive u≠cA/B where radar identity holds but independent rod speed differs. Unit audit [A]=[B]=1, [L]=m, [τ]=s, [u]=m/s. No physical invariance claim from the iff alone.

## P02-S03 — clock/rod scale nonuniqueness (P1, DERIVED)

Static isotropic candidate metric with signature (-,+,+,+):
`ds²=−c²A²dt²+B²d x·d x`, A,B>0. For a null curve, |dx|/dt=cA/B with positive dt; show via squared norm, nonnegative root, positivity. Clock-only Swirl Clock A = sqrt(1−v²/c²), |v|<c, is conditional on the adopted model. Treat B independently.

- `same_clock_different_spatial_scale`: B1≠B2 implies distinct cA/B1 and cA/B2 for c,A,B1,B2>0.
- `common_positive_scale_coordinate_speed`: scaling A,B by same Ω>0 leaves cA/B unchanged.
- `null_coordinate_speed_iff`: equivalence for explicit diagonal metric and positive forward trajectory only.
- `clock_only_underdetermines_optical_index`: constructive two or three metrically admissible witnesses at fixed A; does not assert these are Euler solutions.
- `locally_inferred_speed_conditional`: independent rod/clock theorem plus independently assumed null law gives c.

Counterexamples: B=1 vs B=A at 0<A<1; B=1 may be clock-only; B=A yields optically flat coordinate paths despite nontrivial clock lapse. For v=0, A=1 alone still leaves B undetermined unless asymptotic calibration B→1 is specified. v→c gives degeneracy A→0, excluded domain, not extend by division. With shift/advection or anisotropy use full cone tensor; do not apply scalar ratio outside scope. Absolute light propagation variable in background t,x is an SST hypothesis, not a proof that actual radiation follows the candidate null metric.

Numerical reference from previous 55-digit Decimal run with canonical v=1.09384563e6 m/s, c=299792458 m/s:
- β=0.0036486762785740260350; A=0.99999334355855297923.
- B=1: u=299790462.4490570646 m/s; B=A: u=299792458 m/s.
- B=sqrt(1+β²): optical index B/A=1.00001331292720284415 (illustrative metric, not prediction).
- v=0 and A=B=1 recover Minkowski limit.
Acceptance: symbolic arbitrary positive variables, exact witness (c>0,A=1/2,B1=1,B2=1/2), numeric checks with no fitting, no physical promotion.

## P02-S04 — conformal cone vs full metric (P1, ORTHODOX/DERIVED)

Reuse existing T084 conformal null-direction identity, but explicitly distinguish covectors (g inverse) from vectors (g). Positive smooth conformal scaling ĝ=Ω²g gives vector cone invariance, inverse/covector scaling ĝ⁻¹=Ω⁻²g⁻¹. Prove for nondegenerate metric; record positivity to preserve orientation/conformal class, not just Ω≠0. Prove unparametrized null-geodesic preservation: use connection change
`∇hat_X Y = ∇_X Y + X(logΩ)Y + Y(logΩ)X − g(X,Y) grad(logΩ)`
and null tangent k gives additional term parallel to k. Affine parameters generally change. Derive only if smooth connection infrastructure available; begin with linear/matrix cone result, defer manifold general proof if unsupported.

Explicit full-curvature counterexample in 4D Lorentz signature (-,+,+,+), Riemann convention matching standard conformal scalar formula:
`g=η`, `ĝ=e^(2κx)η`, κ≠0 in m⁻¹.
`R(g)=0`, `R(ĝ)=−6κ² e^(−2κx)` in m⁻².
Weyl tensor zero in both; scalar curvature differs. If formalizing curvature, specify exact sign convention and coordinates, verify Christoffel/Ricci contractions symbolically, not merely assert the conformal formula. If Mathlib differential-geometric support is missing, formalize finite coordinate derivative algebra with an explicit interpretation contract, not claim full geometry theorem. Counterexample defeats null-path-only metric uniqueness, not reconstruction with appropriately calibrated clocks and matter data. Conformal factor cannot be recovered by ray paths alone.

Candidate signatures `vectorNullCone_conformal_iff`, `covectorNullCone_conformal_iff`, `nullGeodesic_pregeodesic_conformal`, `conformal_flat_nonzero_scalar_curvature_witness`. Acceptance: positive factor, inverse metric and affine parameter conditions explicit; nonzero curvature witness; distinguish Weyl vs Ricci; no new ontology assumed.

## P02-S05 — PPN closure and factor-two reuse (P1, DERIVED)

Reuse T085 actual theorem `ppn_lightDeflection_exact_integral_and_clockOnly_factor_two` and existing Cassini clock-only falsification. Weak field w=Φ/c², |w|≪1, model A²=1+2w, B²=1−2γ_PPN w. For A,B>0,
`n=B/A = 1−(1+γ_PPN)w+O(w²)`.
Do not claim universal Taylor bound without domain; choose compact |w|≤δ where 2δ<1, 2|γ|δ<1, prove using rationalization/derivative estimate with explicit constant. Reuse existing exact weak-field integral, factor γ=0 vs γ=1. Do not treat it as new theorem or empirically validate from numerical parameter fitting. Conditions: weak field, static isotropic metric, prescribed impact parameter; GR comparison standard, not a derivation from fluid.

For SST clock A=sqrt(1−v²/c²), v local characteristic swirl, algebraic mapping Φ=−v²/2 IF lapse identified as A²=1+2Φ/c². This is a candidate mapping not physical potential derivation from Euler. No use of observed deflection to set B and then claim prediction. Recover B from physical rod/matter response or independent field equation. In the static spherically symmetric case, require comparison with independent clock/redshift, light deflection, travel delay and tidal response. Record whether G8/G9 measurements are actual or just target comparisons. Candidate `isotropicIndex_weakField_remainder`, `clockOnly_metric_not_full_ppn_closure`.

Acceptance: certified remainder under assumptions, T085 reused, physical closure remains UNRESOLVED unless independent B derived and tested. Absolute vs operational times/distances carefully documented.

## P02-S06 — Jacobi/Lagrange invariant and constructive symplectic no-go (P1, ORTHODOX)

From pp. 12–18. In a transverse frame, take real vector differentiable deviation fields ξ,η satisfying ξ''+R ξ=0, η''+R η=0 with R=Rᵀ. Use λ length parameter (m), ξ/η lengths, R units m⁻². W=ξᵀη'−ξ'ᵀη, derivative W'=ξᵀ(Rᵀ−R)η=0. This is directly verifiable as pointwise bilinear identity and differentiable conservation; on connected domain constant. For canonical phase (ξ,ξ') use compatible normalization/units or nondimensionalize by explicit L0. First-order generator K=[[0,I],[-R,0]] with canonical J: KᵀJ+JK=0. Hence for fundamental solution M with M(0)=I, MᵀJM=J. Reuse T082, not generic "symplectic implies curved" argument.

Two independent tests:
1. Exact rational finite matrices S(D)=[[I,D],[0,I]], D symmetric. Choose D=I and D=diag(1,2). SᵀJS=J for both; D blocks differ. This is a finite symplectic witness, not alone a realization by particular spacetime curvature.
2. Dynamical Jacobi example R0=0 vs R1=diag(1,−1) m⁻². At λ=1m, position-response blocks D0=diag(1,1)m and D1=diag(sin(1),sinh(1))m, for ξ(0)=0, ξ'(0)=I in chosen normalization. Prove ODE solution from trig/hyperbolic identities and initial conditions, preserve symplectic transfer matrix. Previous independent Python observed max symplectic residual 2.22e−16, determinants ~1; axis ratio 1.3966033468 vs 1. This is a mathematical optical-tidal model witness, not an actual SST field or claimed full spacetime realization.

Candidate Lean:
```lean
-- theorem jacobi_wronskian_deriv_zero
--   (ξ η : ℝ → EuclideanSpace ℝ (Fin n)) ...
--   (hR : ∀ t, (R t)ᵀ = R t) ... :
--   HasDerivAt (wronskian ξ η) 0 t := ...
-- theorem hamiltonian_generator_preserves_J ...
-- theorem symplectic_shear_of_symmetric_block (D : Matrix ... ℝ)
--   (hD : Dᵀ = D) : IsSymplecticMatrix (shear D) := ...
-- theorem symplectic_map_not_unique_transverse_response : ∃ M₁ M₂, ... := ...
```
Acceptance: exact rational witness and analytic ODE certificate separate, derivative regularity/symmetric R explicit, no approximate equality accepted as proof, no inference that ω determines metric/curvature. If derivative lemmas require infrastructure, prove algebraic generator identity first as subtranche.

## P02-S07 — geodesic phase-space reduction (P2, ORTHODOX/conditional)

Penrose pp.10–18 and pp.24–26. C=T*M (dim 8 for 4D spacetime), canonical one-form p·dx, ω=d(p·dx), use consistent sign and Hamiltonian convention (factor 1/2 changes affine-flow parameter only). H=1/2 g⁻¹(p,p); nonzero regular level excludes zero covector where dH degenerates. On C_K restriction of ω is presymplectic with kernel generated by X_H under dH≠0 and nondegenerate ω. Local smooth quotient by flow gives dim 6, if appropriate regularity/free proper action or local slice. Do not assert global quotient Hausdorff/smooth without hypotheses.

- Pure algebra first: kernel of ω restricted to regular hyperplane dH=0 spans X_H; show quotient induced form well-defined/nondegenerate and dimension drop.
- Local geometric version: Hamiltonian flow, conserved H, characteristic distribution, descended closed form if quotient exists. Reuse T082 and compare T083 KKS tangent quotient but do not identify their underlying spaces.
- Massless: nonzero null momenta with scale retained -> 6D space of scaled null geodesics; quotient momentum positive rescaling -> 5D projectivized ray space, contact structure locally under appropriate conditions (not symplectic). Do not quotient phase and rescaling interchangeably.
- Incidence family of rays through points carries extra structure; symplectic form alone insufficient (P02-S06).
- Global extensions/causal topology require explicit assumptions; Penrose discusses global hyperbolicity, non-Hausdorff issues without it. Existence of Cauchy slicing is not unique/physical absolute time.

Candidate `regular_hamiltonian_level_kernel`, `reduced_form_well_defined`, `reduced_form_nondegenerate`, `regular_reduction_dim`, `null_ray_projectivization_dimension`. Contact and global tools may be blocked; use explicit local finite-dimensional certificates first, mark unavailable proofs unresolved.

## P02-S08 — twistor algebra and source erratum witness (P2, ORTHODOX)

Pages 21–26. Define complex C⁴ carrier with Hermitian form signature (+,+,−,−), e.g. diag(1,1,−1,−1); Hermitian pairing h sesquilinear. Null Z iff h(Z,Z)=0; orthogonality h(Y,Z)=0, not ≠0 as rendered p.23 Eq.22. For individually null Y,Z, prove all linear combinations null iff h(Y,Z)=0 (use Y+Z and Y+iZ to force real and imaginary parts; conjugation convention explicit). For independent Y,Z, plane dim2; do not equate this elementary lemma alone with spacetime incidence theorem.

Exact witness Y=(1,0,1,0), Z=(1,0,−1,0): hYY=hZZ=0, hYZ=2, h(Y+Z,Y+Z)=4. Null, orthogonal independent witness Q=(0,1,0,1) paired with Y. Implement exact complex rationals if available or real/imag pair of rationals for computable witness, transfer to complex Hilbert space via algebra. Source Eq.(18) flagged but no corrected formula until convention independently verified. Later stage: incidence ω^A=i x^{AA'}π_{A'} and reality of x, null projective lines, conformal group SU(2,2) (special unitary signature 2,2), projective/kernel caveat. Full Kerr theorem (holomorphic/shear-free relation) and curved twistor complex structure are deferred, not introductory axioms.

Candidate `twistor_inner_hermitian`, `null_plane_iff_pair_orthogonal`, `nonorthogonal_null_pair_witness`, `twistor_phase_preserves_norm`, `null_incidence_requires_orthogonality` only once incidence model is constructed. Do not identify twistor Hermitian sign with SST matter/antimatter, or a massless twistor with an electron. Acceptance: exact witnesses, known paper discrepancy recorded, no protected or guessed notation.

## P02-S09 — ignorance vs geometric probability (P2, DERIVED)

Source pp.7–9. Reuse Paper 01 Gram constraint and probability definitions. For finite random latent q∈[0,1], conditionally independent replicate measurements, p=P(+)=E[q], P(++)=E[q²]. Difference Var(q)≥0. Equality iff constant q almost surely; finite proof via weighted square nonnegativity. Construct q≡1/2 vs equal mixture q=0 or1: same p=1/2, joint ++=1/4 vs 1/2, differences 0 vs 1/4. Use exact rational weights, require nonnegative normalized distribution, avoid hidden measurement disturbance assumption. In actual quantum sequential probes, measurement-induced-state-change may alter p' even when direction definite; compare independent preparations or explicit update law (T092 Lüders update), don't claim statistical witness universally infers geometry.

Candidate `latent_repeat_covariance_eq_variance`, `repeat_agreement_iff_latent_constant`, `same_single_probability_different_joint_witness`. Only construct Gram angles after operational well-definedness is established, including finite-spin correction. Acceptance: exact examples, conditional independence specified, distinguish state disturbance, ignorance and physical geometry.

## P02-S10 — independent Euler-to-metric/torsion bridge (P3, SPECULATIVE-RESEARCH-TRACK)

Main physics gap. Under SST background t and Euclidean x, incompressible inviscid unforced Euler, propose a derived observable map:
`fluid state -> independent clock response A, material rod response B (or full spatial tensor), wave characteristics/rays, tidal transfer R`.
Do not postulate torsional pulse wave equation, local light speed or gravitation and then claim derivation. Require explicit carrier and preparation/readout of independent physical units, background versus operational coordinates, no persistent source-speed assumption, and verify characteristics from linearization or validated reduction. Swirl Clock alone does not determine B; T083 symplecticity alone does not determine H or curvature. For general flow include shift/advection or anisotropy if derived, test static isotropic case separately.

Typed contracts, not unconditional theorems:
- `PhysicalClockResponse`, `PhysicalRodResponse`, `TorsionalPropagationLaw` (distinguish torsional phase from Kelvin filament bending), `IndependentMetricClosure`.
- Derived phase space map Φ from suitable reduced SST dynamics to ray/geodesic carrier with pullback ω and Hamiltonian matching (including time parametrization) and matching tidal/metric/clock observables; symplectic agreement alone insufficient.
- For geometry reconstruction, check incidence/holonomy + clocks/rods + null congruence shear; local frame patches/integrability do not by themselves imply global curvature.
- For mass/conformal breaking (paper p.19), analyze scaling of Euler/finite-core degrees of freedom, independent scale selection; core radius and action inputs provenance audited, no electron mass/hbar target feedback. Label as separate Electron Closure candidate only.
- Falsification: wrong independent two-way speed or preferred frame residual, wrong PPN γ, wrong ray focusing/shear, incorrect redshift/rod response; no empirical promotion until uncertainties and independently calibrated observations. Existing A009, T080, T085 gates should be reused if relevant, not duplicated.

Workbench if authorized: use live family_hierarchy.json/catalog_index.json to find compatible family/next ID, no blind reservation. CPU Python/C++ independent reference and actually executed GPU Intel Arc/NVIDIA CUDA (Compute Unified Device Architecture), per-backend seed, configuration, tests and raw outputs, resolution/time-step convergence, fixed physical horizon, conservation/perturbation, blind vs revealed, versioned checksums. Euler Trajectory Generator v0.4.0, Canonical Framework v1.1.2 and Ruban seed on trefoil-related trajectories, record nonapplicability if pure ray/metric toy benchmark. Pure theorem and exact arithmetic don't need GPU; physical lanes NOT_RUN absent execution. Separate model-internal candidate metric tests from actual derived fluid dynamics. No tuning to c/PPN target and claiming independent prediction.

Acceptance: named obligations/stop criteria, no physical closure promoted without proof and independent validation, document negative/underdetermined outcomes.

## P02-S11 — verification, integration and decision gate (P0)

Use actual repo gate commands after inspection, pinned toolchain and Mathlib. Build each module and aggregate then full regression; #print axioms and declaration dependency audit per endpoint; record foundational axiom set plus project axioms; no sorry/admit/opaque unverified premise masquerading as proof. Verify no change in prior theorem statements/certificates or registry unless authorized. Collect exact commands/results, witnesses, source/commit hashes, status dimensions (proof/applicability/provenance/empirical). Existing G7 independent review, G8 Workbench parity, G9 empirical remain separate. No scientific PASS from a symbolic identity or a toy matrix test. Stop before ALLOCATE_PUBLISH until explicit user decision.

# 4. Validation matrix and sequencing

| Gate | Acceptance |
|---|---|
| P02-G0 | Parent/source/registry/toolchain reconciled, errata ledger |
| P02-G1 | Radar identity boundary and independent readout iff + counterexample |
| P02-G2 | Clock/rod nonuniqueness and conformal cone/metric witness |
| P02-G3 | PPN reuse, calibrated vs derived provenance, certified remainder if in scope |
| P02-G4 | Symplectic/Jacobi exact invariants and constructive nonuniqueness |
| P02-G5 | Scoped regular geodesic quotient, twistor exact algebra, no unsupported global theorem |
| P02-G6 | Lean build, axiom audit, regression, evidence ledger |
| P02-G7 | Independent review explicit record |
| P02-G8 | Applicable Workbench parity CPU/GPU actually run; physical transport gates separate |
| P02-G9 | Empirical metrics/light speed/gravity tests with independent scales and uncertainties |

Current status before code: previous Python Decimal, numerical matrix symplectic and exact null-vector examples checked; new Lean signatures NOT_RUN, physical Euler bridge UNRESOLVED, independent dynamical lanes NOT_RUN. This proposal is not a new certification ledger.

Cursor must start P02-S01 → S02–S03 only. Then S04–S06 in small independently reviewed tranches. S07–S09 may be deferred until foundations (including Paper 01 Gram) are accepted. S10 is research-contract work, not permission to implement whole physical closure. S11 freezes audit before explicit allocation decision.

# 5. References

```latex
\bibitem{Penrose1972QuantumGeometry}
R. Penrose (1972), On the Nature of Quantum Geometry,
in Magic Without Magic: John Archibald Wheeler,
J. R. Klauder (ed.), W. H. Freeman, pp. 333--354.

\bibitem{Penrose1971AngularMomentum}
R. Penrose (1971), Angular Momentum: An Approach to
Combinatorial Space-Time, in Quantum Theory and Beyond,
T. Bastin (ed.), Cambridge University Press, pp. 151--180.
\url{https://math.ucr.edu/home/baez/penrose/}

\bibitem{Penrose1967TwistorAlgebra}
R. Penrose (1967), Twistor Algebra,
Journal of Mathematical Physics 8, 345--366.
doi:10.1063/1.1705200.

\bibitem{Hermann1970}
R. Hermann (1970), Vector Bundles in Mathematical Physics,
W. A. Benjamin.

\bibitem{Flanders1963}
H. Flanders (1963), Differential Forms, with Applications
to the Physical Sciences, Academic Press.
```

# 6. Handoff and next paper

- [ ] P02-S01 audit without registry changes.
- [ ] P02-S02–S03 mathematical no-go core, separate physical measurement contract.
- [ ] P02-S04–S06 metric/PPN/Jacobi certificates, reuse existing T085/T082.
- [ ] P02-S07–S09 only after previous gates; paper 01 dependency explicit.
- [ ] P02-S10 open physical contract and new falsification proposal if appropriate.
- [ ] P02-S11 verify only; report exact state and await allocation authorization.

Paper 03 (Applications of Negative Dimensional Tensors) may strengthen Paper 01's tensor/norm algorithm and Paper 02's twistor algebra, but is not part of this plan until analyzed separately.
