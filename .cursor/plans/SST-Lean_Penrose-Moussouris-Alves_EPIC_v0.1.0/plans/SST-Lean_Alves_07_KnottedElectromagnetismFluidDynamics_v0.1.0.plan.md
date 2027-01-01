---
title: "SST-Lean — Alves et al. 07: Knotted Electromagnetism and Fluid Dynamics"
plan_version: "v0.1.0"
date: "2026-12-30"
status: "PROPOSED / VERIFY_ONLY / NO_ALLOCATION"
source_commit: "ff8035b5f92c278f7d53431d542390f35c8171e0"
target_repo: "Swirl-String-Theory/SST-Lean"
---

# 0. Contract, provenance and scientific boundaries

Primary source: D. W. F. Alves, C. Hoyos, H. Nastase, J. Sonnenschein (2017), *Knotted solutions for linear and nonlinear theories: Electromagnetism and fluid dynamics*, Physics Letters B 773, pp. 412–416, DOI https://doi.org/10.1016/j.physletb.2017.08.063, arXiv:1705.06750. Supplied PDF `upload/penrose.pdf` (misleading filename preserved), 355194 bytes, 5 pages, SHA-256 83ffd8c0012ff180ffa9fc4defbdb4a0839e6c54148e85b1ecdc54d8254548ca. All five pages read from extracted text; published p415 eqs (34)–(41) visually checked. Eq (43) is audited below under the two-component interpretation in the surrounding text; reconfirm notation before coding. Related longer paper arXiv:1707.08578 is supplemental, not an eighth supplied source or an independently completed analysis.

HEAD rechecked ff8035b5f92c278f7d53431d542390f35c8171e0; THEOREM_REGISTRY.json schema 3, 94 entries. Relevant entries are PROOF_DECLARED / CONDITIONAL / empirical NOT_RUN at metadata level; no Lean replay in this analysis. Recheck live toolchain, Canon/Rosetta, import graph, source version, registry before implementation. This is a plan with exact symbolic reference checks, not a Lean proof or an empirical result. No edits to target repository, no new registry IDs, no ALLOCATE_PUBLISH, no automatic Workbench implementation. P07-Sxx/Gxx are local story/gate labels.

Distinguish four distinct objects: (1) electromagnetic fields in vacuum; (2) hydrodynamic potential analogy; (3) null stress tensor regarded as pressureless relativistic dust; (4) nonrelativistic 3D incompressible Euler material flow. Do not equate any two without proving the relevant field equations, units, domain and boundary conditions. Distinguish E/B-line topology, vorticity-line topology, velocity-line topology, oriented link diagrams, winding/Hopf index, physical helicity with amplitude, and quantum spin/helicity eigenvalues. All seven supplied papers now have research plans; none is declared empirically validated.

# 1. Source map and audit

| Printed page / PDF page | Equations | scope |
|---|---|---|
| 412 / 1 | (1) | complex Riemann–Silberstein Maxwell vacuum |
| 413 / 2 | (2)–(16) | Bateman ansatz, Hopfion, powers, Rañada/Clebsch, Hopf index, local invariant Lagrangian |
| 414 / 3 | (17)–(29) | nonlinear constitutive equations; Euler helicity; potential analogy; fixed-time initial conditions; stereographic construction |
| 415 / 4 | (30)–(41) | rational maps and helicity; null dust; Hopfion energy/velocity; dimensional reduction |
| 416 / 5 | (42)–(43) | special planar steady solution, reverse initial-condition recipe, references |

Source correction/pitfall ledger:
* (3) plus nullity alone is not sufficient for Maxwell: impose Bateman differential relation or directly check curl/time identity.
* (7) uses angular coordinate, generally not a globally smooth single-valued function. (9) is not a way to get nonzero integral from an everywhere regular scalar gauge on a closed manifold. Patch/boundary accounting is necessary.
* (14) equals an integer for normalized pullback of unit-area 2-form, not arbitrary scaled E/B fields. Bateman amplitude scaling preserves field-line geometry but scales helicity quadratically.
* (16)–(18) apply to differentiable local algebraic Lagrangians in invariants with Maxwell gradient normalization at null point, not arbitrary nonlinear higher-derivative/nonlocal QED actions. Eq (16) restricted sum is sufficient, not the most general smooth invariant Lagrangian. No quantum-state proof.
* (21)–(22) are helicity conservation under regularity/boundary assumptions; nonzero helicity is not necessary for knotted vorticity, nor sufficient for a particular knot or stability. (27)–(28) supply initial data, not solution-level correspondence. Incompressibility requires solving an additional divergence constraint.
* (33) vs (36): published (36) has an extra factor 2 for F=E+iB and the stated density. Correct ratio is i F×F*/(F·F*) for dimensionless velocity. Explicit origin fixture below.
* (35) specifies only v_z². From (3)–(4) and (33), v_z=(R_perp²−1−τ²)/(1+R_perp²+τ²) with τ=t−z. Cannot take positive square-root everywhere.
* (38) as printed is not the stated beta=v_perp/(1−v_z) for this branch. Exact ratio is smooth; paper's expression has pole on R_perp²=1+τ². At x=1/2,y=τ=0 it gives beta_y=+4/3 vs exact −1/2 (orientation ε^xy=+1 fixed by (35)/(41)). Even changing orientation cannot fix magnitude. Do not import proposed shock as Hopfion deduction.
* (40) pressure identification requires curl-free RHS and planar solenoidality. Hopfion satisfies both at τ=0, not for general τ. (43) must use 1−v_z=1∓sqrt(1−|v_S|²), nonzero, after imposing |v_S|≤1 and branch. Printed 1−v_S² is not this denominator under the stated two-component interpretation. At r=1 in (41) at τ=0, |v_S|=1, v_z=0, actual denominator 1, printed denominator 0. Reverse recipe only initial data.

# 2. Euler to effective electromagnetism (ORTHODOX / DERIVED)

For smooth unforced constant-density Euler on ℝ³ or suitable periodic/bounded domain:
$$
\nabla\cdot v=0,\qquad \partial_t v+(v\cdot\nabla)v=-\nabla h,\quad h=p/\rho_f,\quad \omega=\nabla\times v.
$$
Write the SI map with a constant coefficient κ (kg C⁻¹):
$$
A_{eff}=\kappa v,\quad \phi_{eff}=\kappa h,\quad B_{eff}=\kappa\omega,\quad E_{eff}=-\partial_t A_{eff}-\nabla\phi_{eff}=\kappa(v\cdot\nabla)v.
$$
Lamb identity: (v·∇)v=ω×v+∇(|v|²/2). Homogeneous Maxwell identities follow from commuting derivatives without using dynamics. They do NOT suffice for inhomogeneous ones. In SI [A]=kg m C⁻¹ s⁻¹, [φ]=kg m² C⁻¹ s⁻², [B]=kg C⁻¹ s⁻¹, [E]=kg m C⁻¹ s⁻². κ is independent / unspecified, not derived as m_e/e by topology; T073 existing calibrated adapter must remain conditional.

Falsifiers: rigid rotation v=(-Ωy,Ωx,0), h=Ω²(x²+y²)/2 is smooth local Euler, div E_eff=-2κΩ²≠0; do not extend infinite-domain energy statements to this polynomial. Periodic shear v=(U sin ky,0,0) at constant h gives E_eff=0, B_eff,z=-κUk cos ky and curl B_eff=(κUk² sin ky,0,0)≠0. Thus vacuum Gauss and Ampère fail independently on actual Euler solutions. Incompressibility implies pressure Poisson Δh=-Σ_ij ∂_i v_j ∂_j v_i; it is not vacuum Gauss, unless source vanishes. Reverse mapping A→v fixes physical velocity, not arbitrary gauge.

# 3. Helicity balance, patches, scaling, knot-information guards (ORTHODOX / DERIVED)

Let q=v·ω. Under C² smoothness and unforced barotropic Euler (for SST incompressible),
$$
\partial_t q+\nabla\cdot[qv+(h-|v|²/2)\omega]=0.
$$
Prove by differentiating q, vorticity transport and vector identities. Integrate with zero integrated normal flux or integrable decaying fields. In 3D SI [H_v]=m⁴ s⁻². For A→A+∇χ the magnetic helicity difference is the boundary integral ∮χ B·n; divergence-free B is insufficient without boundary/decay (or relative helicity on open domains). Global smooth single-valued Clebsch potential v=λ∇μ+∇Φ yields q=div(Φ∇λ×∇μ), hence H=0 with suitable boundary. Nonzero H obstructs that global chart, not local Clebsch charts. Reuse T009/010/011/013/015/016/049/063/083. Preserve material tube and field-line regularity: reconnections/zero field and loss of smooth flow can invalidate topology transport. The Hopf-index definition needs normalized area 2-form Ω with integral 1, compactification S³, pullback dA, orientation and regular fibers. Then ∫A∧dA = Hopf invariant. Prove gauge independence and pullback/linking via separately certified topology; do not assume helicity integer for dimensional fields.

Amplitude a: H[av]=a²H[v]; positive scaling changes neither regular instantaneous unoriented field lines nor embedding topology but continuous H. P03 bracket at A=-1 loses knot type/chirality; integer Hopf index or Alexander polynomial alone also not complete; framing and topology certificates separate. P06 quantum relative helicity is not H_v or H_m. T066–T068 scale non-selection applies; no Γ, r_c, ħ, charge, mass, stability or statistics selected.

# 4. Maxwell Hopfion, exact symbolic construction (ORTHODOX / DERIVED)

Use dimensionless x,y,z,t; physical x=L x', t=L t'/c and complex RS field F=E+i cB in SI after E normalization. In formulas hereafter primes omitted, c=1. Let R²=x²+y²+z², Q=R²−t²+1+2it,
$$
\alpha=(R²-t²-1+2iz)/Q,\quad \beta=2(x-iy)/Q,\quad F=\nabla\alpha\times\nabla\beta.
$$
Q never zero for real arguments: if imaginary part zero then t=0 and real part R²+1>0. Prove F=i(∂_tα∇β−∂_tβ∇α), div F=0, curl F=i∂_tF and F·F=0 (bilinear complex dot, not Hermitian norm). Chain rule F_{m,n}=mn α^{m−1}β^{n−1}F, for m,n≥1; more generally f'(α)g'(β)F for regular holomorphic f,g, hence null same normalized Poynting velocity where multiplier and F nonzero, energy density times modulus squared. This shows velocity alone cannot identify the entire EM topology or amplitude family. At zeros no normalized flow. Distinguish winding mn of the normalized S³ map with domain/orientation proof from knot type of every field line and Rañada Hopf index; do not identify them without certificate (e.g. m,n not necessarily coprime). Euclidean rational checks in evidence/p7_checks.py confirm all four differential identities plus density and velocity exactly in SymPy. Lean polynomial rational normalization is future work.

Rañada construction: normalized S² area pullback, closed F for smooth map to S²; for paired F,*F representation validate dual compatibility before Maxwell. Global Euler/Clebsch coordinates cannot cover nontrivial Hopf map. The winding/linking and stereographic map proofs need orientation conventions and regular values; holomorphic multiplier at zeros handled separately.

# 5. Stronger explicit 3D incompressible initial-data route (DERIVED, not from paper verbatim)

At t=0 set D=1+x²+y²+z². Define complex potential P=(α∇β−β∇α)/2, A0=Im P. curl P=F by Leibniz and curl grad=0. Exact magnetic component
$$
 A_0=D^{-2}(2(xy+z),\,1-x²+y²-z²,\,-2(x-yz)),\qquad B_0=\nabla\times A_0=4A_0/D .
$$
Direct exact identities: |A0|²=D⁻²; A0·B0=4D⁻³; div A0=2y/D². Thus A0 is not a valid incompressible velocity as given. Integral ∫ℝ³ 4D⁻³ dx=π² (positive for this convention), finite and non-integer unnormalized. This is a direct constructive electromagnetic helicity check, not just source citation. The Coulomb/Leray projection v0=P_sol A0 in L² has div v0=0, curl v0=B0, and H(v0)=H(A0)=π² by orthogonality of gradients and solenoidal B0. Prove Sobolev regularity (A0 smooth, derivatives decay, belongs to H^s for each nonnegative integer s; projection bounded in H^s using Fourier multiplier); enforce behavior at infinity rather than assume compact support. The whole-space Biot–Savart construction in T015 has compact support hypotheses; extend to this decay class or use L² Fourier/Leray projection, not unguarded reuse. The theorem is conditional until the analytic implementation is proved. Local smooth Euler evolution for smooth Sobolev s>5/2 divergence-free initial data is classical; no global in time regularity/stability claim. Vorticity lines at initial time coincide with B0 lines; topology transport needs smooth material diffeomorphism and nonzero vorticity line.

Second independent short algebraic fixture (not compactly supported) avoids needing projection for velocity: choose dimensionless w0=B0/4=A0/D. It is curl(A0/4), so divergence-free, smooth, finite energy. Its velocity streamlines equal those of B0, but its vorticity lines need separate analysis; do NOT call it the same vortex topology. Since curl(fA)=∇f×A+f curl A,
$$
w_0\cdot\nabla\times w_0=4D^{-5};\quad H(w_0)=5\pi²/16;\quad \int |w_0|² dx=\pi²/8.
$$
This provides a finite nonzero-helicity initial witness, alternative to null dust. Verify by radial integral via beta/gamma or elementary trig integral. No steady Euler claim. For v=U w0(x/L), ∥v∥∞=U at origin, H=(5π²/16)U²L², E_kin=(π²/16)ρ_f U²L³. For projected A0, H=π² U²L² but ∥v∥∞ not fixed to U by projection. These are freely normalized examples, not predicted particle observables.

# 6. Null stress tensor (ORTHODOX / DERIVED)

In SI define u_EM=ε0(|E|²+c²|B|²)/2, S=ε0 c² E×B. Null conditions |E|²=c²|B|², E·B=0. If u_EM>0 define n=S/(c u_EM), V=c n. Cauchy identity
$$
u_{EM}²-|S|²/c²=(\epsilon_0²/4)[(|E|²-c²|B|²)²+4c²(E\cdot B)²].
$$
Hence |V|=c precisely at nonzero null field. At zero field ratio undefined. With x⁰=ct, signature (-,+,+,+), k=(1,n), T^{00}=u_EM, T^{0i}=S^i/c, T^{ij}=−σ_Maxwell^{ij}, null T=u_EM k⊗k, k·k=0. Spatial stress nonzero in propagation direction (zero isotropic proper pressure does not mean vanishing stress); no timelike rest frame or massive four-velocity. Reuse T073/T081/T084/T088/T089. ∂_μT^{μν}=0 yields
$$
\partial_t u_{EM}+\nabla\cdot(u_{EM}V)=0,\qquad (\partial_t+V\cdot\nabla)V=0
$$
where positive density. Not incompressible Euler; continuity conserves energy density, not constant SST mass density. Plane wave E=(E0 cos(kz−ωt),0,0), B=(0,E0 cos(...)/c,0), on nonzero patch V=c e_z with zero curl. Nullity does not imply knottedness or photon quantization. Non-null static crossed fields need not saturate ceiling. Use source-free Maxwell for force-free stress conservation, no converse inferred from dust alone.

RS normalization audit: F×F*=-2i E×B in c=1, F·F*=|E|²+|B|². Exact n=iF×F*/(F·F*) (using SI F=E+i cB likewise n dimensionless). Printed (36) with 2i gives twice n. At origin F=(-4,4i,0), u=16, n=(0,0,-1), printed norm 2 violates nullity. Candidate lean theorem equality under nonzero denominator; negative fixture.

# 7. Exact Hopfion dust and reduction (DERIVED)

Set τ=t−z, R_perp²=x²+y², D=1+R_perp²+τ². The dimensionless fields from the actual Bateman F are
$$
u=16D²/[(R²-t²+1)²+4t²]^3,
\qquad n=\frac{(2(y+τx),\,2(-x+τy),\,R_{\perp}²-1-τ²)}{D}.
$$
Exact symbolic checks: |n|²=1; ∂_t n+(n·∇)n=0; ∂_t u+div(un)=0. Most important:
$$
\nabla\cdot n=4τ/D,\qquad n\cdot(\nabla\times n)=4/D.
$$
Not incompressible: sample (t,x,y,z)=(1,0,0,0) div n=2; dimensional divergence c/L times this. At fixed physical time, helicity density not integrable: on centered ball of radius R about (0,0,t),
$$
\int_{B_R}n\cdot\mathrm{curl}\,n\,d³x=16\pi(R-\arctan R).
$$
Linear divergence, arbitrary subtraction scheme requires specifying regulator/counterterm; no canonical finite H or fixed SST mass from this field. ∫u finite, different quantity. For dimensional velocity V=c n the helicity prefactor is c²L². Scaling n to U does not repair div or yield same physical Maxwell field. A constant density pressureless incompressible field would require div=0; fails exactly.

Light-cone map: in c=1 use x⁺=t+z, τ=x⁻=t−z, ∂_+n=0, 1−n_z=2(1+τ²)/D>0. Define β=n_perp/(1−n_z); exact:
$$
\beta=( (τx+y)/(1+τ²),\ (τy-x)/(1+τ²) ).
$$
Satisfies ∂_τβ+(β·∇_perp)β=0, div_perp β=2τ/(1+τ²) (compressible velocity equation; must supply separate reduced density continuity with appropriate x⁺ assumption or construct a density). Example planar flow map X(τ)=(I+τJ)X(0), J(x,y)=(y,−x); actually β at τ=0=J X; X=(I+τJ)X0, β=J(I+τJ)⁻¹X; determinant 1+τ², no finite-time planar shock in this specific exact β field. Uniform initial planar density evolves ρ2(τ)=ρ2(0)/(1+τ²), or transported nonuniform initial data; not the source 3D energy density. Paper's (38) contradicts explicit ratio. The light-cone reduction is not c→∞ and not physical SST time / swirl-clock reparameterization. Reject denominator singular branch n_z=1.

Fixed-τ planar velocity w=n_perp. div_perp w=4τ(1+τ²)/D². G=(1−n_z)∂_τ w has planar curl −16τ(1+τ²)(2R_perp²−1−τ²)/D⁴, so not generally a pressure gradient. At τ=0, both constraints hold:
$$
w=(2y,-2x)/(1+R_{\perp}²),\quad h_2=h_\infty-2/(1+R_{\perp}²),
\quad (w\cdot\nabla_{\perp})w+\nabla_{\perp}h_2=0.
$$
This exact *steady 2D* solution extends via w_z=0, z-independence to 3D Euler, but infinite total energy on full ℝ³ and zero velocity-vorticity helicity pointwise; 2D decay 1/r also gives logarithmically divergent energy. Not a localized 3D knot. For SST dimensional w=U w(x/L), p=p∞+ρ_f U²(h2−h∞), ω_z=−4U/[L(1+r²/L²)²]. Verify radial force sign and no τ evolution. Reverse data requires sign branch, unit disk velocity, and gradient integrability plus smooth solvability, not arbitrary steady-to-Maxwell promotion.

# 8. Nonlinear electrodynamics (ORTHODOX / conditional)

Take Lorentz scalars I=F_{μν}F^{μν}/2, J=F_{μν}(*F)^{μν}/2, with explicit signature/orientation and coefficient normalization; L(I,J) differentiable to required order near 0. Euler–Lagrange equation d(*G)=0, G a linear combination L_I F+L_J *F after consistent factors. For a smooth null source-free solution I=J=0 everywhere, L_I(0,0),L_J(0,0) constant; derivatives of coefficients vanish, both dF=d*F=0 imply nonlinear equations. Maxwell weak-field normalization L_I≠0; constant linear J term topological in source-free sector. Born–Infeld and local algebraic Euler–Heisenberg invariants meet assumptions where smooth/real; derivative corrections, nonlocalities, curved background, charges and quantum state/loop normalization are NOT covered. The reverse implication need not hold. Explicit derivative correction control: individual derivative invariants may not vanish simply from I=J=0; do not assert universal nonlinear model. No deriving Maxwell from Euler by invoking QED robustness.

# 9. SST dimensions, numeric controls and physical falsifiers

Use canonical scalar magnitude U=|v_swirl|=1.09384563e6 m/s, L=r_c=1.40897017e-15 m, ρ_f=7.0e-7 kg/m³. Labels in publications use the full canonical vector \mathbf{v}_{\!\boldsymbol{\circlearrowleft}}, ρ_E for energy density, ρ_m=ρ_E/c², ρ_core only in explicitly justified carrier model. Do not equate u_EM with ρ_f or ρ_core. Derived units / free normalization:
| scale | value SI |
|---|---|
| U/c | 0.003648676278574026 |
| L/U | 1.2880886766444368e-21 s |
| U/L | 7.763440655383073e20 s⁻¹ |
| 2πLU (only circular edge at speed U) | 9.683619203488876e-9 m²/s |
| U² | 1.1964982622700967e12 m²/s² |
| ρ_f U² | 8.375487835890676e5 Pa |
| U²L² | 2.3752846889138838e-18 m⁴/s² |
| π²U²L² (projected A0 witness) | 2.3443120219544634e-17 m⁴/s² |
| (5π²/16)U²L² (B0/4 witness) | 7.325975068607699e-18 m⁴/s² |
| (π²/16)ρ_f U²L³ (B0/4 kinetic energy; free normalization) | 1.4450912472964731e-39 J |
No canonical dimensional amplitude follows from the dimensionless solution. Null speed c ≈274.07 U is propagation/energy-flow speed, not material swirl velocity; cannot set U=c by paper. Limit U→0 at fixed L yields H~U², kinetic energy~U², no discrete Planck scale; L→0 at fixed U yields H~L² and energy~L³, vorticity scale~1/L, so regularity not uniform. No mass, charge, spin, fine structure or clock rate derivation. Density conversion ρ_m=u_EM/c² is legitimate for radiation energy, not a constitutive identification with SST fluid.

Minimal falsifier protocol (future, not run):
1. Exact analytic residual first (symbolic independent check, then Lean), divergence residual must vanish, with local counterexamples retained. Reject adopting null dust velocity as incompressible carrier.
2. Build Coulomb projection on converged grids / domains, measure ∥div v∥, ∥curl v−B0∥, H, E vs known fixture. Independent CPU and GPU if applicable; report mesh/refinement and boundary errors. Do not claim torus knot labels from helicity alone; trace certified regular field lines and linking, guard near zero / finite domain.
3. Evolve smooth Euler initial data conservatively, monitor circulation, helicity flux, energy and vortex-line transport. Separate numerical reconnection from real topology change. Long-time stability needs separate proof or physical observations.
4. To claim emergent EM, specify independent κ and evolution, predict all Maxwell residuals, wave speed/polarization, energy/momentum mapping and source/charge law without fitting target; compare with T073/T088/T089. Field correspondence or fitted κ is not closure.
5. Optical or ideal-fluid laboratory knots can test accessible topology/transport, not automatically femtometre SST medium. SST-specific blind prediction and uncertainty budget required. Empirical gate NOT_RUN.

# 10. Repository integration and implementation stories

Suggested new research namespaces/files under repository's existing research policy; reconcile with live files before creating. Reuse incumbent declarations, not duplicate. `SST/Research/KnottedFields/{PotentialMap,HelicityBridge,Bateman,HopfInitialData,NullDust,LightConeReduction,NonlinearVacuum,PhysicalBoundary}.lean` are proposed paths only. Registry owners T073 (effective EM, Maxwell), T089 (stress), T088 (radiation), T010/013/015/083 (helicity/transport), T049/050 (differential and pressure), T066–068 (nonselection), T075 (S³/SU(2) adapter), T081/084 (Lorentz), T096 (knot labels). Reuse P03 topological diagram guard but do not feed a spin network as velocity field. No claim T075 double cover proves Hopf knot carrier.

## P07-S01 — frozen source, conventions and errata (P0)
Record source SHA, source page numbers, exact corrections and types, SI versus normalized variables, existing declarations; run pinned baseline and check import cycles. Acceptance: seven source/plan links reconciled, correction ledger retained.

## P07-S02 — SI potential mapping and independent Maxwell obstructions (P1; S01)
Candidate `potentialMap_homogeneousMaxwell`, `rigidRotation_gaussCounterexample`, `periodicShear_ampereCounterexample`. Use differential identities and T073; explicit positive/negative controls and κ units, no gauge equivalence of physical v.

## P07-S03 — helicity, flux, gauge and Clebsch (P1; S02)
Candidate `helicityMap_scaleSq`, `gaugeHelicity_boundary`, `globalClebsch_zeroHelicity`; reuse flux/line-transport infrastructure. Explicit zero and sign reversal controls; global patch assumptions, integer normalized Hopf versus dimensional H.

## P07-S04 — verified Bateman rational Maxwell fields (P1; S01)
Candidate `hopfDen_ne_zero`, `hopfBateman_identity`, `hopfMaxwell`, `hopfNull`. Complex bilinear vs Hermitian dot, cross, derivative and polynomial clearing with nonzero denom. Exact source signs checked at sample and general rational identity. Do not assert all null complex gradients solve Maxwell.

## P07-S05 — power maps and normalized topological certificate (P1/P2; S03/S04/P03)
Candidate `batemanPower_chain`, `multiplier_poyntingInvariant`; smooth zero-field exclusion and energy scaling. Separate `HopfNormalizationCertificate` with compactification, orientation, regular value linking and computed normalization. Full degree/Hopf theorem only with topology infrastructure, otherwise DEFERRED, no axiom wrappers.

## P07-S06 — explicit finite-energy initial fields (P1/P2; S03/S04)
Candidate `hopfA_curl_eq`, `hopfA_div_wrong`, `hopfA_helicityIntegral`, `hopfBVelocity_divFree`, `hopfBVelocity_helicity`, `leray_preservesCurlHelicity`. Validate analytic projection hypotheses, decay and global integrals; choose Fourier/PDE real proof or defer projection while keeping exact B0/4 witness. Then conditional local smooth Euler transport via T049/T063; no global existence theorem or empirical stability. Record exact values and differentiability not just sampled mesh.

## P07-S07 — null Poynting identity and stress (P1; S04 / T073/T089)
Candidate `poyntingCeiling_gapIdentity`, `nullPoynting_unit`, `nullStress_rankOne`, `rsVelocity_correctFactor`. Nonzero conditions, SI, stress signs, plane wave and factor-two contradiction. Prove conservation-to-dust division only in positive density region.

## P07-S08 — dust exact solution and incompatibility (P1; S07)
Candidate `hopfDust_speedOne`, `hopfDust_continuity`, `hopfDust_advectiveZero`, `hopfDust_notIncompressible`, `hopfDust_helicityBall`. Prove radial improper integral divergence; no regularization promoted. Exact tests from script, not Lean proof yet.

## P07-S09 — light-cone and special steady Euler (P1; S08)
Candidate `lightCone_burgers`, `hopfBeta_exact`, `paper38_counterexample`, `planarPressure_curlObstruction`, `hopfPlanarSteady`, `reverseMap_branchGuard`. Check τ=0 vs general τ, pressure curl, denominator singular branch, zero 3D helicity of planar extension and no localized 3D carrier. Separate 2D density continuity from 3D EM u.

## P07-S10 — local invariant NLED null preservation (P1/P2; S04)
Candidate `nullMaxwell_solvesLocalNLED` derives EL via coefficient chain rule rather than assume conclusion. Algebraic Born–Infeld/Euler–Heisenberg instances conditional on differentiability; no derivative terms permitted without separate proof. Explicit non-null negative control, nonzero Maxwell limit coefficient.

## P07-S11 — physical interface and independent gates (P2; S02–S10)
Build type-separated `EffectiveEMMap`, `NullDustState`, `InitialVortexRealization`, and `SSTCarrierBridgeObligation`; latter stores missing constitutive law, independent scale normalization, dynamics, source law, empirical tests, not proofs by fields assuming bridge. Align P01–P06 kinematic interfaces and require separate carrier Hilbert structure and dynamics, no quantum statements from helicity. T066/068 nonselection and T073/088/089 wave closure. CPU/GPU reference protocol and empirical prediction blind/reveal. Physical status BLOCKED.

## P07-S12 — verify-only handoff (P0; all accepted scope)
Kernel targeted and root build, no sorry/admit/new unjustified axioms, #print axioms and transitive assumption audit, exact fixtures independent, source evidence ledger, review by independent human/agent explicitly authorized at implementation, immutable parents. No new registry IDs or publication without owner decision. Return gate table distinguishing DECLARED/LEAN_CHECKED/NUMERIC_REFERENCE/PHYSICAL_CONDITIONAL/EMPIRICAL_NOT_RUN.

# 11. Validation gates

| gate | requirement | state at drafting |
|---|---|---|
| P07-G0 | source+registry, pinned toolchain baseline | source/metadata checked; Lean NOT_RUN |
| P07-G1 | homogeneous map and two independent inhomogeneous counterexamples | derived; Lean NOT_RUN |
| P07-G2 | helicity, flux/gauge/Clebsch, normalization and topology guards | derived; Lean NOT_RUN |
| P07-G3 | exact Bateman differential identities and density | external exact symbolic checks PASS; Lean NOT_RUN |
| P07-G4 | power maps, Hopf and normalized linking | chain rule derived; full topology proof DEFERRED |
| P07-G5 | finite initial fields, integral, Leray control | potential fixtures exact; projection proof NOT_RUN |
| P07-G6 | stress, SI null ratio and eq36 correction | exact algebra and origin fixture; Lean NOT_RUN |
| P07-G7 | dust continuity, acceleration, div obstruction, divergent H | symbolic identities PASS; integral derived; Lean NOT_RUN |
| P07-G8 | reduction, eq38/43 branch, steady τ=0 | exact symbolic identities PASS; reverse prescription scoped |
| P07-G9 | local NLED preservation and derivative guard | derived; Lean NOT_RUN |
| P07-G10 | independent physical normalization/dynamics/empirical and Workbench | BLOCKED/NOT_RUN |
| P07-G11 | full Lean kernel + axiom + reviewer audit | NOT_RUN; no ALLOCATE_PUBLISH |

# 12. Reproduction record

Bundle includes `evidence/p7_checks.py` and `evidence/p7_potential.py` with recorded stdout and version. These are analytic reference computations, not Lean evidence. Coordinate symbol q represents light-cone time τ in script. Exact SymPy rational expression clearing, origin/point fixtures, not a floating PDE solver. Check separately any integral, topology, Leray, stress and NLED proof obligations not executed by those scripts. Source equations independently re-derived; typographical inconsistencies identified above are our audit, not a published erratum.

# 13. Bibliography (copy-ready LaTeX)

\begin{thebibliography}{99}
\bibitem{Alves2017Knotted}
D.~W.~F.~Alves, C.~Hoyos, H.~Nastase and J.~Sonnenschein (2017),
\emph{Knotted solutions for linear and nonlinear theories: Electromagnetism and fluid dynamics},
Physics Letters B \textbf{773}, 412--416.
\url{https://doi.org/10.1016/j.physletb.2017.08.063}.
\bibitem{Alves2017Full}
D.~W.~F.~Alves, C.~Hoyos, H.~Nastase and J.~Sonnenschein (2017),
\emph{Knotted solutions, from electromagnetism to fluid dynamics},
arXiv:1707.08578. \url{https://arxiv.org/abs/1707.08578}.
\bibitem{Moffatt1969}
H.~K.~Moffatt (1969), \emph{The degree of knottedness of tangled vortex lines},
Journal of Fluid Mechanics \textbf{35}, 117--129.
\url{https://doi.org/10.1017/S0022112069000991}.
\bibitem{Ranada1990}
A.~F.~Ra\~nada (1990), \emph{Knotted solutions of the Maxwell equations in vacuum},
Journal of Physics A: Mathematical and General \textbf{23}, L815--L820.
\bibitem{Kedia2013}
H.~Kedia, I.~Bialynicki-Birula, D.~Peralta-Salas and W.~T.~M.~Irvine (2013),
\emph{Tying knots in light fields}, Physical Review Letters \textbf{111}, 150404.
\url{https://doi.org/10.1103/PhysRevLett.111.150404}.
\bibitem{BornInfeld1934}
M.~Born and L.~Infeld (1934), \emph{Foundations of the new field theory},
Proceedings of the Royal Society A \textbf{144}, 425--451.
\url{https://doi.org/10.1098/rspa.1934.0059}.
\bibitem{ArnoldKhesin1998}
V.~I.~Arnold and B.~A.~Khesin (1998), \emph{Topological Methods in Hydrodynamics},
Applied Mathematical Sciences 125, Springer.
\bibitem{Kato1972Euler}
T.~Kato (1972), \emph{Nonstationary flows of viscous and ideal fluids in R^3},
Journal of Functional Analysis \textbf{9}, 296--305.
\bibitem{KlecknerIrvine2013}
D.~Kleckner and W.~T.~M.~Irvine (2013), \emph{Creation and dynamics of knotted vortices},
Nature Physics \textbf{9}, 253--258.
\url{https://doi.org/10.1038/nphys2560}.
\end{thebibliography}

# 14. Decision

Adopt algebra, helicity geometry, exact null stress and scoped initial-data construction as separate verification tracks. The projected Hopf potential is the most direct candidate route to a smooth incompressible vorticity carrier at an initial surface; actual smooth Euler dynamics are a separate step. Never import the normalized light-speed dust flow as incompressible matter. Do not treat Penrose/Moussouris combinatorial geometry as derived dynamics of that carrier; link only through explicit, independently tested contracts. This completes research planning for supplied Papers 01–07. Begin integrated epic at G0 and stop at verification handoff.
