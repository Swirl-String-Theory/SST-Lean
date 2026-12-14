# Gauss homotopy invariance and material flow

## Pointwise identity

Write \(g_i=\partial_i g\) with coordinates \((0,1,2)=(\tau,s,t)\). For a \(C^2\) map of a neighborhood into the unit sphere, define

\[
J=g\cdot(g_s\times g_t),\qquad
B_s=g\cdot(g_\tau\times g_t),\qquad
B_t=g\cdot(g_s\times g_\tau).
\]

Differentiating \(g\cdot g=1\) gives \(g\cdot g_i=0\). All three first derivatives belong to the same two-dimensional tangent plane, so their scalar triple product vanishes. The product rule leaves two mixed-partial terms in \(\partial_\tau J\). They agree with the terms from differentiating \(g_\tau\) in \(\partial_s B_s+\partial_t B_t\) by symmetry of the second derivative. The remaining terms are \(g\cdot(g_\tau\times\partial_s\partial_t g+\partial_t\partial_s g\times g_\tau)=0\). Thus \(\partial_\tau J=\partial_s B_s+\partial_t B_t\).

[`LinkingInvariance.lean`](../../SST/Vorticity/LinkingInvariance.lean) already contains the identity as `areaFlux_div_zero`. Its vector has coordinate entries \((J,-B_s,-B_t)\). The private lemmas `triple_partial` and `partial_commute` supply the product rule and mixed partials. `dot_triple_identity` implements the tangent-plane argument by Cartesian algebra. Exposing a reusable, public pointwise statement would require only a wrapper around this machinery.

## Integration and derivative

Use the closed parameter square with both endpoints identified in each variable and an open neighborhood of any compact time slab. Normalize the core difference to obtain \(g\). Smooth core positions on an open product and disjointness on the compact slab give a positive minimum separation and smoothness wherever the normalized difference is evaluated. In a classical differentiation-under-the-integral proof, joint continuity of \(\partial_\tau J\) on a slightly larger compact time slab times the parameter square gives an integrable constant bound on the derivative. The fundamental theorem of calculus reduces the spatial derivatives to the opposing sides. The closed-loop position identities in time, tangents along the unaffected parameter, and matching moving seam velocities identify the values of the corresponding \(B\) on both sides. The factor \(1/(4\pi)\) then gives derivative zero for `gaussLinking` at interior times.

T013 already implements the integrated identity by applying a box divergence theorem to the time slab, which avoids differentiating under the integral. `timeFace_eq_of_matching_sides`, `areaFlux_first_seam` and `areaFlux_second_seam` cancel the four lateral integrals. `timeFace_eq_gaussJacobian` identifies the two time faces with the parameter-square integrals. `gaussLinking_eq_of_smooth_deformation` gives equality between any two times covered by the hypotheses. A derivative theorem would follow by eventual equality to a constant near an interior time using `HasDerivAt.congr_of_eventuallyEq`; at an endpoint use `HasDerivWithinAt` and the relative neighborhood. Endpoint equality already follows from the existing theorem. Neither route uses Gauss integrality, canonical sphere area measure or a sheet decomposition.

## Adapter to the Euler flow

The optional Euler bridge gives Cauchy transport and upstream gives the time-slice inverse and label derivative. Start with two independently embedded disjoint core loops on the chosen label interval. Use the same constructed flow for both loops. Time-slice injectivity preserves disjointness, and compactness supplies a uniformly positive separation on a finite slab. For T013, prove the core compositions jointly `ContDiffOn ℝ 2` on the required open products, or use a closed-slab reformulation with interior derivatives continuous up to the endpoints. `SmoothTimeField` and a time-slice label derivative alone do not supply that joint statement. The two advected loops also need the actual `MaterialLoop` identities with the same Euler velocity. This yields Gauss linking invariance independently of circulation. Apply T009 to the same material loops for the conserved circulations, then combine with T011's thin-tube flux and convergence hypotheses to obtain the mutual-helicity result. Helicity conservation from T010 uses its separate flux boundary condition.

An ambient isotopy statement for knot type still needs continuous time dependence of the ambient homeomorphism and a compatible inverse. A geometric tube certificate still needs an embedded initial disk-bundle chart, smooth cross-axis vorticity and quantitative reach. See the [proof-obligation matrix](EULER_PROOF_OBLIGATION_MATRIX.json).
