# Constructive Euler equilibrium · ring calibration contract

## Normalization and equations

Use midpoint radius R₀ = 1, circulation Γ = 1, density 1 and meridional core area πα². The radial intersections of the core with the symmetry plane have midpoint 1, as in [Norbury (1973), Fig. 1 and Table 1](https://doi.org/10.1017/S0022112073001266). Positive U is the translating speed. In coordinates (r,z), set q = ψ − Ur²/2 − λ, so the core boundary is q = 0 and the relative velocity is w = (−∂z q, ∂r q)/r.

The constant ωφ/r branch is the Norbury comparison. The smooth branch uses ωφ/r = C exp(−0.02/q) for q > 0 inside the support and zero outside, with C fixed by circulation. Its independent stream-function values must be compared with the fitted positive interior field.

## Boundary and field residuals

- RΣ is the RMS of w·n on the held-out angular nodes. RΣmax is the maximum absolute value there. For a boundary parameter θ, the magnitude is |∂θ q| divided by r times the meridional curve speed.
- RHelm is the weighted root mean square of curl w − ω and div w, combining the squared Euclidean norms at held-out volume points. Report the patch-interior, patch-exterior and interface treatment separately.
- RLamb is the L² norm of w × ω − ∇B with Bernoulli function B. For the smooth model B′(q) = −F(q), where F(q) = ωφ/r. Compare derivatives and vorticity recovered independently of the fit.
- RPress is the L² norm of (w·∇)w + ∇p, with p = B − |w|²/2, using the same volume probes and independent field reconstruction. Report quadrature weights, domain truncation and refinement for the volume norms.

## Prequalification run

Use FP64 CPU quadrature on (12,72), (20,120), (32,192) radial and angular source nodes, with independently evaluated boundary probes and doubled source quadrature for each check. Fit six cosine modes with fixed area and midpoint. With polar origin at the midpoint, the first coefficient is minus the sum of the higher odd coefficients, which fixes the radial intersections symmetrically. Use α = 0.10, 0.20, 0.35. The screening limits are fixed for all solver attempts.

| Metric | Limit |
|---|---:|
| Finest-grid maximum boundary normal speed | 0.005 |
| Absolute finest-to-middle speed difference | 0.002 |
| Absolute allowance against the Norbury normalized reference | 0.005 |
| Smooth interior stream-function consistency, maximum | 0.02 |

For the patch use U/(Cα²). The direct Table 1 speeds are 1.0195 and 0.8488 at 0.10 and 0.20. At 0.35 compare against the bracket of adjacent values 0.6586 and 0.7402, with the same numerical allowance. The smooth branch has its own constitutive law and does not inherit these reference speeds.

The prequalification result covers the boundary fit, speed refinement, the patch reference and the smooth interior check. The full `RING_BENCHMARK_GATE` requires all six cases, the independent volume residuals with predeclared thresholds, and validation of the positive and negative controls. Use the existing [P2 obstructed circular profile](../Integration/RC10_P2_COMPARATIVE_TOPOLOGY.md) with its original parameter and interval provenance when validating the negative control.

The subsequent candidate verdicts are `CONVERGED_EQUILIBRIUM_CANDIDATE`, `RPO_OR_BREATHING_CANDIDATE`, `OBSTRUCTED_OR_SHEET_FORMATION` and `UNDECIDED_UNDER_RESOLVED`. Require converged steady residuals for the first, time-recurrence evidence with a rejected steady fit for the second, and a resolved obstruction or sheet signature for the third. Use the fourth if the applicable evidence is missing, unresolved or conflicting. These are numerical dispositions within the declared setup.

## Frozen volume evaluation

The [volume runner](ring_volume_verification.py) reconstructs the frozen source from the finest shape and profile parameters. Solve the second-order meridional Dirichlet problem `-(∂rr - r⁻¹∂r + ∂zz)q = r ωφ` on a Cartesian (r,z) mesh. Evaluate the box boundary by direct azimuth quadrature of the free-space vector potential, using separate meridional source nodes. Recover w and its derivatives using centered fourth-order stencils. This reconstruction does not use fitted velocities or the elliptic kernel of the fit.

Use spacings 0.02, 0.01 and 0.005 on [0.2, 1.8] × [−0.8, 0.8]. Repeat the finest solve on [0.1, 2.1] × [−1, 1]. Compare all solves in the same window, [0.42, 1.58] × [−0.58, 0.58], with cylindrical volume weights 2πr dr dz. In the constant-profile case report the discrete volume norms on either side outside the fixed collar |t−1| < 0.2, where t is the radius divided by the fitted support radius at that angle. Separately report boundary-normal speed and the pressure trace jump at 192 boundary points. The smooth case measures the volume residual on the entire window. Report the interior and exterior subnorms and the collar volume explicitly. The finite window and sampled interface tests define the scope of the numerical gate.

Report raw L² residuals and use the following dimensionless evaluation. Normalize Helmholtz by the L² norm of the supplied ω and Lamb and pressure by the L² norm of |w||ω|, over the same volume mask. Calculate ω from the supplied source and curl w independently from the reconstruction. Construct B from the piecewise constitutive law, and differentiate B and p numerically. For the patch use B = −Cq inside and zero outside. For the smooth profile integrate the specified exp law in q and use zero in the exterior.

| Evaluation | Limit |
|---|---:|
| Finest normalized Helmholtz, Lamb or pressure residual | 0.05 each |
| Absolute middle-to-finest change for each normalized residual | 0.025 |
| Absolute finest-to-expanded-box change for each normalized residual | 0.01 |
| Independent finest and expanded box maximum boundary-normal speed | 0.005, as in prequalification |
| Maximum pressure trace jump divided by U² | 0.02 |

Use exact nonzero steady controls with separately supplied vorticity and pressure. The ABC periodic field and the compact-radial smooth swirl column exercise all three differential operators on three Cartesian grids of 24, 36 and 54 points per side. The swirl column also checks T064 rigid-rotation acceleration at Ω = 0.4. Require the finest normalized residuals at most 0.005 and decreasing from first to last. Hill's translating sphere is a positive control for the meridional solve, discontinuous source and boundary tests. Use the same three meridional grids and volume limits, a fixed sphere collar |sqrt(r²+z²)−1| < 0.08 and the sphere arc with polar angle in [−0.7,0.7]. Use the exact boundary data from the Hill streamfunction. On the ABC data set pressure to zero as an injected fault. Require its finest pressure residual to exceed 0.10. Re-evaluate the circular patch negative control and retain the original independent P2 enclosure, scoped to its own profile.

The gate passes when the unchanged six prequalification cases, all six volume evaluations and the positive and negative controls pass. A missing input or unsuccessful execution is `NOT_RUN`; a completed audit with an unresolved or unmet requirement is `INCONCLUSIVE`. Supplementary reference comparisons remain separate from the frozen historical criteria.

### Numerical corrections after the initial evaluation

The initial evaluator used uniform 4 × 4 subcell quadrature. The production evaluator integrates fully covered constant-source cells exactly and uses a 16 × 16 midpoint rule in cells that may cross the interface. The band is bounded by the Lipschitz estimate for the signed polar radial gap. The volume and interface thresholds above are fixed.

For the Cartesian controls, the column uses the fixed box [−0.75,0.75]³ at every resolution. A residual already within 128 binary64 epsilons on both the first and last grid is treated as roundoff-level instead of requiring a strict decrease. A separate 90-point column calculation and a 0.0025 thin-patch calculation are sensitivity checks outside the gate's fixed grid ladder.
