# RC6.1 review remediation and native Ruban self-linking

## Review archive

The RC4 export regressions read the four members named by `Verification/export_rc4.py::CLAUDE_ARTIFACTS`. The RC6.1 review exporter includes those exact files with LF-normalized hashes matching the frozen RC6 SOURCE. It checks the source inventory against the current online kernel certificate, writes a SHA-256 manifest for the archive members, and runs the Python suite from an isolated extraction of the ZIP before publishing its acceptance record. The original RC6 and the original RC6.1 review ZIP remain available as provenance. The optional EulerBridge is included with its own pins.

## T036 proof boundary

| Obligation | Verified result or remaining input |
| --- | --- |
| Closed topological embedding | `rubanCenterlineCircle_isClosedEmbedding` embeds the angular quotient as a closed subset. |
| Smooth quotient embedding | Open. Establish smoothness and the immersion on the quotient in compatible local charts. |
| Native ribbon realization | `rubanTorusNormal_geometry` and `rubanReferenceRibbon_geometry` give the A008 unit normal and the concrete T014 ribbon with smooth periodic lifts. |
| Outward push-off separation | `rubanReferenceRibbon_pushOff_separated` bounds all centerline-to-edge distances below by the width `ε` for `0 < ε < R0(1-b)`. |
| Width invariance | `rubanReferenceRibbon_selfLinking_eq_of_widths` applies the T014 reduction to T013 on that width interval. |
| Exact native self-linking | `rubanReferenceRibbon_selfLinking_eq_neg_six` evaluates the actual Gauss integral of the reference ribbon with zero added turns at −6. |
| Full tubular chart | Open. Construct a smooth embedded disk-bundle map with an inverse, including the axis. |
| Quantitative reach | Open. The candidate `0.140385 R0` over `0.150 ≤ b ≤ 0.156` still needs proof. The outward edge separation estimate covers one normal direction and supplies no disk-bundle injectivity or nearest-point uniqueness. |
| Discrete-to-smooth correspondence | Open. Bound the Hausdorff, tangent, parametrization, curvature and global-separation errors for the pinned A008 polygon. |

The exact result assumes `R0 > 0`, `0 < b < 1` and `0 < ε < R0(1-b)`. The outer edge has the analytic angular positions for amplitude \(B=b+\varepsilon/R_0\). Equality of the actual tangents on the integration interval follows by uniqueness of the derivative. The first T013 deformation varies the inner amplitude in \((-B,B)\) with the outer edge fixed. Equality of points would force equality of their meridional radii, contrary to \(|a|<B\). The endpoint at zero amplitude is the twice-covered major circle. The proof next changes the major scale through positive values and the outside amplitude through \((0,2)\) to obtain the normalized pair. Those homotopies use disjointness of closed cores, which remains valid at outside amplitude one.

In the normalized pair, let \(u\) be the inner azimuth minus the outer azimuth, \(r=1+\cos w\) the outer planar radius, and \(z=\sin w\) its height. The oriented numerator, after factoring out the inner angular rate, is

\[
(1-r\cos u)z' + z r'\cos u + z r\,v'\sin u.
\]

The squared chord is \(1+2r(1-\cos u)\). The kernel therefore splits into a meridional term and a longitudinal term. The longitude term integrates to zero by reflection, and integrating whole periods removes the outer azimuthal phase from each meridional row. The resulting two-variable integral is that of the Hopf reference pair with two major-circle traversals and three meridian traversals. The chain rule scales both tangents, and periodic change of variables accounts for each traversal. T012 gives the oriented value \(-1\) for one traversal of each loop, so the resulting integral is \(2\cdot3\cdot(-1)=-6\). The proof establishes the integral itself. The `slNative` formula for other winding labels and the evaluation of integrated twist remain separate. [Analytic geometry](../SST/FiniteCore/RubanAnalytic.lean) · [Integral reduction](../SST/FiniteCore/RubanLinking.lean)

## Numerical benchmark

At `B0 = 0.154`, periodic trapezoidal Gauss quadrature in binary64 reproduced the supplied independent values at `N = 1024` points per edge. A finer calculation approaches the invariant value at the smallest width. The quadrature supplies a resolution check without a certified numerical error bound.

| Dimensionless width | Samples per edge | Gauss integral |
| ---: | ---: | ---: |
| 0.01 | 1024 | −6.124568179206283 |
| 0.05 | 1024 | −6.000000004414259 |
| 0.20 | 1024 | −6.000000000000000 |
| 0.80 | 1024 | −5.999999999999999 |
| 0.01 | 2048 | −6.001476691176378 |
| 0.01 | 4096 | −6.000000232456487 |

The analytical width-invariance and exact integral theorems use no quadrature data. [Independent quadrature runner](../Verification/ruban_self_linking_numerical.py)
