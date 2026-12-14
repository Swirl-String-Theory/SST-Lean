# T012 concrete Hopf Gauss integral

The RC4 baseline is commit `52ef2da1`. Its fresh certification is
`rc5-t012-rc4-fresh-baseline.json`. The unshifted and shifted Hopf circles
have Gauss linking integral \(-1\). Reversing the orientation of the first
circle gives \(+1\). The three statements take no hypotheses.

1. The scalar area primitive uses the chart \(x\ne-1\). First derivatives
   come from the sphere-valued map. Symmetry of the actual second Fréchet
   derivatives cancels the mixed terms. The unit constraint gives the
   radial scalar triple product.
2. The rectangular Green identity applies the Mathlib planar divergence
   identity to the vector field `(A_t,-A_s)`. Product Lebesgue measure
   restricted to the unit square is the existing `parameterArea`.
3. RC4's exact negative-pole fiber locates the center at \((3/4,1/4)\).
   The four surrounding rectangles avoid the pole. Adjacent interval
   integration counts the common edges with zero measure. Their inner
   edges are clockwise, and the outer edges cancel by periodicity.
4. The common positive normalization cancels in the angular form. Each
   positively oriented edge has the same nonnegative angular integrand.
   The endpoints of its arctangent primitive give \(\pi/2\) per edge.
   For every common upper bound \(K\) of \(|1+x|\) on the edges, the
   error relative to \(4\pi\) is at most \(2\pi K\). Continuity at the
   pole makes these upper bounds tend to zero.
5. The excluded Jacobian integral has absolute value at most
   \(16\pi^2\varepsilon^2\). The negative inner boundary gives the
   Jacobian integral \(-4\pi\). Normalization by \(4\pi\) finishes
   the linking proof. The two quarter-period translations and the
   orientation reversal use ordinary interval integral substitutions.

The RC4 exact regular-fiber signed count and the conditional
`GaussDegreeData.degree` identity retain their original scope.
The canonical sphere area measure, nontrivial Hopf sheet decomposition,
sheetwise area formula, global signed-count constancy and the general
regular-value degree theorem remain open.

The binary64 quadrature is independent numerical regression. The certified
statements are in [HopfIntegral.lean](../SST/Vorticity/HopfIntegral.lean).
Independent G7 review, G8 and G9 are `NOT_RUN`. Release qualification is
`false` and scientific status is `EXPLORATORY_NOT_CERTIFIED`.
