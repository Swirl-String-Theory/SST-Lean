# SST_T091 · Toroidal eigenmodes and framing holonomy

Integrating the negative normal-frame connection gives the Bishop
rotation angle. T047's frame convention makes the rotated connection
zero, and an integer-turn change of the reference frame leaves the
exponentiated endpoint angle invariant. The T054 thin-limit proof gives
unit limiting holonomy for the candidate twist integral at integral
toroidal winding. Identification of that candidate with the geometric
ribbon for general windings still requires the T054 bridge.

## Spectral model

- The orthonormal Fourier basis uses normalized Haar measure on the
  flat two-torus. The angular lift has eigenvalue
  `(m/R)² + (n/a)²` for constant positive radii and restricts to
  frequency `mp + nq` on a `T(p,q)` winding. The cyclic generator's
  phase depends only on the longitudinal residue modulo `q`. This model
  uses the flat product metric. The embedded torus with varying metric
  coefficients has a separate spectral problem.
- A longitudinal boundary multiplier `exp(iγ)` shifts the first mode
  index to `m + γ/(2π)`. The theorem proves the boundary condition and
  the corresponding shifted positive Laplacian eigenvalue.
- The closed-carrier dispersion of `eq:dispersion` has positive spacing
  `s = 2π cφ/L`. The inverse-cubic sum tends to `ζ(3)/s³` as the gap
  tends to zero, by a summable inverse-cubic bound. This establishes
  the leading factor for the linear tower in `eq:zeta3_result`.
  At finite gap the exact sum retains its gap dependence. Carrier shapes
  sharing the tower can share this factor.
- The E012 tracking score uses the magnitude of the complex inner
  product of normalized eigenvectors. The phase-invariant score and a
  matrix overlap invariant under unitary changes of basis are formalized.
  The A030 Bishop-frame and E012 extractor workflows motivate these
  interfaces. Workbench parity and A008 seed binding are separate checks.

[Toroidal Lean module](../SST/GeometricPhase/ToroidalEigenmodes.lean) ·
[Theorem registry](../THEOREM_REGISTRY.json)
