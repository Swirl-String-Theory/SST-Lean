# T064 · Euler relative equilibrium of the Ruban carrier

The [Lean module](../SST/FiniteCore/RelativeEquilibrium.lean) treats a
prescribed smooth rigid motion on the whole Euclidean space. Write its
pose as `x = a(t) + Q(t)y`, with spatial isometries `Q(t)`, constant body
drift `b` and constant angular generator `B`. The hypotheses are
`a'(t) = Q(t)b`, `Q'(t) = Q(t)B` and smoothness of the origin,
operator family and inverse operator family. The inertial velocity is
`u(t,a(t)+Q(t)y) = Q(t)v(y)`, where `v` is the actual T061/T062
whole-space Biot–Savart velocity.

## Pressure criterion

Lean computes the inertial material derivative and the spatial
divergence. In body coordinates the acceleration is

\[
A(y) = Dv(y)\bigl(v(y)-b-By\bigr)+Bv(y).
\]

Divergence is preserved by conjugation of the spatial derivative.
The pressure form is `α_y(w) = −⟨A(y),w⟩`, using pressure per unit mass.
For the given carrier and motion, Lean proves equivalence between
existence of a smooth whole-space Euler pressure and the pointwise
condition `Dα(y)[w](z) = Dα(y)[z](w)` for all `y,w,z`. Necessity uses
the restriction of any smooth inertial pressure to the initial body
slice and symmetry of its Hessian. Sufficiency uses the convex
Poincaré lemma on all of `ℝ³` and pulls the resulting smooth body pressure
back by the rigid inverse. A single nonzero antisymmetric component
therefore obstructs the specified relative equilibrium.

The uniform translation is constructed in Lean with `B = 0`, giving
`A = Dv(v−b)`. T062 identifies its velocity at each time with the
Biot–Savart velocity of the translated vorticity. The stationary
case uses `b = 0` as well. The `curl(u × ω)` obstruction already
available for that case is an earlier necessary test.

## T061–T063 and T049

- T061 supplies the smooth compactly supported solenoidal vorticity
  and initial coherent strand geometry. T062 supplies the actual
  velocity, its divergence and curl, and the translation law.
- If the initial pose is the identity, the T063 linking theorem gives
  `m−6` for the rigid images of the two supported strands. The labels of
  those images describe the pose of the pattern. T063's Kelvin and
  material-ribbon results use loops carried by the fluid velocity.
- With the pressure criterion satisfied and the finite-horizon
  `SmoothTimeField` matching the rigid velocity, the optional
  [EulerBridge result](../EulerBridge/SSTEulerBridge/RelativeEquilibrium.lean)
  applies T049 to the constructed **particle flow**. Its label
  derivative transports the T061 initial vorticity to the actual
  Euler curl. The bridge assumes identity rotation and zero origin
  at time zero. It evaluates on the closed interval, using the
  Euler equations on the interior.

## Open obligations

- Find and verify the drift and angular generator for a concrete
  nonzero-circulation Ruban carrier and prove closedness, or certify an
  obstruction. The pose and its smooth generator laws are explicit
  inputs. Uniform translation is supplied as a concrete family of poses.
- Discharge the optional time-field matching hypotheses for a
  particular candidate. The resulting material flow can then be used
  with the strand and meridian hypotheses of T063.
- Prove any additional normal-framing, perturbation or stability
  results separately. The criterion is for unforced incompressible
  Euler on the whole space and imposes no extra boundary condition
  or selected normalization at infinity on the pressure.
