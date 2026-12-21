# T065 · Finite-time stability of the Ruban vortex

## Velocity perturbations

Let `v` be the reference Euler velocity, `u` a second classical Euler
velocity and `w = u − v`. Their pressures `p` and `r` are per unit mass.
Lean [subtracts the two momentum equations](../SST/Vorticity/EulerEnergy.lean)
to prove the local relative energy balance

\[
\partial_t\frac{|w|^2}{2}
+\nabla\cdot\left(u\frac{|w|^2}{2}+(p-r)w\right)
=-\langle w,D_xv\,w\rangle.
\]

On a fixed compact spatial region, if the integrated relative flux
divergence vanishes and `‖Dₓv‖ ≤ K` on a finite comparison interval,
the [Grönwall estimate](../SST/FiniteCore/VortexStability.lean) is
`E_rel(t) ≤ E_rel(t₀) exp(2K(t−t₀))`. The two solutions are classical
unforced incompressible Euler solutions on an open neighborhood of
the region and time interval. The Ruban specialization uses T064
pressure closedness to construct the reference pressure for the
T061/T062 Biot–Savart velocity in its prescribed rigid motion.

The optional [whole-space result](../EulerBridge/SSTEulerBridge/VortexStability.lean)
reuses the pinned ordinary Euler `L²` estimate. It assumes that the
two ordinary smooth `L²` evolutions have the specified Helmholtz
constraints and continuous jets, and that the reference evolution
agrees pointwise with the T064 Ruban orbit. Under the uniform
reference gradient bound, the `L²` error is bounded by the initial
`L²` error times `exp(Kt)`.

## Material and geometric perturbations

- **T049.** The two Cauchy identities compare actual vorticities at
  their respective particle positions for the same initial label.
  If `D₁` and `D₀` are the two label derivatives, the error is bounded by
  `‖D₁‖ ‖ω₁(0) − ω₀(0)‖ + ‖D₁ − D₀‖ ‖ω₀(0)‖`. The reference
  is the pressure-closed T064 orbit, initialized with the T061
  vorticity. Both finite-horizon time fields must match their
  respective Euler velocities.
- **T063.** Disjoint smooth material strand motions conserve the
  certified linking. Independently of the Euler estimates, T065
  proves a positional perturbation bound for this topology. If
  two oriented smooth reference strands are separated by `δ > 0`,
  displacements of at most `δ/4` each preserve their Gauss linking
  via a straight disjoint homotopy. Apply this to a reference pair
  whose T061/T063/T064 linking is `m−6`.

## Open obligations

- Exhibit a specific nonzero Ruban state satisfying the T064
  pressure criterion and realize it in the chosen Euler and
  whole-space `L²` solution classes.
- Establish compatible relative flux conditions or the hypotheses
  of the whole-space comparison for a specified class of
  perturbations, and supply usable bounds on the reference gradient.
- Control the difference of the particle-flow derivatives and the
  positions or frames of actual perturbed strands in a suitable
  stronger topology.
- Establish uniform-in-time control modulo translations and rotations
  for nonlinear orbital stability. The exponential comparison is
  for a fixed finite interval on which the solutions exist.
