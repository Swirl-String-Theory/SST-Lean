# T064 · Analytic verification witnesses

The [verification module](../Verification/ConstructiveEulerWitness.lean) exercises the whole-space pressure criterion in [T064](T064_RELATIVE_EQUILIBRIUM.md), reusing the rigid motion from the existing Ruban pressure residual fixture. These declarations are under `Verification/`. The production library and theorem registry keep their existing scope.

| Witness | Lean endpoint | Scope |
|---|---|---|
| Unit-amplitude ABC | `abcBeltramiVelocity_euler` | Smooth stationary unforced Euler on all times and ℝ³, with pressure −‖u‖²/2. Separate endpoints prove nonzero velocity, zero divergence and curl u = u. The profile is periodic. |
| Smooth vortex column | `swirlColumnVelocity_euler`, `swirlColumnPressure_hasFDerivAt` | Smooth nonzero divergence-free velocity with radial cutoff at r = 1. The constructed pressure works on all ℝ³ for every real angular generator Ω in `zAxisRigidMotion 0 Ω`. The cylinder extends along the axial direction. |
| Axisymmetric meridional flow | `axisymmetric_gradShafranov_lamb_is_gradient` | For r > 0, differentiable q = ψ − Ur²/2 and continuous F, the velocity components (−q_z/r, 0, q_r/r) and azimuthal vorticity rF(q) give the Lamb gradient of B(q) = −∫₀^q F. The vorticity law is an input to the reduction. |
| Small pressure-form residual | `numericalResidualSmall_not_existence_proof` | For every δ > 0, a smooth trace-free linear velocity has strictly positive T064 closedness defect below δ in a fixed unit coordinate plane, uniformly in space. There is no global smooth Euler pressure for its stationary orbit. |

For the column, put s = x² + y² and f(s) = expNegInvGlue(1 − s). The velocity is (−f(s)y, f(s)x, 0). Differentiating gives the body acceleration (−f(s)²x, −f(s)²y, 0). The angular-generator terms cancel. The pressure P(x,y,z) = ∫₀^s f(a)²/2 da has the required differential, so the existing `EulerRigidMotion.euler_of_bodyPressure` theorem gives the actual inertial Euler equation.

For the residual counterexample, use a positive multiple k of the linear field (x+y, y, −2z). The T064 antisymmetric pressure derivative in the first two coordinate directions equals 2k². The pressure criterion requires zero. This supplies a concrete obstruction with independently small prescribed tolerance.

## Verification

`Verification/certify.py` compiles the existing rigid-motion fixture and the witness module with warnings as errors, checks the printed axiom dependencies of all 13 public witness endpoints and replays both Verification modules. This evidence is recorded separately from the standard SST kernel replay. The witness proof obligations are independent of the numerical ring comparison and do not establish pressure compatibility for a concrete Ruban carrier.
