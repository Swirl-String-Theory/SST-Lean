# SST-Lean Euler formal reuse audit

## RC6 revalidation and bridge status

The upstream tracked checkout is clean at `b601ef3fd2f37ae58e13d316da349e26a96cb449` and declares Apache-2.0 in its repository `LICENSE`. The supplied ZIP has no root license member. RC6 rehashed all 1,846 first-party sources in the shared import graph against the checkout and the supplied archive. The pinned Lean toolchain and Mathlib commit also match the standard and optional SST lockfiles. The dependency map retains the inherited hypotheses, Lean statements, axiom probes and transitive import data for the original 46 candidates.

RC6 freshly ran the optional Windows `lake build`, replayed `SSTEulerBridge` and `SSTEulerBridge.CauchyTransport` with `leanchecker`, and probed all four bridge theorems with `#print axioms`. Each uses `propext`, `Classical.choice` and `Quot.sound`. The baseline registered theorem suite continues to build through `SST`; the optional project owns the upstream pin. Comparator remains `NOT_RUN`. The original module re-elaboration results below are historical evidence. [Bridge commands](../../EulerBridge/README.md) · [Dependency map](EULER_DEPENDENCY_MAP.json)

Cauchy transport on a closed finite time interval is now available in the optional project. The literal-curl endpoint derives the material law from the compatible Euler contract on interior times. SST's spacetime curl adapter requires ambient differentiability at the two evaluation points. Both draw on the existing constructed flow, label derivative and linear ODE uniqueness. The geometric T036 result `rubanCenterline_injOn_period` supplies injectivity only on the representative half-open interval with `0 < R0`, `b ≠ 0` and `|b| < 1`. A quotient embedding, quantitative reach, axis-compatible vorticity and actual discrete flux correspondence remain future inputs. [Proof-obligation matrix](EULER_PROOF_OBLIGATION_MATRIX.json)

T013 already establishes direct Gauss homotopy invariance via the flux identity and seam cancellation. The optional Euler flow still needs the joint regularity and disjointness adapter to construct its material-loop inputs. The pressure Hessian, a uniform scalar stretching bound and the BKM norm/integral adapter remain distinct entries. The upstream planar circulation witness restricts global scalar-potential claims and leaves the smooth trefoil exterior Hodge construction open. [Gauss homotopy proof plan](GAUSS_HOMOTOPY_PROOF_PLAN.md)

The strongest reuse path is a finite-horizon Cauchy transport theorem built
from the existing material vorticity law and the existing label-Jacobian
evolution. The pressure-Hessian and continuation steps require additional
adapters. The planar vortex gives a checked test for the exterior period
contract.

[Dependency map](EULER_DEPENDENCY_MAP.json) ·
[Proof obligation matrix](EULER_PROOF_OBLIGATION_MATRIX.json)

## Baseline and verification

The authoritative SST-Lean baseline is the frozen RC5 SOURCE archive. Its
certificate SHA-256 is `e8726459e6345b85f77e4f324d16f130d3b71d344cb81707fc46668374f1b7ca`. The archive SHA-256 is
`486fc31faef4ca3eea3b7646df28dbc1101555b3f6b53f0983947390e40b33ed`. RC5 passed 59 kernel modules, 662
registered declarations and 116 Python regressions on each of Windows and Ubuntu.

The upstream Git HEAD is `b601ef3fd2f37ae58e13d316da349e26a96cb449`. The tracked
working tree is clean. Both actual toolchain files select Lean 4.34.0-rc2.
Both manifests and both installed Mathlib checkouts match
`85e3a25e006c35636f0e53b0e9296caca2685bc0`. The archive independently carries
those same pins. Its SHA-256 is
`172a1ca4b6b29acbe4d8c5cc0fc372f97d7ffdc97509a0ff30a52cf04c04e96c`.
All 1846 upstream source files in the audited import closure match
members of the supplied ZIP after LF normalization. 1846 also match byte
for byte. The repository has an Apache-2.0 LICENSE. No LICENSE entry was
found in the supplied archive. The RC5 SOURCE archive has no standalone
LICENSE entry. Repository and archive license inventories are in the map.

Pinned Lean freshly checked 29 copied candidate modules
and printed the exact types and axiom dependencies of 46 declarations.
The copies used the installed dependency artifacts in a temporary build
directory. The full upstream dependency closure and default Lake targets
were not rebuilt. Full upstream kernel replay and Comparator were
`NOT_RUN`. The candidate axioms all fall within the SST allowlist.

The historical `VALIDATION_POTENTIAL_FLOW.json` records a successful
targeted build and a failed default build at its recorded revision.
The separate local `full_repo_build.log` ends in a successful build
with 11,432 jobs. Its log alone does not identify a source revision
or establish Comparator success. The historical FV03-A manifest reports
local Lean success with Comparator unexecuted. The FV03-B starter record
is a plan status. None of these historical statuses was counted as a
fresh result.

## T036 and T049 · One material flow for vorticity and labels

The upstream `EulerBoundedLipschitzFlow.exists_flow_and_inverse` constructs
both maps on a complete real normed space. Its input is a continuous path
in the space of bounded continuous velocity fields on \([0,T]\), with a
single spatial Lipschitz constant. The returned maps are jointly
continuous and two-sided inverses. The derivative uses the actual
velocity on the interval. The endpoint-clamped extension supplies an
auxiliary total field.

Use the flow constructed by `EulerSmoothBanachFlow.flowData` when label
derivatives are needed. Its `SmoothTimeField` requires all spatial jets
as bounded continuous fields, continuous in their uniform norms in time,
with equalities to the actual iterated derivatives. The label derivative
from `forward_hasFDerivAt_label` is the forward evolution produced by
`jacobianEvolution`. The time coefficient is
\(B(r)=D_x u(r,X(r,a))\). The inverse label derivative and
`jacobianEquiv` supply the pointwise linear inverse. In finite dimension
with trace-zero \(D_x u\), `forward_det_one` gives determinant one.
The two measure-preservation theorems use an additive Haar measure and
the Borel measurable structure.

For the Cauchy theorem fix an initial label \(a\). On a finite interval
construct \(X\) and its inverse from the **same** smooth field whose curl
appears in the PDE. The material curl theorem and path chain rule give
\(\frac d{dr}\omega(r,X(r,a)) = B(r)\omega(r,X(r,a))\) on the open
time interval. The linear evolution applied to \(\omega(0,a)\) solves
that ODE and has the same initial value. Subtract the two functions and
apply `Euler.ComparatorBridge.linearODE_eq_zero` using continuity on
\([0,T]\), the interior derivative and continuous coefficients. Substitute
the label-Jacobian theorem to obtain

\[
\omega(t,X(t,a))=D_a X(t,a)\,\omega(0,a).
\]

The statement above is an implementation target in SST-Lean. The inventory
includes the ingredients and the required conversions. The upstream
`EulerExistenceAndSmoothnessR3` instance uses spatial-first indexing and
a solution on all nonnegative times with an energy hypothesis. For a
finite-horizon result, instantiate `vectorCurl_hasDerivAt`,
`joint_vectorCurl_fderiv_apply` and `vectorCurl_euler_rhs` from joint
regularity and momentum on the open strip. Then use continuity to apply
the linear uniqueness theorem up to the included endpoint. This route
avoids importing the all-time solution premise into the statement.
An adapter must identify the coordinates, curl, divergence/trace and
coefficient fields. Existence of velocity and pressure with the required
jet bounds remains a hypothesis.

The existing support theorem gives
\(\operatorname{tsupport}\omega_t \subseteq
X_t(\operatorname{tsupport}\omega_0)\) for compact initial support
and a continuous flow with a right inverse and the stated trajectory
law. Its uniform version sweeps a compact initial support across the
compact time interval. The Cauchy theorem and invertible label derivative
would yield equality of the nonzero sets after transport. Extend equality
to supports using the time-slice homeomorphism. The transported embedding
then uses composition with that homeomorphism and the injective derivative.
This would construct useful hypotheses for T009 and T013 from actual
finite-horizon flow data. Initial Ruban embeddedness, reach, smooth tube
construction, global axis regularity and continuum-to-BEM flux still
require their own proofs. Material transport supplies no trefoil stability
verdict.

## T050 · Pressure Hessian and stretching

The FV03-B pressure file has an exact algebraic Riccati remainder and a
norm estimate. Its `material_gradient_derivative_norm_le` accepts
`hGradientPDE` as a derivative premise. The missing PDE adapter is to
differentiate the normalized-pressure momentum law in space, justify the
time/space commutation for \(D_xu\), and compose with the constructed
trajectory. In matrix convention \(A_{ij}=\partial_j u_i\), the derivative
of \(D_xu\,u\) is \(D_x A[\,\cdot\,]u + A^2\). Symmetry of the actual
second spatial derivatives of each \(u_i\) identifies the first term
with \(D_x A[u]\). Thus the chain rule gives the interior material law
\(\dot A=-A^2-H\), with \(H=D_x^2(p/\rho_f)\) for constant nonzero
\(\rho_f\) or with the already normalized scalar pressure. Require
sufficient joint regularity for the two mixed derivatives and pressure
Hessian. The matrix and CLM conventions must agree.

Once \(\dot\omega=A\omega\) and the gradient law have been transported to
one path, the product rule cancels the two \(A^2\omega\) terms:

\[
\ddot\omega=\dot A\,\omega+A\dot\omega=-H\omega .
\]

Along a path with nonzero initial vorticity, the Cauchy theorem and
invertibility keep \(w=\|\omega\|\) positive. Write
\(\omega=w\xi\), with \(\|\xi\|=1\). Differentiating the unit identity
gives \(\langle\xi,\dot\xi\rangle=0\) and
\(\langle\xi,\ddot\xi\rangle=-\|\dot\xi\|^2\). Projection of the second
material derivative then gives the proposed scalar laws

\[
w''+\bigl(\langle\xi,H\xi\rangle-\|\dot\xi\|^2\bigr)w=0,\qquad
\dot\sigma=-\sigma^2-D_p,\quad \sigma=w'/w .
\]

The zero-initial branch is covered by vorticity transport and uses no
division by \(w\). On an included finite time slice assume continuous
\(\sigma\), its derivative law on the interior, \(K\ge0\), and
\(D_p\ge-K\). For any level strictly above
\(M=\max(\sigma(0),\sqrt K)\), the derivative is negative wherever
\(\sigma\) is at or above that level. The mean-value theorem on a
connected above-level interval excludes a first passage from level \(M\).
Taking levels decreasing to \(M\) proves \(\sigma(t)\le M\).
This argument only requires continuity at included times.

The FV03-A scalar theorem consumes a primitive \(I\) with \(I(0)=0\) and
\(I'=\sigma\) on the open time interval. The scalar cap implies
\(I(t)\le Mt\). A common initial gradient bound controls
\(\sigma(0,a)=\langle \xi(0,a),A(0,a)\xi(0,a)\rangle\) across labels.
Combined with a common \(K\), this supplies \(C=MT\) for the existing
integrated stretching bound. A bound on \(\|H\|\) controls the Hessian
term. A bound on the direction derivative is also needed to infer the
requested lower bound on \(D_p\) from such an estimate. Both quantitative
inputs remain open. The continuum laws and the discrete pressure-phase
Hessian of T050 still need a consistent identification on the actual
tubular geometry.

## Continuation and passive time reparametrization

`EulerOrdinarySobolev.Evolution` carries a velocity and a gradient
pressure force in the ordinary `SmoothL2Field` class. Their \(L^2\) jets
are continuous and the velocity is solenoidal. Its time law is interior.
`FiniteLifespan` supplies compatible shorter evolutions from a common
datum and excludes every strictly longer horizon. It supplies no
evolution smooth at the maximal endpoint.

The three `OrdinaryEulerBKM` declarations concern this class. For a
finite maximal lifespan the partial genuine vorticity integrals are
unbounded and tend to infinity. The extended integral of
`maximalVorticityDensity` over the half-open maximal interval is
infinite. In each shorter evolution `vorticityNormPath` is the norm
of the bounded continuous curl field. Use its pointwise characterization
to transfer a material bound to that norm via a right inverse at every
included time. A common \(M\) and \(W_0\) for all shorter intervals with
horizon \(S<T_*\) give \(\|\omega(t)\|_\infty\le W_0e^{MT_*}\).
The norm is continuous on each shorter interval and the compatible
maximal density is measurable. Consequently every partial integral is
bounded by \(T_*W_0e^{MT_*}\). This would contradict finite maximal
lifespan in the ordinary class under the stated uniform hypotheses.
Per-interval constants that can diverge as \(S\uparrow T_*\) are
insufficient. Compact initial vorticity and a jointly continuous flow
give compact spatial support on a fixed closed interval. They alone
give no uniform bound through a singular endpoint.

The passive clock declarations reparametrize an existing endpoint or
preserve the unboundedness and extended limsup already present there.
The checked integrated limsup is for the source's particular maximal
`eulerC1RealProfile`. Its observable is the \(C^1\) norm.
The integrated clock requires a continuous positive clock rate for the
strictly increasing primitive and inverse correspondence. Connecting it
to SST T004–T005 requires a compatible rate, including strict positivity
on the interval where an inverse is used. Retain the difference between
a passive change of time and a dynamical change of Euler.

## T026 and T038 · Exterior potential and period sectors

The upstream curl-gradient and div-gradient theorems supply local
identities and a harmonicity criterion for a scalar potential.
`bernoulli_reduction_of_joint_contDiff` supplies the scalar-potential
Bernoulli law with its own regularity, connectedness and Euler premises.
The potential here is \(v=\nabla\phi\). A vector potential represents
\(v=\nabla\times A\) and serves a different purpose.

The planar punctured-plane field is smooth away from the core, curl-free
there and has circulation \(2\pi\) around the positively oriented unit
circle. The proved absence of a globally single-valued scalar potential
on that domain gives a concrete test for period-sensitive interfaces.
Use it to check that the Horn-BEM harmonic-sector contract admits a closed
field with nonzero periods and verifies the zero-period consequences of
global exactness. T026 already proves the relevant conditional Green,
cut-domain and period identities. An adapter should reuse those and align
the circulation convention with T002 using \(\theta=2\pi s\). The upstream Hodge interface
supplies reconstruction and harmonic-sector assumptions. A concrete
knotted-exterior existence proof, cohomology basis, trace and jump
theorems, curved single-layer and DtN realization, and BEM error estimate
remain separate obligations.

## Optional verification architecture

Use a nested Lake project at `Verification/EulerBridge/` with its own
lockfile and an opt-in script. Pin the certified SST-Lean source and the
exact Euler source revision by commit and use their common toolchain and
Mathlib pins. The module targets should import only the modules needed by
each proof. The SST default `SST.lean` should stay free of EulerBridge
imports. Keep any future target-specific `SSTFormal` wrapper in the
optional project since the upstream default Lake targets do not expose
`SSTFormal` as a named library.

- `EulerBridgeCore` should check coordinate conventions, finite-horizon
  fields, label derivatives and the Cauchy and volume adapters.
- `EulerBridgeExterior` should check the planar period test and the T026
  contract adapter. Import the small exterior modules directly and
  measure the cost of the upstream umbrella Mathlib import.
- `EulerBridgeContinuation` should be separately invoked for the
  pressure feedback, ordinary Sobolev and BKM adapters. Use the genuine
  predicate and norm from the pinned Euler source.
- Record the exact source SHA-256, imports, checked declarations, axioms
  and results in the opt-in report. Keep Comparator results separate from
  Lean build and axiom checks. Preserve the upstream Apache-2.0 license
  and applicable notices if source is redistributed. A pinned reference
  avoids copying upstream proof bodies into SST-Lean.

## Ordered implementation tasks

1. Establish the optional build and prove coordinate, pressure convention,
   curl, divergence and trace adapters with the pinned sources.
2. Package a compatible finite-time `SmoothTimeField` and close the
   material Cauchy identity by ODE uniqueness.
3. Use the inverse and volume results for vorticity support and transported
   embeddings. Keep the separately certified initial Ruban geometry,
   global axis chart and BEM flux on the obligation matrix.
4. Prove the material velocity-gradient law from the normalized momentum
   equation, then the second vorticity derivative, scalar projection and
   conditional Riccati comparison.
5. Feed a genuinely uniform cap through the FV03-A primitive, flow coverage,
   ordinary supremum norm and shorter-interval BKM integrals. Keep the
   quantitative pressure and direction bounds as separate inputs.
6. Add the planar period regression to the existing harmonic-sector
   contract and independently pursue the smooth knot exterior and BEM
   realization. Apply the passive clock results only after identifying
   the physical time correspondence.
