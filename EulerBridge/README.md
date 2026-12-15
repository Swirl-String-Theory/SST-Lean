# SST-Lean EulerBridge

This optional Lake project connects the material-flow part of T036 and T049
to the audited Euler library. From the SST-Lean root, build it with
`lake -d EulerBridge build`. The workspace under `EulerBridge` has its
own lockfile. The first build materializes the pinned dependencies and
builds the Euler modules needed by the bridge.

The bridge uses the parent SST-Lean checkout as a local dependency. It
imports the Cartesian conventions of SST and the existing
`SST.IncompressibleEulerOn` contract. The upstream
`NavierStokesAndEuler` revision is
`b601ef3fd2f37ae58e13d316da349e26a96cb449`. The toolchain is
Lean 4.34.0-rc2 and Mathlib is pinned at
`85e3a25e006c35636f0e53b0e9296caca2685bc0`.
The default SST Lake target binds only its own dependencies.
[Euler source audit](../Research/EulerReuse/EULER_REUSE_AUDIT.md)

## Theorems

- `SSTEulerBridge.cauchyTransport_of_materialLaw` gives
  \(\omega(t,X_t(a))=D_aX_t(a)\,\omega(0,a)\) for \(t\in[0,T]\).
  The upstream `SmoothTimeField` supplies the constructed flow and
  its bounded continuous spatial jets. The transported field is
  continuous on the closed interval. Its differential stretching law
  is required on the open interval. The label derivative and the
  transported field solve the same homogeneous linear ODE. Applying
  the audited `linearODE_eq_zero` to their difference proves the
  identity, including at the included endpoints.
- `SSTEulerBridge.cauchyTransport_euler` instantiates the result with
  literal spatial curl on \(\mathbb R^3\). The smooth field in the flow
  data must agree with the Euler velocity on \([0,T]\). The velocity is
  jointly smooth on the closed time strip, the pressure is spatially
  smooth at interior times, and the SST Euler contract holds on the
  open strip, with pressure per unit mass. The proof derives the
  stretching law via the audited curl-of-momentum and joint curl
  derivative identities.
- `SSTEulerBridge.sstCurl_eq_vectorCurl` verifies the sign and
  coordinate agreement with SST's Cartesian curl. The corollary
  `SSTEulerBridge.cauchyTransport_sstCurl` uses that curl at the two
  evaluation points. At those points it requires ambient
  differentiability, since SST's definition uses the spacetime
  Fréchet derivative.

T036's initial Ruban geometry, embeddedness and reach and T049's global
axis chart and discrete-to-continuum flux remain separate obligations.

## RC6.5 initial tube vs material transport (documentation only)

RC6.5 constructs an initial Euclidean normal tube

```text
Φ(t,u,v) = X_b(t) + u N(t) + v B(t),   u²+v² < a²
```

with `0 < a < rubanReachCandidate R0` on the certified window. That object is an
**initial** tubular chart in ambient Euclidean space. Under a smooth
incompressible Euler material flow `X_t` the Cauchy transport identity

```text
ω(t, X_t(a)) = D_a X_t(a) · ω(0,a)
```

pushes vorticity forward. Distinctions that must not be collapsed:

1. Initial Euclidean normal-tube geometry (RC6.5).
2. Materially transported tube coordinates along `X_t`.
3. The deformed tube image under the Euler flow.
4. A fresh Euclidean nearest-point tubular chart rebuilt at a later time.

Material transport need not preserve circular cross-sections or the original
quantitative reach lower bound. Volume-preserving flow does not conserve
Federer reach. This README does **not** import the upstream Euler repository
into the default SST-Lean build; EulerBridge verification remains an optional
independent gate (`NOT_RUN` for working-baseline publish).

## Verification

From `EulerBridge`, run the optional build, kernel replay and axiom
inspection with the pinned toolchain.

```text
lake build
lake env leanchecker SSTEulerBridge --verbose
lake env lean -DwarningAsError=true Verification/AxiomAudit.lean
```
