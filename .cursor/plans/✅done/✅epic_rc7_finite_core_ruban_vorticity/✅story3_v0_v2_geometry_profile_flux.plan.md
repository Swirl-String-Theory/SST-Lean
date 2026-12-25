---
name: Story 3 V0-V2 Geometry profile flux
overview: Concrete certified geometry interface, smooth radial bump, parameter-domain flux W with actual div_p W=0. No deprecated chartCertified adapter. Arbitrary Gamma first.
todos:
  - id: v0-geometry-iface
    content: "V0: geometry from RubanSmoothTubularDiffeomorphism + certificate; 0<aStar<a"
    status: completed
  - id: v1-smooth-bump
    content: "V1: Mathlib/explicit C-inf bump; axis regularity; support; F(1)-F(0)=1; G(xi)"
    status: completed
  - id: v2-flux-field
    content: "V2: W=G(xi)(1,-chi'v,chi'u); smoothness; period; support; actual div_p=0"
    status: completed
  - id: chi-hypotheses
    content: Record exact ContDiff/periodicity hypotheses on chi for native/angular/arclength
    status: completed
  - id: compile-block
    content: Independently compileable Lean modules; registry via T036/T047/T049 only
    status: completed
isProject: true
---

# Story 3 — V0–V2 Geometry, smooth profile, parameter flux

**Status: ACCEPTED** — proof ledger [`Integration/RC7_Story3.json`](../../../../Integration/RC7_Story3.json).

Parent: [epic.plan.md](✅epic.plan.md). After Stories 1–2.

## V0 — Concrete certified geometry

**Inputs (mandatory):**

- `RubanEmbeddedTubularCertificate`
- `RubanSmoothTubularDiffeomorphism`
- Actual differential / CLE / positive Jacobian / smooth local inverse (RC6.5.2)

**Forbidden as RC7 geometry witness:** deprecated `EmbeddedTubularChart` adapter with
`chartCertified := True`.

**Radii:**

```text
R0 > 0
3/20 ≤ b ≤ 39/250
0 < aStar < a < 0.140385 * R0
```

Cartesian normal coordinates throughout. Do **not** identify `aStar` with a physical
core radius without a separate derivation.

## V1 — Smooth radial profile (refined)

```text
ξ = (u² + v²) / aStar²
G(ξ) = Γ / (π aStar²) · F'(ξ)
require F(1) − F(0) = 1
```

**F vs F′:**

- `F'` must vanish for `ξ ≥ 1` and be globally smooth **across** `ξ = 1`
- `F` itself may remain **constant** outside the support of `F'`
- Prefer an explicit nonnegative smooth radial profile, **strictly positive** for
  `0 ≤ ξ < 1`, normalized by an **actual positive** integral

**Support distinctions:**

- Support in the normal disk / compact support on the **quotient-circle × disk**
  domain is the correct claim
- Do **not** claim compact support on the unwrapped real longitudinal parameter domain

Prove:

- Smoothness as function of `(u,v)` including through `(0,0)`
- Honest C∞ vs finite-order cutoff (do not overclaim)
- Results for **arbitrary real Γ** first; canonical constants only in numerics
- Prefer Mathlib bump infrastructure when it matches these hypotheses
## V2 — Parameter-domain flux

For smooth winding phase `χ(t)`:

```text
W(t,u,v) = G(ξ) · (1, −χ'(t)·v, χ'(t)·u)
```

Treat components as **flux-density in parameter coordinates**, not Cartesian
physical vorticity.

Prove:

- Actual differentiability of `W`
- Periodicity of `W` under stated lifted χ periodicity conditions
- Smoothness on the core axis
- Correct support (`G=0` outside disk)
- **Actual** Cartesian-parameter divergence `div_p W = 0` using real derivatives
  and identities `∂_u G = 2u/aStar² G'(ξ)`, `∂_v G = 2v/aStar² G'(ξ)`
  (transverse cancellation)

**Forbidden:** a stored proposition declaring `W` divergence-free without derivative proof.

Handle native `m=0`, angular winding, and equal-arclength winding (after P1/P2).

## Proposed Lean modules

| Module (proposed) | Role |
|---|---|
| `SST/FiniteCore/RubanFiniteCoreGeometry.lean` | V0 radius / certificate interface |
| `SST/FiniteCore/RubanFiniteCoreProfile.lean` | V1 bump / G / normalization |
| `SST/FiniteCore/RubanFiniteCoreFlux.lean` | V2 W / div_p |

Reuse: T036 geometry, T049 flux helpers, P1 χ phases, existing Euler vorticity types.
No new families.

## PARTIAL stop

Any of V0–V2 open → stop Story 3 as PARTIAL; do not start Story 4 Piola on a
non-divergence-free W.
