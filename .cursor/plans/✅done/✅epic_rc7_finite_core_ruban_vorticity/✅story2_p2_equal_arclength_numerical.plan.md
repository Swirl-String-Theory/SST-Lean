---
name: Story 2 RC7-P2 Equal-arclength numerical fix
overview: Replace incorrect chi_arc proxy with normalized integral phase; strengthen periodicity, covariance, FD inverse, seam/axis controls; retain eleven gates; justified tolerances only.
todos:
  - id: replace-chi-arc
    content: Implement true equal-arclength chi_arc via RC6.3.1 integration
    status: completed
  - id: winding-increment
    content: Verify endpoint increment equals 2*pi*m
    status: completed
  - id: periodic-continuation
    content: Periodic continuation for arbitrary angular reps including negative angles
    status: completed
  - id: periodic-frames
    content: Periodic induced normal frames
    status: completed
  - id: phase-derivative
    content: Verify actual phase derivative against sigma-weighted density
    status: completed
  - id: coord-diff-cov
    content: Coordinate and differential covariance checks
    status: completed
  - id: inverse-diff
    content: Explicit inverse-differential compositions + independent FD inverse checks
    status: completed
  - id: seam-axis
    content: Angular seam and core-axis regularity controls
    status: completed
  - id: retain-gates-report
    content: Retain eleven gates; record resolutions, tolerances, m sectors, scales honestly
    status: completed
isProject: true
---

# Story 2 — RC7-P2 Correct equal-arclength numerical phase

Parent: [epic.plan.md](✅epic.plan.md). **Status: completed** after Story 1 ACCEPTED.

Implemented in `Verification/rc65_ruban_tubular_numerical.py` +
`Verification/test_rc65_arclength_phase.py`. Eleven gates retained and green.

## Bug

`Verification/rc65_ruban_tubular_numerical.py` currently uses

```text
chi_arc = m * t * (sigma / mean_sigma)
```

Replace with

```text
chi_arc(t) = 2π m · ∫_0^t σ(θ) dθ / ∫_0^{2π} σ(θ) dθ
```

Reuse the existing RC6.3.1 integration implementation (cumulative / trapezoid
consistent with ribbon numerics).

## Strengthened acceptance checks

1. Endpoint increment `χ(2π) − χ(0) = 2π m`
2. Periodic continuation for arbitrary angular representatives, including **negative** angles
3. Periodic induced normal frames after one full period
4. Actual phase derivative vs σ-weighted density
5. Coordinate covariance (Φ invariant under passive rotation)
6. Differential covariance (align with P1 once available)
7. Explicit inverse-differential compositions `G_{-χ}` / `DG^{-1}`
8. Independent finite-difference inverse checks
9. Angular seam and core-axis regularity controls

## Reporting requirements

- Retain the **eleven** prior numerical gates
- Record expanded coverage honestly (do not claim old suite covered new checks)
- Record resolutions, absolute/relative tolerances, tested winding sectors
  (`m ∈ [-12,12]` where relevant), and scale controls (`R0`, `b`, `a/R0`)
- Comparisons use **justified tolerances**, never exact float equality

## PARTIAL stop

If the integral phase or any mandatory check fails: keep prior gates green if still
true; report the failing check with observed error; do not weaken tolerances to pass.
