# Phase B proof specifications — T038–T045 (v0.3.1)

This document supersedes the historical T038/T039-only draft formerly in
`PhaseB_T038_T039_ProofSpec.md` (retained as a redirect).

Scientific status: **EXPLORATORY / NOT CERTIFIED**. No α / `N_RT` / Electron
Closure physical promotion.

Mandatory plan amendments A–G apply (see `.cursor/plans/✅route_b_v0.3.1_9114f759.plan.md`).

## ID map

| ID | Topic |
|---|---|
| T038 | Concrete boundary operators (Laplace/Yukawa; SL / SL⁻¹ / int-DtN / ext-DtN / interface / BEM) |
| T039 | Relative R–T operator (finite SPD; links T048) |
| T040 | Pair subtraction between knot and reference geometries (**cancellation problem 2**) |
| T041 | Relative Laplace/Yukawa symbol / planar q₋₂ (**cancellation problem 1**) |
| T042 | Heat-kernel / normalizer law + abstract F_M telescoping counterexample |
| T043 | Soft-sector coefficient + physical mode admissibility audits |
| T044 | Fine-structure error budget with M-sensitivity and signed intervals |
| T045 | Independent Fine Structure Closure with **four separate** route contracts |

## Amendment A (T040–T041)

Distinguish:

1. Relative symbol on **one** boundary (Laplace vs Yukawa / screening).
2. Subsequent **pair subtraction** between knot and reference geometries.

Do not assume the pair-subtracted operator retains order −2. Investigate whether
the order−2 coefficient itself cancels under matched geometry, screening, and
spectral normalization. Require justified boundary identification or comparison
of integrated spectral coefficients.

## Amendment B (T042)

Abstract diagonal benchmark (not trefoil BEM):

- `r_j = √j`, `q_j = −½ log(1+1/j)`, `F_M = −∑_{j=1}^M q_j = ½ log(M+1)`
- Shows order−2 asymptotics alone do not imply `M·L²` extensivity.

Preserve `FAIL_NOT_ENOUGH_KNOTS` vs five-knot ML³-over-ML² diagnostic as historical
evidence only.

## Amendment C (T043)

Separate affine harmonic dimension from physically admissible pressure-mode
count. Audit monopole/volume, dipole/translation, unit-amplitude normalization,
and finite-cell ↔ oscillator energy identification. Do not promote `16π/3`
beyond the stated reduction.

## Amendment D (T044)

Include sensitivity in `M`; signed interval propagation (may cross zero); positive
denominator bounds; independent analytical Python regressions; separate rigorous
bounds from empirical diagnostics.

## Amendment E (T045)

Four separate dependency contracts:

1. Geometric leading-term candidate
2. B004 relative R–T spectral correction
3. B001 finite-cell BEM/NLS closure
4. Optional physical twist correction

Distinct unresolved types for physical twist vs GP phase gradient (no assumed
equality or inequality). No merged corrections without a derived non-overlapping
decomposition.

## Amendments F–G

See `Integration/FormalIntegrityRemediationLedger.md` and Stage 5 release gates
(source-hash binding; G5 execution ≠ physical independence; no manufactured PASS).
