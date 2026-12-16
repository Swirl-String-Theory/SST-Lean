---
name: Story 3 T056-T059 Partial Ledger
overview: Attempt the authorized T056–T059 endpoints in bounded proof blocks after T054/T055; record precise PARTIAL obligations when blocked. No stub counts as a theorem.
todos:
  - id: t056-sl
    content: "T056: native outward push-off + SL=m-pq strategy; no T(2,3) reach transfer"
    status: completed
  - id: t057-gear
    content: "T057: q|ell*m stabilizer criterion; reuse T053 under explicit lattice hypotheses"
    status: completed
  - id: t058-nogo
    content: "T058: classical current-moment no-go + correction-current criterion"
    status: completed
  - id: t059-anomaly
    content: "T059: conditional a_geom coefficients via T055; keep QED discrepancy; no fitting"
    status: completed
isProject: true
---

# Story 3 — T056–T059 PARTIAL ledger

Parent: [✅epic.plan.md](✅epic.plan.md). Unified source-scope and authorization rules are normative. After Story 2 for T059 coefficient dependence; T056–T058 may proceed in parallel as ledger-first work.

## Goal

Execute bounded proof attempts for the authorized T056–T059 targets, not merely placeholder registration. Preserve partial progress; register only actual declarations with correct kinds, and keep missing targets as explicit obligations. Do not mark families kernel-checked without evidence.

## Family endpoints (from ProofSpec)

| ID | Target | Hard forbid |
|---|---|---|
| T056 | `SL = m − pq` via native outward `b ↦ b+ε/R0` | Transferring `reach(T(2,3))` |
| T057 | Equivariance iff `q ∣ ℓ m` for exact `C_ℓ` stabilizer and phase increment 2πm/q per symmetry sector | Claiming Euler dynamics selects sectors |
| T058 | Proportional current ⇒ `g=1`; correction-current identity | Identifying hydrodynamic twist with physical `g` |
| T059 | Conditional `a_geom` series vs QED second-order coeff | Fitting `b` or corrections to α / anomaly |

## Verify

- [x] Registry entries exist with unresolved obligations listed
- [x] All added Lean is sorry-free; uncompiled candidates stay outside certification SOURCE
- [x] Complementary ledger / VALIDATION note updated; no RELEASE_QUALIFIED change

## Trace

| Field | Value |
|---|---|
| Commit | See `Integration/RC8_Story3_T056_T059.md` |
| Status | `PARTIAL` — bounded proof work complete; T056 rotated-ribbon obligations remain open · cert `.lake/release-runs/rc8-story3-t056-t059-20261215/windows-retry/CERTIFICATE.json` |

## Endpoint separation

- T056: actual Gauss native link −pq via disjoint outward homotopy; separate twisted push-off existence/separation and actual meridional +1 increment. Require valid explicit radius bounds for each geometry.
- T057: prove centerline and native frame equivariance and phase increment per sector for angular and equal-arclength phases. Exact finite stabilizer C_l gives iff; subgroup inclusion gives sufficiency only; axisymmetric profiles unrestricted. T053 applies only after the lattice is established, not as physical selection.
- T058: actual integrable charge-current and momentum-density moments, M>0, Q≠0, L≠0 and signed collinear relation; prove proportional-current g=1 and correction-current criterion. Full spin/EM realization OPEN.
- T059: distinguish conditional coefficient identity from independently predicted b, α, or g. Keep the T(3,2) second-order coefficient −141/200 versus QED −0.328478965579 as a discrepancy diagnostic. No fit.
