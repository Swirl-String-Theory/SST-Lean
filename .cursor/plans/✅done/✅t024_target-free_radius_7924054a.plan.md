---
name: T024 Target-Free Radius
overview: "COMPLETE. SST_T024 formalized in TargetFreeRadius.lean; registry + BoundarySmoke + VALIDATION certify runs recorded. Absolute a_* / continuum remainder derivative remain open (T033/T035)."
todos:
  - id: lean-t024
    content: Add SST/FiniteCore/TargetFreeRadius.lean with dimensionless 1/(2π) theorems, shifts, and SST.lean import
    status: completed
  - id: boundary-smoke
    content: Add BoundarySmoke examples for target-free dimensionless root
    status: completed
  - id: registry-docs
    content: Register SST_T024 and update README, ROADMAP, LegacyTrefoilRecovery, VALIDATION
    status: completed
  - id: certify
    content: Run certify.py / lake build and record results in VALIDATION.md
    status: completed
isProject: false
---

# T024 Target-Free Radius Closure

> **Status (2026-12-21 audit):** All plan todos complete. Evidence:
> [`SST/FiniteCore/TargetFreeRadius.lean`](../../../SST/FiniteCore/TargetFreeRadius.lean),
> `SST_T024` in [`THEOREM_REGISTRY.json`](../../../THEOREM_REGISTRY.json) (`PROOF_DECLARED`, physical `CONDITIONAL`),
> BoundarySmoke target-free examples, VALIDATION certify runs (2026-12-11 / 2026-12-12).

## Checkoffs

- [x] Lean module `SST/FiniteCore/TargetFreeRadius.lean` + `SST.lean` import
- [x] Dimensionless `y_* = 1/(2π)` / dimensional `a_* = |Γ|/(2π v)` theorems
- [x] Contact / cutoff / shift-free lemmas linked to T021–T022
- [x] BoundarySmoke examples (`Γ = -2`, `v = 1` → `a_* = 1/π`)
- [x] Registry `SST_T024` + README / ROADMAP / LegacyTrefoilRecovery docs
- [x] `certify.py` recorded in [`VALIDATION.md`](../../../VALIDATION.md)

## Out-of-scope residuals (tracked elsewhere; not T024 plan steps)

These were never todos of this plan. They remain scientific follow-ups under other backlogs (`open_obligations_priority` P2/P0, T035, T033) and must not block T024 Done:

- Hard-cutoff / smoothed `|R'|` bound for full continuum stationarity → T035 / P2
- Independent `Γ`,`v` provenance before absolute-radius claim → T033 / P0

## Claim (delivered)

Contact-free Option B asymptotic specialization with `A = 1/(4π)`, `B = 0`:

\[
y_* = \frac{1}{2\pi},\qquad a_* = \frac{|\Gamma|}{2\pi v}.
\]

No electron-mass input in the dimensionless root. Absolute `a_*` remains provenance-conditional.
