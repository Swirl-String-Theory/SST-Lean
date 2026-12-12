---
name: Route B v0.3.1
overview: Fill reserved T038–T045 on SST-Lean v0.3.0 under mandatory amendments A–G, harden formal integrity through T052, certify staged evidence bound to source hashes, and qualify a v0.3.1 candidate without α/N_RT physical promotion or GitHub push.
todos:
  - id: housekeeping-cursor-plans-rules
    content: Copy SST-Lean formalization plans into .cursor/plans; mirror global ~/.cursor/rules/*.mdc into .cursor/rules
    status: completed
  - id: amend-plan-A-G
    content: Amend Route B v0.3.1 plan with mandatory A–G (cancellation split, F_M counterexample, T043–T045, integrity ledger, release gates)
    status: completed
  - id: stage0-baseline-ledger
    content: Baseline certify; RouteB source ledger + compact Integration evidence; supersede PhaseB specs; sync T046–T052; seed FormalIntegrityRemediationLedger
    status: completed
  - id: stage1-t038-t039
    content: Implement/prove T038 boundary operators + T039 relative R–T; certify t038-t045-stage1.json
    status: completed
  - id: stage2-t040-t042
    content: "T040–T042 with A/B amendments: two cancellation problems; F_M telescoping counterexample; certify stage2.json"
    status: completed
  - id: stage3-t043-t045
    content: "T043–T045 with C/D/E: mode admissibility; M-sensitivity intervals; four separate route contracts; certify stage3.json"
    status: completed
  - id: stage4-formal-integrity
    content: "Stage 4 + amendment F: durable remediation ledger; KERNEL_CHECKED; unit-circle E_norm; Win/Linux/CI; formal-integrity-v0.3.1.json"
    status: completed
  - id: stage5-release-qualify
    content: "Stage 5 + amendment G: freeze hashes; bump 0.3.1; full certify; no push; no α/N_RT/Electron promotion"
    status: completed
isProject: false
---

# SST-Lean v0.3.1 — Route B Completion, Formal Integrity & Non-Vacuity

Approved plan with **mandatory amendments A–G** (below). Staged architecture and all prior requirements are preserved.

## Housekeeping — done

- Plans in [`SST-Lean/.cursor/plans/`](c:\workspace\projects\SST-Lean\.cursor\plans)
- Rules in [`SST-Lean/.cursor/rules/`](c:\workspace\projects\SST-Lean\.cursor\rules)

## Baseline (authoritative)

- Library **v0.3.0**; twist-closure certify PASS: **44** modules, **380** decls, T001–T037 + T046–T052.
- **T038–T045 absent**; obsolete [`PhaseB_T038_T039_ProofSpec.md`](c:\workspace\projects\SST-Lean\Integration\PhaseB_T038_T039_ProofSpec.md) superseded by this ID map.
- Scientific status **EXPLORATORY / NOT CERTIFIED**. No α / calibrated `r_c` / `N_RT` / Electron Closure physical promotion. **No GitHub push.**
- Preserve all FAIL / BLOCKED / INCOMPLETE / NOT_RUN evidence. Do not manufacture PASS by weakening hypotheses or thresholds. Unresolved registry entries are **not** proved families.

| ID | Family |
|---|---|
| T038 | Concrete boundary operators |
| T039 | Relative R–T operator (+ T048) |
| T040 | Pair subtraction (knot vs reference) — amendment A |
| T041 | Relative Laplace/Yukawa symbol / q₋₂ planar — amendment A |
| T042 | Heat-kernel / normalizer + F_M counterexample — amendment B |
| T043 | Soft-sector + physical mode admissibility — amendment C |
| T044 | Error budget with M-sensitivity — amendment D |
| T045 | Independent closure; four separate contracts — amendment E |

```mermaid
flowchart TD
  S0[Stage0 baseline ledger] --> S1[Stage1 T038-T039]
  S1 --> S2[Stage2 T040-T042]
  S2 --> S3[Stage3 T043-T045]
  S3 --> S4[Stage4 formal integrity F]
  S4 --> S5[Stage5 qualify G]
```

## Lean layout

`SST/FiniteCore/RouteB/` — BoundaryOperators, RelativeRTOperator, PairSubtraction, PrincipalSymbolMinusTwo, HeatKernelNormalizer, SoftSectorCoefficient, FineStructureErrorBudget, IndependentFineStructureClosure.

Anti-patterns: `sorry`, `admit`, new axioms, `True := trivial`, hypothesis-echo proofs, definitions-as-derivations.

---

## Mandatory amendments A–G

### A. T040–T041 — Two cancellation problems

1. **Relative symbol cancellation (one boundary):** Laplace vs Yukawa / screened relative symbol on a fixed boundary (T041 planar core).
2. **Geometry pair subtraction:** subsequent subtraction between knot and reference geometries (T040).

- Investigate whether the **order−2 coefficient itself** cancels under matched geometry, screening, and spectral normalization.
- Do **not** assume the pair-subtracted operator retains order −2.
- Require justified boundary identification **or** comparison of integrated spectral coefficients before claiming cancellation across geometries.

### B. T042 — Exact analytical counterexample

Dimensionless diagonal spectral benchmark (abstract; **not** a trefoil BEM spectrum):

- `r_j = √j`, `q_j = −½ log(1 + 1/j)` for `j = 1..M`
- Prove exact telescoping: `F_M = −∑ q_j = ½ log(M + 1)`
- Conclude: order−2 asymptotics alone do **not** imply linear mode extensivity or physical normalizer `M·L²`

Preserve distinction:

- Historical **insufficient-knot smoke-test failure** (`FAIL_NOT_ENOUGH_KNOTS`)
- **Five-knot production diagnostic** favoring ML³ over ML² (evidence narrative only; not Lean axiom)

`routeB_normalizer` stays definitional; physical ID UNRESOLVED.

### C. T043 — Physical mode admissibility

Separate **affine harmonic space dimension** from **physically admissible pressure-mode count**.

Explicit audits (assumptions / obligations, not silent promotion):

- Volume constraints and monopole sector
- Translational zero modes and dipole sector
- Unit-amplitude mode normalization
- Identification of finite-cell energy with canonical oscillator energy

Do not promote four-sector / `16π/3` beyond the stated conditional reduction. Reuse T051 where appropriate.

### D. T044 — Rigorous error intervals

- Budget `F = ½ (C·L + ΔF/(M·L²))` with **positive denominator** bounds
- Sensitivity **w.r.t. M** included
- Interval propagation for **signed** spectral corrections (intervals may cross zero)
- Independent analytical Python regressions (`Verification/test_routeb_error_budget.py`)
- Separate **rigorous input bounds** from **empirical refinement diagnostics** (do not treat regression spread alone as rigorous error)

### E. T045 — Separate historical routes

Register **four separate** dependency contracts (do not merge corrections without a derived non-overlapping energy/observable decomposition):

1. Geometric leading-term candidate
2. B004 relative R–T spectral correction
3. B001 finite-cell BEM/NLS closure
4. Optional physical twist correction

Replace notation `q ≠ k` with **distinct physical types/variables** whose relationship is **unresolved** (neither equality nor inequality assumed). No calibrated α / target-driven model selection / physical promotion without evidence.

### F. Formal integrity — durable remediation ledger

Import the **original independent-review Stage 4 findings** as `Integration/FormalIntegrityRemediationLedger.md` (verbatim durable ledger — do not replace with a weaker paraphrase). Stage 4 implements that ledger plus:

- `KERNEL_CHECKED` **separate** from Canon fidelity, theorem kind, non-vacuity, and empirical status
- Complete T011–T016 statement and proof review
- Concrete witnesses **or** explicit unresolved witness obligations
- Positive physical conversion speed `c` in T033
- Meaningful Ruban polygon→smooth-filament relationships
- Bidirectional registry coverage
- Working-directory-independent certification
- Clean source, certification, and numerical evidence bundles
- Windows **and** Linux certification entrypoints
- Actual CI workflow inclusion
- Separate counts: substantive proofs / identities / aliases / unresolved obligations

Unit-circle asymptotic benchmark (verify vs T023):

`E_norm(a) = [log(4/a) − 2 + 3·a²/16 + O(a⁴)] / (4π)`

### G. Release gates

- Freeze final source state; bind every certification report to exact source hashes
- Record G5 **audit execution** separately from physical target independence
- Do not count unresolved registry entries as proved theorem families
- Preserve FAIL / BLOCKED / INCOMPLETE / NOT_RUN
- Do not manufacture successful certification by weakening hypotheses or acceptance thresholds
- Release may contain explicitly unresolved physical obligations; must not contain misleading proof claims
- No GitHub push; no α / `N_RT` / Electron Closure physical promotion

---

## Stage 0 — Baseline and source recovery

1. Baseline certify: `python -B Verification/certify.py --report .lake/certification/v0.3.0-baseline-pre-t038.json` (bind hashes).
2. Source ledger `Integration/RouteB_v031_SourceLedger.json` (+ MD): B001, B003, B004 v5–v19, `B007_`, Ideal/Coupled twist packages; preserve FAIL/BLOCKED/INCOMPLETE.
3. Compact evidence under `Integration/RouteB_v0.3.1_sources/`.
4. Confirm T046–T052 registry; do not retune.
5. Rewrite PhaseB T038/T039 spec → historical redirect; add `PhaseB_T038_T045_ProofSpec.md` (includes A–G).
6. Seed `Integration/FormalIntegrityRemediationLedger.md` from original Stage 4 findings + amendment F (durable ledger).

## Stage 1 — T038–T039

Unchanged core: concrete SL/DtN distinctions; relative R–T finite SPD algebra via T048; no continuum ΨDO lift. Exit: `t038-t045-stage1.json`.

## Stage 2 — T040–T042

As above with **A** and **B**. Exit: `t038-t045-stage2.json`.

## Stage 3 — T043–T045

As above with **C**, **D**, **E**. Exit: `t038-t045-stage3.json`.

## Stage 4 — Formal integrity

Execute durable ledger (**F**). Unit-circle witness + corrected `E_norm` vs T023. Exit: `formal-integrity-v0.3.1.json`.

## Stage 5 — v0.3.1 qualification

Bump `0.3.1`; full certify under **G**; docs/registry; stop for review; no push.

## Acceptance

- T001–T052 registered with status, assumptions, scope, witnesses, unresolved lists; separate proof/identity/alias/unresolved counts.
- Amendments A–G implemented in Lean/audits/docs as specified.
- Historical diagnostics preserved; Electron/FineStructure/Route-B normalizer non-promoted.
- Automated certify PASS at `0.3.1` without weakened gates; G7–G9 honest (`NOT_RUN` unless evidence).
