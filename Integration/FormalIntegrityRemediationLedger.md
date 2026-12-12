# Formal integrity remediation ledger (v0.3.1)

**Status:** Durable ledger imported from the original independent-review Stage 4
requirements of the SST-Lean v0.3.1 Route B brief, plus mandatory amendment F.
Do **not** replace this document with a weaker paraphrased checklist.

Scientific status of the library remains **EXPLORATORY / NOT CERTIFIED** until
independent physical obligations are discharged. G7 remains `NOT_RUN` until an
external reviewer completes the packet.

---

## Original Stage 4 findings (verbatim remediation requirements)

Address all findings from the independent static audit / Stage 4 brief:

1. Registry and certification synchronization through T052.
2. Concrete unit-circle `BSFilament` witness.
3. Exact circle Biot–Savart normalization benchmark.
4. Separate aliases, definitions and substantive theorems.
5. Explicit HollowCoreNoGo assumptions.
6. Mathematically meaningful Ruban seed-to-filament obligations.
7. Separation of T033 interval theorems from provenance.
8. Review T011–T016 and other important abstract structures for non-vacuity.
9. Bidirectional registry coverage; unsafe declaration audit; Windows and Linux
   reproducibility.

Use `KERNEL_CHECKED` only when actual certification evidence exists.
Preserve unresolved entries without counting them as proved results.

---

## Amendment F — additional mandatory requirements

Require:

- `KERNEL_CHECKED` separate from Canon fidelity, theorem kind, non-vacuity and
  empirical status.
- Complete T011–T016 statement and proof review.
- Concrete witnesses or explicit unresolved witness obligations.
- Positive physical conversion speed `c` in T033.
- Meaningful Ruban polygon-to-smooth-filament relationships.
- Bidirectional registry coverage.
- Working-directory-independent certification.
- Clean source, certification and numerical evidence bundles.
- Windows and Linux certification entrypoints.
- Actual CI workflow inclusion.
- Separate counts for substantive proofs, identities, aliases and unresolved
  obligations.

Correct the unit-circle asymptotic benchmark:

```text
E_norm(a) = [log(4/a) - 2 + 3*a²/16 + O(a⁴)]/(4*pi).
```

Verify the exact normalization against T023.

---

## Tracking columns (to be filled during Stage 4)

| ID | Finding | Status | Evidence | Notes |
|---|---|---|---|---|
| F1 | Registry/certify sync through T052 | ADDRESSED | Stage 3 certify: 52 families T001–T052 | Keep sync at each release |
| F2 | Unit-circle BSFilament witness | OPEN | `unitCircleBSFilamentWitnessObligation` | Explicit unresolved O(a⁴) witness |
| F3 | Circle Biot–Savart / E_norm vs T023 | ADDRESSED | `SST/FiniteCore/RouteB/UnitCircleAsymptotics.lean`; T023 decls | Formula + log coeff vs T023; O(a⁴) open |
| F4 | Aliases vs defs vs substantive theorems | ADDRESSED | `declaration_kinds` on T023/T025/T033/T036/T043 + `formal_integrity_counts` | Untagged still default to substantive_proof |
| F5 | Explicit HollowCoreNoGo assumptions | ADDRESSED | `HollowCoreNoGoAssumptions` + `hollowCoreNoGoAssumptions_components` | Physical discharge of assumptions remains conditional |
| F6 | Ruban polygon→smooth filament | OPEN | T036 `DiscreteToSmoothFilamentGap` | Obligation preserved (P0; no silent discharge) |
| F7 | T033 intervals ≠ provenance; positive c | ADDRESSED | `independent_requires_positive_c`, `…_pos_c`; registry assumption `0 < c` | Provenance inventory still UNRESOLVED |
| F8 | T011–T016 non-vacuity review | ADDRESSED | [T011_T016_NonVacuityReview.md](T011_T016_NonVacuityReview.md) | No vacuous `True := trivial`; open obligations stay open |
| F9 | Bidirectional registry + unsafe audit | PARTIAL | G3/G4 axiom audit | Bidirectional Lean↔registry scan TBD |
| F10 | KERNEL_CHECKED distinct status fields | ADDRESSED | `kernel_checked` in certification report | Separate from empirical/Canon/kind |
| F11 | CWD-independent certify | ADDRESSED | `Verification/certify.py` ROOT via `__file__`; `CwdIndependentCertifyTests` | lake cwd forced to ROOT |
| F12 | Clean evidence bundles | ADDRESSED | RouteB_v0.3.1_sources + `formal-integrity-v0.3.1.json` + `v0.3.1-qualify.json` | Follow-up patch re-binds via integrity certify |
| F13 | Windows + Linux entrypoints | ADDRESSED | `scripts/certify.cmd`, `scripts/certify.sh` | |
| F14 | CI workflow inclusion | ADDRESSED | `.github/workflows/certification.yml` | ubuntu + windows matrix |
| F15 | Separate proof/identity/alias/unresolved counts | ADDRESSED | `formal_integrity_counts` in report | |

---

## RC2 cumulative acceptance (stable requirement IDs)

Checkout HEAD at RC2 start: `0b30c36453e6a1137aaba83549934ec48cb3f3d7` (working tree dirty;
uncommitted Route-B work preserved). Ruban fixture SHA verified
`127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89`.
Workbench A008 v0.3.0 and Closure v0.1.2 are **read-only**; baseline hashes in
[`WorkbenchReadOnlyBaseline_v0.3.1-rc2.json`](WorkbenchReadOnlyBaseline_v0.3.1-rc2.json).

Machine matrix: [`ReleaseAcceptance_v0.3.1.json`](ReleaseAcceptance_v0.3.1.json).
Route B obligations: [`RouteBProofObligations.md`](RouteBProofObligations.md).

| ID | Original requirement | Families / files | Implementation | Assumptions | Evidence | Status | Blocker | Acceptance |
|---|---|---|---|---|---|---|---|---|
| F1 | Registry/certify sync through T052+ | T001–T053, `THEOREM_REGISTRY.json` | Pending T053 registration | — | baseline report | PARTIAL | T053 not yet registered | Registry + certify cover T001–T053 |
| F2 | Concrete unit-circle BSFilament | T023, `UnitCircleFilament.lean` | Concrete X=(cos,sin,0); chord; Separated; Tendsto | Separated+Lipschitz | — | PARTIAL | Exact integral + O(a⁴) open | Concrete BSFilament + T023 apply |
| F3 | Exact + asymptotic E_norm | T023 | Truncation defs; exact chord form missing | 0<a<2 | — | PARTIAL | Exact integral identity open | Exact identity + asymptotic + remainder |
| F4 | Kind classification | all | Partial `declaration_kinds`; default was substantive | — | certify report | FAIL | Default substantive_proof | UNCLASSIFIED default; no inflated stats |
| F5 | HollowCore assumptions | T025 | `HollowCoreNoGoAssumptions` | cavity/additive assumed | Lean | PARTIAL | Not Euler-derived | Conditional scope accurate in registry |
| F6 | Ruban polygon↔smooth | T036 | Gap structure | — | fixture SHA | UNRESOLVED | C¹ lift / reach | Meaningful links; REFERENCE_NOT_PROMOTED |
| F7 | T033 intervals ≠ provenance; 0<c | T033 | positive-c theorems | 0<c | Lean | PARTIAL | No INDEPENDENT_PROVENANCE_VERIFIED | Enums + negative regressions |
| F8 | Full T011–T016 review | T011–T016 | Skim review only | — | `T011_T016_NonVacuityReview.md` | PARTIAL | Structure witnesses | Statement+proof review + witnesses |
| F9 | Bidirectional + unsafe | certify | Forward axiom audit only | trusted axioms | — | PARTIAL | Reverse/unsafe missing | Both directions + unsafe PASS |
| F10 | KERNEL_CHECKED separate | certify | Present | — | report | PASS | — | Distinct from empirical/Canon/kind |
| F11 | CWD-independent certify | `certify.py` | ROOT via `__file__` | — | unit tests | PASS | — | Foreign-cwd tests PASS |
| F12 | Three clean archives | scripts | Not yet for RC2 | — | — | NOT_RUN | Export pending | SOURCE/CERT/NUMERICAL + manifests |
| F13 | Win+Linux entrypoints | scripts | Present | — | — | PASS | — | Both entrypoints |
| F14 | CI workflow in export | `.github/workflows` | Present in repo | — | — | PARTIAL | Must be in SOURCE zip | Workflow in SOURCE archive |
| F15 | Separate counts | certify | Present but inflated | — | — | PARTIAL | UNCLASSIFIED fix | Counts exclude unclassified inflation |
| RC2-T043 | B001 spectrum + volume + equipartition | T043 | Wrong −ℓ(ℓ+1); ring volume | bridges explicit | SoftSectorCoefficient.lean | PASS | Math restore | Lemmas as specified |
| RC2-T044 | HasDerivAt + full intervals | T044 | Algebraic rewrite only | M,L>0 | FineStructureErrorBudget.lean | PASS | Math restore | Four HasDerivAt + RigorousBudgetInputs |
| RC2-T045 | Typed contracts + normalizer | T045 | rt.normalizer ignored | denom>0 | IndependentFineStructureClosure.lean + Integration/IndependentFineStructure*.json | PASS | Math restore | Four executable contracts |
| RC2-T038-42 | Strengthen operators/spectral | T038–T042 | Finite/planar | — | — | PARTIAL | Continuum open | Stated Tendsto/series/linear-law |
| RC2-T053 | General lattice twist selection | T053 | Under T046 today | B>0; no C3 force | — | UNRESOLVED | Register T053 | General lattice + specializations |
| RC2-A008 | Native framing SL=m−6; read-only | T036 | External evidence | A008 orientation | Workbench | NOT_RUN | Lean analytic TBD | Document + optional Lean; no WB edits |
| RC2-T047 | Frame curvature + connection cov. | T047 | Section set only | differentiable χ | Closure audit | UNRESOLVED | — | k1/k2/A/k_tw identities |
| RC2-T049 | Axis regularity closed forms | T049 | Local flux only | regularity hyps | — | UNRESOLVED | Diff-geom infra | Restricted results or obligations |
| RC2-WB | Workbench packages unchanged | external | Hash baseline recorded | — | `WorkbenchReadOnlyBaseline…` | PASS | — | End-of-tranche hash match |

Statuses use PASS / FAIL / PARTIAL / BLOCKED / UNRESOLVED / NOT_RUN accurately.
Documentation alone never yields PASS.

