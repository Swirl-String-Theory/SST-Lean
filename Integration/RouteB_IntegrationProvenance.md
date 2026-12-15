# Route B integration provenance (T038–T040 KEEP)

Decision: [Decisions/ROUTE_B_INTEGRATION_KEEP.json](Decisions/ROUTE_B_INTEGRATION_KEEP.json)  
Decision date: **2026-12-15** (prospective KEEP; not a retrospective authorization).  
Baseline: `v0.3.1-RC6.5.2`.

No historical commits or past authorization dates are fabricated below.
Missing reconstructible details are stated explicitly.

## Shared baseline binding

All three endpoints are present in the immutable RC6.5.2 SOURCE archive
(`f9694adefd5a7ee439c87b746eed0e2ff94a159c1f08dc9934700c4b83eaa37c`) and in
Windows/Linux CERTIFICATION_EVIDENCE axiom audits with axioms
`Classical.choice`, `Quot.sound`, `propext`. Mathematical content is preserved
unchanged by the KEEP decision.

---

## SST_T038 · `sphericalLaplaceConstantTrace_eq`

| Field | Finding |
|---|---|
| Lean module | `SST/FiniteCore/RouteB/BoundaryOperators.lean` |
| Family | SST_T038 |
| Mathematical purpose | Exact constant-mode spherical single-layer / Laplace trace `R(1−sin a)` |
| Registry classification (RC6.5.2) | `substantive_proof` |
| First known Git occurrence | Present in committed tree by `c725b68f` (2026-12-14, RC5–RC6.2 packaging era). Confirmed present at documented commit **`212fcf25`** (`RC-6.3.1`, 2026-12-14) in both live `SST/.../BoundaryOperators.lean` and `.archive/t038-postfreeze-research-snapshot/...`. |
| First published SOURCE occurrence | **`v0.3.1-RC6.4`** SOURCE (`fcc0d188…a8ebf21`). Absent from frozen RC6.3.1 / RC6.3 / RC6.2 SOURCE zips. |
| Certification history | Covered by RC6.4→RC6.5.2 source-bound cert runs; RC6.5.2 Windows+Linux axiom audit as above. Scheduled VALIDATION entry T038 (2026-12-14). |
| Integration authorization | KEEP authorized 2026-12-15 |

**Discrepancy origin:** present in Git at the RC6.3.1 commit while absent from the
frozen RC6.3.1 SOURCE pack — hence the unexpected Route B delta when RC6.4 SOURCE
was compared to published RC6.3.1 SOURCE.

---

## SST_T039 · `relativeRT_charpoly_congr`

| Field | Finding |
|---|---|
| Lean module | `SST/FiniteCore/RouteB/RelativeRTOperator.lean` |
| Family | SST_T039 |
| Mathematical purpose | Finite relative R–T characteristic polynomial invariant under common invertible basis change |
| Registry classification (RC6.5.2) | `identity` |
| First known Git occurrence | `git log -S` first hits **`c8460a6d`** (2026-12-14, RC6.3). Confirmed present at **`212fcf25`** (RC-6.3.1). |
| First published SOURCE occurrence | **`v0.3.1-RC6.4`** SOURCE (`fcc0d188…a8ebf21`). Absent from frozen RC6.3.1 / RC6.3 / RC6.2 SOURCE zips. |
| Certification history | Covered by RC6.4→RC6.5.2 cert; RC6.5.2 axiom audit as above. Scheduled VALIDATION entry T039 (2026-12-14). |
| Integration authorization | KEEP authorized 2026-12-15 |

Same Git-vs-frozen-SOURCE discrepancy pattern as T038.

---

## SST_T040 · `pair_subtraction_summable_iff_leading_coeff_eq`

| Field | Finding |
|---|---|
| Lean module | `SST/FiniteCore/RouteB/PairSubtraction.lean` |
| Family | SST_T040 |
| Mathematical purpose | Leading-coefficient criterion: paired spectral series difference summable iff leading coefficients agree |
| Registry classification (RC6.5.2) | `substantive_proof` |
| First known Git occurrence | **Not reconstructible as a dedicated committed introduction.** As of HEAD `3c57a23b`, `git show HEAD:…/PairSubtraction.lean` does **not** contain the theorem name; the working tree file is modified (`git status` shows `M`) and contains the theorem. `git log -S"pair_subtraction_summable_iff_leading_coeff_eq"` returns no commits. |
| First published SOURCE occurrence | **`v0.3.1-RC6.5.1`** SOURCE (`3e0e5e6c…56c87f`). Absent from RC6.4 and RC6.5 SOURCE zips. Present in RC6.5.2 SOURCE. |
| Certification history | RC6.5.1 / RC6.5.2 source-bound cert; RC6.5.2 axiom audit as above. VALIDATION scheduled-run note dated 2026-12-15 (T040 leading-coefficient criterion). |
| Integration authorization | KEEP authorized 2026-12-15 |

**Missing historical detail (explicit):** no discrete Git commit SHA can be cited as
the first introduction of this theorem name. Packaging into RC6.5.1 SOURCE from a
dirty / packaging checkout is the earliest immutable published occurrence found.

---

## What KEEP does not change

- No continuum curved BEM realization
- No general continuum relative spectrum / `N_RT` identification
- No independent fine-structure, mass, or Electron Closure
- G5 independence classifications unchanged
- G7–G9 remain NOT_RUN / unresolved as recorded
- No Route B expansion during RC7
