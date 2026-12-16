# ITG research ledger (Story 6) — PLAN_ONLY

Status: **PLAN_ONLY** · not mandatory RC7 acceptance · no Lean/registry/test execution in this tranche.

The [post-RC7 execution decision](Decisions/ITG_POST_RC7_EXECUTE.json) authorizes
the ITG research scope of RC8 Stories 0–5 against the verified RC7 SOURCE.
Story 6 records any later decision on inclusion in the RC8 candidate.

Authoritative policy lock: [Decisions/ITG_PLAN_ONLY.json](Decisions/ITG_PLAN_ONLY.json)  
Complementary ledger: [RC7_ITG_ComplementaryLedger.json](RC7_ITG_ComplementaryLedger.json)  
Story ledger: [RC7_Story6.json](RC7_Story6.json)

## Role

ITG (Intrinsic Torus Geometry / gyromagnetic research) is **complementary** to RC7
finite-core vorticity. Excluding ITG from RC7 PASS criteria is not enough if ITG
files, imports, registry changes, or tests enter certified SOURCE without a
post-freeze `EXECUTE_TRANCHE`.

## Restored ITG tranche split

| Tranche | Scope | Family policy |
|---|---|---|
| **ITG-1A** | Exact native T(2,3) Ribbon twist | Reuse **T036 / T014 / T047**; **no new family** |
| **ITG-1B** | Generalized T(p,q) native twist | Candidate **T054** only on explicit auth (reconcile with live thin-limit T054) |
| **ITG-1C** | Generalized framing increment | Reuse RC6.3.1 / RC7-P1; no auto new family |
| **ITG-2** | Asymptotics incl. actual uniform sixth-order remainder | Candidate **T055** only on explicit auth |

Do **not** automatically bundle T055 coefficient algebra into an ITG-1A authorization.
Never auto-chain ITG-1B/1C/2 or physical closure after 1A.

## Poloidal Symmetry Compatibility (restored)

Under an exact `C_ℓ` profile stabilizer hypothesis, restore:

```text
q ∣ ℓ·m
```

Do **not** reduce the entire symmetry investigation to `m ∈ qℤ`.
Mark `m ∈ qℤ` only as a candidate subset when exploring integer windows; the
compatibility condition under the stabilizer is the restored scientific form.

## Scientific obligations to preserve (not RC7 gates)

Keep as documented research obligations / candidate theorems:

- Actual gyromagnetic current no-go theorem
- Non-proportional current correction
- Frame invariance of observables
- QED second-order coefficient discrepancy
- Independent radius selection
- Multi-target dependency audit
- Retrospective target-exposure classification
- `|g|=|Tw₀|` remains EXPLORATORY / NOT CERTIFIED
- α / anomaly / Electron Closure remain UNRESOLVED; no fitting for promotion

## RESEARCH_PATCH isolation

| Field | Value |
|---|---|
| Kind | `UNVERIFIED_RESEARCH_PATCH` |
| File | `SST-Lean_v0.3.1-RC7_RESEARCH_PATCH.zip` |
| Parent | `v0.3.1-RC6.2` (not RC6.5.2) |
| SHA-256 | `2C9FE24C72F8FE03E412605B6AFFEEA499B00FC5EB8A7E438551F9341D11CA94` |
| Lean/kernel/axiom in patch | `NOT_RUN` |
| Live-tree overlay | **not applied** (2026-12-15 audit) |

Blind complete overlay is **forbidden**. After an authorized EXECUTE, adapt stubs
and audits to the live RC6.5.2/RC7 tree; do not copy RC6.2 paths as if certified.

## Execution gate (future)

Lean/registry/tests only after messages of the form:

```text
EXECUTE_TRANCHE ITG-1A Exact Native T(2,3) Ribbon Twist
WORK_CONTEXT: post-RC7-freeze | isolated
ALLOCATE_FAMILIES: none
```

Concurrent ITG requires verified source isolation or a separate authorized
integration decision (not silent).
