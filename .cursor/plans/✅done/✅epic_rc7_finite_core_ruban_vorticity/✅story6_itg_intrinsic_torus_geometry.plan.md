---
name: Story 6 ITG Intrinsic Torus Geometry
overview: Research ledger only. ITG complementary to RC7 but outside mandatory release scope. Default PLAN_ONLY for entire RC7 development. RESEARCH_PATCH is UNVERIFIED on RC6.2 — never blind overlay. Restore ITG-1A/1B/1C/ITG-2 split and full scientific specification.
todos:
  - id: policy-lock
    content: Lock PLAN_ONLY + post-RC7-freeze-only ITG execution policy
    status: completed
  - id: conflict-ledger
    content: Maintain RC7↔ITG↔RESEARCH_PATCH complementary ledger
    status: completed
  - id: itg-split-restore
    content: Restore ITG-1A/1B/1C and ITG-2 split; no auto-bundle T055 into 1A
    status: completed
  - id: symmetry-restore
    content: Restore Poloidal Symmetry Compatibility q|ell*m under C_ell stabilizer
    status: completed
  - id: wait-rc7-freeze
    content: Do not execute ITG until RC7 freeze+cert+export; then explicit EXECUTE only
    status: completed
  - id: patch-isolation
    content: RESEARCH_PATCH remains UNVERIFIED; never blind complete overlay
    status: completed
isProject: true
---

# Story 6 — ITG research ledger (not RC7 mandatory scope)

Parent: [epic.plan.md](✅epic.plan.md).

## Role and policy (corrected)

- ITG mathematics is **complementary** to RC7 finite-core vorticity.
- ITG is **not** part of mandatory RC7 release / acceptance scope.
- Default throughout RC7 development: **PLAN_ONLY**.
- **Do not** execute Story 6 or import the research patch during this planning audit
  or during P1–P2 / V0–V8 implementation.
- Proposed patch `SST-Lean_v0.3.1-RC7_RESEARCH_PATCH.zip` is based on **RC6.2** and
  remains **`UNVERIFIED_RESEARCH_PATCH`**. Do **not** apply the complete overlay blindly.

### Same-repo sequential rule

If the live repository is used:

1. Finish and freeze the RC7 release  
2. Certify and export its exact SOURCE  
3. Preserve the immutable RC7 baseline  
4. **Only then** execute an explicitly authorized ITG tranche  

Merely excluding ITG from acceptance criteria is **insufficient** if ITG files,
imports, registry changes, or tests enter the actual certified SOURCE.

If concurrent ITG is requested: require verified source isolation **or** a separate
authorized integration decision (not silent).

Separate worktree is optional for sequential development; required only if concurrent.

---

## Restored ITG tranche split

| Tranche | Scope | Family policy |
|---|---|---|
| **ITG-1A** | Exact native T(2,3) Ribbon twist | Reuse **T036 / T014 / T047**; **no new family** |
| **ITG-1B** | Generalized T(p,q) native twist | Candidate **T054** only on explicit auth |
| **ITG-1C** | Generalized framing increment | Reuse RC6.3.1 / P1; no auto new family |
| **ITG-2** | Asymptotics incl. actual uniform sixth-order remainder | Candidate **T055** only on explicit auth |

**Do not** automatically bundle T055 coefficient algebra into an ITG-1A authorization.

### Poloidal Symmetry Compatibility (restored)

Under an exact `C_ℓ` profile stabilizer hypothesis, restore:

```text
q ∣ ℓ·m
```

Do **not** reduce the entire symmetry investigation to `m ∈ qℤ`.

---

## Full scientific specification to preserve (PLAN_ONLY)

Keep as documented research obligations / candidate theorems — **not** RC7 gates:

- Actual gyromagnetic current no-go theorem
- Non-proportional current correction
- Frame invariance of observables
- QED second-order coefficient discrepancy
- Independent radius selection
- Multi-target dependency audit
- Retrospective target-exposure classification
- `|g|=|Tw₀|` remains EXPLORATORY / NOT CERTIFIED
- α / anomaly / Electron Closure remain UNRESOLVED; no fitting for promotion

---

## Overlap with RC7 (reuse only; do not fork)

| RC7 | ITG reuse |
|---|---|
| P1 `G_χ` / passive vs active | Framing increment / frame notes |
| P2 χ_arc integral | Framing phase numerics |
| V0–V5 kinematic field | Blocks later physical gyro coupling |
| V6–V7 winding / covariance | Conceptual adjacency; statuses separate |

Hard forbid in RC7 certified SOURCE without post-freeze EXECUTE: T054–T060 allocation,
ITG Lean modules, torus gyro tests, registry additions from the patch.

---

## Dependency note vs RESEARCH_PATCH

```text
RC7 Stories 1–5 ──mandatory──► RC7 freeze / cert / export
                                   │
                                   ▼
                         explicit EXECUTE_TRANCHE ITG-1A
                                   │
                    ┌──────────────┼──────────────┐
                    ▼              ▼              ▼
                 ITG-1B         ITG-1C         ITG-2 (T055)
              (T054 auth)    (reuse only)   (separate auth)
```

Patch Lean stubs / Python audits may be **adapted** only after EXECUTE; never
copied as if already RC6.5.2-certified.

---

## Execution gate (future)

Lean/registry/tests only after messages of the form:

```text
EXECUTE_TRANCHE ITG-1A Exact Native T(2,3) Ribbon Twist
WORK_CONTEXT: post-RC7-freeze | isolated
ALLOCATE_FAMILIES: none
```

Never auto-chain ITG-1B/1C/2 or ITG physical closure after 1A.

## Trace

| Field | Value |
|---|---|
| Policy | PLAN_ONLY during RC7; post-freeze EXECUTE only |
| Patch | UNVERIFIED_RESEARCH_PATCH (RC6.2 parent); no blind overlay |
| ITG-1 split | 1A / 1B / 1C restored; T055 not bundled into 1A |
| Symmetry | `q ∣ ℓ·m` under `C_ℓ` stabilizer restored |
| RC7 gate impact | none |
| This audit | planning refinement only — **no Story 6 execution** |
