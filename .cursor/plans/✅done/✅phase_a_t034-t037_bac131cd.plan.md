---
name: Phase A T034-T037
overview: "Implement SST-Lean Phase A only: T034–T037 to close the T023→T024 finite-core gap, certify Ruban geometry hypotheses for T023, and extend the dependency audit to α-target independence—then stop for review before Route-B spectral operators."
todos:
  - id: t034-minimizer-bound
    content: Prove T034 global_minimizer_shift_of_uniform_remainder + targetFree specialization; register SST_T034
    status: completed
  - id: t035-remainder-deriv
    content: Investigate/prove T035 |R'| on admissible or smoothed cutoff; wire to targetFree_continuum_shift; honest conditionals if blocked
    status: completed
  - id: t036-ruban-geometry
    content: Lean RubanGeometryCertificate + Integration/RubanT023GeometryCertificate.json for pinned SHA 127de915
    status: completed
  - id: t037-alpha-audit
    content: Add FineStructureDependencies/RouteContract; generalize certify CLI/tests for dual target audits
    status: completed
  - id: phase-a-docs-certify
    content: Update registry, SST.lean, ROADMAP/VALIDATION/Recovery/IndependentReview/priority plan; bump to 0.2.0; run certify; stop for review
    status: completed
isProject: false
---

# SST-Lean Phase A — T034–T037 Finite-Core and Target Independence

## Baseline (do not rewrite)

- Keep `SST_T001`–`SST_T033` and all 322 registered declarations.
- Preserve theorem IDs, Canon locators, and certification semantics (`VERIFIED` / `CONDITIONAL` / `NOT_RUN`).
- Scientific status remains **EXPLORATORY / NOT CERTIFIED**; no Route-B `N_RT` or α promotion.
- Version bump: [`lakefile.toml`](c:\workspace\projects\SST-Lean\lakefile.toml) `0.1.1` → `0.2.0` only when Phase A certify + registry land together.
- Phase B (T038–T045 spectral operators) is **out of scope**; stop for review after Phase A.

```mermaid
flowchart TD
  T023["T023 |R| bound"] --> T034["T034 minimizer shift"]
  T020["T020 quadratic gap"] --> T034
  T034 --> T024m["Near 1/(2pi) for global minimizers"]
  T023 --> T035["T035 |R'| on admissible interval"]
  T035 --> T024s["Existing targetFree_continuum_shift"]
  Ruban["Frozen Ruban SHA 127de915"] --> T036["T036 geometry certificates"]
  T036 --> T023app["Instantiate T023 hypotheses"]
  Alpha["alpha as external target"] --> T037["T037 FineStructure audit"]
  T037 --> G5b["Reject calibrated v_star / r_c / Gamma_0 paths"]
```

## Delivery order

### 1. T034 — Uniform remainder minimizer bound (Lean first win)

**Goal.** Prove the audit’s analytic bound using existing T020 gap + T023-style `|R| ≤ δ`:

\[
|y_\*-y_0| \le 2\sqrt{\delta/\pi}
\]

for a global minimizer of `E_0 + R` when `|R| ≤ δ` on a common admissible interval.

**Where.** Add theorems next to the sensitivity lemmas in [`SST/FiniteCore/TargetFreeRadius.lean`](c:\workspace\projects\SST-Lean\SST\FiniteCore\TargetFreeRadius.lean); reuse gap from [`SST/FiniteCore/EnergyFunctional.lean`](c:\workspace\projects\SST-Lean\SST\FiniteCore\EnergyFunctional.lean) (`stationaryRadius_quadratic_gap` / normalized modulus `π`).

**Proposed Lean names**
- `global_minimizer_shift_of_uniform_remainder`
- `targetFree_global_minimizer_shift` (Option-B / `y_0 = 1/(2π)` specialization)

**Hypotheses to keep explicit:** existence of a global minimizer on the stated interval; uniform `|R| ≤ δ`; contact-free normalized energy. Do **not** claim continuum stationarity from `|R|` alone (that remains T035).

**Registry.** New family `SST_T034` with links to T020/T023/T024; leave no fake “physical radius closed” claim.

### 2. T035 — Finite-core Biot–Savart derivative bound (investigate + conditional)

**Goal.** Feed existing [`stationary_shift_of_remainder`](c:\workspace\projects\SST-Lean\SST\FiniteCore\TargetFreeRadius.lean) / `targetFree_continuum_shift` with a real `|R'| ≤ ε` hypothesis package—not an identity that restates `ε`.

**Hard constraint (from audit).** The hard chord cutoff in [`BiotSavartAsymptotics.lean`](c:\workspace\projects\SST-Lean\SST\FiniteCore\BiotSavartAsymptotics.lean) is not automatically differentiable in `a`. Phase A will:

1. Define the continuum remainder `R` in Lean (normalized and/or `y`-form).
2. Restrict to an **admissible open interval** of radii away from the free boundary, **or** introduce an explicitly justified smoothed cutoff (named, documented, not silent).
3. Prove what is feasible; if full uniform `|R'|` is blocked, register a **conditional** theorem with unresolved obligations rather than a vacuous `h : |R'|≤ε → |R'|≤ε` (cf. current T028 `heatKernel_normalizer_error` anti-pattern).

**Registry.** `SST_T035`; mark `physical_applicability: CONDITIONAL`; keep `|R'|` obligation open if proof incomplete.

### 3. T036 — Certified Ruban geometry realization

**Goal.** Instantiate T023 hypotheses for the frozen Ruban seed—not re-prove the log coefficient.

**Pinned fixture** ([`LegacyTrefoilSources.json`](c:\workspace\projects\SST-Lean\Integration\LegacyTrefoilSources.json)):
- `RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz`
- SHA-256 `127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89`

**Certificates to produce** (Lean structure + machine-readable numeric certificate):
- Length `L`, tangent Lipschitz `K`, local window `h` with `Kh ≤ 1/2`, far separation `d` (`Separated h d`), cutoff factor `κ` (v9.3 default `1`).
- Provenance: seed SHA, Framework `1.1.2`, Trajectory Generator `0.4.0`, P1 summary path.

**Implementation split**
- Lean: `RubanGeometryCertificate` / hypotheses wrapper that plugs into `BSFilament` assumptions (no claim that discrete polyline *is* a smooth filament without stating discretization error).
- Python/Integration: `Integration/RubanT023GeometryCertificate.json` generated from the frozen XYZ (reuse P1 geometry helpers where possible), with SHA pins and `scientific_status: REFERENCE_NOT_PROMOTED` until Lean hypotheses are discharged.

Controls (unknot / figure-eight / mirror) stay documented; only Ruban is certified in this tranche.

### 4. T037 — Fine-structure target independence

**Goal.** Extend dependency audit so α cannot sneak in via `v_* = αc/2`, `r_c = αℏ/(2m_e c)`, or `Γ_0 = 2π r_c v_*`.

**New files** (mirror electron-mass schema):
- [`Integration/FineStructureDependencies.json`](c:\workspace\projects\SST-Lean\Integration\FineStructureDependencies.json) — `target: fine_structure_constant`
- [`Integration/FineStructureRouteContract.json`](c:\workspace\projects\SST-Lean\Integration\FineStructureRouteContract.json)

**Graph intent**
- Canonical route: paths through calibrated Canon `v_*` / `r_c` / `Γ_0` → `TARGET_DEPENDENT`.
- Candidate/independent route: unresolved until α-free geometry/spectral inputs exist → `UNRESOLVED`.

**Wiring**
- Core [`audit.py`](c:\workspace\projects\SST-Lean\Verification\DependencyAudit\audit.py) stays generic.
- Generalize CLI defaults and [`certify.py`](c:\workspace\projects\SST-Lean\Verification\certify.py) `dependency_results` to run **both** mass and fine-structure audits (do not replace the mass gate).
- Add regression tests in [`Verification/test_certification.py`](c:\workspace\projects\SST-Lean\Verification\test_certification.py).

Optional companion stub only if needed for future Route B (do **not** invent spectral operator theorems): `Integration/RouteBSpectralDependencies.json` as a **declared inventory of terms** (`L_cert`, `M_max`, `DeltaF_pair`, soft-sector product) with forbidden α inputs—status EXPLORATORY, no Lean T038+.

### 5. Hygiene tied to Phase A (no Phase B proofs)

- Annotate T028 `heatKernel_normalizer_error` / abstract DtN in registry notes as **FORMAL_INTERFACE** (hypothesis-restating), without changing Lean math in this tranche beyond a comment if useful.
- Expand [`Verification/IndependentReview.md`](c:\workspace\projects\SST-Lean\Verification\IndependentReview.md) checklist through **T033** (and new T034–T037 stubs); G7 remains `NOT_RUN`.
- Update [`ROADMAP.md`](c:\workspace\projects\SST-Lean\ROADMAP.md), [`VALIDATION.md`](c:\workspace\projects\SST-Lean\VALIDATION.md), [`Integration/LegacyTrefoilRecovery.md`](c:\workspace\projects\SST-Lean\Integration\LegacyTrefoilRecovery.md), and [`.cursor/plans/open_obligations_priority.plan.md`](c:\workspace\projects\SST-Lean\.cursor\plans\open_obligations_priority.plan.md): map P2→T035, add T034 minimizer route, T036 Ruban cert, T037 α-audit; keep P3–P5 / Phase B blocked.
- Import new modules via [`SST.lean`](c:\workspace\projects\SST-Lean\SST.lean); register exact Lean names in [`THEOREM_REGISTRY.json`](c:\workspace\projects\SST-Lean\THEOREM_REGISTRY.json).
- Boundary smoke for T034 (and T035 if proved); run `python -B Verification/certify.py` and record results (unexecuted gates stay `NOT_RUN`).

## Acceptance criteria (Phase A)

- Existing 322 declarations remain registered; new T034–T037 add substantive implications (not hypothesis echo).
- Zero unauthorized axioms / `sorry` in new production modules.
- T034 proved and certified.
- T035 either proved on an admissible/smoothed setting or explicitly conditional with honest unresolved obligations.
- T036 ships pinned Ruban certificate artifact + Lean hypothesis interface; no α-tuned geometry.
- T037 mass+α audits both executable; canonical α route `TARGET_DEPENDENT`, candidate `UNRESOLVED`.
- G7–G9 / Phase B spectral identities remain `NOT_RUN` / not implemented.
- Stop for review before T038–T045.

## Explicit non-goals

- No principal-symbol / pair-subtraction / heat-kernel operator proofs (Phase B).
- No new BEM/GPU production campaign; reuse P1 reference only.
- No claim that Ruban or Gilbert predicts α.
- No PhysLean/SciLean/Cadabra.
