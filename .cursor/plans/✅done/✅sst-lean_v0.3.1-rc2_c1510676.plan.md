---
name: SST-Lean v0.3.1-RC2
overview: Cumulative RC2 acceptance executed in the user’s P0→P1→P2 priority order — remediation ledger and classification first, then T043–T045 restoration, then unit-circle / T038–T042 / T025–T033–Ruban / T011–T016 / T053, then clean archives and release decision. Stop for review; retain RC if integrity incomplete; no push/promotion.
todos:
  - id: p0-remediation-ledger
    content: "P0 — Cumulatieve remediation ledger: FormalIntegrityRemediationLedger + ReleaseAcceptance_v0.3.1.json + RouteBProofObligations met stabiele IDs; checkout/evidence inspecteren"
    status: completed
  - id: p0-cert-classification
    content: "P0 — Certificerings- en bewijsclassificatie: UNCLASSIFIED default; separate kernel/kind/non-vacuity/Canon/provenance/empirical fields; bidirectional + unsafe scaffolding"
    status: completed
  - id: p0-t043-t045
    content: P0 — T043/T044/T045 inhoudelijk herstellen (B001 spectrum, volume integrals, equipartition; HasDerivAt + intervals; typed contracts + executable deps)
    status: completed
  - id: p1-unit-circle
    content: P1 — Concrete eenheidscirkel-witness X(s)=(cos s,sin s,0); exact + asymptotische E_norm; T023 apply; Python quadrature
    status: completed
  - id: p1-t038-t042
    content: P1 — T038–T042 mathematisch versterken
    status: completed
  - id: p1-t025-t033-ruban
    content: P1 — T025 HollowCore, T033 provenance enums + regressions, Ruban SHA + polygon–smooth links; REFERENCE_NOT_PROMOTED
    status: completed
  - id: p1-t011-t016
    content: P1 — Volledige T011–T016 statement/proof review; GaussDegreeData/PairRealization/SelfRealization/EmbeddedTubularChart
    status: completed
  - id: p1-t053
    content: P1 — T053 Integer Twist Sector Selection; migrate from T046; 3Z; Triple Gear UNRESOLVED
    status: completed
  - id: p2-distribution
    content: P2 — Schone distributiebundels SOURCE/CERTIFICATION_EVIDENCE/NUMERICAL_EVIDENCE + SHA manifests; CI in source zip
    status: completed
  - id: p2-certify-release
    content: P2 — Integrale certificering dual reports; acceptance taxonomy; releasebesluit (retain RC if incomplete); stop for review; no push
    status: completed
isProject: false
---

# SST-Lean v0.3.1-RC2 — Cumulative Acceptance (P0→P1→P2)

## Instruction continuity (mandatory)

RC2 is an **amendment**, not a replacement, of:

1. Original Formal Integrity & Non-Vacuity Qualification
2. Route B Completion T038–T045
3. Mandatory Route B plan amendments A–G
4. Latest independent audit of the T001–T052 snapshot
5. RC2 mathematical corrections and T053 Integer Twist Sector & Helical Locking

The earlier instruction not to implement T038–T045 is **explicitly superseded**. No other prior requirement is silently removed. Prior plan: [`.cursor/plans/✅route_b_v0.3.1_9114f759.plan.md`](✅route_b_v0.3.1_9114f759.plan.md).

**Before any implementation:** inspect the actual checkout and existing certification evidence.

**Baseline (pre-RC2, verified):** Verification **51/51 OK**; registry ends at T052 (474 decls / 52 families / 53 modules); Ruban SHA **matches** `127de915…`; CI workflow present at [`.github/workflows/certification.yml`](../../../.github/workflows/certification.yml). Scientific status **EXPLORATORY / NOT CERTIFIED**. **No GitHub push.**

**Execution order is the priority ladder below.** Do not start P1 until listed P0 items are done; do not start P2 until listed P1 items are done (per-story certify gates as noted).

```mermaid
flowchart TD
  P0a[P0 ledger] --> P0b[P0 classification]
  P0b --> P0c[P0 T043-T045]
  P0c --> P1a[P1 unit-circle]
  P0c --> P1b[P1 T038-T042]
  P0c --> P1c[P1 T025 T033 Ruban]
  P0c --> P1d[P1 T011-T016]
  P0c --> P1e[P1 T053]
  P1a --> P2a[P2 distribution]
  P1b --> P2a
  P1c --> P2a
  P1d --> P2a
  P1e --> P2a
  P2a --> P2b[P2 certify release decision]
```

---

## P0 — Cumulatieve remediation ledger opstellen

Create/update:

- [`Integration/FormalIntegrityRemediationLedger.md`](../../../Integration/FormalIntegrityRemediationLedger.md) — keep original findings **verbatim**; extend with stable IDs for every subsequent correction
- [`Integration/ReleaseAcceptance_v0.3.1.json`](../../../Integration/ReleaseAcceptance_v0.3.1.json) — machine-readable acceptance matrix
- [`Integration/RouteBProofObligations.md`](../../../Integration/RouteBProofObligations.md) — Route B / T053 obligation register

For **every** requirement: original text; affected family/files; actual implementation; assumptions; evidence locator + source hash; status (`PASS`/`FAIL`/`PARTIAL`/`BLOCKED`/`UNRESOLVED`/`NOT_RUN`); remaining blocker; acceptance criteria.

Do **not** mark complete because documentation or interfaces exist.

---

## P0 — Certificerings- en bewijsclassificatie corrigeren

Files: [`Verification/certification_report.py`](../../../Verification/certification_report.py), [`Verification/certify.py`](../../../Verification/certify.py), [`Verification/test_certification.py`](../../../Verification/test_certification.py), [`Verification/IndependentReview.md`](../../../Verification/IndependentReview.md).

- Default unknown declarations to **`UNCLASSIFIED`** (never silent `substantive_proof`)
- Refuse to publish proof-substance statistics until decls are explicitly classified
- Independent fields: kernel verification; theorem kind; non-vacuity; Canon fidelity; independent provenance; numerical/empirical validation
- Bidirectional registry coverage scaffolding + environment-level unsafe declaration check
- CWD-independent certify preserved; IndependentReview checklist through T053 (G7 remains `NOT_RUN` until executed)

Gate: unit tests for UNCLASSIFIED / foreign-cwd / classification refusal.

---

## P0 — T043, T044 en T045 inhoudelijk herstellen

### T043 — [`SoftSectorCoefficient.lean`](../../../SST/FiniteCore/RouteB/SoftSectorCoefficient.lean)

- Keep Laplace `sphericalLaplaceSymbol = -ℓ(ℓ+1)` distinct
- Add B001 surface-variation `k(ℓ)=(ℓ-1)(ℓ+2)` with `k≤0 ↔ ℓ≤1`, `k=0 ↔ ℓ=1`, `k>0` for `ℓ≥2`, and `∑_{ℓ=0}^{1}(2ℓ+1)=4`
- Do not infer four physically admissible pressure modes from that dimension
- Replace ring `unitBall_volume` with genuine integral evaluation (reuse T051 `unitBall_radial_third`)
- Prove cycle-averaged oscillator equipartition via `∫ sin²` / `∫ cos²`, not definitional rewrite
- Keep physical bridge assumptions explicit

### T044 — [`FineStructureErrorBudget.lean`](../../../SST/FiniteCore/RouteB/FineStructureErrorBudget.lean)

- Rename algebraic `fineStructureBudget_dF_dM` appropriately
- Real `HasDerivAt` for `C`, `L`, `ΔF`, `M`
- Interval propagation using all `RigorousBudgetInputs` fields; signed numerators; uncertain strictly positive denominators
- Python regressions for negative / positive / zero-crossing corrections

### T045 — [`IndependentFineStructureClosure.lean`](../../../SST/FiniteCore/RouteB/IndependentFineStructureClosure.lean)

- Distinct types for soft coefficient, geometric leading, spectral correction, physical observable
- Use `rt.normalizer` in `conditionalObservable`; require denominator positivity
- Four executable dependency contracts (geometric, B004, B001, optional twist)
- No non-overlapping decomposition by assuming the desired sum
- Remove/classify hypothesis echoes, string inequalities, promotion-flag aliases

Gate: BoundarySmoke + staged certify after P0 math.

---

## P1 — Concrete eenheidscirkel-witness construeren

Construct `BSFilament` from `X(s)=(cos s, sin s, 0)`.

Prove all structure fields: periodicity, smoothness, unit speed, curvature bound, local chord bounds, nonlocal separation, admissible cutoffs. Apply T023 to the witness.

- Exact for `0 < a < 2`:

```text
E_norm(a) = [log((2 + sqrt(4 - a²))/a) - sqrt(4 - a²)]/(4*pi)
```

- Asymptotic:

```text
E_norm(a) = [log(4/a) - 2 + 3*a²/16 + O(a⁴)]/(4*pi)
```

Prove local log coefficient and explicit remainder where possible. Distinguish proved integral identity vs closed-form definition. No new axioms for unresolved integrals. Export Python numerical quadrature + analytical regression tests. Demote `x=x` identities so they are not substantive proofs.

---

## P1 — T038–T042 mathematisch versterken

Modules under [`SST/FiniteCore/RouteB/`](../../../SST/FiniteCore/RouteB).

- **T038:** separate kernel defs, derived Fourier multipliers, operator realizations
- **T039:** permutation covariance / log-det beyond diagonal where Mathlib supports
- **T040:** infinite-series pair-subtraction convergence under common leading coeff + summable remainders
- **T041:** explicit `Tendsto`; connect relative symbol to T038 multipliers
- **T042:** exclude every constant-coefficient linear law; prove `benchmarkAction M / M → 0`; curved-boundary normalizer **UNRESOLVED**

---

## P1 — T025, T033 en Ruban-verplichtingen controleren

### T025 Hollow Core

Distinguish assumed cavity-work normalization, assumed additive decomposition, proven positivity/inequalities, conditional exclusion of `χ_E = 2π`. Do not claim assumed cavity energy is derived from primitive Euler. Align names, registry assumptions, Canon mappings.

### T033 Independent mass

Complete interval theorems with `0 < c`. Separate math intervals from provenance. Distinguishing states: `TARGET_DEPENDENT`, `UNRESOLVED`, `NO_DECLARED_TARGET_PATH`, `INDEPENDENT_PROVENANCE_VERIFIED`. Positive theorems must use required hypotheses. Negative regressions for missing denominators, target-dependent energy, incorrectly promoted provenance.

### Ruban

Re-verify SHA `127de915c8eaae59325b8bd2697a0ab50c71eb1c5cf0a91fc55ed44de70fcc89`. Meaningful polygon↔smooth links: Hausdorff, parametrization correspondence, tangent/derivative approximation, curvature, global separation. SHA alone ≠ smooth embedded realization. Keep `REFERENCE_NOT_PROMOTED`. Wire fixture into twist campaign README/scripts.

---

## P1 — Volledige T011–T016-proofreview

Statement-by-statement and proof-by-proof review (beyond skim). For every important theorem: exact conclusion, explicit hypotheses, structure-inherited assumptions, proof dependencies, witness status, Canon fidelity.

Focus: `GaussDegreeData`, `PairRealization`, `SelfRealization`, `EmbeddedTubularChart`. Concrete witnesses where feasible; else specific unresolved existence obligations. Unit-circle `BSFilament` is **not** non-vacuity for unrelated structures.

---

## P1 — T053 Integer Twist Sector Selection

Integer-sector content currently in [`AffineTwistEnergy.lean`](../../../SST/FiniteCore/TwistClosure/AffineTwistEnergy.lean) under T046.

- New module `IntegerTwistSector.lean`; reuse `affineKineticEnergy_quadratic`
- Registry ownership → **SST_T053**; T046 compatibility aliases tagged `alias`
- Strict convexity, continuous minimizer, completed-square gap, nearest-integer, half-integer degeneracy, nine-turn on `ℤ` (`8.5 < q* < 9.5`), nine-turn on `3ℤ` (`7.5 < q* < 10.5`), interval-certified selection, witnesses/boundary cases
- Mathematical `3ℤ` ≠ physically derived locking; no C₃ ⇒ `3ℤ`; no free Euler helicity-sector jumps
- Triple Gear mechanical→Euler bridge **UNRESOLVED**; no alpha fitting

---

## P2 — Schone distributiebundels en reproduceerbaarheid

Produce separate artifacts + SHA-256 manifests:

- `SST-Lean_v0.3.1_SOURCE.zip` — include CI workflow, dependency locks, review specs, Windows/Linux certify entrypoints; exclude nested duplicate zips, `__pycache__`, temps, stale builds
- `SST-Lean_v0.3.1_CERTIFICATION_EVIDENCE.zip`
- `SST-Lean_v0.3.1_NUMERICAL_EVIDENCE.zip`

Preserve historical evidence separately from newly executed evidence. Bind reports to frozen source hashes. Retain pinned Lean/Mathlib versions.

---

## P2 — Integrale certificering en releasebesluit

Run complete pipeline: kernel replay, axiom audit, registry audit, all regressions, dependency audits.

Export:

```text
.lake/certification/v0.3.1-rc2-t001-t053.json
.lake/certification/formal-integrity-v0.3.1.json
```

Update registry, roadmap, architecture, provenance, validation through T053. Evaluate **every** cumulative ledger requirement.

Acceptance taxonomy:

- `SOFTWARE_CERTIFICATION_PASS`
- `FORMAL_INTEGRITY_INCOMPLETE`
- `RELEASE_QUALIFIED`
- `PHYSICAL_CLOSURE_UNRESOLVED`

If mandatory integrity requirements remain unresolved → **retain RC**; report blockers; do not declare final release qualified. Compilation ≠ scientific completion. G7–G9 reflect actual executed evidence only.

**Stop for review. No GitHub push.** No unauthorized axioms, placeholder proofs, alpha fitting, or physical promotion of `N_RT` / Electron Closure.

---

## Explicit preserved unresolved / non-goals

- Continuum ΨDO lift; physical `N_RT = M L²`; curved-boundary normalizer from first principles
- Long-range α identification; Triple Gear locking bridge; Ruban C¹/reach until proved
- Assumed HollowCore cavity energy as Euler-derived (forbidden claim)
- `INDEPENDENT_PROVENANCE_VERIFIED` without real independent Γ/v/E sources
- G7/G8/G9 promotion without executed evidence

---

## Explore-derived implementation anchors (pre-execution)

Checkout research folded from [T043–T045 audit](eb6ce3d6-c16e-4ff7-a8e1-ad0982032275), [T038–T042 / T053 map](b0f424c8-4581-41c0-82f1-42dc96091b72), and [certification integrity map](6b45032d-74d0-4b77-a6ba-f45b773af1d9). No code changes from those explores.

### P0 classification / export

- Change `formal_integrity_counts` in [`Verification/certification_report.py`](../../../Verification/certification_report.py) (`kind_map.get(..., "substantive_proof")` → `UNCLASSIFIED`; count key + refuse substance stats while unclassified remain)
- Reverse Lean→registry + `unsafe` scan: extend [`Verification/AxiomAudit.lean`](../../../Verification/AxiomAudit.lean) and [`Verification/certify.py`](../../../Verification/certify.py) `check_axioms` (today: registry→audit equality only)
- `local_hashes()` should also pin [`scripts/certify.sh`](../../../scripts/certify.sh) (workflow + `certify.cmd` / `bootstrap.cmd` already listed)
- Prefer evolving [`Verification/export_v021_evidence.py`](../../../Verification/export_v021_evidence.py) into a v0.3.1 triple-archive exporter (today: evidence dir, no zip); P1 zip pattern in [`p1_discrete_trefoil_campaign.py`](../../../Verification/p1_discrete_trefoil_campaign.py)
- [`Verification/IndependentReview.md`](../../../Verification/IndependentReview.md) still stops at T033 + Phase A stubs — rewrite through T053

### P0 T043–T045

- B001 `k_ℓ=(ℓ−1)(ℓ+2)` documented in `Integration/RouteB_v0.3.1_sources/B001/`; keep Laplace symbol separate
- Reuse [`unitBall_radial_third`](../../../SST/FiniteCore/TwistClosure/B001SphericalReduction.lean); `HasDerivAt` template: [`GPPhaseGradient.lean`](../../../SST/FiniteCore/TwistClosure/GPPhaseGradient.lean)
- `RigorousBudgetInputs` is currently dead code; `conditionalObservable` ignores `rt.normalizer`
- Integration JSON RouteB/FineStructure contracts are **not** the Lean T045 contracts — add four new executable graphs/contracts

### P1 T038–T042 / circle / Ruban / T053

- T038–T042: no `sorry`; upgrades are continuum/`Tendsto`/non-diagonal log-det/series limits — Mathlib `Filter.Tendsto` / `Asymptotics.IsBigO` already used in T023
- Unit-circle O(a⁴) still string obligation F2; exact chord-cutoff `E_norm` formula is new RC2 work beyond current truncation defs
- Ruban fixture path + SHA already in Lean `RubanSeedProvenance`; Workbench twist sweep live tree: `SST-Workbench/01_research/B_closures/Coupled_Twisted_Core_Pressure_Phase_Closure_v0.1.2/` (`run_twist_sweep.cmd`)
- Integer-sector lemmas already under **T046** registry — T053 takes ownership; do not duplicate decls
