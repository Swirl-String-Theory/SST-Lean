---
name: Twist Closure Integration
overview: Integrate Coupled_Twisted_Core_Pressure_Phase_Closure_v0.1.1 into SST-Lean v0.2.1 as families T046–T052 (skipping reserved T038–T045), prove T046–T048 first with real Mathlib algebra, register honest obligations for the rest, add a TwistedCore dependency audit, archive numerical diagnostics without α/N_RT promotion, certify to twist-closure-integration.json, and stop for review without pushing.
todos:
  - id: ingest-package
    content: Verify zip MANIFEST.sha256; stage compact Integration/TwistedCorePressurePhase_v0.1.1 evidence + provenance pins
    status: completed
  - id: t046-t048-lean
    content: Implement and prove T046 AffineTwist, T047 CircularTubeFrame, T048 SchurComplement under SST/FiniteCore/TwistClosure/
    status: completed
  - id: t049-t052-lean
    content: Prove available T049–T052 lemmas or register honest UNRESOLVED obligations; no fake discharges
    status: completed
  - id: twist-audit-tests
    content: Add TwistedCorePressurePhase Dependencies/Contract; certify wiring; negative tests (α, k=q, provenance)
    status: completed
  - id: registry-docs-certify
    content: Registry/SST.lean/BoundarySmoke/docs; bump 0.3.0; certify to twist-closure-integration.json; stop, no push
    status: completed
isProject: false
---

# SST-Lean — Coupled Twisted-Core & Pressure-Phase Closure Integration

## Baseline (authoritative checkout)

- Current library: **v0.2.1**, 37 families (`SST_T001`–`SST_T037`), **345** registered declarations ([`VALIDATION.md`](c:\workspace\projects\SST-Lean\VALIDATION.md), [`lakefile.toml`](c:\workspace\projects\SST-Lean\lakefile.toml)).
- User’s “v0.2.0 / 333” note is historical; do **not** reset or rewrite Phase A.
- **Reserve T038–T045** (Phase B specs only in [`Integration/PhaseB_T038_T039_ProofSpec.md`](c:\workspace\projects\SST-Lean\Integration\PhaseB_T038_T039_ProofSpec.md)); allocate **T046–T052**.
- Version bump for this tranche: **`0.2.1` → `0.3.0`** (new theorem families outside Phase B).
- **Do not push** to GitHub. Stop for review after certify.

## Research package source

Zip: [`SST-Workbench/01_research/B_closures/Coupled_Twisted_Core_Pressure_Phase_Closure_v0.1.1.zip`](c:\workspace\projects\SST-Workbench\01_research\B_closures\Coupled_Twisted_Core_Pressure_Phase_Closure_v0.1.1.zip)

On implement: verify `MANIFEST.sha256` against extracted members; record zip LF/SHA in Integration provenance. Import **compact** evidence only under:

`Integration/TwistedCorePressurePhase_v0.1.1/`

Include: README/FALSIFIER_SPEC/PROVENANCE/VALIDATION/ACCEPTANCE_CRITERIA/campaign excerpts or copies, `lean/PROOF_OBLIGATIONS.md`, `vendor/SOURCES.json`, `outputs/cpu_smoke/status.json` + `hashes.json`, `outputs/cpu_bem_refine/status.json`, `outputs/gpu_parity.json`, selected historical FAIL/INCOMPLETE status JSONs. Do **not** dump full `ideal.txt` / huge CSV/NPY as Lean axioms. Point Ruban original SHA to existing [`Integration/fixtures/ruban_t23/…xyz`](c:\workspace\projects\SST-Lean\Integration\fixtures\ruban_t23) (`127de915…`); package’s `ruban_sha256: null` → keep **G0_original_ruban BLOCKED** for package runs that lacked the seed.

## Evidence classification (record as-is)

| Claim | Status |
|---|---|
| CPU smoke/refine numerics | DIAGNOSTIC_ONLY |
| Legacy BEM G2 | FAIL (historical; preserve) |
| New regularized discrete G2 | PASS_DIAGNOSTIC_ONLY |
| Original Ruban in package runs | BLOCKED (unless exact SHA used) |
| Continuous geometry / tube reach | UNRESOLVED |
| Field refine | INCOMPLETE (historical) |
| GPU parity | BLOCKED |
| GP↔Euler physical bridge | UNRESOLVED |
| Fine Structure Closure / G9 | BLOCKED_NO_OBSERVABLE_MAP |

No α, `N_RT`, or Electron Closure promotion.

```mermaid
flowchart TD
  pkg["Package v0.1.1 zip"] --> integ["Integration/TwistedCorePressurePhase_v0.1.1"]
  T046["T046 affine twist energy"] --> certify
  T047["T047 circular frame"] --> certify
  T048["T048 Schur SPD"] --> certify
  T049["T049 closed two-form"] --> oblig["Obligations if chart blocked"]
  T050["T050 pressure/chirality"] --> oblig
  T051["T051 B001 reduction"] --> oblig
  T052["T052 GP phase k"] --> certify
  audit["TwistedCore dependency audit"] --> certify["certify twist-closure-integration.json"]
```

## Lean layout

New namespace (imported via [`SST.lean`](c:\workspace\projects\SST-Lean\SST.lean)):

`SST/FiniteCore/TwistClosure/`

- `AffineTwistEnergy.lean` (T046)
- `CircularTubeFrame.lean` (T047)
- `SchurComplement.lean` (T048)
- `ClosedTwoForm.lean` (T049) — substantive local lemmas only if available
- `EulerPressureChirality.lean` (T050)
- `B001SphericalReduction.lean` (T051)
- `GPPhaseGradient.lean` (T052)

Reuse T010/T014–T018 helicity/energy infrastructure where hypotheses match; do not duplicate families.

### Prioritize proofs (tranche A)

**T046 — Affine Twist Energy (VERIFIED target)**  
Finite-dim / inner-product model: `u(q)=u₀+q u₁`, `ω(q)=ω₀+q ω₁`.
- `E(q)=½‖u₀+q u₁‖²` quadratic expansion; even part `½‖u₁‖² q² ≥ 0`; odd part `q ⟨u₀,u₁⟩`.
- Helicity `H(q)=⟨u(q),ω(q)⟩` as bilinear quadratic; **no** universal linearity-in-`q` claim.
- Mirror/isometry parity under explicit hypotheses.
- Finite-box domain stated explicitly.

**T047 — Circular Tube Frame Invariance (VERIFIED target)**  
- Angular translation of the normal frame leaves the circular-tube boundary set unchanged.
- Distinguish frame reparameterization from physical twist `q`.
- Spectral/operator invariance only under an explicit conjugacy/unitary hypothesis (not from numerics).

**T048 — Schur Complement Spectral Equivalence (VERIFIED target)**  
Mathlib matrix algebra for SPD `S`, orthonormal complement basis `Q` of constant mode `c`:
- Inverse-compression / Schur identity.
- Generalized eigen-equivalence for a pair of SPD forms (block identity level; residual eigentheory noted if needed).
- Exact permutation covariance of full matrices / projected forms.
- **Do not** infer Route-B `N_RT` / `q₋₂`.

### Remaining families (prove only if genuine; else UNRESOLVED obligations)

**T049 — Closed Two-Form Vorticity**  
Local flux normalization + axis smoothness statements under an **independently certified embedded tubular chart** hypothesis. Do not transfer B007 reach to Gilbert/Ruban. Global `d(…)=0` may stay obligation if Mathlib exterior calculus is insufficient.

**T050 — Euler Pressure and Chirality**  
`Δp = −ρ ∑ ∂ᵢuⱼ ∂ⱼuᵢ` for smooth divergence-free `u` (component hypotheses). Scalar energy/pressure evenness vs helicity oddness under mirror map. Physical pressure-phase Hessian = separate obligation.

**T051 — B001 Pressure-Phase Reduction**  
Conditional four-sector / unit-ball identities and oscillator half-energy under stated mode-family hypotheses. Link **future** Phase-B T043 as related obligation text only — **do not create T043** or promote `N_RT`/α. Mode-counting / energy-identification remain open.

**T052 — GP Phase Gradient**  
Evenness of defined GP longitudinal-gradient energy in `k`; evenness of `inf` on identical admissible sets; conditional Hessian parity. **`k ≠ q`**; no `w_⊥=1`.

Anti-patterns (reject): `sorry`, `admit`, new axioms, `True := trivial`, hypothesis-echo “proofs”.

## Dependency audit

Add (mirror existing schema):

- [`Integration/TwistedCorePressurePhaseDependencies.json`](c:\workspace\projects\SST-Lean\Integration\TwistedCorePressurePhaseDependencies.json)
- [`Integration/TwistedCorePressurePhaseRouteContract.json`](c:\workspace\projects\SST-Lean\Integration\TwistedCorePressurePhaseRouteContract.json)

Nodes must separate: geometric frame rotation, physical vortex twist `q`, GP phase `k`, kinetic energy, helicity, Euler residual, pressure Poisson source, pressure-phase Hessian, spectral normalization, fine-structure observable mapping.

Canonical/calibrated α routes stay `TARGET_DEPENDENT`; independent twist-closure prediction stays `UNRESOLVED` with forbidden α / calibrated `r_c` / target-dependent Γ / model-selection-to-α inputs. Document that `NO_DECLARED_TARGET_PATH ≠` verified provenance.

Wire a **fourth** G5-style check in [`certify.py`](c:\workspace\projects\SST-Lean\Verification\certify.py) / [`certification_report.py`](c:\workspace\projects\SST-Lean\Verification\certification_report.py) **without weakening** mass, FineStructure, or RouteBAlpha audits.

Regression tests: missing provenance; α contamination of independent route; `k` aliased to `q`; promoting unresolved → external without target (`NO_DECLARED_TARGET_PATH`); missing package hash pin.

## Certification and docs

- Update [`THEOREM_REGISTRY.json`](c:\workspace\projects\SST-Lean\THEOREM_REGISTRY.json) for T046–T052 (exact Lean names; unresolved lists honest).
- Canon mapping only where justified (prefer existing circulation / swirl-energy locators; avoid inventing α locators).
- Update [`ARCHITECTURE.md`](c:\workspace\projects\SST-Lean\ARCHITECTURE.md), [`ROADMAP.md`](c:\workspace\projects\SST-Lean\ROADMAP.md), [`VALIDATION.md`](c:\workspace\projects\SST-Lean\VALIDATION.md); add Integration provenance note (package PROVENANCE digest, not a root PROVENANCE.md overwrite unless one already exists).
- BoundarySmoke examples for T046–T048 (and T052 if proved).
- Run `python -B Verification/certify.py --report .lake/certification/twist-closure-integration.json` (pinned Lean/Mathlib). Unexecuted G7–G9 stay `NOT_RUN`; package G9 remains `BLOCKED_NO_OBSERVABLE_MAP` in evidence narrative.
- Return actual diff summary, test counts, registry deltas, and blockers; **no push**.

## Acceptance

- T046–T048 proved and certified (substantive).
- T049–T052 either proved under explicit hypotheses or registered as real obligations (no placeholders).
- Existing T001–T037 untouched in statement/proof.
- TwistedCore audit executable; mass/α/RouteB audits intact.
- Historical FAIL/BLOCKED/INCOMPLETE preserved.
- Certify PASS at `0.3.0`; scientific status **EXPLORATORY / NOT CERTIFIED**.
- Stop for review; no Phase B implementation; no α-fitted correction.