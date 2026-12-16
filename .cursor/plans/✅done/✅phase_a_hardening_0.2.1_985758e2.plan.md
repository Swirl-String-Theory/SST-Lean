---
name: Phase A Hardening 0.2.1
overview: "Harden SST-Lean Phase A at v0.2.1: strengthen T034 (admissible-set + oscillation + a↔y), correct T035 (pointwise `|R'|` bridge, Ruban δ insufficiency), deepen T036 (scale roles, Gilbert diameter, real discretization obligation, SHA-fail exit + bundled seed), make T037 Route-B audit executable with full α-budget graph and negative tests, then certify and write T038–T039 proof specs only—no α/N_RT promotion and no T038+ Lean proofs."
todos:
  - id: a1-t034
    content: Prove T034 admissible-set + oscillation + a↔y companions; register + BoundarySmoke
    status: completed
  - id: a2-t035
    content: Pointwise |R'| lemmas; fix admissible bridge; record Ruban δ insufficiency + research spec
    status: completed
  - id: a3-t036
    content: Scale roles, L_cert invariance, Gilbert diameter, real disc. gap, SHA-fail exit, bundle Ruban seed
    status: completed
  - id: a4-t037
    content: Executable RouteBAlpha Dependencies/Contract + certify wiring + negative tests
    status: completed
  - id: a5-certify-evidence
    content: Registry/docs/version 0.2.1; certify; evidence bundle; geometry campaign stub; FAIL_NOT_ENOUGH_KNOTS preserved
    status: completed
  - id: phase-b-specs
    content: Write T038–T039 proof specs only; stop (no Lean Phase B, no α/N_RT promotion)
    status: completed
isProject: false
---

# SST-Lean v0.2.1 — Phase A Hardening & Phase B Readiness

## Baseline (do not rewrite)

- Start from certified **v0.2.0**: 37 families, 333 declarations, [`.lake/certification/t034-t037-phase-a.json`](c:\workspace\projects\SST-Lean\.lake\certification\t034-t037-phase-a.json).
- Preserve all existing valid theorem *statements* and proofs; add new lemmas / weaken redundant hypotheses only where A2 requires a documented correction.
- Scientific status stays **EXPLORATORY / NOT CERTIFIED**. No α, `N_RT`, Electron Closure, or G7–G9 promotion. No Lean implementation of T038–T045.
- Version bump [`lakefile.toml`](c:\workspace\projects\SST-Lean\lakefile.toml) `0.2.0` → `0.2.1` only when certify + registry land together.
- Note: current unittest suite has **20** cases (not 24); keep all 20 and add new negatives so the suite is ≥24 after this tranche.

```mermaid
flowchart TD
  T034a["T034 admissible-set + oscillation"] --> T024near["Near y0 for minimizers on S"]
  T034a --> ay["a = y * |Gamma| / v"]
  T035fix["T035 pointwise |R'| bridge"] --> T024shift["targetFree continuum shift"]
  RubanDelta["Ruban delta ~ 2.30539"] --> insuff["Insufficient for precision radius"]
  T036scale["T036 scale roles + L_cert"] --> inv["Intrinsic length scale-invariant"]
  T037rb["T037 RouteB alpha graph"] --> G5c["G5 Route-B audit"]
  Cert["certify v0.2.1"] --> Specs["T038-T039 proof specs only"]
```

## A1 — Strengthen T034 ([`TargetFreeRadius.lean`](c:\workspace\projects\SST-Lean\SST\FiniteCore\TargetFreeRadius.lean))

Keep existing `global_minimizer_shift_of_uniform_remainder` / `targetFree_global_minimizer_shift`.

Add:

1. **`global_minimizer_shift_on_admissible_set`**
   - Domain `S : Set ℝ` with `y₀ = √(A/π) ∈ S`, `y ∈ S`, `IsMinOn (E+R) S y`.
   - Quadratic gap restricted to that pair (reuse `normalizedEnergy_quadratic_gap`).
   - Same absolute-envelope conclusion when `|R| ≤ δ` on `S` (not necessarily `(0,∞)`).

2. **`global_minimizer_shift_of_remainder_oscillation`**
   - Hypothesis: `R y₀ - R y ≤ ω` (or `ω ≥ osc(R;S)` via `sup_S R - inf_S R`).
   - Conclude `|y - y₀| ≤ √(2ω/π)` (from `(π/2)(y-y₀)² ≤ ω`). Prefer oscillation form over `2δ` when only relative swing is known.
   - Specialize Option B / target-free.

3. **Physical ↔ dimensionless link**
   - Use existing [`dimensionlessRadius`](c:\workspace\projects\SST-Lean\SST\FiniteCore\ContactBarrier.lean) `y = a v / |Γ|`.
   - Prove companion: if `|y - y₀| ≤ η` and `Γ ≠ 0`, `v > 0`, then `|a - a₀| ≤ η * |Γ| / v` with `a₀` the image of `y₀`.
   - **Coordinate gap (from codebase audit):** `BSFilament.continuumLogRemainder` is in physical cutoff radius `a`, while T034/T024 bridges act on dimensionless `y` in legacy `normalizedEnergy`. Do **not** silently identify them; prove the pullback `a(y) = y |Γ| / v` (and converse) as explicit lemmas. Instantiating `R := continuumLogRemainder ∘ a(·)` remains a separate conditional obligation when feeding T023 envelopes into T034.
   - Register under `SST_T034`; BoundarySmoke example for oscillation-zero → exact root, and one `a↔y` identity.

## A2 — Correct T035 ([`ContinuumRemainder.lean`](c:\workspace\projects\SST-Lean\SST\FiniteCore\ContinuumRemainder.lean))

**Documented correction:** `stationary_shift_of_remainder` (lines 168–185) only uses `HasDerivAt` / `|G'|` **at the stationary point**. Confirmed by [Explore T034-T035 Lean](18ef5c46-d039-47c4-912a-7802e94083d5): `admissible_remainder_deriv_implies_stationary_shift` uses only `hPack.pos_lo` and ignores `hPack.has_deriv` / `hPack.deriv_bound`, re-asking global `hExt`/`hε`.

Concrete work:

- Add **pointwise** lemmas (`stationary_shift_of_remainder_at` / `targetFree_continuum_shift_at`) with hypotheses only at `y` (sufficient for the existing proof).
- Keep global lemma **names**; reimplement as corollaries of the pointwise forms (BoundarySmoke API stable).
- Rewrite `admissible_remainder_deriv_implies_stationary_shift` to call the pointwise lemma via `hPack.has_deriv` / `hPack.deriv_bound` at `y ∈ Ioo aLo aHi` — **drop** `hExt`/`hε`.
- Keep explicit module comments: hard-cutoff Biot–Savart `|R'|` is **not** constructed.

**Ruban δ insufficiency (numeric + registry):**

- From pinned Ruban estimates (`L≈12.901`, `Kh≈0.495`, `d≈0.308`) and `errorBound/(4π)`, record **`δ ≈ 2.30539`** in `RubanT023GeometryCertificate.json` / ContinuumRemainder notes.
- Under T034 bound, `2√(δ/π) ≳ 1.7` while `y₀=1/(2π)≈0.159` — envelope is **not** precision-radius capable. Mark unresolved obligation + short research spec file [`Integration/T035_RemainderBoundResearchSpec.md`](c:\workspace\projects\SST-Lean\Integration\T035_RemainderBoundResearchSpec.md) for tighter oscillation / smoothed-cutoff / free-boundary `|R'|` work.

## A3 — Strengthen T036 ([`RubanGeometry.lean`](c:\workspace\projects\SST-Lean\SST\FiniteCore\RubanGeometry.lean) + generator)

**Scale roles / intrinsic length** (reuse T027 [`a_tube`](c:\workspace\projects\SST-Lean\SST\FiniteCore\BEMScaleCovariance.lean) / `physicalLength`; add explicit named defs under T036):

| Role | Meaning |
|---|---|
| `rawCenterlineLength` | polyline / Fourier arc length as stored |
| `physicalCenterlineLength` | SI length of centreline |
| `localTubeRadius` | `a_tube` |
| `hornRadius` | `R_horn` (calibration input when used; not for Ruban cert) |
| `geometricThickness` | diameter `D = 2 a_tube` |
| `diameterNormalizedCertifiedLength` | `L_cert = L_phys / D` |

Prove **`intrinsicNormalizedLength_scale_invariant`**: dilating `L_phys` and `a_tube` by `λ` leaves `L_cert` unchanged.

**Gilbert diameter convention** (from [Explore T036-T037 integration](50e8dc3a-2b3b-4d27-807f-97f384977278)): P1 uses database **`L` column** as `L_cert = 16.371637` for `3:1:1`, with separate **`D_database = 1.0`**. Lean-side identity stays `physicalLength = 2 * a_tube * L_cert` (diameter `D = 2 a_tube`); document that Gilbert’s archived `L` is already diameter-normalized when `D_database=1`. Do **not** retune Ruban polyline `L≈12.901` to Gilbert.

**Discretization gap:** replace `discretizationGapAcknowledged : True := trivial` with a nontrivial Prop structure, e.g. `DiscreteToSmoothFilamentGap`, requiring stated approximation hypotheses (C¹ proximity / Hausdorff / tangent error). Certificate field has **no** default `trivial` discharge.

**Generator / evidence:**

- [`generate_ruban_t023_certificate.py`](c:\workspace\projects\SST-Lean\Verification\generate_ruban_t023_certificate.py) currently **always returns 0** even when `sha_match` is false — change to **nonzero exit** on mismatch; optionally fail certify if committed certificate has `sha_match: false`.
- Bundle unmodified Ruban XYZ under `Integration/fixtures/ruban_t23/` (today only Workbench `path_workbench` + hash; Gilbert `ideal.txt` is already copied into P1 outputs). Point certificate + evidence zip at the bundled seed.
- No α- or Gilbert-length calibration of Ruban geometry.

## A4 — Strengthen T037 (Route-B executable audit)

Replace inventory-only use of [`RouteBSpectralDependencies.json`](c:\workspace\projects\SST-Lean\Integration\RouteBSpectralDependencies.json) with an **executable** pair mirroring mass/α:

- `Integration/RouteBAlphaDependencies.json` — `target: fine_structure_constant`
- `Integration/RouteBAlphaRouteContract.json`

Nodes covering the full historical prediction budget:

- `L_cert`, `N_soft`, `V_soft`, `N_soft_V_soft`, `M_max`, `DeltaF_pair`, `N_RT`, `overall_factor_half`, `boundary_geometry`, `regularization_and_subtraction`, plus forbidden/calibrated α inputs where relevant.

Statuses:

- Candidate Route-B prediction: keep inputs that are not independently derived as **`unresolved`** → audit `UNRESOLVED`.
- Routes with only non-target externals and no unresolved: `NO_DECLARED_TARGET_PATH` — document explicitly that this is **not** verified provenance.
- Any path through α-calibrated geometry/`v_*`/`r_c`: `TARGET_DEPENDENT`.

Pin `soft_index_count = 4` and unit-ball normalization as **historical model choices** in the Route-B contract notes (today they appear only in P1 BEM run configs / CSVs, not in Integration audit JSON). Not Lean theorems.

Wire third audit in [`certify.py`](c:\workspace\projects\SST-Lean\Verification\certify.py) / [`certification_report.py`](c:\workspace\projects\SST-Lean\Verification\certification_report.py) (G5-routeB) without removing mass or FineStructure gates. Keep exploratory [`RouteBSpectralDependencies.json`](c:\workspace\projects\SST-Lean\Integration\RouteBSpectralDependencies.json) as a non-executable term inventory companion, or fold its terms into the new graph and mark the inventory superseded.

**New regression tests** in [`test_certification.py`](c:\workspace\projects\SST-Lean\Verification\test_certification.py) (today: no unit coverage of successful `NO_DECLARED_TARGET_PATH`):

- Missing required provenance → contract `ValueError`.
- Reclassify unresolved → `external` without introducing target → status becomes `NO_DECLARED_TARGET_PATH` (explicitly **not** verified provenance).
- Inject target-dependent geometry selection → `TARGET_DEPENDENT`.
- Ruban generator SHA mismatch → nonzero process exit (smoke/unit).

## A5 — Certification, evidence, numerical prep

Baseline confirmed by [Explore certify registry docs](f6f75a97-cd74-4380-9d0a-d18187651c93): dual G5 already wired; **20** unittests; G8 parity is **electron_closure only** (P06/P08/P09); geometry fixtures already live in [`fixture_ledger.json`](c:\workspace\projects\SST-Lean\Integration\P1_DiscreteTrefoilCampaign_v0.1.0-outputs\fixture_ledger.json); certify already exports `local_sha256_lf`.

- Update [`THEOREM_REGISTRY.json`](c:\workspace\projects\SST-Lean\THEOREM_REGISTRY.json) for T034–T037 (new declaration names; keep T037 Lean-empty / `UNRESOLVED`). Prefer **additive** pointwise lemmas so the prior 333 remain and the count only increases.
- Import new modules via [`SST.lean`](c:\workspace\projects\SST-Lean\SST.lean); BoundarySmoke for A1/A2.
- Bump `lakefile.toml` → **0.2.1**; run `python -B Verification/certify.py --report .lake/certification/t034-t037-v0.2.1.json`; record module/declaration/test counts in [`VALIDATION.md`](c:\workspace\projects\SST-Lean\VALIDATION.md).
- Evidence bundle: certification report (includes `local_sha256_lf` + embedded theorems), `THEOREM_REGISTRY.json`, CI workflow path pin [`.github/workflows/certification.yml`](c:\workspace\projects\SST-Lean\.github\workflows\certification.yml), bundled Ruban seed. Ensure new Integration JSON is under the existing `Integration/` hash walk.
- **Numerical comparison prep only** (do **not** fold into G8 PASS): new suite/stub keyed off P1 `fixture_ledger` entries (Ruban, Gilbert `ideal.txt`, unknot, Boocher `4_1`, mirrored Ruban) with `independent_reference` + `gpu` lanes `NOT_RUN`. Preserve P1 BEM smoke as execution evidence; keep **`FAIL_NOT_ENOUGH_KNOTS`** ([`bemv18_multiknot_report.md`](c:\workspace\projects\SST-Lean\Integration\P1_DiscreteTrefoilCampaign_v0.1.0-outputs\bem_smoke\bemv18_multiknot_report.md)).
- Update ROADMAP / Recovery / IndependentReview / open-obligations priority notes for v0.2.1.

## Stop condition — Phase B readiness (specs only)

After v0.2.1 certify PASS, write **proof specifications** (no Lean proofs; **no** `SST_T038`/`SST_T039` registry entries yet):

- [`Integration/PhaseB_T038_T039_ProofSpec.md`](c:\workspace\projects\SST-Lean\Integration\PhaseB_T038_T039_ProofSpec.md): operator domains, BCs, function spaces, kernel removal, symmetry, positivity.
- Draw on fragmented hints only: [`RouteBSpectralDependencies.json`](c:\workspace\projects\SST-Lean\Integration\RouteBSpectralDependencies.json) and [`.cursor/plans/✅t028_steklov_normalization.plan.md`](c:\workspace\projects\SST-Lean\.cursor\plans\✅t028_steklov_normalization.plan.md) — do not invent cancellation proofs.
- Explicit non-goals: no speculative principal-symbol cancellation; no α / `N_RT` / Electron Closure / G7–G9 claims.

## Acceptance

- T034 admissible-set + oscillation + `a↔y` proved and registered.
- T035 local package actually used; no hard-cutoff `|R'|` claim; Ruban `δ≈2.30539` recorded as insufficient; research spec present.
- T036 scale roles + intrinsic scale invariance; Gilbert diameter convention verified; nontrivial discretization obligation; SHA mismatch exits nonzero; seed in evidence bundle; no α/Gilbert retuning of Ruban.
- T037 Route-B graph executable; full budget terms; statuses distinguished; new negative tests green.
- Certify PASS at `0.2.1`; G7–G9 `NOT_RUN`; T038–T039 specs only.