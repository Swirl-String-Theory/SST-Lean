---
name: Epic RC8 Biot-Savart Helicity
overview: "PLAN_ONLY continuation from independently reviewed v0.3.1-RC7: close the global finite-core field certificate (P0), realize whole-space Biot–Savart velocity (Story A), then discharge T015 SelfRealization/CoherentRibbon for exact H=Γ²(m−6) (Stories B1–B5), with independent numerical gates. Candidate release v0.3.1-RC8 remains unallocated until authorized freeze. Scientific status stays EXPLORATORY_NOT_CERTIFIED."
todos:
  - id: p0-field-certificate
    content: "P0: global finite-core field certificate + Helicity.div/polar/volume adapters + phase periodicity"
    status: pending
  - id: story-a-biot-savart
    content: "Story A: whole-space Biot–Savart u with A1–A7 (curl recovery is primary blocker)"
    status: pending
  - id: story-b1-strand-family
    content: "Story B1: PhiHat Tube + embedded disk Profile from RC7 bump with proved atomlessness"
    status: pending
  - id: story-b2-represents-current
    content: "Story B2: strand-current CoV and actual RepresentsCurrent for Story A velocity"
    status: pending
  - id: story-b3-pairwise-linking
    content: "Story B3: a.e. pairwise RibbonPairDeformation/CoherentRibbon with linking m-6"
    status: pending
  - id: story-b4-self-realization
    content: "Story B4: spatial density domination, BS integrability, inducedVelocity equality, SelfRealization"
    status: pending
  - id: story-b5-exact-helicity
    content: "Story B5: total_eq_ribbonSelfHelicity ⇒ H=Γ²(m-6) for actual RC7 field+velocity"
    status: pending
  - id: story-n-numerical
    content: "Story N: independent CPU Biot–Savart/helicity diagnostics; GPU NOT_RUN≠PASS; no Workbench edits"
    status: pending
  - id: release-freeze-gate
    content: "On explicit auth only: allocate RC8, parent-delta, certify, isolate; keep EXPLORATORY_NOT_CERTIFIED"
    status: pending
isProject: false
---

# Epic: SST-Lean Post-RC7 — Biot–Savart and Exact Finite-Core Helicity

## Target / Refs

- **Repo:** SST-Lean
- **Authoritative baseline:** independently reviewed `v0.3.1-RC7` SOURCE (immutable)
- **COMPLETE SHA-256:** `66d585fc77f6980bf1337c1b1aa0cc71e1fb74f0bb8f51fbcd5de0f1dbbdd157`
- **SOURCE archive SHA-256:** `e355aaeb919a742ae7a741f9b61014b6e43cb4497347a25bea00d7eb30e3f64e`
- **Certified source fingerprint:** `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303`
- **RC7 registry snapshot (EXPORT_INDEX):** 1396 declarations · 855 substantive proofs · 77 unresolved obligation entries · 0 UNCLASSIFIED · 91 kernel modules · 52 declared/kernel-checked theorem families
- **Series pointer today:** [`Releases/v0.3.1/CURRENT_RELEASE.json`](Releases/v0.3.1/CURRENT_RELEASE.json) still names `v0.3.1-RC6.5.2`; RC7 is exported/certified but not HISTORY-promoted
- **Candidate next release (NOT allocated):** `v0.3.1-RC8` — free (no `Integration/ReleaseCandidates/RC8.json`, no reservation). Major research tranche per [`Integration/RELEASE_PACKAGING_STANDARD.md`](Integration/RELEASE_PACKAGING_STANDARD.md). Parent at freeze: immutable RC7 SOURCE. Do not allocate, prepare, or publish until explicit authorization + exclusive series lock
- **Scientific status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false`
- **Plan location:** [`.cursor/plans/epic_rc8_biot_savart_exact_helicity/`](.cursor/plans/epic_rc8_biot_savart_exact_helicity/) (epic + per-story files; PLAN_ONLY until authorized)

## Absolute restrictions (carry forward)

- PLAN_ONLY until explicit EXECUTE authorization
- No automatic implementation, release allocation, Git commit, or GitHub push
- No A008 / Coupled Twist Closure / Route B expansion / upstream Euler / toolchain migration
- No α / anomaly / radius fitting; no stationary Euler; no Electron Closure promotion
- No new theorem families; reuse T011–T016, T026–T028, T036, T049
- No T055–T060 allocation; do not blind-import ITG RESEARCH_PATCH; ITG remains PLAN_ONLY
- Preserve immutable RC7 archives; no Workbench modifications in this campaign
- Do not auto-start later energy/Euler dynamics tranches after helicity

## Dependency graph

```mermaid
flowchart TD
  RC7[Immutable_RC7_SOURCE] --> P0[P0_FieldCertificate]
  P0 --> A[StoryA_BiotSavart]
  A --> B1[StoryB1_StrandFamily]
  B1 --> B2[StoryB2_RepresentsCurrent]
  A --> B2
  B2 --> B3[StoryB3_PairwiseLinking]
  B3 --> B4[StoryB4_SelfRealization]
  A --> B4
  B4 --> B5[StoryB5_ExactHelicity]
  B5 --> N[StoryN_NumericalGates]
  N --> Freeze[Authorized_RC8_Freeze]
  ITG[ITG_PLAN_ONLY] -.->|isolated after freeze| Later[LaterResearchLedger]
  B5 -.->|does not include| Later
```

## Source inventory and reusable signatures

### RC7 finite-core field (preserve; do not duplicate theory)

| Asset | Module | Role |
|---|---|---|
| `RubanFiniteCoreGeometry` + `aStar` | [`SST/FiniteCore/RubanFiniteCoreGeometry.lean`](SST/FiniteCore/RubanFiniteCoreGeometry.lean) | V0 admissible geometry |
| `rubanFiniteCoreRho/F/G` bump | [`RubanFiniteCoreProfile.lean`](SST/FiniteCore/RubanFiniteCoreProfile.lean) | V1 radial profile |
| `rubanFiniteCoreW`, `rubanFiniteCore_div_p_eq_zero` | [`RubanFiniteCoreFlux.lean`](SST/FiniteCore/RubanFiniteCoreFlux.lean) | V2 parameter flux |
| `rubanParam_div`, `rubanFiniteCore_div_p_eq_param_div`, `rubanFiniteCore_div_x` | [`RubanFiniteCorePiola.lean`](SST/FiniteCore/RubanFiniteCorePiola.lean) | V3 Piola / Cartesian div |
| `rubanFiniteCoreOmegaGlobal`, ContDiff, compact support, classical `div_x=0` | [`RubanFiniteCoreExtension.lean`](SST/FiniteCore/RubanFiniteCoreExtension.lean) | V4 global ω |
| polar disk circulation `=Γ` | [`RubanFiniteCoreCirculation.lean`](SST/FiniteCore/RubanFiniteCoreCirculation.lean) | V5 flux (polar adapter only) |
| phase-path linking `= m−6` | [`RubanFiniteCoreLinking.lean`](SST/FiniteCore/RubanFiniteCoreLinking.lean) | V6 centerline linking |
| angular / arclength phases | Framing / TwistedRibbon / Covariance | active χ |

Key proved endpoints already available:

- `rubanFiniteCore_div_p_eq_zero` + `rubanFiniteCore_div_p_eq_param_div` discharge `hChiDiv : rubanParam_div (rubanFiniteCoreW …) = fun _ => 0`
- `rubanFiniteCoreOmegaGlobal_contDiff` / `_hasCompactSupport` / `_div_x_eq_zero`
- `rubanFiniteCoreCirculationIntegral_eq_Gamma` (polar Jacobian `r`; Cartesian disk is native)
- `rubanWindingCurve_linking_eq_winding_sub_six` / `rubanFiniteCorePhasePath_linking_eq_winding_sub_six`
- Distributional divergence: **status note only** (`rubanFiniteCoreOmegaGlobalBoundarySourceNote`); classical global div proved

### T015 / Biot–Savart reuse layer

| Asset | Module | Status |
|---|---|---|
| `biotSavartKernel`, `Tube`, `Profile`, `inducedVelocity`, `gaussLinking` | [`SST/Vorticity/FilamentLinking.lean`](SST/Vorticity/FilamentLinking.lean) | proved defs / T011 limits |
| `RepresentsCurrent` | [`ThinTubeHelicity.lean`](SST/Vorticity/ThinTubeHelicity.lean) | predicate (hypothesis) |
| `RibbonPairDeformation`, `CoherentRibbon`, `SelfRealization`, `total_eq_ribbonSelfHelicity` | [`SelfHelicity.lean`](SST/Vorticity/SelfHelicity.lean) | conditional T015 |
| `integrable_selfBiotSavart_of_spatial_density`, `SelfRealization.of_spatial_density` | same | density criterion proved; realization still open |
| `gaussLinking_eq_of_smooth_deformation` | [`LinkingInvariance.lean`](SST/Vorticity/LinkingInvariance.lean) | T013 proved |
| `Helicity.div` / `curl` / `total` | [`Helicity.lean`](SST/Vorticity/Helicity.lean) | Cartesian convention |
| Ruban `SL(m)=m−6` | T036 twisted-ribbon theorems | proved |
| Filament energy asymptotics | [`BiotSavartAsymptotics.lean`](SST/FiniteCore/BiotSavartAsymptotics.lean) | T023; **not** curl recovery |

**Absent today (this campaign’s core gap):** whole-space
`u(x)=1/(4π)∫ (ω(y)×(x−y))/‖x−y‖³ dy` with proved measurability, regularity, `div u=0`, `curl u=ω`, decay/energy, and a concrete Ruban `SelfRealization` so that `Helicity.total = Γ²(m−6)` is no longer forbidden.

**Mathlib note:** pinned Mathlib tree has no `PotentialTheory` package surface usable here. Analytic route is hand-built Newtonian / weak-fundamental-solution / controlled regularization on top of existing Mathlib measure and calculus APIs (same style as inverse-square integrability in SelfHelicity).

### Architecture bridge

`Velocity := SpaceTime → EulerSpace3`, and `vorticity u := curl(components u)`. Story A must produce a (time-independent) velocity whose curl recovers RC7 `ω`, so that T015’s `Helicity.total` and `RepresentsCurrent` apply to the **same** field pair `(u,ω)`.

```mermaid
flowchart LR
  omega[RC7_omega_global] --> BS[wholeSpace_BiotSavart]
  BS --> u[velocity_u]
  u -->|curl| omega
  omega --> current[RepresentsCurrent]
  u --> induced[eq_inducedVelocity]
  current --> SR[SelfRealization]
  induced --> SR
  SR --> H[total_eq_ribbonSelfHelicity]
  H --> target["H = Gamma^2 * (m-6)"]
  T036[T036_SL_eq_m_minus_6] --> target
```

---

## P0 — RC7 interface closure (field certificate)

**Goal:** Convenient actual global finite-core certificate packaging existing mathematics; adapters only; no duplicate div/curl theory.

**Candidate module:** `SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean` (plus small adapter lemmas in Extension/Piola/Circulation as needed).

**Certificate contents (all discharged, not assumed):**

1. `ContDiff ℝ ∞` of `rubanFiniteCoreOmegaGlobal`
2. `HasCompactSupport`
3. Actual global `rubanFiniteCore_div_x … = 0`
4. Exact normalized cross-sectional flux `= Γ`
5. Actual admissible geometry (`RubanFiniteCoreGeometry`)
6. Exact phase hypotheses for native / angular / equal-arclength χ, including **proved** `Function.Periodic (deriv χ) (2π)` for each concrete phase
7. Auto-discharge of `hChiDiv` via `rubanFiniteCore_div_p_eq_zero` + `rubanFiniteCore_div_p_eq_param_div`

**Adapters:**

- Equality / transport between `rubanFiniteCore_div_x` and `Helicity.div` (same Cartesian convention; no second divergence calculus)
- Polar change-of-variables adapter (preserve distinction: polar for disk area with Jacobian `r`; Cartesian `(u,v)` native elsewhere)
- Determinant–volume coordinate adapter for subsequent spatial integrals (reuse `rubanTubularMap_fderiv_det_eq` / `rubanFiniteCoreJ`)
- If potential theory needs it: integration-by-parts against compactly supported smooth test functions for the classical/distributional pairing (upgrade the status note only as far as IBP requires; do not invent a full current theory)

**Docs/registry:** Correct stale CURRENT/VALIDATION path wording (`_review_RC7` → authoritative [`Releases/v0.3.1/RC7/`](Releases/v0.3.1/RC7/)) and release descriptions where they still imply helicity or Biot–Savart closure.

**Complexity:** Medium. **Blockers:** none mathematical if limited to packaging + adapters; IBP is optional stretch inside P0.

---

## Story A — Whole-space Biot–Savart velocity

**Goal:** Actual free-space velocity realization for certified compactly supported smooth ω.

**Candidate modules:** `SST/FiniteCore/BiotSavartVelocity.lean` (+ lemmas file if needed). Reuse `biotSavartKernel` from FilamentLinking where the algebraic kernel matches.

**Definition (locked):**

```text
u(x) = (1/(4π)) ∫ cross(ω(y), x−y) / ‖x−y‖³ dy
```

over `EulerSpace3` (whole-space Bochner/Lebesgue integral).

**Chosen analytic route (locked):** Newtonian vector-potential / weak fundamental-solution identity with **controlled singularity regularization** (ε-smoothed kernels or truncated singular integrals), then pass to the limit using dominated convergence / Hardy–Littlewood–Sobolev-type bounds already compatible with Mathlib measure APIs. Do **not** differentiate the singular kernel under the integral without a justified dominated or difference-quotient argument.

**Proof blocks:**

| ID | Claim | Notes |
|---|---|---|
| A1 | Measurability + absolute integrability of the integrand in y | compact support + locally integrable `1/r²` singularity |
| A2 | Regularity of u for C∞_c ω | bootstrap from regularized kernels |
| A3 | `div u = 0` | from antisymmetry / zero mean + potential route |
| A4 | `curl u = ω` | **primary analytic blocker**; weak identity then regularity |
| A5 | Far-field decay + finite kinetic energy | prove ∫ω=0 for compactly supported div-free ω; obtain at least `O(r⁻³)` where moments hold; **do not claim compact support of u** |
| A6 | Stokes circulation recovery on admissible cross-sections | match V5 Γ |
| A7 | Linearity + positive homothetic scaling | algebraic + change of variables |

**Explicit non-claims:** compact support of u; Euler stationarity; Electron Closure.

**Complexity:** A1/A3/A7 medium; A2/A5/A6 high; **A4 very high**.

**PARTIAL stop:** If A4 cannot be closed with a justified argument, export PARTIAL with A1–A3/A5 as available; **do not** enter Stories B4–B5 helicity claims.

---

## Story B — Exact finite-core helicity via T015

### B1 — Concrete coherent strand family

- Use RC7 phase paths; define `PhiHat(t,z) = Phi(t, Rot_ψ(t) z)`
- Longitudinal `s ∈ [0,1]` with `t = 2π s`; account for the `2π` tangent factor in `Tube.tangent`
- Embed the 2D unit-disk label into a fixed plane of ambient `EulerSpace3` (required by `Profile.measure : Measure Space`)
- Build actual `ThinTube.Tube` from Ruban geometry + phase
- Construct nonnegative normalized radial probability measure from RC7 bump; **prove** probability normalization and atomlessness (no assumptions)

**Complexity:** High (measure construction + Tube differential hypotheses).

### B2 — Strand-current representation

For suitable measurable test fields F, prove

```text
∫ ⟪F(x), ω(x)⟫ dx
  = Γ ∫∫ ⟪F(PhiHat(t,z)), ∂_t PhiHat(t,z)⟫ dt dμ(z)
```

then package as actual `RepresentsCurrent` for Story A velocity (with `vorticity u = ω` from A4), accounting for signed/zero Γ, tubular determinant, normalized transverse measure, angular↔unit-parameter conversion, compact support, and integrability. **No assumed current.**

**Complexity:** High. Depends on P0 volume adapters + A4.

### B3 — Pairwise strand linking

Extend RC7 centerline linking to a.e. distinct transverse labels via the prescribed homotopy

```text
z1_λ = (1−λ) z1
z2_λ = (1−λ) z2 + λ δ (z2−z1)
```

with difference `(1−λ+λδ)(z2−z1)`. Prove disk admissibility, label distinctness, spatial disjointness (all longitudinal representatives), smooth open-time homotopy, λ=1 reduction to centerline + positive-radius strand, and linking `= m−6` in increasing orientation. Build actual `RibbonPairDeformation` / `CoherentRibbon`. Treat the diagonal via atomless profile measure. Reuse T013 + RC7 radial/phase homotopies + quotient-circle injectivity.

**Complexity:** High (geometry + measure AE quantifiers).

### B4 — Absolute integrability and induced velocity

- Dominate spatial pushforward of sample measure by a bounded density on compact support using positive Jacobian lower bound + bounded radial profile
- Apply `integrable_selfBiotSavart_of_spatial_density` and `SelfRealization.of_spatial_density`
- Prove equality of whole-space Biot–Savart velocity with strand `inducedVelocity` on samples
- Construct `SelfRealization` without assuming its physical representation properties

**Complexity:** Medium–high once B2 and A hold.

### B5 — Exact finite-core helicity

Apply `total_eq_ribbonSelfHelicity` and T036 `SL = m−6` to obtain

```text
H = Γ² (m − 6)
```

for the **actual** RC7 ω and Story A velocity, under coherent integer-winding conditions. Handle Γ>0, Γ<0, and Γ=0. **Do not** claim arbitrary differential winding profiles; **do not** substitute a thin-tube limit or an assumed helicity identity.

**Complexity:** Medium given B3+B4; documentation must keep `EXPLORATORY_NOT_CERTIFIED`.

---

## Story N — Numerical validation (Lean-repo CPU; no Workbench edits)

**Candidate:** extend/add under [`Verification/`](Verification/) beside [`rc7_finite_core_vorticity_numerical.py`](Verification/rc7_finite_core_vorticity_numerical.py).

**Independent CPU diagnostics:** whole-space Biot–Savart; curl recovery; velocity divergence; far-field decay; kinetic-energy integrability; cross-sectional Stokes circulation; strand-current representation; exact finite-core helicity.

**Sweep:** `b ∈ {0.150,0.152,0.154,0.156}`; multiple support-radius ratios and radial profiles; multiple positive `R0`; integer `m = -12..+12` where relevant; angular and equal-arclength phases; Γ ∈ {+1,−1,0} (and scaled positives).

**Helicity routes (both required):** (1) spatial `∫ u·ω`; (2) strand-pair Gauss linking integral. Do **not** compute H solely from `Γ²(m−6)`. Require convergence under spatial/quadrature refinement; near-singular quadrature controls mandatory.

**Lanes:** preserve separate reference CPU and Intel Arc SYCL DD32 GPU validation lanes; `GPU NOT_RUN ≠ GPU PASS`.

---

## Later research ledger (non-mandatory; after B+N)

Retain as PLAN_ONLY ledger items — **not** initial Biot–Savart gate scope:

- Actual affine twist-energy coefficients (T046 reuse context)
- Weighted enstrophy-minimizing phase gradient
- Homothetic energy/impulse scaling
- Tube-volume and Ruban ropelength no-go
- Euler material transport; pressure Hessian; relative equilibria/stability
- Independent physical radius selection
- Prior Canon-derived research notes already tracked under Integration / TwistedCore / Route B ledgers

### ITG isolation

- Deferred `rubanTwistedRibbon_native_twist_eq_integral` stays in ITG-1A research tranche
- Preserve local research result; no blind import into finite-core certification SOURCE
- [`Integration/Decisions/ITG_PLAN_ONLY.json`](Integration/Decisions/ITG_PLAN_ONLY.json) remains locked; no simultaneous uncertified ITG changes in the same certification source

---

## Registry mapping

| Work | Families | Action |
|---|---|---|
| Field certificate / adapters | T036, T049 | register new decls under existing families |
| Whole-space Biot–Savart | T011, T015, T026 (exterior context only) | extend obligations; no new family |
| Strand current / SelfRealization | T015, T011 | discharge concrete realization obligations |
| Pairwise linking / CoherentRibbon | T013, T014, T015, T036 | reuse |
| Exact H=Γ²(m−6) | T015 + T036 | update unresolved list when proved; keep CONDITIONAL physical applicability until scientific qualification |
| Numerics | verification only | no theorem-family allocation |
| ITG / T055–T060 | — | **forbidden** in this tranche |

---

## Acceptance gates and PARTIAL criteria

**ACCEPT a story only with actual proof/numerical evidence for its endpoints.**

| Gate | ACCEPT requires |
|---|---|
| P0 | Certificate structure + adapters + phase periodicity proofs + docs/registry hygiene |
| A | A1–A7 proved for RC7 ω class; no compact-support-u or Euler claims |
| B1–B5 | Concrete Tube/Profile/RepresentsCurrent/CoherentRibbon/SelfRealization; `Helicity.total = Γ²(m−6)` under stated integer-winding hypotheses |
| N | CPU diagnostics PASS with dual helicity routes + refinement; GPU reported honestly |
| Release freeze | Authorized only: parent-SOURCE delta classification, `--prepare`, clean-extraction certify (Win+Linux), isolation, series lock; `RELEASE_QUALIFIED` stays false |

**PARTIAL stop:** preserve completed proofs; do not weaken endpoints; do not claim helicity if A4 or B2–B4 open; do not allocate RC8 on aborted runs.

---

## Estimated complexity and blockers

| Block | Effort | Blocker risk |
|---|---|---|
| P0 adapters/certificate | M | Low |
| A1–A3, A7 | M–H | Medium (integrability bookkeeping) |
| A4 curl recovery | VH | **Highest** — no Mathlib PotentialTheory; regularization justification |
| A5 decay/energy | H | Medium (moment lemmas) |
| B1 Tube/Profile measures | H | Medium (2π factor, plane embedding, atomlessness) |
| B2 RepresentsCurrent | H | High (depends on A4 + CoV) |
| B3 CoherentRibbon homotopy | H | Medium–High |
| B4–B5 packaging | M | Low if priors hold |
| Numerics near-singular BS | H | Medium (quadrature, not Lean) |

---

## Release freeze and certification requirements

1. Preserve immutable RC7 COMPLETE/SOURCE/REVIEW/NUMERICAL/CERTIFICATION artifacts and fingerprints above
2. Candidate ID `v0.3.1-RC8` only after explicit allocate/freeze authorization; write `Integration/ReleaseCandidates/RC8.json` at that time, not now
3. Parent = RC7 SOURCE fingerprint `7a72bc8d…`; mandatory parent-SOURCE delta review (authorized math / KEEP-inherited / unexpected / packaging / provenance)
4. Windows + Linux source-bound certify; record GPU as `NOT_RUN` unless actually run
5. Scientific status remains `EXPLORATORY_NOT_CERTIFIED`; no G7–G9 promotion by this campaign alone
6. Failed/aborted runs allocate no accepted version; keep unsuccessful attempts separate

## Execution order (when authorized)

1. Author story plan files under `.cursor/plans/epic_rc8_biot_savart_exact_helicity/`
2. Run available tests/regressions before first story
3. Execute **P0 → A → B1 → B2 → B3 → B4 → B5 → N** sequentially
4. After each story: lint/certify gate as applicable; update Trace; commit only if user requests
5. Stop; do not start later-research or ITG automatically
