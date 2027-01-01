---
name: RC6.3-6.5 Ruban campaign
overview: Epic for sequential SST-Lean releases RC6.3 (twisted ribbon SL), RC6.4 (metric reach), and RC6.5 (embedded tubular geometry) on the verified RC6.2 baseline, with separate story plans, per-release certify/export, and no GitHub push.
todos:
  - id: write-story-plans
    content: Write Story 0–4 plans under SST-Lean/.cursor/plans/epic_rc6_3_to_rc6_5_ruban_geometry/
    status: completed
  - id: story-0-baseline
    content: "Execute Story 0: verify RC6.2 fingerprints + baseline certify"
    status: completed
  - id: story-1-rc63
    content: Execute Story 1 RC6.3 twisted ribbon; certify/export or PARTIAL stop
    status: completed
  - id: story-2-rc64
    content: Execute Story 2 RC6.4 reach; certify/export or PARTIAL stop
    status: completed
  - id: story-3-rc65
    content: Execute Story 3 RC6.5 tubular geometry; certify/export or PARTIAL stop
    status: completed
  - id: story-4-summary
    content: Write campaign summary + update Trace
    status: completed
isProject: false
---

# Epic: RC6.3–RC6.5 Ruban Geometry Campaign

## Canonical plan location

**Use the project folder** (full epic + stories):

[`SST-Lean/.cursor/plans/epic_rc6_3_to_rc6_5_ruban_geometry/`](c:/workspace/projects/SST-Lean/.cursor/plans/epic_rc6_3_to_rc6_5_ruban_geometry/)

- `epic.plan.md`
- `story0_baseline_lock.plan.md`
- `story1_rc6_3_twisted_ribbon.plan.md` (Part B §§4–11)
- `story2_rc6_4_ruban_reach.plan.md` (Part C §§12–20)
- `story3_rc6_5_tubular_geometry.plan.md` (Part D §§21–29)
- `story4_campaign_summary.plan.md` (Part E deliverables)

This Cursor plan file is a pointer/overview mirror. Story files carry the full campaign checklists.

## Target / Refs

- **Repo:** [SST-Lean](c:/workspace/projects/SST-Lean)
- **Authoritative baseline:** `v0.3.1-RC6.2` via [Releases/v0.3.1/CURRENT_RELEASE.json](c:/workspace/projects/SST-Lean/Releases/v0.3.1/CURRENT_RELEASE.json)
- **Verified stats** (match campaign claims against the **frozen** release): 675 declarations, 232 substantive proofs, 76 open obligations, 135 Python regressions (SOURCE+REVIEW), 60 kernel modules; 53 families = 52 declared + 1 unresolved T037 ([EXPORT_INDEX.json](c:/workspace/projects/SST-Lean/Releases/v0.3.1/RC6.2/EXPORT_INDEX.json), [VALIDATION.md](c:/workspace/projects/SST-Lean/VALIDATION.md)). Confirmed by [Verify RC6.2 baseline](4b0a31ec-5081-429c-bf86-a004e8e6f287).
- **Worktree ahead of freeze:** live registry is **676 / 233 substantive** (post-freeze T038). Do **not** treat worktree `THEOREM_REGISTRY.json` as the RC6.2 baseline. Story 0 starts from the accepted RC6.2 SOURCE zip / mathematical fingerprint, then layers only the RC6.3 tranche (quarantine or park T038 so it is not silently absorbed into RC6.3).
- **Packaging:** [Integration/RELEASE_PACKAGING_STANDARD.md](c:/workspace/projects/SST-Lean/Integration/RELEASE_PACKAGING_STANDARD.md) + `scripts/export_release.cmd` / `Verification/export_release.py`. Per release: write `Integration/ReleaseCandidates/RC6.N.json` (`parent` = prior accepted id) → `--prepare` → `--certify-candidate` → `--candidate` publish under `Releases/v0.3.1/.release-publish.lock`.
- **Hard restrictions:** no GitHub push; no RC7; no A008 / Coupled Twist Closure / upstream Euler edits; no toolchain migration; no physical closure promotion; stop for review after accepted RC6.5 or first unresolved mandatory gate

## Sequential flow

```mermaid
flowchart TD
  B62[Verify_RC6.2_baseline] --> S63[Story_RC6.3]
  S63 --> A63{SL_m_kernel_checked?}
  A63 -->|yes| E63[Certify_export_accept_RC6.3]
  A63 -->|no| P63[PARTIAL_experimental_stop]
  E63 --> S64[Story_RC6.4]
  S64 --> A64{reach_lower_bound?}
  A64 -->|yes| E64[Certify_export_accept_RC6.4]
  A64 -->|no| P64[PARTIAL_experimental_stop]
  E64 --> S65[Story_RC6.5]
  S65 --> A65{tubular_embedding?}
  A65 -->|yes| E65[Certify_export_accept_RC6.5]
  A65 -->|no| P65[PARTIAL_experimental_stop]
  E65 --> Review[Independent_review_stop]
```

Per accepted release: baseline certify → implement tranche only → incremental Lean build → full `Verification/certify.py` → freeze SOURCE → export SOURCE/CERT/NUM/REVIEW/COMPLETE → isolated archive regressions → update `CURRENT_RELEASE` / history. Do not combine stages into one certificate. Windows certify is mandatory; WSL/Linux when available (same as RC6.2).

**Publish acceptance** (from [Explore release cert tooling](80edb5e6-5813-46fe-bae2-b0da29386995)): Must **PASS** `ARCHIVE_INTEGRITY`, `SOURCE_INTEGRITY`, `ISOLATED_PYTHON_REGRESSIONS`, `LEAN_BUILD`, `KERNEL_REPLAY`, `AXIOM_AUDIT`, `REGISTRY_AUDIT`, `NUMERICAL_VALIDATION`. Must remain `WORKING_BASELINE_ACCEPTED: true`, `RELEASE_QUALIFIED: false`, and `NOT_RUN` for `EULERBRIDGE_VERIFICATION`, `SCIENTIFIC_VALIDATION`, `UPSTREAM_COMPARATOR`, offline reconstruction, and G7–G9. Numerical evidence stays CPU hopf+ruban only.

## Story index (separate plans under `.cursor/plans/`)

On approval, write these story files before executing Story 0/1; execute **one story at a time**.

### Story 0 — `rc6_3_baseline_lock.plan.md`

1. Verify freeze fingerprints: SOURCE archive SHA `08883be42fdc52a39e02a8b814ee36a5a10e405415121b945c1ec5cfa76d1c9a`, `mathematical_sha256` `19102d21…`, `dependency_lock_sha256` `b053b1b3…`, `CURRENT_RELEASE` pointer.
2. Diff worktree vs freeze (expect T038 / +1 declaration); decide quarantine so RC6.3 parent math equals RC6.2 freeze plus only authorized Ruban geometry.
3. Fresh baseline certify (Windows; WSL if available) from clean SOURCE extraction or byte-matched tree. Record before-manifest.
4. Series publish lock only at export. Do not start RC6.3 Lean edits until this passes.

### Story 1 — RC6.3 Exact Twisted Ribbon Closure — `rc6_3_twisted_ribbon.plan.md`

**Modules:** `SST/FiniteCore/RubanFraming.lean`, `SST/FiniteCore/RubanTwistedRibbon.lean` (+ `SST.lean` imports). Register under **T014–T016, T036, T047** only.

**Reuse:** `rubanCenterline` / `rubanTorusNormal` / `rubanReferenceRibbon` / `rubanReferenceRibbon_selfLinking_eq_neg_six` / `Ribbon.twistDensity` / CWF with `hLocal`. Preserve RC6.2 Hopf/Ribbon/Ruban/EulerBridge sources unchanged in meaning.

**Mandatory math checklist (§4–9)**
- Actual twisted ribbon from `X_b`, unit `T`, native `N`, `B=T×N`; prove speed>0, smooth, periodic, unit norms, pairwise orthogonality, right-handed orientation, Ribbon compatibility
- Phase `f` with `f(t+2π)=f(t)+1`; `χ_m=2π m f`; `N_m=cosχ_m N+sinχ_m B`; push-off `Y_m=X_b+ε N_m`
- Both **uniform angular** and **equal-arclength** winding; prove correspondence **without** equating local twist densities; never silently swap conventions
- Twisted push-off separation for small admissible ε, **uniform in m** at fixed displacement; do **not** apply `ε<R0(1−b)` to arbitrary normals; introduce conservative normal-separation bound for reuse in RC6.4
- Differential identity `T·(N_m×N_m')=T·(N×N')+χ_m'` → `rubanTwistedRibbon_twist_eq_native_add_winding` / `Tw(m)−Tw(0)=m` (orientation, units, seam, ±m, reparametrization)
- **Committed SL route:** discharge `hLocal` for concrete Ruban native+twisted via local Taylor/`ribbonSignedLocalProfile`; apply CWF to both; same writhe; twist increment; reuse SL(0)=−6 → `rubanTwistedRibbon_selfLinking_eq_winding_sub_six` for all integer m and admissible widths. No Călugăreanu axiom; no hidden `hLocal` on endpoint; `slNative` is **not** the endpoint
- Native benchmark: investigate `B·N'=-6/v_b` and Tw(0) integral; reproduce Tw≈−2.9538574119 at B0=0.154; identify Wr formally only after CWF hypotheses discharged

**Numerics (§10):** m∈{−12,…,12} including non-multiples of 3; expected SL=m−6; B0∈{0.150,0.154,0.156}; multiple widths/resolutions; angular vs arclength; orientation reversal; ambient reflection; uniform rescale; winding increment; native m=0 regression; distinguish reversing one edge vs both; do not call underresolved quadrature a topological discrepancy

**Accept (§11):** twisted Ribbon + framing + separation + `Tw(m)−Tw(0)=m` + `SL(m)=m−6` kernel-checked without unresolved linking hyps + RC6.2 preserved + full certify/packaging. If only twist increment: report **PARTIAL**, do not claim SL closure, stop.

### Story 2 — RC6.4 Quantitative Ruban Reach — `rc6_4_ruban_reach.plan.md`

**Modules:** `RubanChordBounds.lean`, `RubanCurvature.lean`, `RubanReach.lean`. Reuse RC6.3 separation. Target `reach(X_b)≥0.140385 R0` on `R0>0`, `0.150≤b≤0.156`. Analytical proof, not numerical certification. Stronger bound recorded separately only if proved. Never calibrate to physical `r_c`.

**Mandatory math checklist (§13–18)**
- Exact chord identity: `‖X(t)−X(s)‖²/R0² = 4b²sin²(3d/2)+4 r_s r_t sin²(d)` with `r_s=1+b cos(3s)`, reduce `|d|` to `[0,π]` including seam
- Speed `‖X'‖≥2(1−b)R0`; accel candidate `‖X''‖≤(4+22b)R0`; curvature `κ≤‖X''‖/‖X'‖²` ⇒ `κ≤2.60832/R0` with conservative certificate `κ≤2.7/R0`; all Lean constants from exact/rational/certified transcendental inequalities (no float hyps)
- Near region `δ=1/5`: chord `≥2(1−b)R0 sin(d)`, `sin(d)≥d(1−δ²/6)`, Taylor remainder `|⟨n,X(t)−X(s)⟩|≤‖n‖ M d²/2` with signed shortest displacement
- Intermediate `δ≤d≤π−δ`: `≥2(1−b)R0 sin(δ)`; antipodal `π−δ≤d≤π`: `≥2b R0 cos(3δ/2)`; reproduce prompt threshold inequalities showing all exceed 0.140385
- Unique nearest-point for `‖n‖<0.140385 R0` in every normal direction; then metric reach via compactness + nearest-point existence + orthogonality + strict inequality. Precise projection-uniqueness definition (not `chartCertified`)
- Scaling `reach(λX)=λ reach(X)` or scaled lower-bound theorem; keep distinct: minor radius `b R0`, outward ribbon width, physical `r_c`, geometric reach

**Numerics (§19):** b∈{0.150,0.152,0.154,0.156}; analytic vs numerical derivatives; chord/speed/accel/curvature/near/intermediate/antipodal/nearest-point/seam; report proven lower bound vs numerical reach vs curvature focal radius vs bottleneck. Sampling validates only.

**Accept (§20):** kernel-checked unique-nearest-point / `rubanReach_ge_certifiedRadius`; update `rubanReachCandidate` obligation accurately; lower bound ≠ exact reach. Else PARTIAL stop.

### Story 3 — RC6.5 Embedded Tubular Geometry — `rc6_5_tubular_geometry.plan.md`

**Modules:** concrete tubular realization + adapters replacing vacuous `EmbeddedTubularChart.chartCertified : Prop`; Ruban instance `Phi(t,u,v)=X_b+u N+v B` on `S¹×openDisk(a)` for `0<a<0.140385 R0`. Register **T036, T049**; reuse **T047**.

**Mandatory math checklist (§21–27)**
- Smoothness, periodicity, quotient-circle representation, orthogonal normals, global injectivity mod period (from RC6.4 uniqueness + N,B independence), continuous/smooth inverse, image = open metric tube of radius a. Global embedding ≠ local chart
- Jacobian: arclength `det DPhi=1−κ₁u−κ₂v`; angular `det=‖X'‖(1−κ₁u−κ₂v)`; `1−κ a ≥ 1−(2.7/R0)a > 0.6209605` in certified domain
- Frame covariance under periodic `χ`: `N_χ`, `B_χ`; same spatial point; transform curvature components with the frame (no rotate-normals-only mistake); image/disk/Jacobian-factor invariance; distinguish coordinate rotation vs physical winding vs cross-section relabel vs vorticity change
- Concrete certificate fields: positive radius, centerline, normal frame, smoothness, periodic closure, injectivity, positive Jacobian, inverse/embedding, normal-domain conditions + historical adapters
- RC7 prep only: Cartesian normals, inverse coords, Jacobian, frame, radial `u²+v²`, periodic longitudinal, covariance, axis smoothness; optional polar off-axis; interfaces for forms/Piola; **no** finite-core vorticity field; **no** divergence-free vortex claim
- EulerBridge: preserve Cauchy transport; document initial Euclidean tube vs material transport vs deformed tube vs later nearest-point chart; reach not conserved by volume-preserving flow; do not import upstream Euler into default build

**Numerics (§28):** `a/R0 ∈ {0.01,0.05,0.10,0.14}`; forward/inverse/nearest-point; analytic vs numerical Jacobian; positive Jacobian bound; frame rotation; seam; core axis; scaling; twisted frames m=−12…12; out-of-range radii reported as outside proved domain (not auto-invalid, not an extension of the guarantee)

**Accept (§29):** concrete tubular object + kernel-checked injectivity/Jacobian/inverse/covariance/scaling. If only weaker coordinate embedding: state that explicitly; do not mark full manifold diffeomorphism done. Else PARTIAL stop.

### Story 4 — Campaign summary — `rc6_3_5_campaign_summary.plan.md`

Per-release reports (§34) plus campaign summary: delta vs RC6.2; accepted/failed stages; new endpoints; remaining obligations; registry stats; cert outcomes; archive names/sizes/SHA-256; current baseline; recommended RC7 obligations.

**Scientific limitations (§33) remain stated:** independent mass / fine-structure / physical twist / stability / finite-core realization **UNRESOLVED**; `RELEASE_QUALIFIED: false`; `EXPLORATORY_NOT_CERTIFIED`; no electron=trefoil / m=9 / 3ℤ winding / stability / α / Euler regularity / `r_c` claims.

## Shared engineering constraints (Parts A + E)

- Preserve HopfIntegral, GaussDegree, LinkingInvariance, Ribbon, RubanAnalytic, RubanGeometry, RubanLinking, CircularTubeFrame, ClosedTwoForm, EulerBridge; A008 v0.3.0 and Coupled Twist Closure v0.1.2 read-only; before/after source manifests
- Sequential only; no combined certificate; no accepting a release whose principal theorem is unresolved; experimental candidate + exact blocker if stuck; no weakening the mathematical target; series lock prevents concurrent baseline writes
- Registry (§30): every new declaration fully classified; zero UNCLASSIFIED; no inflated substantive counts via helpers/aliases/echoes; close obligations only when content discharged
- Per-release cert (§31): full Lean build, kernel replay, endpoint axiom audit, bidirectional registry, unsafe audit, public inventory, proof classification, dependency independence, existing + new Python regressions, archive verify, isolated SOURCE+REVIEW regressions; Win+WSL where available; pinned toolchain; record commands/exit/memory/duration/platform; no sorry/admit/unauthorized axioms/assumed endpoints
- Packaging (§32): unified exporter only; produce SOURCE / CERTIFICATION_EVIDENCE / NUMERICAL_EVIDENCE / REVIEW / COMPLETE + metadata sidecars; exclude `.lake` build/packages/oleans/caches/venvs/temps; keep historical fixtures and needed `.lake/certification` evidence
- Restrictions (§35): no GitHub push; no RC7; no α fitting; no fabricated cert; no physical closure promotion; no deletion of historical evidence; no unnecessary new theorem families; stop for independent review after accepted RC6.5 or first unresolved mandatory gate
- Inventory from [Explore Ruban Ribbon Lean](9f5c6fc9-2b4c-464d-8251-178110ff1e4c): build on proved `SL(0)=-6` + width/separation; must construct `N_m`, discharge **`hLocal`**, prove geometric `SL(m)` / twist increment, reach, and real Φ
- **Out of campaign scope** (stay open unless separately scheduled): `DiscreteToSmoothFilamentGap`, smooth quotient-circle embedding promotion, B007→Ruban reach transfer, global exterior `dω=0` / axis smoothness from off-axis closedness

## Trace

| Item | Value |
|------|--------|
| Epic | `SST-Lean/.cursor/plans/epic_rc6_3_to_rc6_5_ruban_geometry/epic.plan.md` |
| Stories | `story0` … `story4` in that folder |
| Baseline | `v0.3.1-RC6.2` @ SOURCE SHA-256 `08883be4…` |
| Commits / PR | none until user asks; no push |
| Current release | `v0.3.1-RC6.5.2` (campaign complete; superseded by later RC7+ work) |

## Todos

- [x] Write Story 0–4 plans under epic folder
- [x] Story 0: verify RC6.2 baseline
- [x] Story 1 RC6.3 twisted ribbon; certify/export
- [x] Story 2 RC6.4 reach; certify/export
- [x] Story 3 RC6.5 tubular geometry; certify/export
- [x] Campaign summary + Trace update
