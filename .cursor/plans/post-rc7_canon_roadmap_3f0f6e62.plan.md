---
name: Post-RC7 Canon Roadmap
overview: PLAN_ONLY post-RC7 research ledger for Canon-derived finite-core mathematics after the active RC7 kinematic vorticity campaign. It freezes reuse targets, proposed endpoints, assumptions, dependencies, falsifiers, and per-tranche authorization gates without changing RC7 scope, ITG, A008, Coupled Twist Closure, Route B, or upstream Euler.
todos:
  - id: lock-status
    content: "Record PLAN_ONLY lock: no RC7/ITG/A008/TwistClosure/RouteB/Euler scope change; EXPLORATORY_NOT_CERTIFIED"
    status: pending
  - id: ledger-A-BS
    content: "Tranche A ledger: whole-space BS vs T026–T028 Hodge split; endpoints, falsifiers, auth gate"
    status: pending
  - id: ledger-B-helicity
    content: "Tranche B ledger: SelfRealization path to H=Γ²(m-6); reuse T015 + SL=m-6"
    status: pending
  - id: ledger-C-energy
    content: "Tranche C ledger: affine E(m)=A+2Bm+Cm² from actual u; reuse T046; no winding selection"
    status: pending
  - id: ledger-D-enstrophy
    content: "Tranche D ledger: A_frame, Q-weight, CS bound, three windings; enstrophy≠KE≠mass"
    status: pending
  - id: ledger-E-nogo
    content: "Tranche E ledger: V=πa²L, reach≤bR0, R_leading>337 exclusion; not universal Route B no-go"
    status: pending
  - id: ledger-F-scale
    content: "Tranche F ledger: homothetic scale covariance + impulse; variational KE no-go vs Euler volume preservation"
    status: pending
  - id: ledger-G-kam
    content: "Tranche G ledger: identity return map / radial KAM degeneracy; optional differential-winding spec separate"
    status: pending
  - id: ledger-H-dynamics
    content: "Tranche H ledger: pressure/Cauchy/relative-equilibrium pipeline; no-monopole gravity guard"
    status: pending
  - id: ledger-I-independence
    content: "Tranche I governance: Electron Closure channel map + Core–Torsion Impedance Matching retained"
    status: pending
  - id: auth-graph
    content: Dependency + per-tranche EXECUTE/ALLOCATE_FAMILIES policy; no auto T054+
    status: pending
isProject: false
---

# Post-RC7 Canon-Derived Research Roadmap

## Status lock (non-negotiable)

- **Mode:** `PLAN_ONLY` — research ledger only. No Lean implementation, no registry allocation, no certify/export, no commit/push/release.
- **Do not interrupt** active RC7 ([`.cursor/plans/epic_rc7_finite_core_ruban_vorticity/epic.plan.md`](.cursor/plans/epic_rc7_finite_core_ruban_vorticity/epic.plan.md)): V0–V8 gates, Stories 0–5, mandatory endpoints unchanged.
- **Do not import** ITG research patch; Story 6 remains separate `PLAN_ONLY` ([`story6_itg_intrinsic_torus_geometry.plan.md`](.cursor/plans/epic_rc7_finite_core_ruban_vorticity/story6_itg_intrinsic_torus_geometry.plan.md)).
- **Preserve:** A008 read-only, Coupled Twist Closure (`SST_T046`–`T053`), Route B KEEP (`SST_T038`–`T040` only; no expansion), upstream Euler.
- **Scientific status:** `EXPLORATORY_NOT_CERTIFIED`; `RELEASE_QUALIFIED: false`.
- **No new theorem families** until an explicit post-RC7 `EXECUTE_TRANCHE … ALLOCATE_FAMILIES: …` decision (template: [`Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json`](Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json) + [`Integration/RELEASE_PACKAGING_STANDARD.md`](Integration/RELEASE_PACKAGING_STANDARD.md)). Nearest free IDs start at **T054**.
- **Baseline:** accepted `v0.3.1-RC6.5.2`; RC7 field family is the *future* realization target once RC7 freezes — this roadmap does not redefine that family.

**Artifact location (when user authorizes writing plans to disk):**  
[`.cursor/plans/epic_post_rc7_canon_research_roadmap/epic.plan.md`](.cursor/plans/epic_post_rc7_canon_research_roadmap/epic.plan.md)  
Optional later story files (one per tranche A–I) only after RC7 freeze + tranche auth — not now.

---

## Target / Refs

| Item | Pin |
|---|---|
| Repo | SST-Lean |
| Canon | v0.8.36 main + research-track ([`CANON_MAPPING.json`](CANON_MAPPING.json); sibling tex under SwirlStringTheory `SST-CANON/been_processed/v0.8.36/`) |
| RC6.5.2 | SOURCE `f9694ade…` · certified `1d61f477…` · COMPLETE `bc0c99c5…` |
| RC7 field (future input) | Compactly supported smooth div-free ω on certified Ruban tube; coherent integer winding; `0 < aStar < a < 0.140385 R0`; b-window `3/20 ≤ b ≤ 39/250` |
| Registry | 53 families through `SST_T053`; 76 open obligations at RC6.5.2 SOURCE freeze |

---

## Dependency graph

```mermaid
flowchart TD
  RC7[RC7_V0_V8_freeze_cert_export] --> Auth[PostRC7_EXECUTE_TRANCHE_auth]
  Auth --> A[A_WholeSpace_BiotSavart]
  A --> B[B_Exact_FiniteCore_Helicity]
  A --> C[C_Continuum_Twist_Energy]
  A --> F[F_Homothetic_Scaling]
  Geo[RC6.5_Tubular_Jacobian_Reach] --> D[D_Weighted_Enstrophy_Twist]
  Geo --> E[E_Geometry_NoGo_Certs]
  A --> D
  B --> C
  A --> G[G_KAM_Spatial_Degeneracy]
  A --> H[H_Pressure_Dynamics]
  C --> H
  I[I_Electron_Closure_Independence] -.governance overlay.-> Auth
  ITG[ITG_Story6_PLAN_ONLY] -.separate auth.-> Auth
  Keep[A008_TwistClosure_RouteB_Euler] -.frozen.-> Auth
```

**Execution order after RC7 freeze (when authorized):**  
`A → (B ∥ E) → (C ∥ D ∥ F) → G → H`, with **I** as continuous independence governance (no math endpoint by itself). Optional radial-KAM research spec is **not** part of mandatory coherent RC7 family.

---

## Reuse map (prefer before allocating T054+)

| Need | Prefer |
|---|---|
| Free-space BS kernel / induced velocity | [`SST/Vorticity/FilamentLinking.lean`](SST/Vorticity/FilamentLinking.lean): `biotSavartKernel`, `inducedVelocity`, `interaction` |
| Self-helicity scaffolding | [`SST/Vorticity/SelfHelicity.lean`](SST/Vorticity/SelfHelicity.lean): `SelfRealization`, `CoherentRibbon`, `RibbonPairDeformation`, `total_eq_ribbonSelfHelicity` |
| Helicity / div curl | [`SST/Vorticity/Helicity.lean`](SST/Vorticity/Helicity.lean), T049 `Helicity.div_curl` |
| Enstrophy / KE | T018 [`HelicityEnergyBounds.lean`](SST/Vorticity/HelicityEnergyBounds.lean), [`EulerEnergy.lean`](SST/Vorticity/EulerEnergy.lean) |
| Bounded-domain Hodge / harmonic periods | **T026–T028** [`ExteriorHarmonic.lean`](SST/FiniteCore/ExteriorHarmonic.lean), BEM scale, Steklov — **not** free-space BS |
| Affine twist energy algebra | **T046** [`AffineTwistEnergy.lean`](SST/FiniteCore/TwistClosure/AffineTwistEnergy.lean) |
| Lattice / sector selection (conditional) | **T053** — do not promote to physical winding |
| Frame / Jacobian invariance | **T047**, [`RubanTubularCovariance.lean`](SST/FiniteCore/RubanTubularCovariance.lean) |
| Ruban tube / reach / CLE | T036/T049 stack: `rubanTubularJacobian*`, `rubanTubularMap_fderiv_det`, `HasReachAtLeast`, certificate B1–B5 |
| Ribbon SL = m−6 | [`RubanSelfLinkingIncrement.lean`](SST/FiniteCore/RubanSelfLinkingIncrement.lean): `rubanTwistedRibbon_selfLinking_eq_winding_sub_six` |
| Filament log energy (thin asymptotics only) | T023 `BSFilament.*` — **not** exact finite-core identity |

**Clarification:** Whole-space Biot–Savart realization reuses **vorticity** modules (T011/T015 lineage). T026–T028 are reserved to **separate** bounded-domain Hodge / harmonic circulation sectors from that free-space reconstruction — matching Canon `subsec:bounded_domain_biot_savart` vs RT `subsec:rt_biot_savart_realizability`.

---

## Tranche ledger

### A — Concrete Biot–Savart realization

**Canon:** `subsec:rt_biot_savart_realizability` (M.10); `eq:rt_biot_savart_vorticity_conditions`; `eq:canon_biot_savart_kernel` / curl left-inverse; `subsec:bounded_domain_biot_savart` (§3.6).

**Proposed endpoints (after RC7 ω exists):**
1. `u = BS[ω]` actual whole-space Biot–Savart of compactly supported smooth RC7 vorticity.
2. `curl u = ω` on ℝ³.
3. `div u = 0`.
4. Stokes: circulation of `u` about a transverse disk recovers Γ (align with RC7 V5 flux).
5. Integrability / decay: `u ∈ L^p_loc`, far-field `‖u(x)‖ = O(‖x‖^{-3})`; higher-order decay when leading Kelvin impulse vanishes.
6. Explicit **non-identification** of free-space BS with exterior harmonic / cut-domain cohomology (T026) or Steklov normalizers (T028).

**Assumptions:** RC7 V4 global C∞ compact support + global `div ω = 0`; no distributional boundary source; moment hypotheses for impulse vanishing stated explicitly.

**Do not:** infer Euler stationarity; claim thin-tube BS asymptotics (T023) as exact continuum identity.

**Minimal falsifiers:** curl residual; discrete div residual; Stokes disk Γ mismatch; measured far-field exponent vs −3; nonzero monopole/impulse when claimed zero.

**CPU/GPU:** CPU quadrature of BS + curl/div residuals on certified tube grids; GPU `NOT_RUN` ≠ PASS until campaign scripted. Independent of G7–G9.

**Auth:** `EXECUTE_TRANCHE POST-RC7-A`; allocate families only if reuse of T011/T015/T026 scaffolding is insufficient — candidate **T056** (suggested label: FiniteCoreWholeSpaceBS) only on explicit `ALLOCATE_FAMILIES`.

---

### B — Exact finite-core helicity

**Canon:** `eq:moffatt_ricca_single_tube_helicity`; `eq:helicity-decomp-sst`; RT S.50.5 / `eq:rt_alpha_selflink_twist_v0835`.

**Reuse:** `SelfRealization`, `CoherentRibbon`, `RibbonPairDeformation`, `total_eq_ribbonSelfHelicity`; RC6.3.1 `rubanTwistedRibbon_selfLinking_eq_winding_sub_six`; RC7 V7 bridge `physical SL = m−6` after passive/active framing.

**Proposed target:** for the specified coherent RC7 field family,
`Helicity.total = Γ² (m − 6)`.

**Discharge path:**
1. Construct actual `SelfRealization` of RC7 ω (induced velocity = free-space BS from A; `RepresentsCurrent`; absolute integrability via spatial density).
2. Atomless transverse profile.
3. Pairwise `RibbonPairDeformation` for a.e. distinct transverse labels through **actual disjoint** homotopies (certified tube + `rubanSafeRadius` / RC6.3.1 endpoints — do not reopen linking proofs).
4. Coordinate CoV through tubular Jacobian; induced velocity = current representation.

**Do not:** treat thin-tube limit as exact finite-core identity; claim helicity without A’s velocity.

**Falsifiers:** atom with positive mass in profile; intersecting homotopy; `Helicity.total / Γ² ≠ m−6` on coherent family; passive-frame SL confused with physical SL.

**CPU/GPU:** CPU helicity volume integral vs Γ²(m−6); cross-check ribbon Gauss linking samples. GPU optional for dense grids; `NOT_RUN` ≠ PASS.

**Auth:** `POST-RC7-B` after A (or joint A+B if same family). Prefer extend T015 obligations; new family only if continuum finite-core helicity cannot sit under T015.

---

### C — Actual continuum twist energy

**Canon:** RT S.50.5; `eq:rt_alpha_twist_energy_bound_v0835`; Coupled Twist package (frozen).

**Reuse:** T046 affine algebra (`affineKineticEnergy_quadratic`, minimizer/convexity); T053 only as **conditional** lattice comparison — not physical selection.

**Field family:** fixed geometry, radial profile, phase basis:
`ω_m = ω_0 + m·ω_inc` ⇒ (via A) `u_m = u_0 + m·u_inc` ⇒
`E(m) = A + 2 B m + C m²` with A,B,C from **actual** velocity integrals
`A=½‖u₀‖²`, `B=⟨u₀,u_inc⟩`, `C=½‖u_inc‖²` (notation aligned to T046 quadratic form).

**Do:** distinguish energetic comparisons across helicity sectors from physically allowed ideal-Euler transitions.

**Do not:** infer dynamical winding selection from an unconstrained energy minimum; edit Coupled Twist Closure sources.

**Falsifiers:** measured E(m) not quadratic in m; C≤0 for nontrivial increment; silent promotion of T053 lattice pick to Euler-allowed transition.

**Auth:** `POST-RC7-C` after A; reuse T046 first; candidate **T057** only if continuum realization needs a new family.

---

### D — Weighted enstrophy-minimizing twist

**Canon:** `subsec:canon_isoperimetric_helicity_guard`; T018 enstrophy bounds; T047 frame connection.

**Proposed math:**
1. Frame-invariant connection `A_frame = ⟨B, N'⟩` (reuse circular-tube / Ruban frame lemmas).
2. Physical vorticity representation + exact enstrophy decomposition with **positive** tubular Jacobian `J = rubanTubularJacobianAngular` (or factor form as proved).
3. For nonzero-circulation family, weight `Q(t) = ∫_disk G² r² / J`.
4. Weighted Cauchy–Schwarz lower bound; minimizing phase gradient at fixed winding.
5. Compare three windings: angular · equal-arclength · weighted-enstrophy-minimizing.

**Keep distinct:** enstrophy ≠ kinetic energy ≠ rest mass.

**Falsifiers:** Q not positive; CS bound violated numerically; conflation of three windings; enstrophy used as mass proxy.

**Auth:** `POST-RC7-D`; geometry can start from RC6.5.2 Jacobian without waiting for A for pure geometric weight; minimizer-with-velocity needs A. Candidate **T058** only if needed.

---

### E — Geometry no-go certificates

**Canon:** RT S.50.3 `eq:rt_alpha_tube_volume_identity_v0835`, `eq:rt_alpha_tube_volume_no_go_v0835`; leading response `eq:rt_alpha_leading_response_v0835` (disambiguate: Canon \(\mathscr R_0\) form differs from the geometric certificate below).

**E1 — Tube volume:** prove `V = π a² L` via actual tubular Jacobian + CoV; zero constant-radius volume correction under curvature or **passive** frame rotation (reuse Jacobian frame invariance).

**E2 — Reach upper bound:** with `P = R0 e_x`, establish
`‖X_b(t)−P‖² / R0² = b² + 4(1 + b cos(3t)) sin(t)²`,
two distinct nearest points at distance `b R0`, hence `reach ≤ b R0`. Do not claim this closes exact metric reach (T036 exact-reach remains open unless this upper bound + certified lower bound pin it).

**E3 — Leading geometric response exclusion:** combine E2, actual Ruban speed integral, and `a ≤ reach`. For `b ∈ [0.150, 0.156]`, prove
`R_leading := 4π L / (3a) > 337`,
excluding **direct** substitution of current Ruban geometry into the ideal-trefoil leading-α formula under the same embedded-tube radius convention.

**Do not:** classify as no-go for every Route B response; expand Route B KEEP.

**Falsifiers:** volume CoV residual; nearest-point multiplicity failure; `R_leading ≤ 337` in window; misuse as universal Route B killer.

**Auth:** `POST-RC7-E` — largely independent of A; strong candidate to reuse T036/T049 without new family; allocate only if endpoints cannot sit under T036.

---

### F — Homothetic scaling and radius selection

**Canon:** T027 scale covariance patterns; RT Biot–Savart optical/size notes; no target-derived radius.

**Proposed:** fixed Γ,
`ω_λ(x) = λ⁻² ω(x/λ)`, `u_λ(x) = λ⁻¹ u(x/λ)`;
prove scaling of KE, helicity, enstrophy, Kelvin **impulse** (new Lean object — none exists today).

**Variational no-go:** if unrestricted homothetic contraction is admissible, no positive-scale KE minimum.

**Distinguish:** this variational no-go ≠ volume-preserving Euler evolution.

**Keep separate:** physical core radius · vorticity support radius · geometric reach · global R0.

**Do not:** target-derived radius selection; overwrite T019/T023 radius stories.

**Auth:** `POST-RC7-F` after A (impulse needs velocity). Candidate **T059** for impulse + scale package if not foldable into T027.

---

### G — KAM spatial degeneracy

**Canon:** `subsec:canon_kam_caged_knot_guard` (§13.15); RT Appendix P `eq:rt_kam_spatial_rotation_number`, `eq:rt_kam_spatial_twist`; no Lean KAM family today.

**For coherent integer-winding RC7 field:** prove transverse return map after one longitudinal period is the **identity**; rotation number radially constant ⇒ **nondegenerate radial KAM twist criterion is not established** by this family.

**Optional research spec (separate):** radial differential winding — must not modify mandatory coherent RC7 family.

**Do not:** claim KAM stability before steady / relative-equilibrium hypotheses (tranche H).

**Falsifiers:** numerically non-identity return for coherent m; false claim of twist nondegeneracy from this family alone.

**Auth:** `POST-RC7-G` after RC7 V6 field-line ODEs + A optional; candidate **T060** only on explicit auth. Optional differential-winding spec stays PLAN_ONLY until separate EXECUTE.

---

### H — Pressure and dynamics

**Canon:** `subsec:swirl_pressure_law`; `incompressible_euler`; RT KAM relative-equilibrium residual; `sec:rt_no_monopole_transport_stress_audit`.

**Reuse:** T050 pressure Poisson interfaces (do not silently claim continuum closure); T009 Kelvin.

**Later pipeline (ordered):** BS velocity (A) → Cauchy material transport → pressure Poisson → pressure-Hessian diagnostics → relative-equilibrium residual → stability **only after** converged relative state.

**Guards:** transport-stress **no-monopole**; no Newtonian gravity claim from smooth compact-vorticity stress without independent density / boundary-source mechanism.

**Auth:** `POST-RC7-H` strictly after A (+ preferably B/C). Highest bar; may require multiple family allocations — none until residual definitions are fixed in an EXECUTE doc.

---

### I — Electron Closure independence (governance)

**Not a theorem tranche.** Map every future endpoint from A–H to:

| Channel | Independence rule |
|---|---|
| Mass / inertia | [`ElectronMassDependencies.json`](Integration/ElectronMassDependencies.json) / route contract — calibrated ≠ independent |
| Charge / EM coupling | separate constitutive inputs |
| Spin / statistics | not derived from helicity weight alone |
| Magnetic moment | not from SL without EM closure |
| Independent α response | E3 geometric exclusion ≠ α derivation; FineStructure independence contracts |

Retain **Core–Torsion Impedance Matching** (RT S.53 / `eq:rt_core_torsion_matching_lemma`) as independent constitutive/dynamical obligation.

**Do not:** use calibrated canonical constants as independent inputs for the same observable; promote RC7 kinematics to Electron Closure.

**Auth:** every math tranche’s parent-SOURCE delta review must include an I-checklist; no `ALLOCATE_FAMILIES` for I alone.

---

## Independent validation matrix (all tranches)

| Gate | Rule |
|---|---|
| Lean | Actual proofs; axioms allowlist only ([`AXIOMS.md`](AXIOMS.md)) |
| CPU | Scripted residuals with seeds, grids, tolerances recorded |
| GPU | Explicit `NOT_RUN` until executed; never silent PASS |
| G7–G9 / Comparator | Remain `NOT_RUN` unless separately authorized |
| Certify | Only after authorized EXECUTE + parent-SOURCE delta classification |

---

## Explicit non-goals (whole roadmap)

- No automatic RC8 start
- No α / anomaly fitting; no radius fitting to targets
- No stationary/stable Euler or Electron Closure claims
- No weakening of RC7 V0–V8 mandatory endpoints
- No blind ITG / RESEARCH_PATCH overlay
- No Route B expansion; KEEP extras unchanged
- No edits to A008, Coupled Twist Closure package sources, or upstream Euler during this ledger’s life unless a future EXECUTE explicitly names them (default: frozen)

---

## Authorization checklist (per tranche)

Before any implementation story is opened:

1. RC7 freeze + certify + export complete (immutable baseline SHA recorded).
2. Written `EXECUTE_TRANCHE POST-RC7-{A…H}` with scope, reuse-first policy, and `ALLOCATE_FAMILIES: none | T0xx,…`.
3. Parent-SOURCE delta classification plan.
4. I-independence checklist attached.
5. Falsifier + CPU/GPU plan attached.
6. Scientific status remains `EXPLORATORY_NOT_CERTIFIED` until a future release decision says otherwise.

---

## Trace (ledger)

| Field | Value |
|---|---|
| Created | 2026-12-15 |
| Kind | PLAN_ONLY research epic |
| Blocks on | RC7 Stories 0–5 freeze/cert/export |
| Parallel PLAN_ONLY | ITG Story 6 (separate auth) |
| Next action | User confirms ledger; **no code**; optional disk write of epic under `.cursor/plans/epic_post_rc7_canon_research_roadmap/` |
