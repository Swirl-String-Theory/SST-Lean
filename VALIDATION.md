# SST-Lean validation

## Phase A hardening v0.2.1 (T034–T037)

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t034-t037-v0.2.1.json` exited with status 0 on Windows for library version `0.2.1`. The kernel replayed 37 modules. The axiom and placeholder audit covered **345** registered declarations in 37 families. Boundary smoke covers T034 `a↔y` and T036 scale/Gilbert identities. All **25** certification regressions passed (mass, FineStructure, Route-B, Ruban SHA-fail). G5 mass, G5-alpha, and G5-routeB each report canonical `TARGET_DEPENDENT` and independent/candidate `UNRESOLVED`. G7–G9 were `NOT_RUN`. Ruban absolute envelope `δ≈2.30539` is insufficient for precision radius; P1 BEM v18 remains `FAIL_NOT_ENOUGH_KNOTS`. Scientific status remains EXPLORATORY / NOT CERTIFIED. Evidence: [PhaseA_v0.2.1_EvidenceManifest.json](Integration/PhaseA_v0.2.1_EvidenceManifest.json) · [Geometry prep](Integration/GeometryComparisonCampaign_v0.2.1-plan.json) · [Route-B deps](Integration/RouteBAlphaDependencies.json) · [T035 research spec](Integration/T035_RemainderBoundResearchSpec.md) · [T038/T039 specs](Integration/PhaseB_T038_T039_ProofSpec.md)

## Phase A T034–T037 (finite-core + target independence) — v0.2.0 baseline

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t034-t037-phase-a.json` exited with status 0 on Windows for library version `0.2.0`. The kernel replayed 37 modules. The axiom and placeholder audit covered 333 registered declarations in 37 families (T001–T037; T037 has no Lean declarations and is formal-status `UNRESOLVED`). Boundary smoke includes the T034 zero-remainder global-minimizer case. All 20 certification regressions passed, including FineStructure dependency tests. G5 mass and G5-alpha both report canonical `TARGET_DEPENDENT` and independent `UNRESOLVED`. G7–G9 were `NOT_RUN`. Scientific status remains EXPLORATORY / NOT CERTIFIED; Phase B (T038–T045) is out of scope pending review. [Ruban cert](Integration/RubanT023GeometryCertificate.json) · [FineStructure deps](Integration/FineStructureDependencies.json)

## P1 discrete trefoil / BEM CPU reference campaign

On 2026-12-11, `python -B Verification/p1_discrete_trefoil_campaign.py --workbench ../SST-Workbench --n-a 16` wrote [P1_DiscreteTrefoilCampaign_v0.1.0-outputs](Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/) and the sibling zip (sha256 `7f1d4890…`; re-check `summary.json` after reruns). Fixture SHAs match the Lean pins for Gilbert `ideal.txt`, Ruban A075 and Boocher `4_1`; the unit-circle control was generated and frozen. Discrete NumPy A-fits vs `A_req = 1/(4π)`:

| Fixture | `A_K` | `A_K / A_req` | remainder proxy |
|---|---:|---:|---:|
| unit circle N=1024 | 0.07362 | 0.925 | 0.0131 |
| Ruban 2048 | 0.07727 | 0.971 | 0.0153 |
| Boocher `4_1` N=2400 | 0.07893 | 0.992 | 0.0097 |

BEM smoke (v8→v13 on Gilbert `3:1:1`, soft mesh `6/2/8`) reported `L_cert = 16.371637`, `M_max = 19.0` and diagnostic `M_max L_cert² ≈ 5092.58` with `N_RT_promoted = false`. Status is `REFERENCE_NOT_PROMOTED`. Independent `Γ`/`v`/`E` for T033 remain unresolved; next Lean step is P2 (`|R'|`). Runner: [p1_discrete_trefoil_campaign.py](Verification/p1_discrete_trefoil_campaign.py) · summary: [summary.json](Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/summary.json).

## P0 independent mass provenance inventory

On 2026-12-11 the P0 inventory [IndependentMassProvenance.json](Integration/IndependentMassProvenance.json) was filled with concrete paths and LF digests. `light_speed_c` is `independent` (`SST/Constants/CanonV0836.lean`, sha256 `4b0ccd53…`). Correction envelopes are explicitly `0 J`. Canonical `v_*` (P03) and `Γ₀` (P06) from Workbench `PROVENANCE.md` (commit `883f4d5…`, sha256 `1bf44acb…`) are recorded as `excluded`. Independent `Γ`, `v` and `E` remain `missing`; `independent_route_ready` stays `false`. P1 supplies geometry/BEM diagnostics only; it does not close G9.

## T027–T033 epic (BEM scale through independent mass)

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t027-t033-online.json` exited with status 0 on Windows. The kernel replayed 35 modules. The axiom and placeholder audit covered 322 registered declarations in 33 families, including T027–T033. Boundary smoke covers Route-B normalizer scaling, DtN energy recovery, Madelung phase patches, healing length, matched energy and independent mass intervals. All 16 certification regressions passed. G7–G9 were `NOT_RUN`. Sub-plans live under [`.cursor/plans/`](.cursor/plans/).

## T026 exterior harmonic circulation and energy

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t026-online.json` exited with status 0 on Windows. The kernel replayed 29 modules. The axiom and placeholder audit covered 268 registered declarations in 26 families, including all 18 T026 theorems (`HarmonicVelocityOn`, local and box Green identities, Neumann compatibility, cut-domain energy `(1/2) ρ Γ Φ_cut`, far-field decay, scalar gauge invariance, prescribed cohomology periods and obstruction to global potentials). The Lean boundary checks and all 16 certification regressions passed. G7–G9 were `NOT_RUN`. [Exterior harmonic proofs](SST/FiniteCore/ExteriorHarmonic.lean) · [Scope and open obligation](Integration/LegacyTrefoilRecovery.md#t026-exterior-harmonic-circulation-and-energy)

## T024 stationary-shift sensitivity (partial closure of the remainder obligation)

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t024b-online.json` exited with status 0 on Windows. The kernel replayed 28 modules. The audit covered 250 registered declarations, including the four new T024 declarations `normalizedEnergy_hasDerivAt`, `stationary_shift_of_remainder`, `targetFree_continuum_shift` and `stationary_shift_zero_remainder`. The boundary check verifies that the zero-remainder bound collapses to the target-free root. All 16 certification regressions passed. G7–G9 were `NOT_RUN`. The T023 remainder derivative bound remains open. [Sensitivity lemma](SST/FiniteCore/TargetFreeRadius.lean) · [Scope and open point](Integration/LegacyTrefoilRecovery.md#t024-target-free-dimensionless-radius)

## T025 hollow-horn cavitation no-go and T001/T006–T008 links

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t025-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 28 modules. The axiom and placeholder audit covered 246 registered declarations in 25 families, including all 8 T025 theorems linking the positive-cavitation exclusion of `2π` to T001 SI energy dimensions, T006 `E/c²` conversion, T007 `massFromHorn`/`hornDensity` closure and T008 `(v, r, ρ)` rescaling invariance. The Lean boundary checks and all 16 certification regressions passed. G7–G9 were `NOT_RUN`. [Hollow-horn proofs](SST/ElectronClosure/HollowCoreNoGo.lean) · [Recovery audit](Integration/LegacyTrefoilRecovery.md)

## T024 target-free dimensionless radius

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t024-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 28 modules. The axiom and placeholder audit covered 241 registered declarations in 25 families, including all 11 T024 theorems. The Lean boundary checks (including `Γ = -2, v = 1` yielding `a_* = 1/π` and `y_* = 1/(2π)`) and all 16 certification regressions passed. G7–G9 were `NOT_RUN`. [Target-free radius proofs](SST/FiniteCore/TargetFreeRadius.lean) · [Assumptions, root shifts and open obligations](Integration/LegacyTrefoilRecovery.md#t024-target-free-dimensionless-radius)

## T023 continuum Biot–Savart energy

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t023-online.json` passed on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 27 modules. The axiom and placeholder audit covered 230 registered declarations in 24 families, including all five T023 declarations. The Lean boundary checks (including exclusion at exact chord-cutoff equality) and all 16 certification regressions passed. The archived v9.3 source also matched its recorded LF-normalized SHA-256 at the pinned Workbench commit. [Proof and explicit error bound](SST/FiniteCore/BiotSavartAsymptotics.lean) · [Continuum model, source and limitations](Integration/LegacyTrefoilRecovery.md#t023-continuum-biot–savart-log-coefficient)

G7–G9 were `NOT_RUN` in the T023 certification. The earlier G8 parity report covers T002, T006 and T007. Numerical convergence of the finite trefoil scan remains open for T023.

## T022 shift-free contact barrier and external gates

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t022-online.json` passed on Windows with `LEAN_NUM_THREADS=4`. Lean replayed 26 modules. The audit covered 225 declarations in 23 families, including all eight T022 declarations. The boundary examples and certification regressions passed. The v9.3 result covers the zero value and derivative at the admissible anchor, nonnegativity on the open interval and uniqueness of the zero. The dimensional energy corollary assumes the T020 minimum is admissible and the contact weight is nonnegative. [T022 proofs](SST/FiniteCore/ContactBarrier.lean) · [Source and assumptions](Integration/LegacyTrefoilRecovery.md#t022-anchored-contact-energy)

### G7 independent review — NOT_RUN

The local certification report is ready for review (SHA-256 `ed8a9567fdde585a2db7aebb73010eecaa5e653d299e340bdf35913847770fe4`). The review packet covers T001–T011. No completed record with an independent reviewer, revision and verdict for each family was found in the repository or its pull requests. [Review packet](Verification/IndependentReview.md)

### G8 Workbench parity — PASS for suite v0.1.0

After building SST, `python -B Verification/run_workbench_parity.py ../SST-Workbench --report .lake/certification/t022-g8.json` compared the three frozen cases against P06, P08 and P09 of Workbench commit `883f4d5aa1535795547f8626d44386b6c84b2607`. All three binary64 results met their original tolerances. Lean also checked all three absolute-error inequalities on the exact decimal inputs with warnings treated as errors. The suite covers the T002 circular circulation, the T006 historical density fixture and the T007 electron-calibrated horn density. The general certification runner records external checks as `NOT_RUN`; the separate G8 run supplies the verdict below. [Frozen cases](Integration/WorkbenchParityCases.json) · [Executed report with inputs, units, tolerances and residuals](Verification/WorkbenchParityResult-v0.1.0.json)

| Workbench reference | Absolute error | Allowed error |
| --- | ---: | ---: |
| P06 circulation (m²/s) | 2.349 × 10⁻¹⁷ | 9.684 × 10⁻¹⁵ |
| P08 mass-equivalent density (kg/m³) | 3.505 × 10⁻¹⁸ | 2.330 × 10⁻¹⁷ |
| P09 calibrated horn density (kg/m³) | 3.770 × 10¹² | 1.947 × 10¹³ |

### G9 empirical validation — NOT_RUN

The A027 v0.2.1 dataset provenance in SST-Workbench describes a scalar VortexLab diagnostic excerpt and excludes scalar-only logs from its primary speed estimator. No independent physical clock-response observations suitable for G9 were identified. For the mass test, `python -B Verification/DependencyAudit/audit.py` found three declared paths to measured electron mass in the canonical reconstruction. The independent candidate still needs a horn-equivalent density, swirl speed and core radius with independent provenance. The pinned Workbench D0.1/D1.1 source also marks D1 readiness blocked. [Declared dependencies](Integration/ElectronMassDependencies.json) · [Workbench source pin](Integration/WorkbenchMapping.json)

## T021 v9.3 contact barrier

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new cases check curvature `16` at `D=2, p=1, y=1/2` and the tangent-subtracted barrier value `10/9` at `β=4, p=2, x=1/2` with anchor 1. The archived v9.3 file matched its LF-normalized source digest. Lean verifies strict convexity in both branches, strict convexity of the physical legacy total, and the normalized stationary-radius comparison to T020. [Contact proofs](SST/FiniteCore/ContactBarrier.lean) · [Boundary checks](Verification/BoundarySmoke.lean) · [v9.3 source pin](Integration/LegacyTrefoilSources.json)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t021-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 26 modules, the audit covered 222 declarations in 23 families including all 16 T021 declarations, and all 16 Python regressions passed. G7–G9 are `NOT_RUN`.

## T020 unique contact-free stationary radius

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new cases use stationary radius 2 with negative circulation. A closed cutoff at 1 attains its minimum at 1, and an open cutoff at 2 has no minimizer. Lean checks the unconstrained stationary point, its unique global minimum, a quadratic energy gap, the reference-radius calibration equivalence and the minimum of the T019 shell functional. The pinned Option B file matched its LF-normalized source digest. [Radius proofs](SST/FiniteCore/EnergyFunctional.lean) · [Shell minimizer](SST/FiniteCore/RadiusReduction.lean) · [Boundary checks](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t020-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 26 modules, the audit covered 213 declarations in 23 families including all 16 T020 declarations, and all 16 Python regressions passed. G7–G9 are `NOT_RUN`.

## T019 Trefoil Stability radius functional

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The two new boundary cases verify a squared negative circulation in the annular term and infinite energy at the archived contact threshold `2a = d`. The Trefoil Stability source was read from the pinned Workbench Git commit and its LF-normalized SHA-256 matched the source manifest. [Lean reduction](SST/FiniteCore/RadiusReduction.lean) · [Boundary checks](Verification/BoundarySmoke.lean) · [Source pin](Integration/LegacyTrefoilSources.json)

On 2026-12-11, the first certification attempt stopped during kernel replay when `leanchecker` could not read the cached Mathlib module `Mathlib.Algebra.Module.Congruence.Defs`. The file was subsequently readable. A full rerun with `LEAN_NUM_THREADS=4` and `python -B Verification/certify.py --report .lake/certification/t019-retry-online.json` exited with status 0. The kernel replayed 26 modules, the audit covered 204 declarations in 23 families including all 15 T019 declarations, and all 16 Python regressions passed. G7–G9 are `NOT_RUN`.

## T018 helicity-constrained kinetic energy

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The signed boundary check evaluates the kinetic energy `1/2` and helicity `−2` of a helical mode and verifies equality in the magnitude-based bound for curl scale 2. The registered periodic Euler construction proves that every positive kinetic energy occurs at fixed unit helicity on the same unit cell. The T016 application uses a uniform upper curl scale and convergent kinetic energy in addition to the stated profile, framing and degree assumptions. [Helicity bounds](SST/Vorticity/HelicityEnergyBounds.lean) · [Signed boundary case](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t018-online.json` exited with status 0 on Windows. The kernel replayed 25 project modules. The axiom and placeholder audit covered 194 declarations in 23 theorem families, including all 19 registered T018 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T017 Euler kinetic energy

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary check supplies the smooth unforced Euler field `u(t,x) = (t,0,0)` and the pressure per unit mass `p(t,x) = −x₁`. At time 2 on the unit box, Lean verifies the outward energy flux `−2` from the exact energy derivative `2`. This checks the sign and the pressure contribution for a region with a nonzero boundary flux. The conservation proof also verifies cancellation on impermeable walls and periodic faces. [Energy proofs](SST/Vorticity/EulerEnergy.lean) · [Pressure-work check](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t017-online.json` exited with status 0 on Windows. The kernel replayed 24 project modules. The axiom and placeholder audit covered 175 declarations in 22 theorem families, including all 15 registered T017 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T016 finite vortex-link helicity

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary case enumerates the three distinct pairs of a three-index family and checks the signed mutual sum `−62` for supplied circulations `(2, 3, 5)` and linking values `(−1, 2, −3)`. The finite-family proof expands Eulerian helicity, combines the T011 and T015 limits, and uses T012 and T014 for the degree and writhe–twist form. The material theorem assembles T009 and T013 conservation for the same terms. [Finite-link proofs](SST/Vorticity/VortexLinkHelicity.lean) · [Three-component boundary case](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t016-online.json` exited with status 0 on Windows. The kernel replayed 23 project modules. The axiom and placeholder audit covered 160 declarations in 21 families, including all seven registered T016 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T015 single-tube self-helicity

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new signed check sets the circulation to 3 and the reference link to −2 under the realization and framing hypotheses, and obtains the single self contribution −18. Lean proves an inverse-square bound and absolute integrability for bounded spatial density on bounded support. Fubini, atomlessness and T013 then give the finite-width identity and the T015 limit. The classical writhe–twist form uses the identity in the applicable T014 case. [Single-tube proofs](SST/Vorticity/SelfHelicity.lean) · [Signed boundary case](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t015-online.json` exited with status 0 on Windows. The kernel replayed 22 project modules. The axiom and placeholder audit covered 153 declarations in 20 families, including all 17 registered T015 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T014 framed ribbons

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary check evaluates the local twist profile integral at width 3 and cutoff 4, giving `8/5`. T014 also checks the signed equal-label kernel, preservation of self-linking across disjoint widths, the fixed-cutoff off-diagonal limit and the planar identity. The general Călugăreanu–White–Fuller identity uses explicit integrability and local error hypotheses. The roadmap records the remaining Taylor estimate and treatment of the periodic seam. [Ribbon proofs](SST/Vorticity/Ribbon.lean) · [Boundary check](Verification/BoundarySmoke.lean) · [Proof obligations](ROADMAP.md)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t014-online.json` exited with status 0 on Windows. The kernel replayed 21 modules. The axiom and placeholder audit covered 136 declarations in 19 families, including all 11 registered T014 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T013 linking invariance

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary case uses two disjoint unit circles at heights 0 and 1, each transported by the same nonzero constant velocity. Lean checks the material-loop hypotheses and applies T013 between times 0 and 1. The proof registers Gauss integral invariance, the transport of the T012 integer and the T009 and T011 mutual-helicity corollaries. [Moving-circle case](Verification/BoundarySmoke.lean) · [T013 proof](SST/Vorticity/LinkingInvariance.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t013-online.json` exited with status 0 on Windows. The kernel replayed 20 project modules. The axiom and placeholder audit covered 125 declarations in 18 theorem families, including all six T013 theorems. All 16 Python certification regressions passed. G7 independent review, G8 numerical parity and G9 empirical validation are `NOT_RUN`.

## v0.1.1 hardening and current proofs

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t012-online.json` exited with status 0 on Windows. The build used the pinned Lean and Mathlib versions and completed 3002 jobs. Lean's kernel replayed 19 project modules. The axiom and placeholder audit covered 119 declarations across 17 theorem families. It found only allowlisted dependencies and zero proof placeholders. Source verification checked three pinned files, 20 Canon locators, 48 constant locators and seven Workbench locators. All 16 Python certification regressions passed. The JSON report passed validation and reproduced byte for byte when serialized again.

G5 dependency audit execution is `PASS`. The declared canonical route is `TARGET_DEPENDENT`, the independent route is `UNRESOLVED`, and physical closure is `UNRESOLVED`. G7 independent review, G8 numerical parity and G9 empirical validation are `NOT_RUN`.

The Windows bootstrap passed for the T001–T011 baseline, with kernel replay of 15 project modules, an axiom audit of 78 registered declarations and 15 certification regressions. The Linux and Windows CI workflow passed a static `actionlint` 1.7.12 check. Hosted execution on both platforms is `NOT_RUN`.

The current Lean boundary runner passed with warnings treated as errors. It covers the zero Gauss integral for coplanar axes and the finite-core cases for T019–T022 and T025. The T012 area identity applies to the signed Gauss kernel of T011. Its integer conclusion requires oriented sheet data, local change of variables, and almost-everywhere constancy of the signed regular-fiber count. Deriving these conditions or a general area-degree formula for arbitrary disjoint embedded curves remains open in Lean. [Boundary cases](Verification/BoundarySmoke.lean) · [T012 proof](SST/Vorticity/GaussDegree.lean)

## v0.1.0 certification run

On 2026-12-10, `scripts\bootstrap.cmd` and `scripts\certify.cmd` each exited with status 0 on Windows. The bootstrap used the existing pinned Mathlib cache. `scripts\certify.cmd --offline` also passed with remote source verification marked `NOT_RUN`. The Ubuntu workflow passed `actionlint` 1.7.12. Its GitHub-hosted run is `NOT_RUN`.

`lake env leanchecker SST --verbose` returned status 0 after replaying the 11 project modules with Lean's kernel. Isolated failure cases confirmed that the certification checks reject a duplicate theorem ID, an unknown Canon locator, an incorrect source digest, a missing registered theorem, an unimported Lean module, a project axiom and a proof that depends on `sorryAx`.

## Gate results

- **G0 · PASS FOR THE IMPLEMENTED FORMULAS.** `python -B Verification/certify.py` checked the three pinned sources, 20 Canon locators, 48 constant locators and five Workbench locators. The T008 source locators also matched the pinned local Canon with line endings normalized to LF. [Canon mapping](CANON_MAPPING.json) · [Workbench mapping](Integration/WorkbenchMapping.json)
- **G1 · PASS FOR T001 AND ITS T002–T011 LINKS.** The 48-entry inventory assigns seven SI exponents per entry and checks every recorded formula and reduction against them. The circulation product in T002 has SI dimensions `m² s⁻¹`. The quotient in T003 has dimension `s⁻¹`, as declared for the Compton angular frequency. Both powers `(v/c)²` and `(v/c)⁴` have the dimensionless unit of the Swirl Clock rate. T006 checks the conversion between `kg m⁻¹ s⁻²` and `kg m⁻³` in both directions. T007 checks `kg m⁻³` for the horn-density formula and `kg` for the mass-closure formula. T008 checks that the dimensionless scale factors preserve the units of the speed, radius and compensated density. T009 checks `m² s⁻¹` for circulation and `m² s⁻²` for its time derivative, pressure per unit mass and squared speed. T010 checks the helicity balance and flux dimensions. T011 uses the T010 check that total helicity has the SI dimension of circulation squared. Lean proves the dimensional mismatch between the VAM-7 generating expression and the reference density. [Canon constants](SST/Constants/CanonV0836.lean)
- **G2 · PASS.** `lake build` succeeded with `warningAsError = true` on Lean `v4.34.0-rc2` and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- **G3 · PASS.** The SST-Lean sources contain zero proof placeholders.
- **G4 · PASS.** The certification runner audited 15 SST modules and 78 registered declarations. The T009–T011 circulation, helicity and linking declarations use only `propext`, `Classical.choice` and `Quot.sound`. The T008–T010 dimension theorems are axiom-free. [Axiom audit](Verification/AxiomAudit.lean)
- **G5 · TARGET_DEPENDENT / UNRESOLVED.** The canonical reconstruction reaches the measured electron mass through three declared paths. The candidate reconstruction still needs a horn-equivalent density, a speed and a radius with independent provenance. The audit was also exercised with a missing node, a cycle and a graph without a declared target path. [Dependency graph](Integration/ElectronMassDependencies.json)
- **G6 · PASS FOR THE IMPLEMENTED STATEMENTS.** The automated examples cover the Swirl Clock at `v = 0` and `v = ±c`, the endpoint error in the weak-swirl approximation, horn rescaling and counterexamples at `c = 0`. The T002 circulation check used a translated circle of radius 2 and signed tangential speeds `+2` and `−2`, yielding `+8π` and `−8π`. [Automated examples](Verification/BoundarySmoke.lean) · [Circulation proof](SST/Vorticity/Circulation.lean)
- **G7 · NOT_RUN.** Independent review of the statements and proof evidence remains open.
- **G8 · NOT_RUN.** Numerical parity with Workbench evidence remains open.
- **G9 · NOT_RUN.** Physical clock response and a prediction of the electron mass remain open.

`lake env lean --run Verification/ConstantAudit.lean` exported the inventory with source locators, SI exponents, formulas, declared inputs and electron-mass status. The validation checked the two source hashes, the exported locations and the expected statuses for 18 entries spanning direct, inherited, cancelling, external, open and historical routes.

T003 was exercised at `t = 1` with angle `−t²` on a translated circle of radius 3. Lean checked `v_* = −6`, `ω_c = −2`, and the T002 corollary `Γ₀ = −36π` for a field with that constant signed speed around the loop. A nonzero rational instance of the Compton calibration identity also compiled. [Core-frequency proof](SST/Vorticity/CoreFrequency.lean)

T005 was exercised at `c = 5` and `v = −3`, where the clock equals `4/5` and the signed remainder is `−1/50`. At `v = −c`, the approximation error attains `1/2`. Lean also checked the Big-O statement at fixed `c = 5` and both circular substitutions on a radius-two circle with normalized speed `−3/5`. [Weak-swirl proof](SST/SwirlClock/WeakSwirl.lean) · [Circular substitutions](SST/SwirlClock/CircularKinematics.lean)

T006 was exercised in both directions with nonzero `c`, including a negative algebraic input, and with an explicit counterexample to the unrestricted equivalence at `c = 0`. Under the local model at `c = 5`, `v = −3` and `ρ_eff = 10`, Lean obtained `ρ_m = 9/5` and an exact signed error of `−1/5` relative to `ρ_eff (1 − S)`. The absolute error bound was also checked at `ρ_eff = −10`. [Conversion proof](SST/ElectronClosure/HornMass.lean) · [Clock identities](SST/ElectronClosure/SwirlEnergyDensity.lean)

T007 was exercised in both directions at `ρ_horn = 1/2`, `m_e = π`, `v_* = 2`, `r_c = 1` and `c = 2`. Lean also checked the T006 normalization, exact recovery for a nonzero calibrated example, and separate counterexamples for `v_* = 0`, `r_c = 0` and `c = 0`. The provenance audit reproduced the three declared paths to the measured electron mass. [Horn-mass proof](SST/ElectronClosure/HornMass.lean) · [Dependency graph](Integration/ElectronMassDependencies.json)

T008 was exercised with `(ρ_horn, v_*, r_c) = (6, 2, 1)` and `(3, 1, 2)` at `c = 3`. Lean verified the rescaling, equal products and masses, the compensating density and the T007 closure after rescaling. A `c = 0` example yielded equal masses for different products, checking the need for the nonzero condition in the identifiability statement. An initial Lean toolchain file read failed on Windows. The retry and the complete certification run succeeded. [Horn-mass proofs](SST/ElectronClosure/HornMass.lean)

The T009 certification run exited with status 0. Lean checked the zero time derivative, equality of circulation at two times and conservation of the T002 initial value on the material loop. A separate Lean smoke example instantiated the main theorem in Euclidean three-space at times 0 and 1 for a stationary trigonometric loop in a flow at rest. [Kelvin proof](SST/Vorticity/Kelvin.lean)

The T010 certification run exited with status 0. Lean checked the local helicity balance, its integral on a compact region and the flux identity and conservation theorem for a Cartesian box. The audit includes cancellation on a periodic cell and zero outward flux under wall tangency of velocity and vorticity. `lake env leanchecker SST --verbose` replayed all 13 SST modules with exit status 0. A separate Lean smoke example proved the Euler hypotheses for the stationary shear `u = (0, x₁, 1)` at zero pressure, checked helicity density 1 and the three flux components, and applied conservation between times 0 and 1 on a box. [Helicity proof](SST/Vorticity/Helicity.lean)

The T011 certification run exited with status 0. Lean checked positive separation of disjoint compact axes, the signed Gauss kernel, convergence of the off-diagonal interaction, the two ordered Eulerian pairings and the thin-tube limits for mutual and total helicity. It also checked the T002 circle specialization, T009 preservation of the strengths and the passage of T010 conservation to existing limits. The integer linking formula and the self-helicity limits have the hypotheses recorded in the theorem registry. `lake env leanchecker SST --verbose` replayed all 15 SST modules with exit status 0. A separate Lean smoke check evaluated the Gauss kernel at a right-handed coordinate triple as `1/(4π)` and recovered its negative after reversing one tangent. It also checked the factor and sign at `Γ₁ = 2`, `Γ₂ = 3`, `L = −1`, and exercised the convergent zero-interaction case for two separated constant curves. [Gauss limit](SST/Vorticity/FilamentLinking.lean) · [Helicity limit and Euler corollaries](SST/Vorticity/ThinTubeHelicity.lean)
