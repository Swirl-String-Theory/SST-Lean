# RC7 changelog (working notes)

Series: `v0.3.1-RC7` — Concrete Finite-Core Ruban Vorticity Realization  
Parent baseline: `v0.3.1-RC6.5.2`  
Scientific status: `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED: false`

Frozen RC6.* release sidecars under `Releases/v0.3.1/RC6.*/CHANGELOG.md` are
historical packaging texts and are **not** rewritten.

## RC7-P0 — Final RC6 campaign reconciliation (2026-12-15)

- Verified RC6.5.2 COMPLETE / SOURCE / certified fingerprint against the
  independent-review brief (hashes match).
- Completed Story 4 campaign summary through accepted RC6.5.2 endpoints
  (`Integration/RC6_3_5_CampaignSummary.md`).
- Added per-release reports for RC6.5.1 and RC6.5.2.
- Advanced `CURRENT_RELEASE` / `RELEASE_HISTORY` to `v0.3.1-RC6.5.2` as the
  working mathematical baseline.
- Initially recorded Route B keep/strip as a publication blocker (no fabricated
  KEEP at that moment).
- Opened RC7 epic under `.cursor/plans/✅epic_rc7_finite_core_ruban_vorticity/`.

## Route B KEEP authorization (2026-12-15)

- Explicit project-owner KEEP for T038–T040 extras already in RC6.5.2 SOURCE.
- Decision: `Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json`
- Provenance: `Integration/RouteB_IntegrationProvenance.md`
- Publication blocker **RESOLVED**; no new mathematical release created solely
  for this administrative record; include the decision in the next certified export.
- No Route B expansion; mathematics unchanged; G5/G7–G9/physical closure unchanged.

## RC7-P1 — Geometric covariance (ACCEPTED 2026-12-15)

In `SST/FiniteCore/RubanTubularCovariance.lean`:

- Defined `rubanCoordRotation` (`G_χ`) and `rubanTubularMapRotated` (`Φ_χ`)
- Proved `Φ_χ ∘ G_χ = Φ` (incl. angular / equal-arclength **map** identities)
- Defined `DG_χ` coefficient matrix / CLM including `χ'` terms; matrix `det = 1`
- Proved `G_{-χ} ∘ G_χ = id = G_χ ∘ G_{-χ}` and `Φ_χ = Φ ∘ G_{-χ}`
- Proved `ContDiff` of `G_χ` when `χ` is ContDiff
- Scalar `U`/`V` Fréchet formulas; `HasFDerivAt G_χ` / `G_{-χ}` = CLM
- Volume bridge; chain rule `D(Φ_χ)(G_χ p) ∘ DG_χ p = D(Φ) p`
- Angular and equal-arclength **differential** covariance
- Arclength ContDiff witness reused from certified
  `rubanArclengthWindingPhase_contDiff` (not a P2 dependency)

Proof ledger: `Integration/RC7_Story1.json`  
Axiom audit (arclength endpoint): `propext`, `Classical.choice`, `Quot.sound` only.

## Plan audit (2026-12-15)

Revised epic + Stories 0–6: KEEP reconciled; P1/P2 specs strengthened; Stories 3–5
created; Story 6 ITG restored as PLAN_ONLY post-freeze research (no blind patch).

## RC7-P2 — Equal-arclength numerical phase (2026-12-15)

In `Verification/rc65_ruban_tubular_numerical.py`:

- Replaced incorrect proxy `chi_arc = m·t·(σ/mean_σ)` with the normalized
  integral phase `χ_arc(t) = 2π m · ∫₀ᵗ σ / ∫₀^{2π} σ`
- Strengthened checks: endpoint increment, periodic continuation (incl. negative),
  periodic frames, phase derivative vs density, inverse FD, seam/axis
- Retained the eleven prior numerical gates; all pass
- Unit tests: `Verification/test_rc65_arclength_phase.py`

P2 is numerical only; analytic ContDiff was already certified in RC6.5.2.

## RC7-V0–V2 — Geometry, smooth profile, parameter flux (ACCEPTED 2026-12-15)

Modules:

- `SST/FiniteCore/RubanFiniteCoreGeometry.lean` — certified tube + `0 < aStar < a`;
  deprecated `chartCertified` adapter explicitly not an RC7 witness
- `SST/FiniteCore/RubanFiniteCoreProfile.lean` — `ρ = expNegInvGlue(1−ξ)`,
  `Z > 0`, `F(1)−F(0)=1`, `G(ξ)=Γ/(π aStar²)·F'(ξ)`, ContDiff through the axis
- `SST/FiniteCore/RubanFiniteCoreFlux.lean` — `W=G(ξ)(1,−χ'v,χ'u)` with actual
  `div_p W = 0` (native / angular / equal-arclength)

Proof ledger: `Integration/RC7_Story3.json`  
Axiom audit (`div_p_eq_zero`): `propext`, `Classical.choice`, `Quot.sound` only.  
Registry: declarations under `SST_T036` (no new family).

## RC7-V3–V5 — Piola, global extension, exact flux (ACCEPTED 2026-12-15)

Modules:

- `SST/FiniteCore/RubanFiniteCorePiola.lean` — local Piola
  `(div_x ω)(Φ p) = (div_p W)(p)/J(p)` for arbitrary ContDiff `W`, then
  specialize with Story-3 `div_p W = 0`
- `SST/FiniteCore/RubanFiniteCoreExtension.lean` — global
  `rubanFiniteCoreOmegaGlobal` with ContDiff on `EulerSpace3`, compact support
  via `aStar < a`, global `div_x = 0`
- `SST/FiniteCore/RubanFiniteCoreCirculation.lean` — `⟨ω, T⟩ = G` and explicit
  polar disk integral `= Γ` with section independence and Γ sign controls

Proof ledger: `Integration/RC7_Story4.json`  
Axiom audit (Piola / global div / circulation): `propext`, `Classical.choice`,
`Quot.sound` only. Registry under `SST_T036`.

Numerical smoke: `Verification/test_rc7_circulation_integral.py`.

## RC7 Story 5 — V6–V7 proof endpoints

The normalized finite-core parameter field gives the transverse winding
equations in the increasing longitudinal coordinate. The explicit phase path
preserves the radius and maps to a curve tangent to the existing Piola field.
Zero circulation gives zero parameter and spatial fields.

Closed phase paths match both ribbon conventions. Disjoint radius and phase
homotopies connect them to the older safe-width evaluation using the
certified reach domain. The passive phase change preserves the spatial
Piola field and gives the actual relative, frame and physical linking values.
[Story 5 proof ledger](RC7_Story5.json)

The independent V8 CPU suite records reconstruction, finite-difference
divergence, flux, rotation, phase and scaling errors. Source certification
and archive isolation are recorded in the RC7 acceptance evidence.

## RC7 Story 6 — ITG research ledger (PLAN_ONLY 2026-12-15)

Locked the complementary ITG research ledger without executing ITG Lean,
registry allocation, or torus-gyro tests:

- Policy: `Integration/Decisions/ITG_PLAN_ONLY.json`
- Complementary ledger: `Integration/RC7_ITG_ComplementaryLedger.json`
- Human spec (tranche split, `q ∣ ℓ·m`, scientific obligations):
  `Integration/ITG_ResearchLedger.md`
- Story ledger: `Integration/RC7_Story6.json`

`SST-Lean_v0.3.1-RC7_RESEARCH_PATCH.zip` remains `UNVERIFIED_RESEARCH_PATCH`
(parent RC6.2; SHA-256 `2C9FE24C…11CA94`); overlay paths are absent from the
live tree. ITG-1A/1B/1C and ITG-2 restored; T055 not bundled into 1A.
Future work requires explicit `EXECUTE_TRANCHE` after RC7 freeze/cert/export.
