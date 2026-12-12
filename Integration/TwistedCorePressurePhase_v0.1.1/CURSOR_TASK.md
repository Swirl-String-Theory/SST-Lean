# Cursor Agent task — SST-Lean: Coupled Twisted-Core & Pressure-Phase Closure integration

Use the current SST-Lean checkout as authoritative. The last audited baseline was v0.2.0, T001–T037, 333 declarations; inspect the actual current registry, existing Phase A hardening/Phase B changes, AGENTS.md and certification contract before changes. Do not overwrite or reset user changes. Preserve all existing valid IDs including reserved T038–T045. Work on a new local branch only if compatible with the user's repository policy; never push automatically.

Read this package's README.md, FALSIFIER_SPEC.md, PROVENANCE.md, ACCEPTANCE_CRITERIA.json, VALIDATION.md, lean/PROOF_OBLIGATIONS.md, campaign.json, vendor/SOURCES.json, `outputs/cpu_smoke/status.json`, `outputs/cpu_bem_refine/status.json`, `outputs/gpu_parity.json`, and the numeric evidence. Inspect `coupled.py` and B007/B001 original vendor source. The historical incomplete/failed runs are not promotable. Verify SHA-256 manifest and each run's source/output hashes. Copy only compact provenance, specification and evidence references into SST-Lean Integration; do not copy huge solver artifacts or introduce numerical data as proof axioms.

## Tranche A: implement only substantive finite-dimensional or algebraic proofs

Allocate free IDs after T045 (proposed T046–T052, adjust if occupied, never silently renumber). Add a dedicated `SST/FiniteCore/TwistClosure/` namespace or reuse existing modules when appropriate. Candidate families:

T046 fixed-chart affine twist energy: prove quadratic expansion, even term nonnegative, odd term, norm-preserving mirror identity; include finite-box assumptions. H quadratic, do not assume helicity linear. Reuse existing T014–T016 for physical framing.
T047 circular tube frame invariance: set equality under angular shift; distinguish chart/frame change from a physical state. Operator invariance only by explicit unitary/conjugacy hypothesis.
T048 finite SPD Schur complement quotient: derive inverse compression and generalized spectrum equivalence; do not merely assume the identity. If abstract eigen theory unavailable prove substantive block identities and record residual obligation. Exact permutation covariance separate from numeric clipping.
T049 flux and closed-form local identities: prove derivative/flux normalization within chart and Cartesian smooth-axis cancellation if supported. Full embedded chart and global closed two-form proof remain open unless actually constructed. Reuse B007 specialized reach proof only for its analytic torus, not Gilbert or Ruban.
T050 even/odd and mirror symmetry of pressure and helicity; derive pressure Poisson source under incompressible Euler using explicit calculus assumptions. Do not claim full pressure-phase Hessian.
T051 B001 spherical affine-sector and oscillator half-budget conditional results; connect existing T043 proof obligations without promoting N_RT. Keep physical mode counting, volume normalization and same-energy bridge separate. No duplicate theorem definitions.
T052 GP longitudinal-gradient parity; proof for identical admissible set, energy even in k, infimum even, conditional derivative identity. k is NOT physical vortex twist q. w_perp=1 remains open.

If a family cannot be proved in the available Mathlib, register a real proof obligation (no fake proved theorem, no `True := trivial`, no restating premise, no `sorry/admit`, no new axioms). Work within bounded tranche: prioritize T046, T047 and finite matrix T048; specify others if blocked. No actual Phase B q_-2/heat kernel implementation or promotion.

## Dependency and evidence

Add a versioned twist-route contract (e.g. Integration/TwistedCorePressurePhaseDependencies.json and route contract using existing schema). Distinguish frame-only, Euler q, B001 sector modes, GP k, finite-box energy, pressure source, physical phase Hessian, spectral normalizer, empirical comparison. Preserve both G5 mass and alpha audits; provenance not inferred from absence of a path. Empirical alpha never used to choose q, k, profile, geometry, regularization, resolution, normalizer or sign. B001 historical numerical alpha is archived diagnostic only; not a new output.

Record formal proof status, applicability, provenance and numerical/empirical status independently; G0–G6 scoped, G7–G9 NOT_RUN unless actually executed. Physical G9 BLOCKED_NO_OBSERVABLE_MAP, no alpha/N_RT/Electron Closure promotion. Record old B004 v18 b=3 selection, canonical b=2 subleading only. Record legacy BEM G2 FAIL and new regularized discrete G2 PASS_DIAGNOSTIC_ONLY, never erase prior failure. Original Ruban BLOCKED absent exact SHA; no certified continuum reach. GP proxy not physical w_perp(q). XPU and CUDA unavailable in supplied outputs.

## Certification

Use existing pinned Lean/Mathlib toolchain, `lake build`, existing `Verification/certify.py` CLI (inspect it first), full axiom audit and kernel replay, all existing regressions plus negative tests for cross-route promotion, missing hashes, alpha contamination and k=q alias. Include new declarations in THEOREM_REGISTRY.json, Canon mappings only where justified, architecture, provenance, roadmap and validation. Export machine-readable `.lake/certification/twist-closure-integration.json` with source hashes, actual counts, proof obligations, axiom dependencies and gate decisions. No claim kernel verified if not executed. Stop for review after this tranche; do not implement a speculative physical bridge or start unrestricted Phase B. Do not push. Return diff, test commands, actual results and blockers.
