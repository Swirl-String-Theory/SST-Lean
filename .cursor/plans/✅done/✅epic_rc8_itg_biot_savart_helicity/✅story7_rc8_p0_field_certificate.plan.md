---
name: Story 7 RC8 P0 Field Certificate
overview: Close RC7 interface and actual volume/measure adapters.
todos:
- id: cert
  content: Package actual global field and concrete phases
  status: completed
- id: adapters
  content: Prove divergence, polar and volume adapters
  status: completed
- id: ibp
  content: Prove needed weak IBP identity if used
  status: completed
- id: audit
  content: Check actual Lean endpoints and dependencies
  status: completed
isProject: true
---

Parent: [✅epic.plan.md](✅epic.plan.md). Start only after Story 6.

## P0 — RC7 interface closure (field certificate)

**Goal:** Convenient actual global finite-core certificate packaging existing mathematics; adapters only; no duplicate div/curl theory.

**Candidate module:** `SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean` (plus small adapter lemmas in Extension/Piola/Circulation as needed).

**Certificate contents (all discharged, not assumed):**

1. [x] `ContDiff ℝ ∞` of `rubanFiniteCoreOmegaGlobal`
2. [x] `HasCompactSupport`
3. [x] Actual global `rubanFiniteCore_div_x … = 0`
4. [x] Exact normalized cross-sectional flux `= Γ`
5. [x] Actual admissible geometry (`RubanFiniteCoreGeometry`)
6. [x] Exact phase hypotheses for native / angular / equal-arclength χ, including **proved** `Function.Periodic (deriv χ) (2π)` for each concrete phase
7. [x] Auto-discharge of `hChiDiv` via `rubanFiniteCore_div_p_eq_zero` + `rubanFiniteCore_div_p_eq_param_div`

**Adapters:**

- [x] Equality / transport between `rubanFiniteCore_div_x` and `Helicity.div` (same Cartesian convention; no second divergence calculus)
- [x] Polar change-of-variables adapter (preserve distinction: polar for disk area with Jacobian `r`; Cartesian `(u,v)` native elsewhere)
- [x] Determinant–volume coordinate adapter for subsequent spatial integrals (reuse `rubanTubularMap_fderiv_det_eq` / `rubanFiniteCoreJ`)
- [x] If potential theory needs it: integration-by-parts against compactly supported smooth test functions for the classical/distributional pairing (upgrade the status note only as far as IBP requires; do not invent a full current theory) — **status note only** (`rubanFiniteCoreFieldCertificateIBPNote`)

**Docs/registry:** Correct stale CURRENT/VALIDATION path wording (`_review_RC7` → authoritative [`Releases/v0.3.1/RC7/`](../../../Releases/v0.3.1/RC7/)) and release descriptions where they still imply helicity or Biot–Savart closure.

**Complexity:** Medium. **Blockers:** none mathematical if limited to packaging + adapters; IBP is optional stretch inside P0.

Do not change series pointers as documentation hygiene. Distinguish active source from historical release. The IBP lemma becomes mandatory if chosen Story A proof uses it. No general manifold integration assumed.

## Acceptance

- [x] Module `SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean` builds without sorry/admit/custom axioms
- [x] `SST.lean` imports the module after Circulation
- [x] New decls registered under `SST_T036` (no new family)
- [x] Ledger `Integration/RC8_Story7.md`
- [x] Full certify evidence under `.lake/release-runs/rc8-story7-p0-20261216/windows/` (PASS)

## Trace

| Item | Value |
|---|---|
| Story plan | `.cursor/plans/epic_rc8/story7_rc8_p0_field_certificate.plan.md` |
| Ledger | `Integration/RC8_Story7.md` |
| Module | `SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean` |
| Registry family | `SST_T036` (extended; no new ID) |
| Focused build | `lake env lean SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean` PASS (2026-12-16) |
| Commit | none (owner: no commit this turn) |
| Certify | PASS · report SHA-256 `f9704c1820a940710b3f98038f8e19f188d7349c360d0dcff25ae243908f595e` · `LEAN_NUM_THREADS=4` |
