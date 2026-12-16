---
name: Story 6 ITG to RC8 Source Scope
overview: Resolve the transition from the certified ITG research snapshot to the authorized RC8 source scope without rewriting
  RC7.
todos:
- id: review-overlay
  content: Verify exact checkpoint A source and evidence
  status: completed
- id: select-scope
  content: Obtain explicit KEEP_VERIFIED or ISOLATE_ITG decision
  status: completed
- id: rc8-execute
  content: Obtain RC8 implementation authorization and record actual parent/overlay fingerprints
  status: completed
isProject: true
---

# Story 6 — Scope and execution gate

Parent: [✅epic.plan.md](✅epic.plan.md). Stop after checkpoint A; do not infer RC8 implementation authorization from plan consolidation.

## Owner decision (2026-12-16)

- **`KEEP_VERIFIED`** — retain the exact Checkpoint A source-bound, kernel-verified ITG overlay in the RC8 candidate.
- **`RC8 EXECUTE`** — Stories 7–11 authorized after combined RC7+ITG certification.
- Ledger: [`Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json`](../../../Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json)
- Prior research record updated: [`ITG_POST_RC7_EXECUTE.json`](../../../Integration/Decisions/ITG_POST_RC7_EXECUTE.json) (`rc8_source_inclusion_decision=KEEP_VERIFIED`)
- Story ledger: [`Integration/RC8_Story6.md`](../../../Integration/RC8_Story6.md)

## Checkpoint A verification (executed)

Evidence: `.lake/release-runs/rc8-story5-itg-overlay-20261216/`

- [x] Receipt / seal digests match
- [x] Windows + Linux certificates `execution_status=PASS` and SHA-256 match receipt
- [x] Parent SOURCE fingerprint `7a72bc8d…` and overlay fingerprint `7669798d…` recorded
- [x] Registry delta / formal integrity: 1,471 declarations, 59 IDs, 0 UNCLASSIFIED; T054–T059 kernel-checked
- [x] Axiom allowlist path recorded; G0–G4/G6 PASS; G5 audits executed; G7–G9/GPU `NOT_RUN`
- [x] Live Lean mathematical files bound in Checkpoint A inventory: **0 hash mismatches** (registry/docs extras expected)

## Proposed default for a single repository

**KEEP_VERIFIED** is recommended, not pre-authorized by this plan. Retain the sound, source-bound ITG proof subset in the later RC8 candidate after explicit owner decision. RC8 parent remains immutable RC7; record a second exact ITG overlay fingerprint and authorized delta. Require new combined-source certification. Unfinished definitions or open research obligations are not equivalent to verified proof endpoints; exclude uncompiled WIP, preserve its research snapshot. RC8 acceptance is based on its own P0/A/B/N gates, not on completion of all T054–T060.

Alternative **ISOLATE_ITG**: retain the separately hashed ITG overlay; use a clean RC7 source scope for RC8, in the same Git repository if practical. Before any restore or staging action, preserve all ITG/unrelated edits and verify the snapshot. No destructive reset, checkout overwrite, stash loss or automatic commit. If exact separation cannot be established, stop. A directory label alone is insufficient; verify imports, registry, verification inventory and source fingerprint.

For both paths:
- Reconcile the old ITG PLAN_ONLY record with the authorized post-RC7 research (historical record preserved).
- Check the actual series pointer: input RC8 plan reports RC6.5.2 still CURRENT; RC7 archive is the mathematical parent. Do not advance it without actual release-policy approval.
- Record scope decision, specific retained endpoint names and hashes, excluded WIP, actual baseline counts, and explicit RC8 EXECUTE authorization. No automatic release allocation.
- If ITG is PARTIAL but its retained subset is sound and newly certified, this does not preclude an independently authorized RC8 campaign. If certification failed, do not treat the subset as certified.

## Acceptance

- [x] Actual source/evidence match for Checkpoint A certificates and receipt
- [x] Scope decision recorded (`KEEP_VERIFIED`)
- [x] Explicit RC8 EXECUTE recorded
- [x] Combined RC7+ITG full certification PASS before Story 7 math
- No unexplained competing certification snapshot edits

## Trace

| Field | Value |
|---|---|
| Decision | `KEEP_VERIFIED` + `RC8 EXECUTE` |
| Decision ledger | `Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json` |
| Checkpoint A receipt | `a8cbe9645f0c5278e8b316186b1b9d7b389a81530ad78db444bdb2d46258801c` |
| Overlay fingerprint | `7669798d3f4781853c10ac46ac5afa63ced4bf1a2f646ad9f9ace94e7a4ac636` |
| Parent fingerprint | `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303` |
| Combined cert | PASS — `.lake/release-runs/rc8-story6-keep-verified-20261216/windows/CERTIFICATE.json` (`39ce661aaa7fac5004ef01d6c9aa9a42a6b93493ca5061a3f12a5c8719c45f00`) |
