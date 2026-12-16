---
name: Story 0 ITG Handoff Intake Unlock
overview: Intake the RC7 ITG research handoff, unlock the PLAN_ONLY decision for authorized T054–T060 development, correct the truncated T054 hash, and confirm live sources via recovery dry-run without blind apply.
todos:
  - id: extract-handoff
    content: Extract handoff zip outside the worktree; verify SHA256SUMS
    status: completed
  - id: unlock-decision
    content: Update ITG_PLAN_ONLY / Story6 / complementary ledger to AUTHORIZED research on RC7
    status: completed
  - id: fix-t054-hash
    content: Correct recover_verified_overlays expected T054 LF SHA-256 to the historical verified 64-char hash
    status: completed
  - id: recovery-dry-run
    content: Run recovery dry-run against live repo; confirm T036 exact + T054 present; no --apply
    status: completed
isProject: true
---

# Story 0 — Handoff intake and decision unlock

Parent: [✅epic.plan.md](✅epic.plan.md). Unified source-scope and authorization rules are normative.

## Goal

Make the handoff operable in this Git worktree and replace the locked `PLAN_ONLY` gate with an explicit **authorized ITG research** decision bound to immutable RC7. Do not modify production Lean mathematics in this story.

## Steps

1. Extract `SST-Lean_RC7_ITG_RESEARCH_HANDOFF_PARTIAL.zip` **outside** the repo (e.g. Downloads / temp). Verify `SHA256SUMS.txt`.
2. Copy handoff Integration artifacts into repo Integration as research ledgers (ProofSpec, PROOF_OBLIGATIONS, BASELINE_IDENTITY, T054_HISTORICAL_RECEIPT) without claiming new certification.
3. Unlock decisions:
   - [`Integration/Decisions/ITG_PLAN_ONLY.json`](../../../Integration/Decisions/ITG_PLAN_ONLY.json) → authorized development on RC7 baseline; keep `RELEASE_QUALIFIED: false`
   - Update [`Integration/RC7_Story6.json`](../../../Integration/RC7_Story6.json), complementary ledger, [`ITG_ResearchLedger.md`](../../../Integration/ITG_ResearchLedger.md)
   - Record ITG authorization now; later inclusion in RC8 requires Story 6 explicit source-scope decision. Historical PLAN_ONLY remains true for the frozen RC7 release, not for current authorized ITG.
4. Import / adapt `Verification/recover_verified_overlays.py` + tests; set expected hashes to:
   - T036 `RubanTwistedRibbon.lean` = `d1b2cccc3c6dfcdf0a54687e688506afb59646a7f77d44393dc7e64c84506859`
   - T054 `RubanIntrinsicTwist.lean` = historical verified LF `da6109c816c8b9366c49bc5c21a7d10d18fa26736746039a77055f9162f20bb9`
5. Dry-run recovery (`--repo .`, no `--apply`). The submitted ITG plan reports both files already live. Recompute LF hashes, verify against the original historical SOURCE_OVERLAY.json and certificate, and compare the actual declaration/import/registry delta against frozen RC7. Do not apply an overlay when the exact sources and registry are already present. If bytes are absent, recover exact source or reconstruct a new proof with new provenance; never substitute a guessed digest. Run a fresh full RC7-parent integration certification before generalizing T054. If recovery is blocked, preserve evidence and continue only independent authorized blocks.

## Verify

- [x] Handoff checksums match
- [x] Decision JSON shows authorized ITG research; historical RC7 archives untouched
- [x] Recovery dry-run reports both exact sources; four recovery unit tests PASS; new integration kernel/registry/axiom results recorded separately from the historical RC6.5.2 PASS
- [x] No unnecessary Lean math diff; verify that both endpoints and their required imports/registry entries exist and no RC7 declarations were lost

## Trace

| Field | Value |
|---|---|
| Commit | `3872e5fb` (intake checkout) |
| Evidence | `Integration/RC8_Story0_Intake.md` · `.lake/release-runs/rc8-story0-20261215/windows-retry/CERTIFICATE.json` · `Integration/Decisions/ITG_POST_RC7_EXECUTE.json` |
