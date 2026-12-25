---
name: Story 0 RC6.2 baseline lock
overview: Preserve post-freeze T038 without destructive revert; create isolated RC6.2 campaign worktree; verify fingerprints; baseline certify; reserve release ids. Block Story 1 until PASS. No GitHub push.
parent: ✅done/✅epic_rc6_3_to_rc6_5_ruban_geometry/✅epic.plan.md
todos:
  - id: inspect-t038
    content: Inspect T038 source/registry delta; hashes; statements; cert status
    status: completed
  - id: preserve-t038
    content: Isolate T038 on branch/worktree/recoverable snapshot (no destructive delete)
    status: completed
  - id: campaign-worktree
    content: Create isolated Ruban campaign worktree from accepted RC6.2 SOURCE
    status: completed
  - id: concurrency-setup
    content: Reserve RC6.3–RC6.5 ids; record parent fingerprints; CAS/conflict notes
    status: completed
  - id: verify-fingerprints
    content: Verify CURRENT_RELEASE + RC6.2 SOURCE/math/dep lock SHAs
    status: completed
  - id: baseline-certify
    content: Fresh Windows (and WSL if available) certify on campaign worktree / clean SOURCE
    status: completed
  - id: before-manifest
    content: Record before-manifest and Story 0 Trace
    status: completed
isProject: true
---

# Story 0 — RC6.2 baseline lock (Amendment A + B)

Parent epic: [epic.plan.md](✅epic.plan.md)

## Goal

1. **Preserve** post-freeze T038 mathematics (676 decls / 233 substantive) without deletion or destructive revert.  
2. Establish a **clean isolated** Ruban campaign workspace from the accepted **RC6.2** SOURCE freeze (675 / 232).  
3. Do **not** include T038 in RC6.3 unless explicitly authorized.  
4. Pass baseline gate before Story 1.

## Authoritative RC6.2 fingerprints

| Field | Value |
|---|---|
| release | `v0.3.1-RC6.2` |
| SOURCE archive SHA-256 | `08883be42fdc52a39e02a8b814ee36a5a10e405415121b945c1ec5cfa76d1c9a` |
| mathematical_sha256 | `19102d2116f311a6680dc3928a3a04f92b62e813d04c14508fd350776867725c` |
| dependency_lock_sha256 | `b053b1b33ee5a5fce54bbf6242effa81e5a5fc1b600c852129434080d8a8f837` |
| declarations | 675 |
| substantive proofs | 232 |

## Amendment A — Preserve T038

Before starting the Ruban campaign:

1. Inspect the exact T038 source and registry delta vs RC6.2 freeze.
2. Preserve all modified, untracked, and associated evidence files.
3. Record source hashes and mathematical statements.
4. Isolate this research contribution in a **separate branch, worktree, or recoverable research snapshot** (e.g. `research/t038-spherical-laplace` or dated snapshot under `.archive/` / sibling worktree). **Do not delete or destructively revert.**
5. Record whether T038 has actually been certified (likely uncertified post-freeze work).
6. Create the **Ruban campaign worktree** from the accepted RC6.2 SOURCE snapshot (extract SOURCE zip or `git worktree` at freeze-matching tree).
7. Do **not** include unrelated T038 in RC6.3 unless explicitly authorized.
8. Preserve T038 for a separately reviewed RouteB research tranche.
9. **No GitHub push.**

## Amendment B — Concurrency setup (start of campaign)

- Use isolated campaign worktree for all Ruban Lean edits.
- Reserve release identifiers early: draft `Integration/ReleaseCandidates/RC6.3.json`, `RC6.4.json`, `RC6.5.json` with parents and recorded parent SOURCE fingerprints (RC6.3 parent = RC6.2).
- At publish time: atomic publication + compare-and-swap / conflict detection on `CURRENT_RELEASE.json`.
- If another scheduled task advances the baseline: do not overwrite silently; preserve both paths and report integration decision.
- Do not change external scheduled tasks without authorization.

## Baseline feature check (§1)

Confirm freeze docs still record: 53 families / 675 / 232 / 76 / 60 modules / 135 Python tests; Win+Linux cert evidence; exact Hopf; native Ruban SL=−6; optional EulerBridge; unified packaging.

## Steps (execution order)

1. [x] Diff main worktree vs RC6.2 freeze → list T038 files.  
2. [x] Preserve T038 (branch/worktree/snapshot) + hash inventory + cert status note.  
3. [x] Create campaign worktree from RC6.2 SOURCE-equivalent freeze math (git worktree + restore freeze files).  
4. [x] Verify SOURCE SHA and `export_release --verify-only Releases\v0.3.1\RC6.2`.  
5. [x] Reserve ReleaseCandidates stubs for RC6.3–RC6.5.  
6. [x] Baseline certify on campaign tree (Windows PASS; WSL NOT_RUN this run).  
7. [x] Record before-manifest of campaign mathematical sources.  
8. [x] Update epic Trace with T038 snapshot path and campaign worktree path.

## Exit criteria

- [x] T038 preserved (recoverable); hashes + statements recorded; cert status recorded  
- [x] Campaign worktree = RC6.2 freeze mathematics (no T038)  
- [x] Fingerprints verified  
- [x] Baseline certify PASS (Windows campaign worktree)  
- [x] Release ids reserved; parent fingerprints recorded  
- [x] Before-manifest stored  
- [x] Story 1 unblocked (Story 0 complete)

## Trace

| Field | Value |
|---|---|
| T038 snapshot path | `SST-Lean/.archive/t038-postfreeze-research-snapshot/` (+ `INVENTORY.json`) |
| T038 branch | `research/t038-spherical-laplace` @ `c725b68f` (local only; no push) |
| T038 certified? | **false** — post-freeze checkout; not in accepted RC6.2 SOURCE certificate |
| T038 delta | `sphericalLaplaceConstantTrace_eq` + modified `BoundaryOperators.lean` / registry / VALIDATION |
| Campaign worktree | `C:/workspace/projects/SST-Lean-RC6-ruban-campaign` (`campaign/rc6-ruban-from-rc62`) |
| Campaign math | 675 decls / 232 substantive; freeze `BoundaryOperators` SHA `afbfd03d…` |
| Before-manifest | `SST-Lean-RC6-ruban-campaign/.lake/certification/rc6.2-baseline-recheck/BEFORE_MANIFEST.json` |
| RC6.2 verify-only | PASS (`SOURCE` SHA `08883be4…`; `CURRENT_RELEASE` = RC6.2) |
| Reserved ids | `Integration/ReleaseCandidates/RC6.{3,4,5}.json` in campaign worktree |
| Baseline evidence | `.lake/certification/rc6.2-baseline-recheck/CERTIFICATE.json` — **PASS** (~154s; 60 modules; 675 decls; 135 tests) |
| Fixture fix | Restored freeze Ruban XYZ + `RubanT023GeometryCertificate.json` after SHA mismatch on first attempt |
| Notes | Story 0 complete; Story 1 may start on campaign worktree. WSL recheck NOT_RUN |
