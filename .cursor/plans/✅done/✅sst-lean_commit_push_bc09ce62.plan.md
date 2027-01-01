---
name: SST-Lean commit push
overview: Commit the current SST-Lean working tree (RC5–RC6.2 source, verification, releases, archives) and push to origin/main, excluding Lake build trees only.
todos:
  - id: stage-safe
    content: Stage all intended paths; confirm .lake and root throwaway zip stay unstaged
    status: completed
  - id: commit
    content: Create commit with style-matching message; verify log
    status: completed
  - id: push
    content: Push main to origin and confirm tracking status
    status: completed
isProject: false
---

# SST-Lean commit + push (no privates)

## Scope

On branch `main` (tracking `origin/main` at `52ef2da1`), stage and commit the current worktree, then `git push origin main`.

**Exclude (heavy builds only):**
- Root [`.lake/`](c:/workspace/projects/SST-Lean/.lake/) — already in [`.gitignore`](c:/workspace/projects/SST-Lean/.gitignore)
- [`EulerBridge/.lake/`](c:/workspace/projects/SST-Lean/EulerBridge/.lake/) — already in [`EulerBridge/.gitignore`](c:/workspace/projects/SST-Lean/EulerBridge/.gitignore)

**Also leave out** root throwaway [`SST-Lean_T001-T053.zip`](c:/workspace/projects/SST-Lean/SST-Lean_T001-T053.zip) (~18 MB outside `.archive/`), per [`.archive/README.md`](c:/workspace/projects/SST-Lean/.archive/README.md) (optional root zips unless asked). Review packs already live under `.archive/` and `Releases/`.

**Include (no private/secret paths found):**
- Modified Lean/docs/verification: `SST.lean`, `SST/FiniteCore/*`, `THEOREM_REGISTRY.json`, `VALIDATION.md`, `ROADMAP.md`, `AGENTS.md`, `ARCHITECTURE.md`, Integration/Verification updates
- New Lean: `SST/FiniteCore/RubanLinking.lean`, `SST/Vorticity/HopfIntegral.lean`
- Release packaging: `Verification/export_rc5.py`, `export_rc6*.py`, `export_release.py`, `release_*.py`, tests, `requirements-release.txt`, `scripts/export_release.*`, [`.gitattributes`](c:/workspace/projects/SST-Lean/.gitattributes)
- Integration docs/schemas/candidates under `Integration/`
- `.archive/` RC5/RC6/RC6.1 packs (+ sidecars) and extracted pack dirs (same pattern as existing RC4)
- `Releases/v0.3.1/` accepted distributions + history JSON
- `Research/EulerReuse/`
- `EulerBridge/` **source only** (~8 files; `.lake` ignored)

## Commit + push steps

1. Re-check `git status` / `git diff` / recent `git log` for message style.
2. Stage explicitly (paths above); verify `git status` shows **no** `.lake` paths staged.
3. Commit with HEREDOC message matching recent style, e.g. subject focused on shipping RC5–RC6.2 formal integrity / Hopf / release packaging on the RC4 baseline; short bullets for main buckets.
4. Verify `git log -1 --format=%B` and clean staged state.
5. `git push -u origin HEAD` to `https://github.com/Swirl-String-Theory/SST-Lean.git` and confirm branch is up to date with `origin/main`.

No force-push, no hook skip, no config changes.