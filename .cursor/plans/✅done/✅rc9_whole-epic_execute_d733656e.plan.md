---
name: RC9 whole-epic EXECUTE
overview: Broaden RC9 owner authorization from Story 01-only to the full epic continuum, so agents run stories sequentially without owner pauses, and after each completed story create a git commit summarizing that story.
todos:
  - id: amend-rc9-decision
    content: Amend RC9_EXECUTE.json to whole-epic scope + sequential no-pause + commit-per-story; keep push/Canon/release exclusions
    status: completed
  - id: sync-epic-story20-story00
    content: Update epic.plan.md, story20 Trace/outcomes, and story00 stale PLAN_ONLY line to match whole-epic EXECUTE
    status: completed
  - id: align-plans-rule
    content: "Update SST-Lean and global plans.mdc: whole-epic EXECUTE means continue stories; commit after each; pause only on real blockers"
    status: completed
  - id: verify-docs-consistency
    content: Grep RC9 plans/decision for leftover Story-01-only / separate-authorization wording and fix
    status: completed
isProject: false
---

# RC9 whole-epic EXECUTE + commit per story

## Problem

[`Integration/Decisions/RC9_EXECUTE.json`](Integration/Decisions/RC9_EXECUTE.json) only authorizes `story01` and excludes Story 02+. The epic overview and Story 20 Trace repeat “later tranches need separate authorization.” Agents therefore correctly stop after each story and ask for a new decision.

## Decision (owner)

- **Authorize the whole RC9 epic** (Stories 00–20 continuum / T054–T080 research contracts as written).
- **No owner pause between stories** for “may I continue?”
- **After each completed story: one git commit** with a short English subject + bullets summarizing that story (still follow [`git-safety-pr`](.cursor/rules/git-safety-pr.mdc): no force, no push unless separately asked; JIRA via hook if present).
- **Still stop and ask** only on real blockers: failing certify/CI gate, missing fingerprints that invent PASS, Canon pin change, release allocation / CURRENT advance, push/publish, or a story that explicitly requires a new scientific policy choice not already in the epic.

Standing exclusions remain: no silent Canon rewrite, no push, no Zenodo, no `RELEASE_QUALIFIED` promotion from this authorization alone.

## Changes

### 1. Decision record

Update [`Integration/Decisions/RC9_EXECUTE.json`](Integration/Decisions/RC9_EXECUTE.json) (or add a superseding sibling `RC9_EXECUTE_EPIC.json` and point Trace at it — prefer **update in place** with a clear `supersedes` / `amendment` note so one file stays authoritative):

- `authorized_scope`: entire epic `epic_rc9_electron_closure` (stories 00–20)
- `authorized_story`: replace single-story field with `authorized_stories: "all"` / list, or `authorized_through: "story19"` plus completed gate story20
- `execution_policy`: sequential one-story-at-a-time **without** owner re-approval between stories
- `git_policy`: commit after each story acceptance; push still excluded
- Rewrite `excluded` so “Story 02 and later” is removed; keep push, Canon, release allocation, publication
- Refresh `decision_context` / date to this owner amendment (whole-epic + per-story commit)

### 2. Epic + Story 20 text

Update [`epic.plan.md`](.cursor/plans/epic_rc9_electron_closure/epic.plan.md):

- Overview/Status/Trace: whole-epic EXECUTE; remove “later tranches require separate authorization”
- Locked decisions / EXECUTE row: point at amended decision; state commit-per-story standing auth
- Keep scientific status `EXPLORATORY / NOT CERTIFIED` and `RELEASE_QUALIFIED=false`

Update [`✅story20_rc9_execute_gate.plan.md`](.cursor/plans/epic_rc9_electron_closure/✅story20_rc9_execute_gate.plan.md) Trace/decision outcomes:

- RC9 EXECUTE = whole epic continuum; sequential stories; commit after each; no inter-story owner gate
- Registry: stories that allocate may write under this epic auth when the story acceptance requires it; still no duplicate families / still express assumptions explicitly

Fix stale line in [`story00_rc9_intake_preservation.plan.md`](.cursor/plans/epic_rc9_electron_closure/story00_rc9_intake_preservation.plan.md) (“PLAN_ONLY until Story 20”) so it matches whole-epic EXECUTE (Story 00 remains executable intake if still pending).

### 3. Agent rule alignment (SST-Lean + global plans rule)

In [`.cursor/rules/plans.mdc`](.cursor/rules/plans.mdc) and the matching user global rule: for an epic whose decision JSON grants **whole-epic EXECUTE**, do not stop for owner re-approval between stories; after each story verify gate → plan checkoffs/`✅` rename → **commit story summary** → continue next pending story. Keep pause only for the real blockers listed above.

### 4. Resume order after amendment

Once the decision/docs are updated (and that hygiene change itself committed if you ask), next execution chat should:

1. Finish any incomplete earlier story (Story 00 still pending in the epic index while 01/20 are done)
2. Then Story 02 → … in index order
3. After each: certify/tests as the story requires → plan hygiene → commit → next

This plan only **amends authorization and docs**; it does not itself run Stories 00/02+.

## Out of scope

- Running remaining RC9 stories in this amendment commit
- Push to remote
- Advancing `CURRENT_RELEASE` / release packaging
- Changing scientific PASS claims
