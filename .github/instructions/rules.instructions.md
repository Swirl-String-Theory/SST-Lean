---
applyTo: '**'
description: Mandatory repository-wide rules from .cursor/rules
---

# Mandatory SST-Lean rules

These rules apply to every file and every task. If a rule conflicts with another
instruction, follow the highest-priority instruction and do not silently deviate
from the repository rules.

## Windows file paths

- Prefer workspace-relative paths when mentioning files.
- If an absolute path is required, use forward slashes, for example
  `C:/workspace/projects/SST-Lean/SST.lean`.
- Do not use backslash Windows paths in markdown links or as the only clickable
  form of a path.
- Put zips and binaries that must be opened outside the editor on the Desktop or
  another normal folder, and instruct the user to open them through Explorer.

## Versioned dotfolders

Keep these folders in Git:

- `.archive/`
- `.cursor/`
- `.github/`
- `.idea/`, while preserving `.idea/.gitignore` exclusions for local-only files

When work changes or creates files in these folders, include them in the commit
that was requested. Do not leave them out merely because they are tooling files.
Do not commit secrets, credentials, Lake build trees (`.lake/packages`,
`.lake/build`, `.olean`, or `.ilean`), or unrelated root throwaway zips.
Use `.archive/README.md` for archive-policy guidance.

## Plans

- Store plans for this repository in `.cursor/plans/`.
- During execution, plans may only be updated for progress:
  - mark frontmatter todos `in_progress` or `completed`;
  - check off completed steps;
  - record verify, CI, and build results once run;
  - fill in Trace links between the plan, PR, and commit.
- Do not rewrite plan scope or implementation steps unless the user asks.
- For large work, use an Epic-Plan plus separate story plans in
  `.cursor/plans/`. Execute one story at a time and run its relevant gate before
  marking it complete, committing it, or starting the next story.
- When implementing an attached plan, implement the plan as specified. Use the
  plan's existing todos; mark them `in_progress` and then `completed` without
  recreating them.

## Git safety

- Never run `git reset --hard`, force push, branch overwrite, or another
  destructive rewrite unless the user explicitly asks.
- Never update Git configuration unless the user explicitly asks.
- Never skip hooks or signing unless the user explicitly asks.
- Never force-push `main` or `master`; warn the user if requested.
- Do not amend commits unless every amend condition is met.
- Do not push to a remote unless the user explicitly asks.
- Do not use interactive Git flags.

### YES token

Before an irreversible Git action, the user must type the literal token `YES`
in that turn. Casual approval such as "ok", "go", "doe maar", or "lgtm" is not
approval.

For a destructive action, give a short proposal and risk assessment, then wait
for `YES` before executing.

## Commits

- Create a commit only when the user explicitly requests it.
- Before committing, run `git status`, `git diff`, and `git log` and inspect the
  results in parallel.
- Read and apply the target repository's `.cursor/rules/git-commits.mdc` if it
  exists. Otherwise follow the repository's short English subject and optional
  bullet format. Keep JIRA keys out of the commit-message text when a hook adds
  them.
- Higher-priority instructions may require a `Co-authored-by` trailer.
- Stage the intended files, commit without skipped hooks, and verify both
  `git status` and `git log -1 --format=%B`.

## Pull requests

- Use `gh` for GitHub operations.
- Gather status, diff, and log before creating or updating a PR.
- Analyze every commit in the PR.
- Push with `-u` only when the user explicitly requests a push or PR creation
  requires it.
- Use a Summary and Test plan for PR descriptions.

## Communication

- Use clear, complete sentences with length proportional to the task.
- Use the `startLine:endLine:filepath` citation format for code citations.
- Use markdown links for paths and URLs.
- Avoid engagement baiting at the end of responses.
- Use bold sparingly; lead with the outcome and keep supporting detail concise.

## CI and tests

- Before marking work done or ready for PR, run the target repository's available
  lint, test, build, or CI gate.
- Never claim a gate is green without command output.
- For plans and stories, run available tests before starting and ensure tests still
  pass before finishing.
- After each story in large work, run that story's CI, lint, test, or build gate
  before committing or starting the next story.
- For new code, build tests for nearly every created function. Fix production code
  before changing tests when an unexpected test failure exposes a production bug.

## SST-Lean project requirements

- Keep `SST.lean` as the library entry point and import every production module
  under `SST/` through it.
- Keep verification runners under `Verification/`.
- Use the pinned Lean and Mathlib versions.
- Give every new statement family a stable `SST_T…` ID in
  `THEOREM_REGISTRY.json`, with exact Lean names, scope, Canon locators, and
  application assumptions.
- Express model assumptions as explicit hypotheses and follow `AXIOMS.md`.
- Use the pinned physical names and provenance for `rho_sub`, `rho_eff`,
  `rho_horn`, and legacy `rho_ref`.
- Run `python -B Verification/certify.py` or `scripts/certify.cmd` after changes.