---
trigger: always_on
description: Keep .archive .cursor .github .idea versioned in SST-Lean
---

# Versioned project dotfolders

In **SST-Lean**, these folders are first-class and must stay in git:

- `.archive/` — review/share packs + README
- `.cursor/` — plans, rules, workspace files
- `.github/` — CI / GitHub config
- `.idea/` — IDE project files (honor `.idea/.gitignore` for local-only IDE junk)

## When committing

If any of these folders changed (or are still untracked after related work), **stage and include them** in the commit the user asked for. Do not silently leave them out as "local tooling".

## Exceptions

Still exclude true secrets, credentials, and heavy Lake build trees (`.lake/packages`, `.lake/build`, compiled `.olean` / `.ilean`). Root throwaway zips outside `.archive/` are optional unless the user asks.

## Docs

See [`.archive/README.md`](../../.archive/README.md) for archive policy and slim review-pack guidance.
