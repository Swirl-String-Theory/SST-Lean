---
name: Story 11 RC8 Release Certification
overview: Freeze and certify the final authorized source scope, only with explicit release allocation approval.
todos:
  - id: scope
    content: Verify source parent and approved ITG overlay if any
    status: completed
  - id: freeze
    content: Freeze exact candidate and verify reverse coverage
    status: completed
  - id: cert
    content: Run full platform certs and independent regressions
    status: completed
  - id: export
    content: Export and verify five archives and isolated tests
    status: completed
  - id: stop
    content: Stop for independent review
    status: completed
isProject: true
---

# Story 11 — Final RC8 certification

Parent: [✅epic.plan.md](✅epic.plan.md).

## Outcome

Checkpoint B dual-platform certify completed, then owner authorized series packaging:

- [`Integration/ReleaseCandidates/RC8.json`](../../../Integration/ReleaseCandidates/RC8.json)
- [`Releases/v0.3.1/RC8/`](../../../Releases/v0.3.1/RC8/)
- [`Releases/v0.3.1/RC8.zip`](../../../Releases/v0.3.1/RC8.zip)

`CURRENT_RELEASE.json` was **not** advanced (`WORKING_BASELINE_ACCEPTED=false`). Scientific status remains
`EXPLORATORY_NOT_CERTIFIED`; `RELEASE_QUALIFIED=false`. See [RC8_Story11.md](../../../Integration/RC8_Story11.md).

## Release freeze and certification requirements (executed)

1. Preserve immutable RC7 COMPLETE/SOURCE/REVIEW/NUMERICAL/CERTIFICATION artifacts and fingerprints above
2. Candidate ID `v0.3.1-RC8` allocated as series package after explicit owner authorization
3. Parent = RC7 SOURCE fingerprint `7a72bc8d…`; mandatory parent-SOURCE delta review (authorized math / KEEP-inherited / unexpected / packaging / provenance)
4. Windows + Linux source-bound certify; GPU recorded as `NOT_RUN`
5. Scientific status remains `EXPLORATORY_NOT_CERTIFIED`; no G7–G9 promotion by this campaign alone
6. Component archives remain byte-identical to Checkpoint B research packaging; unsuccessful attempts stay separate

Mandatory additions completed: Story 6 KEEP_VERIFIED overlay fingerprint verified; full pinned kernel replay, registry and axiom audits, baseline and expanded Python regressions on frozen source; five archive kinds exported and verified; dual-platform results recorded. No automatic commits/push. No physical qualification.
