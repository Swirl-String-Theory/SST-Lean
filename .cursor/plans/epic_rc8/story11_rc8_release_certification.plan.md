---
name: Story 11 RC8 Release Certification
overview: Freeze and certify the final authorized source scope, only with explicit release allocation approval.
todos:
- id: scope
  content: Verify source parent and approved ITG overlay if any
  status: pending
- id: freeze
  content: Freeze exact candidate and verify reverse coverage
  status: pending
- id: cert
  content: Run full platform certs and independent regressions
  status: pending
- id: export
  content: Export and verify five archives and isolated tests
  status: pending
- id: stop
  content: Stop for independent review
  status: pending
isProject: true
---

# Story 11 — Final RC8 certification

Parent: [epic.plan.md](epic.plan.md). RC8 identifier remains proposed until authorized and checked against actual reservations.

## Release freeze and certification requirements

1. Preserve immutable RC7 COMPLETE/SOURCE/REVIEW/NUMERICAL/CERTIFICATION artifacts and fingerprints above
2. Candidate ID `v0.3.1-RC8` only after explicit allocate/freeze authorization; write `Integration/ReleaseCandidates/RC8.json` at that time, not now
3. Parent = RC7 SOURCE fingerprint `7a72bc8d…`; mandatory parent-SOURCE delta review (authorized math / KEEP-inherited / unexpected / packaging / provenance)
4. Windows + Linux source-bound certify; record GPU as `NOT_RUN` unless actually run
5. Scientific status remains `EXPLORATORY_NOT_CERTIFIED`; no G7–G9 promotion by this campaign alone
6. Failed/aborted runs allocate no accepted version; keep unsuccessful attempts separate

Mandatory additions: verify Story 6 decision and exact accepted overlay fingerprint if KEEP_VERIFIED. Run full pinned kernel replay, registry and axiom audits, baseline and expanded Python regressions on frozen source. Export SOURCE, CERTIFICATION_EVIDENCE, NUMERICAL_EVIDENCE, REVIEW, COMPLETE only through official workflow; verify all manifests, source binding and isolated tests. Separate partial evidence from accepted release; no pointer advancement on PARTIAL. Both platform results based on actual runs; GPU NOT_RUN unless executed. No automatic commits/push. No physical qualification. Do not execute later research.
