---
name: Story 4 Campaign summary
overview: After final stop (accepted RC6.5 or first PARTIAL gate), write per-release reports and campaign summary with registry/cert/archive Trace; preserve scientific limitations; recommend RC7 obligations without implementing RC7.
todos:
  - id: per-release-reports
    content: Write RC6.3 / RC6.4 / RC6.5 (or PARTIAL) reports per §34
    status: completed
  - id: campaign-summary
    content: Write campaign delta, stats, archives, baseline, RC7 recommendations
    status: completed
  - id: update-epic-trace
    content: Update epic Trace checkboxes and VALIDATION.md pointers
    status: completed
isProject: true
---

# Story 4 — Campaign summary and independent-review stop

Parent epic: [epic.plan.md](✅epic.plan.md). Campaign Part E §§30–35 deliverables.

## When to run

After:

- Accepted `v0.3.1-RC6.5`, **or**
- First unresolved mandatory mathematical gate (PARTIAL stop on RC6.3 / RC6.4 / RC6.5)

Then **stop for independent review**. Do not implement RC7.

### Amendment I — Stop condition

Retain sequential acceptance `RC6.2 → RC6.3 → RC6.4 → RC6.5`. If a mandatory endpoint remains unresolved:

- Preserve all valid intermediate proofs
- Record the exact remaining mathematical obligation
- Export a clearly labelled experimental candidate
- Preserve the last accepted release
- Stop for review

Do **not** invent an accepted release to continue the sequence. Report any Amendment B baseline conflict / integration decision if another scheduled task advanced `CURRENT_RELEASE`.

## §30 Registry reminder

For every new declaration recorded during the campaign, ensure the registry lists:

- Exact Lean declaration
- Theorem family
- Mathematical statement
- Explicit hypotheses
- Proof classification
- Kernel verification status
- Constructive witness status
- Mathematical generality
- Physical applicability
- Provenance independence
- Numerical and empirical status

Maintain zero UNCLASSIFIED. Do not inflate substantive-proof counts with helper identities, aliases, or hypothesis echoes. Close obligations only when actual mathematical content is discharged.

## §31–32 Cert / packaging checklist (verify evidence exists)

For each **accepted** release, confirm presence of:

- Full Lean build + kernel replay + endpoint axiom audit
- Bidirectional registry + unsafe + public inventory + proof classification audits
- Dependency independence audits
- Existing + new Python regressions
- Archive verification
- Isolated SOURCE and REVIEW regressions
- Windows and (if available) Linux/WSL evidence with commands, exit codes, memory, duration, platform
- Archives: `*_SOURCE.zip`, `*_CERTIFICATION_EVIDENCE.zip`, `*_NUMERICAL_EVIDENCE.zip`, `*_REVIEW.zip`, `*_COMPLETE.zip`
- Sidecars: `RELEASE_METADATA.json`, `EXPORT_INDEX.json`, `ACCEPTANCE.json`, `SHA256SUMS.txt`, `CHANGELOG.md`, `REPRODUCE.md`, `REVIEW.md`, `SIZE_REPORT.json`

## §33 Scientific limitations (must appear in summary)

State explicitly that the following remain **UNRESOLVED**:

- Independent mass closure
- Independent fine-structure closure
- Independent physical twist closure
- Physical stability
- Physical finite-core realization

And:

- `RELEASE_QUALIFIED: false` unless independently justified by all required gates (it will not be)
- Scientific status: `EXPLORATORY_NOT_CERTIFIED`

Exact geometric results do **not** prove:

- That the electron is a Ruban trefoil
- That physical vortices select `m=9`
- That C3 symmetry enforces winding in `3ℤ`
- That a vortex tube is dynamically stable
- That the fine-structure constant is derived
- That Euler solutions remain globally regular
- That the SST core radius is independently determined

## §34 Per-release reports

### RC6.3 (or PARTIAL)

- Actual twisted-ribbon definition
- Exact winding increment
- Exact self-linking result (or blocker)
- Admissible radius conditions
- Numerical winding regression
- Certification and archive evidence

### RC6.4 (or PARTIAL / not started)

- Exact chord identity
- Derivative and curvature bounds
- Complete parameter-region argument
- Proven metric reach lower bound (or blocker)
- Numerical reach diagnostics
- Certification and archive evidence

### RC6.5 (or PARTIAL / not started)

- Actual embedded tubular map
- Global injectivity theorem
- Positive Jacobian theorem
- Inverse-coordinate realization
- Concrete tubular geometry certificate
- Frame covariance
- EulerBridge preparation notes
- Certification and archive evidence

## Campaign summary contents

- Changes relative to RC6.2
- Accepted and failed release stages
- New endpoint theorems
- Remaining mathematical obligations
- Registry statistics (vs freeze 675/232/76)
- Actual certification outcomes
- Archive filenames, sizes, and SHA-256 values
- Current accepted working baseline (`CURRENT_RELEASE`)
- Recommended next **RC7** proof obligations (documentation only)

## Suggested output locations

- `Integration/RC6_3_5_CampaignSummary.md` (or dated equivalent)
- Per-release notes under `Integration/` if not already in `Releases/v0.3.1/RC6.N/REVIEW.md`
- Update epic Trace table
- Update `VALIDATION.md` pointers

## Restrictions reminder (§35)

- No changes to A008 v0.3.0 or Coupled Twist Closure v0.1.2
- No upstream Euler or NavierStokes source modifications
- No toolchain migration
- No unnecessary new theorem families
- No α / alpha fitting
- No GitHub push
- No deletion of historical evidence
- No fabricated certification
- No physical closure promotion
- Do not implement RC7
- Stop for independent review after accepted RC6.5 or first unresolved mandatory gate

## Trace

| Field | Value |
|---|---|
| Summary path | `Integration/RC6_3_5_CampaignSummary.md` |
| Final baseline | `v0.3.1-RC6.5.2` |
| Stop reason | accepted RC6.5.2 (B5); historical PARTIAL at RC6.5 / RC6.5.1 preserved |
| Independent review | RC6.5.2 confirmed (RC7-P0 reconciliation) |
| Publication blocker | RESOLVED — KEEP 2026-12-15 (`Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json`) |
| RC7 handoff | `.cursor/plans/✅epic_rc7_finite_core_ruban_vorticity/` |
