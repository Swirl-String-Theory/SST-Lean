# SST-Lean evidence contract for app_07

The report producer records the exact source it inspected and the exact evidence it imported. Counts and statuses are scoped to a snapshot. All authority to certify stays with the corresponding runner.

| Field | Validation |
|---|---|
| `source.git_commit`, `source.git_dirty` | Record the full commit and whether the inspected checkout differs. Preserve an explicitly reported dirty snapshot identity using its inventory. |
| `source.registry_sha256`, `source.registry_sha256_lf` | Hash the exact register bytes. Separately compute the LF-normalized hash used by the certification inventory. |
| `source.family_ids`, `source.family_count`, `source.declaration_count` | Derive the IDs and counts from that registry. Use the actual ID list. Identify T060 as a supplementary ledger and T061–T062 as results registered in other families. |
| `imported_certificate.sha256`, `imported_certificate.covered_source_lf`, `imported_certificate.platform` | Hash the actual certificate bytes. Compare the certificate's `local_sha256_lf` register entry and all available covered paths to the inspected snapshot. Report uncovered files, missing files and mismatches separately. |
| `status.extraction` | Report the execution and outcome of the reporter's own source inspection. |
| `status.certification` | Record the imported gate outcomes with their platform and binding verdict. Record the reporter's independent run as `NOT_EXECUTED` for static extraction. A source mismatch suppresses imported PASS for that snapshot. |
| `status.physical_closure` | Carry the closure verdict from the audit evidence. G5 audit execution and independence verdicts have separate fields. |
| `status.empirical_execution` | Preserve individual G7–G9 fields with their original meanings. Scope empirical runs to the evidence actually supplied. |

Keep the accepted release pointer and its source fingerprint in a separate section. The number in a PDF filename can identify the report artifact even when the Lean package and release identifiers differ.

## Negative acceptance cases for Workbench

| Fixture | Required result |
|---|---|
| Story 05 certificate paired with the Story 06 register | Detect a normalized register hash mismatch. No imported PASS for Story 06. |
| Correctly paired Story 06 certificate and checkout plus an uncovered draft module | Report PASS for imported evidence only within the certificate inventory. List the uncovered module. |
| Caption gives the older discussion counts of 78 and 2,226 over the register for `116cb383` | Detect stale counts. Source-derived counts are 86 and 2,388. |
| A G5 audit-execution PASS arrives with physical closure `UNRESOLVED` | Preserve both independently, without a physical PASS. |
| Windows runner was never executed for a Linux-only package | Retain platform-specific status. Keep the separate broken Windows archive tied to its source fingerprint. |
| Static extraction of a declared theorem and no empirical evidence | Show the declaration and its assumptions. The report's independent proof run and empirical run remain unexecuted. |

This is the handoff contract for the Workbench reporter. SST-Lean's certificates and export records remain the source artifacts.
