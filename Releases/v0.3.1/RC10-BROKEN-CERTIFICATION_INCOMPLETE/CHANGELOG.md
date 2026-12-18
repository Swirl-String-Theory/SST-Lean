# v0.3.1-RC10 — RC10 broken series package

Parent: `v0.3.1-RC8`.

**Packaging status: `BROKEN_CERTIFICATION_INCOMPLETE`**
**Final certificate: `NOT_ISSUED`**

This folder holds the frozen RC10 SOURCE (Lean proofs for odd-q
`SL_m = m − pq` / `H = Γ²(m − pq)` and related RC10 work) plus the failed
Windows certification attempt for provenance.

## What is included

- Frozen SOURCE with proofs and registry (`SST-Lean_v0.3.1-RC10_SOURCE.zip`)
- Failed Windows certify evidence (NOT a PASS certificate)
- Research ledger copies (queue / S9 evidence pointers)

## What is NOT claimed

- No G0–G6 final PASS certificate
- No Linux dual-platform certify
- No G7–G9
- No `WORKING_BASELINE_ACCEPTED`
- No CURRENT pointer advance (`CURRENT_RELEASE.json` remains `v0.3.1-RC6.5.2`)
- `RELEASE_QUALIFIED=false`
- Scientific status remains `EXPLORATORY_NOT_CERTIFIED`

## Broken reason

Windows candidate certify stopped after G2 kernel_replay FAIL: leanchecker could not read Mathlib .olean.private under a shared dependency cache / Windows checkout. lake build reached PASS on the same attempt (registry/toolchain/cache also PASS). No final G0–G6 PASS certificate is issued. Linux dual-platform certify was NOT_RUN. G7–G9 remain deferred.

Observed Windows checks on the retained attempt: registry PASS, toolchain PASS,
cache PASS, lake build PASS, kernel_replay FAIL.
