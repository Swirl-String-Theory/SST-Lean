# RC4 pre-edit baseline (before T012 Hopf tranche)

Executed against the current SST-Lean checkout **before** any RC4 source edits.

## Command

```text
python -B Verification/certify.py --offline --report .lake/certification/rc4-baseline-pre-edit.json
```

Log: `.lake/certification/rc4-baseline-pre-edit.log`

## Observed outcomes

| Check | Status | Notes |
|-------|--------|-------|
| G0 registry | PASS | 53 theorem IDs, 586 Lean declarations |
| Build | PASS | `lake build` completed (3068 jobs) |
| Toolchain pins | PASS | Lean 4.34.0-rc2; Mathlib `85e3a25e…` |
| Kernel replay | FAIL | `lake env leanchecker SST` → `INTERNAL PANIC: out of memory` (≈14–16 GiB free RAM at start) |
| Later gates | NOT_RUN | Abort after G2 kernel failure |

Partial report: `.lake/certification/rc4-baseline-pre-edit.json`

Formal integrity snapshot from the partial report (matches RC3 inventory figures cited in the tranche brief):

- registered declarations: 586
- UNCLASSIFIED: 447
- aliases / identities / conditional_reductions / metadata present as in RC3 working tree

## Retries

1. `lake env leanchecker SST --verbose` → OOM / then toolchain `.olean.private` read failure
2. `lake env leanchecker SST` → Mathlib `FaaDiBruno.olean` read failure after long run
3. WSL has no `lake` / Lean toolchain; not used

No Lean/Lake server processes were holding the tree at retry time. Treat kernel replay as an **environmental capacity** issue on this host for the full SST environment; retry at frozen RC4 final certification.

## Historical Claude artifacts preserved

Unmodified copies under `.archive/claude-artifacts-rc4-t012/` (SHA-256 recorded in that folder’s README / file hashes):

- `GaussDegreeWitness.lean`
- `HopfCore.lean`
- `hopf_gauss_map_check.py`

## Authority

RC3 remains the mathematical baseline (`rc3-final.json`, RC3 archives). This note records the pre-RC4-edit certification attempt only.
