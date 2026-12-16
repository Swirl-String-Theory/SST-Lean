# SST-Lean v0.3.1-RC4 — T012 Non-Vacuity & Exact Hopf Benchmark

## Status

- [x] Pre-edit baseline certification attempted (build/G0 PASS; kernel OOM — see `Integration/RC4BaselinePreEdit.md`)
- [x] Preserve Claude artifacts under `.archive/claude-artifacts-rc4-t012/`
- [x] Integrate/compile `SST/Vorticity/HopfCore.lean`
- [x] Integrate/compile `SST/Vorticity/GaussDegreeWitness.lean` + coplanar Jacobian extract
- [x] Exact regular-fiber benchmarks + shifted cores
- [x] Numerical regressions
- [x] Registry / exclusions / integration docs / RC4 Hopf review
- [x] Full RC4 certification + export archives

## Constraints

- Target: `C:/workspace/projects/SST-Lean` only
- No T054+, no Workbench edits, no toolchain migration, no unauthorized axioms
- No push / alpha fitting / physical promotion
- Scientific status: EXPLORATORY / NOT CERTIFIED

## Trace

- Baseline report: `.lake/certification/rc4-baseline-pre-edit.json`
- Final report: `.lake/certification/rc4-t012-hopf-final.json` (`execution_status=PASS`)
- Export: `.archive/SST-Lean_v0.3.1-RC4-t012-hopf/` (`RELEASE_QUALIFIED=false`)
