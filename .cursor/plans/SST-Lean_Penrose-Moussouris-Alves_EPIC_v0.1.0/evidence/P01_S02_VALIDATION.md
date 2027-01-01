# P01-S02 doubled-spin labels and coupling dimensions

Status `PASS` for the P01-S02 research story. Baseline `ff8035b5f92c278f7d53431d542390f35c8171e0`, Lean `4.34.0-rc2`, Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`. E0 acceptance and the scope of the pinned baseline are in [EG0_RECONCILIATION.md](EG0_RECONCILIATION.md).

[SpinLabels.lean](../../../../Research/Penrose/SpinLabels.lean) is a standalone research module in namespace `SST.Penrose`. Its mathematical source is Paper 01, electronic PDF pp. 13–18, with the triangle and parity convention corroborated by Paper 03, printed pp. 241–242. The file remains outside the production aggregate during `VERIFY_ONLY / NO_ALLOCATION`. The checked LF SHA-256 is `ed1079bc798b3078687787c334b5e8fa6ee68b731ea879b7f32fb3d112d27724`.

| Obligation | Lean endpoints |
|---|---|
| Parity and triangle inequalities, permutation symmetry, zero unit | `Admissible`, `admissible_swap`, `admissible_rotate`, `admissible_zero_left` |
| Existence and uniqueness of the three strand counts | `admissible_iff_strand_counts`, `strand_counts_unique` |
| Exact finite admissible set, including the zero unit | `admissibleOutputs`, `mem_admissibleOutputs`, `admissibleOutputs_comm`, `admissibleOutputs_zero_left` |
| Output progression from `max a b − min a b` with increments of two | `admissible_iff_output_index`, `admissibleOutputs_eq_image` |
| Sum of dimensions for every pair of labels | `spinDim`, `coupling_dim` |

`lake env lean -DwarningAsError=true Research/Penrose/SpinLabels.lean` passed. Lean fixtures also passed for `(0,0)`, general `(0,n)`, `(1,1)` with outputs `{0,2}`, and `(2,3)` with outputs `{1,3,5}` and dimension sum 12. The fixtures reject `(1,1,1)` for parity and `(1,1,4)` for the triangle inequality. `#print axioms` found only `propext`, `Classical.choice` and `Quot.sound` in the 11 public theorem endpoints. The exact Python check enumerated strand allocations directly for all 400 input pairs `0 ≤ a,b < 20`. It compared the resulting output sets and dimension sums with an independent inequality and parity filter. All 400 passed. Logs are under `.lake/certification/penrose-p01-s02/`.

A separate `leanchecker Research.Penrose.SpinLabels --verbose` replay of the generated object exited 0. Evidence for the production baseline and the standalone module is recorded here to preserve the existing working-tree edits in the root `VALIDATION.md`.

The post-change baseline command `LEAN_NUM_THREADS=2 py -3.14 -B Verification/certify.py` also exited 0 in the isolated audited snapshot. G0–G6 passed, including 159 kernel-replayed modules, 2,556 audited declarations, Lean boundary examples and 227/227 regressions. The G5 dependency audits passed with independent physical obligations still unresolved. The certificate is `.lake/certification/penrose-p01-s02/CERTIFICATE.json`. All 421 input fingerprints match the audited snapshot. The separate research build and replay above cover the new module itself. The live `Verification/certify.py` changed concurrently to LF SHA-256 `552a0927b82440ab6c2890c9d1a491592e9f0428ecdd896a398cd7ab905fc7be`. The isolated certificate used the audited Git version, and this work left the live version in place.

EG1 remains open. Signed diagram evaluation, graph norms and their adapter to positive norms are subsequent stories. Independent review, Workbench parity and empirical validation are `NOT_RUN`.
