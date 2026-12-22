# RC10 Ruban P0 · Source-bound verification

The P1–P3 research baseline is the sealed T065 `PROOF_SOURCE.zip` with SHA-256 `71eff30280d6ed9d13019d22086c5578265659eb77084b8cbd0feadd98670e1d`. Use the archived source and its lock files together. A proof or numerical result produced from a different source tree requires its own recorded fingerprint and verification.

## Source and execution identities

The source column uses the fingerprint recorded by the corresponding package or checkpoint. Mathematical and lock fingerprints use the sorted path-to-SHA-256 mapping defined by `Verification/release_archive.py` and the lock set in `Verification/release_pipeline.py`. The archived runs below use Lean `4.34.0-rc2` and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`.

| Object | Source fingerprint | Mathematical fingerprint | Lock fingerprint |
|---|---|---|---|
| [RC7](../Releases/v0.3.1/RC7/EXPORT_INDEX.json) | `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303` | `5c9005c527ed809957bd895e69b1fa602a9c48121f804935b2e9ec7ff24f620a` | `9a6fb98a442331735b82c04fdb38de17497ea61c66b814108307c45b4736565e` |
| [RC8](../Releases/v0.3.1/RC8/EXPORT_INDEX.json) | `8ed26bc877bcdd4a46b7d7895ed19269fdbebd1cf91358b8cc97c58c9959e84d` | `d2775cc753a7248293c92df3501edbcf431022a00a2e996b1aa298fa5795080e` | `2251f2a706a366366fd6d13a4ea5e80f1bdd2a0042bf1d608df169b5040ab24a` |
| [RC10 failed attempt](../Releases/v0.3.1/RC10-BROKEN-CERTIFICATION_INCOMPLETE/EXPORT_INDEX.json) | `571f321517b3116db1262404c1d0de9c59de7b23ba44425445d4f21aac8e49fc` | `0d9ad1f550aa66069db758c2737ac9b087791b9b6b3fd3af3379adfd9e056060` | `ab15ead549e195d6fcf633f708d50b9e6305af5d25d25467e9d0035b81daccd6` |
| [RC10 Linux package](../Releases/v0.3.1/RC10/EXPORT_INDEX.json) | `023080bc40c27a5c8b673372a39a1d7a7d8941d598bcc53446c7f555158d79e3` | `7ab35da02ff9637734bb272c13ac46d6cc3c8e0981376c53842c390649aa8432` | `ab15ead549e195d6fcf633f708d50b9e6305af5d25d25467e9d0035b81daccd6` |
| [T064 checkpoint](../.lake/rc10-checkpoints/t064-relative-equilibrium/SOURCE_RECEIPT.json) | `3d3716814b221aac3c546c193aee7dcdb080ca21f684883920ae57c736c9d665` | `c4188b3bb4dba7010f027056af087ba0968ed59fb9c79ce7535bb8da3daec203` | `ab15ead549e195d6fcf633f708d50b9e6305af5d25d25467e9d0035b81daccd6` |
| [T065 checkpoint](../.lake/rc10-checkpoints/t065-vortex-stability/SOURCE_RECEIPT.json) | `5d2c3add8b81b6b29cdc5bce7adf4bec596024477fbe9155a2004f51f9c8d121` | `0151481c92fb498a890465a49127cf3cb9c935b801d1e4ca9d5e6260c603c848` | `ab15ead549e195d6fcf633f708d50b9e6305af5d25d25467e9d0035b81daccd6` |
| [Current release pointer](../Releases/v0.3.1/CURRENT_RELEASE.json) · RC6.5.2 | `1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6` | `bb84fa582caacefdfac214e27c67dea26d757bc8009ab8a6b2e91d2f91cf3c42` | `ad3b993c187c337550b6da12712b1f553a9bab9d6ceee0ca6e54777023f8e575` |

| Archived execution | When | Exit and scope | Certificate SHA-256 |
|---|---|---|---|
| RC7 Linux / Windows | 2026-12-15 | 0 / 0, PASS | Linux `ff5d1a923a787682e1ee280c0ad337dd50bd126e3e9bbaceead4982db1acab85`, Windows `925af997d969bfe052126e1e6ca046af5c7f440bea8b783de972d46a4c6dfc8f` |
| RC8 Linux / Windows | 2026-12-16 | 0 / 0, PASS | Linux `45e665a4891c114969cd491e18b9bbf66c690b884a5fcf5648d12c7d1d398b49`, Windows `d0aeeb1e1c8e06aefa97cca81689789b47753dff182e7a78cffb234d87f0ea64` |
| RC10 failed Windows attempt | 2026-12-17, 616.71 s | 1, kernel replay FAIL, final certificate `NOT_ISSUED` | Attempt record `6004c437145f2c797ef55ce263a88deb385c75da4d4f64597feea12567a29290` |
| RC10 Linux | 2026-12-18, 635.439 s | 0, PASS | `b58116668a9f324df51567856812d3e4fa04e47df08dfc3968d21a5755d0bca0` |
| T064 Linux | 2026-12-21, 112.986 s | 0, G0–G6 PASS, 118 kernel modules, 167 regressions | `6d8a8cafb29b589d0761bae71023ebbf765e4be092cb27dcdcc6f3b7dd6dd894` |
| T065 Linux | 2026-12-21, 143.201 s | 0, G0–G6 PASS, 119 kernel modules, 167 regressions | `21ea3386eda0566a52a03c095d39e0d318f5fa29dcf53eb475880f4bcfeb4e32` |

The RC7, RC8 and both RC10 SOURCE ZIP byte hashes match their acceptance records. The RC6.5.2 export index recovered from Git HEAD matches the current pointer's `export_index_sha256`. Direct access to the RC6.5.2 package was denied. Its pointer metadata is recorded above.

## Checkpoint binding and working tree

- Rehashed 44 T064 seal members and 39 T065 seal members. Recomputed the full source, mathematical and lock fingerprints from both ZIPs. T065's recorded parent archive and parent certificate match T064. Each recorded Linux execution exited 0 with matching source fingerprints before and after the run. [T064 execution](../.lake/rc10-checkpoints/t064-relative-equilibrium/linux/EXECUTION.json) · [T065 execution](../.lake/rc10-checkpoints/t065-vortex-stability/linux/EXECUTION.json)
- Both certificates record PASS for build, kernel replay, registry coverage and axiom/placeholder audit. The coverage records have zero unregistered public theorems and zero stale exclusions. Their separate EulerBridge build, kernel and axiom logs are sealed, and all three exit files contain 0 for each checkpoint. Full Windows certification, the upstream comparator and G7–G9 were `NOT_RUN` for T065. G5 audit execution is PASS with physical closure `UNRESOLVED`. [T065 run summary](../.lake/rc10-checkpoints/t065-vortex-stability/RUN_SUMMARY.json)
- The inspection ran at HEAD `7b2799af9f5fe253a18af272b6bdd9dae3fc467f`, with local changes including plan and validation work and untracked verification drafts. Against T065, the byte comparison across archived production Lean files, the registry and the seven locks differed at `SST.lean`, `THEOREM_REGISTRY.json` and `lakefile.toml`. The worktree also contains `SST/FiniteCore/RubanFilamentRefinement.lean`. The `lakefile.toml` difference persists after line-ending normalization. A fresh G0–G6 run is `NOT_RUN` for this inspection and is required before adopting the working tree for this epic.

## Visualizer input and reporting contract

The App07 v0.3.3 PDF SHA-256 is `183fb61102dcc5277617e359c5a006c6a21726c937952f19a04fc9daeea9073d`. The matching `REPORT_RESULT.json` binds `report_contract.json` by SHA-256 `d92b8adac848c8644b2658f89186a178447da5ac93e8265a6e5cfd6cba565641`. The report records Git HEAD `98a5984e7b2c806df8cdfb87e3aae8b7e098395a`, 62 families and 1,852 declarations. Its registry evidence hash `16d35f3b9c96af4929e7c92710aba4bb24bcc46ed065980e623bd26135c3a25c` matches the registry inside the T064 archive.

The contract identifies the imported G2 `FAIL` input as `.lake/certification/report.json`, with SHA-256 `0ca747d5786a12902d630a36d10814e973938cb31ac3fb13cc10e16f45790ea4`. The currently accessible file has SHA-256 `b7bbc04658ed7d636bcd9c4dbc28034bc6fd10be9f466e909fe49ffe1e65cdb2`. The archived RC10 Windows attempt has a separate certificate hash. The specific execution behind the imported Visualizer value is therefore **untraced**, even though the report records the input path and hash.

Each displayed gate should carry the gate's check name, result, execution kind, source fingerprint, certificate or input hash, execution time when known and platform when known. A report-only run uses `NOT_EXECUTED` for its own gate. Classify a matching archived execution as source-bound for its own snapshot and historical when displayed beside a newer snapshot. Classify an imported result with no verified execution binding as unconfirmed.

| Control example | Displayed result | Evidence label |
|---|---|---|
| PDF G2 import | `FAIL` | Unconfirmed execution binding. Keep the imported input hash and display the report's own execution as `NOT_EXECUTED`. |
| RC10 Windows kernel replay | `FAIL` | Historical, source-bound to the failed RC10 package. |
| T065 Linux kernel replay | `PASS` | Source-bound to the sealed T065 archive. |
| T065 G5 | Audit execution `PASS`, physical closure `UNRESOLVED` | Render both fields independently. |
