# RC8 Story 0 · RC7 and ITG source intake

The 2026-12-15 intake used the local checkout at `3872e5fb` and the
[post-RC7 authorization](Decisions/ITG_POST_RC7_EXECUTE.json). The RC8 plan
manifest verified all 16 entries.

The exporter independently verified the `RC6.5.2` and `RC7` release
directories. The accepted series pointer names `v0.3.1-RC6.5.2` and its
release, SOURCE fingerprint, mathematical fingerprint, dependency-lock
fingerprint and export-index digest match that directory. The mathematical
parent for this intake is the separate frozen `v0.3.1-RC7` archive.

| RC7 evidence | SHA-256 |
|---|---|
| COMPLETE archive | `66d585fc77f6980bf1337c1b1aa0cc71e1fb74f0bb8f51fbcd5de0f1dbbdd157` |
| SOURCE archive | `e355aaeb919a742ae7a741f9b61014b6e43cb4497347a25bea00d7eb30e3f64e` |
| SOURCE fingerprint | `7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303` |
| Mathematical fingerprint | `5c9005c527ed809957bd895e69b1fa602a9c48121f804935b2e9ec7ff24f620a` |

The local `SST-Lean_RC7_ITG_RESEARCH_HANDOFF_PARTIAL.zip` had SHA-256
`97c1ba842aae3023c9379637199df07cb4e3ce30872e5d72a41905f17c62078f`.
All 43 manifest entries verified before extraction outside the checkout.
The [ProofSpec](ITG_T054_T060_ProofSpec.md), [obligations](ITG_PROOF_OBLIGATIONS.json),
[baseline identity](RC7_BASELINE_IDENTITY.json) and
[T054 receipt](T054_HISTORICAL_RECEIPT.json) were imported as handoff records.
Their open items reflect the source handoff. The results below supersede its
source-recovery status.

## Recovery result

Both Lean files were already present in the checkout. Their LF-normalized
hashes matched the historical `SOURCE_OVERLAY.json` receipts in
`Releases/v0.3.1/RC7.zip`, nested under `RC7/.lake.zip`.

| Registered endpoint | LF-normalized source SHA-256 | Historical receipt directory |
|---|---|---|
| `SST.FiniteCore.rubanTwistedRibbon_native_twist_eq_integral` | `d1b2cccc3c6dfcdf0a54687e688506afb59646a7f77d44393dc7e64c84506859` | `release-runs/scheduled-20261215-t036-native-twist/linux/` |
| `SST.FiniteCore.torusNativeTwistIntegral_tendsto_thin` | `da6109c816c8b9366c49bc5c21a7d10d18fa26736746039a77055f9162f20bb9` | `release-runs/scheduled-20261215-t054-thin-integral/linux-verified/` |

Both historical certificates report PASS for their respective RC6.5.2 overlays.
The adapted recovery runner uses the full 64-character T054 digest and checks
the current RC7-parent integration independently of the historical runs.
The active registry preserves the RC7 inventory of 1,396 declarations and
contains the two verified source endpoints. The T040 and T049 scope and
assumption descriptions were restored from the frozen RC7 registry. The root
Lake configuration differs only in the package version field. The working
tree uses `0.3.1` and the archive uses `0.3.1-RC7`.

The read-only dry run reported `READY_FOR_RECERTIFICATION`, no unexpected
drift and 1,398 registered declarations across 54 families. The four recovery
unit tests passed. Reproduce the intake checks with the following commands
from the repository root.

```powershell
python -B Verification/export_release.py --verify-only Releases/v0.3.1/RC6.5.2
python -B Verification/export_release.py --verify-only Releases/v0.3.1/RC7
python -B Verification/recover_verified_overlays.py --repo . --source Releases/v0.3.1/RC7/SST-Lean_v0.3.1-RC7_SOURCE.zip
python -B -m unittest discover -s Verification -p test_recover_verified_overlays.py
```

## Windows certification

The initial run passed registry validation, the pinned toolchain check and
the default build. Kernel replay failed when Lean reported
`Mathlib.Topology.Algebra.Module.ClosedSubmodule.olean` missing. The file,
its companion artifacts and the pinned Mathlib checkout were present on
inspection. The run is retained as a failed attempt.
[Initial report](../.lake/release-runs/rc8-story0-20261215/CERTIFICATE.json)

The full retry with `LEAN_NUM_THREADS=4` passed. Lean replayed 92 modules.
The registry, reverse coverage and axiom audits covered 1,398 registered
declarations, with 53 of the 54 families carrying kernel-checked declarations.
The environment had 1,841 public declarations, including 443 documented
exclusions and zero unexplained or stale entries. Both recovered endpoints
used only `Classical.choice`, `Quot.sound` and `propext`. All 144 Python
regressions passed. The report's 239 LF-normalized input hashes were checked
again against the live checkout with zero differences.

The successful certificate SHA-256 is
`173332294fdc7c5d8380ccc4f293459035c7275210349c7dbd4060e107786c16`.
G0–G4 and G6 passed and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this intake.
[Certificate](../.lake/release-runs/rc8-story0-20261215/windows-retry/CERTIFICATE.json) ·
[Recovery report](../.lake/release-runs/rc8-story0-20261215/windows-retry/RECOVERY_REPORT.json) ·
[Raw log](../.lake/release-runs/rc8-story0-20261215/windows-retry/certify.log)

**Story 0 complete.** The next obligation is Story 1's regularity and
injectivity modulo `2π` for the centerline with positive coprime windings.
The T054 general native Ribbon identification remains open.
