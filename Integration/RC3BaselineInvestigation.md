# RC2 pre-edit kernel replay and RC3 comparison

The retained `v0.3.1-rc2-baseline-pre-edit.json` records a successful registry check, build and toolchain comparison, then `kernel_replay=FAIL`. It has no replayed-module inventory and its downstream axiom, source and boundary checks were not run. The report schema used by that run did not retain the failing command's stderr or per-module output. The certificate identifies the failed stage but does not identify a failed module or a root cause.

The retained `v0.3.1-rc2-t001-t053.json` records a later successful 56-module replay at the same Lean and Mathlib pins. Of the 121 source entries bound by the pre-edit certificate, the later report has 99 unchanged and 22 changed, plus 10 new entries. The later replay supplies evidence for its own snapshot. These reports leave the original failure cause undetermined. The RC3 replay and its own file hashes supply the evidence for the RC3 candidate.

The independent review's 130/131 archive-hash finding is an export mismatch: the RC2 review export omitted the tracked CI workflow. The RC3 SOURCE verification checks the bytes of every certificate-bound entry, including `.github/workflows/certification.yml`. This check is separate from Lean kernel replay.
