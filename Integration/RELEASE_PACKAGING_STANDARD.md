# SST-Lean Release Packaging Standard

`Releases/<series>/CURRENT_RELEASE.json` identifies the accepted working snapshot.
`RELEASE_HISTORY.json` records original historical distributions and newly accepted
releases. The unified exporter verifies and publishes into a new immutable directory.
Use the original historical artifacts for old proofs, logs and locators.

## Versioning

Use a new major RC for a research tranche and a dotted increment for a substantive
mathematical change. Use `-r1`, `-r2`, etc. for packaging-only changes and
`-cert2`, `-cert3`, etc. for additional runs against byte-identical SOURCE archives.
A bounded mathematical follow-up can use a third component such as `RC6.3.1`,
ordered between `RC6.3` and `RC6.4`. Its candidate specification can pin the
published parent SOURCE and allowlist the files and registry families to overlay.
Everything outside the overlay is inherited from the verified parent archive.
Exact Lean bytes from the default and optional bridge projects determine the
mathematical fingerprint. The registry and dependency locks have separate fingerprints.

Release qualification is version-dependent. The versioned policy in
`Integration/ReleasePolicies/` sets v0.3.x to `FORMAL_RESEARCH`; G0–G6,
source-bound Windows/Linux certification, CPU regressions, packaging integrity,
and isolation remain mandatory. G7–G9, Intel Arc, CUDA, C++ parity and
EulerBridge remain `NOT_RUN` unless actually executed and are deferred to v0.4.0.
The v0.4.0 policy requires applicable deferred obligations to pass. Every
acceptance record keeps execution status, requirement, applicability and
deferred target as separate fields. Deferral never changes execution status.

`FORMAL_RELEASE_QUALIFIED` is independent of scientific qualification.
Formal certification does not promote `SCIENTIFIC_RELEASE_QUALIFIED`,
`PHYSICAL_CLOSURE` or the legacy scientific `RELEASE_QUALIFIED` field.
For v0.3.x, G5 must preserve `TARGET_DEPENDENT` and `UNRESOLVED` route results;
open physical routes do not imply independent physical closure.
See `Integration/RC8_v0.4.0_DeferredValidationLedger.json` for the deferred
obligation acceptance criteria.

### Parent-SOURCE delta review (mandatory before accepted publication)

Before publishing an accepted release, compare the candidate mathematical SOURCE
inventory against the accepted **parent** SOURCE archive. Classify every delta as
exactly one of:

1. **Authorized release-scope mathematics** — declared in the candidate / story scope.
2. **Authorized inherited research** — previously KEEP-authorized extras (for example
   [Decisions/ROUTE_B_INTEGRATION_KEEP.json](Decisions/ROUTE_B_INTEGRATION_KEEP.json)).
3. **Unexpected out-of-scope additions** — require explicit review and a written
   KEEP/STRIP (or defer) decision before acceptance; do not auto-discard valid
   independent research — park it in an isolated research context until authorized.
4. **Packaging-only changes** — exporter / sidecar / documentation with no Lean math.
5. **Provenance or documentation changes** — ledgers, fingerprints, decision records.

Unexpected additions without authorization block ACCEPTED publication.

An aborted task allocates no accepted version. Scheduled tasks read the current pointer,
verify the release, check the current proofs and dependency locks against it, pick the
next authorized bounded obligation, verify the resulting snapshot, and publish only
after successful isolation checks. Retain unsuccessful runs in `.lake/release-runs/`
or in the caller's explicit evidence directory. Supply no concurrent writes to shared
dependency caches during certification. Publication uses an exclusive series lock.
A stale lock requires inspection of the owning execution and already published records.

## Commands

From the repository on Windows use `scripts\export_release.cmd`. On Linux use
`sh scripts/export_release.sh`. Both call `python -B Verification/export_release.py`.

- `--version v0.3.1-RC6.2 --dry-run` lists the frozen source inventory and excluded sizes.
- `--allocate --version v0.3.1-RC8 --parent v0.3.1-RC7 --scope "<scope>"` allocates an authorized
  candidate while holding the same exclusive series lock used by publication.
- `--version v0.3.1-RC6.2 --prepare <candidate-dir>` freezes source before building.
- `--certify-candidate <candidate-dir> --evidence-dir <new-run-dir>` runs the full online gate pipeline from a clean SOURCE extraction.
- `--candidate <candidate-dir> --certification-evidence <run-dir>` publishes after verification. Repeat the latter flag for independent runs on additional platforms.
- `--version <id> --complete` runs the above stages automatically if the release is unpublished. Choose `--source-only`, `--certification-only`, `--numerical-only`, or `--review` to select an already published artifact. For a yet unpublished version, SOURCE can be frozen using `--prepare`.
- `--verify-only <ZIP-or-directory>` validates CRC, member hashes and structure, and checks the cross-archive bindings when the remaining files are available.
- `--test-isolated <SOURCE-or-REVIEW.zip>` runs the exporter checks followed by Python regressions from a fresh extraction. `--with-lean` optionally reruns default build, kernel replay and axiom/registry checks on the embedded SOURCE.

A new mathematical version without a candidate specification also accepts `--scope`
and `--parent`. Keep external scheduled configurations and read-only Workbench inputs
outside this operation.

## Coverage, verification and evidence

SOURCE includes the default and optional pinned projects, first-party verification,
documentation and the four hash-checked historical Claude regression fixtures. Known
source and configuration hidden paths are retained from the source inventory.
Downloaded repositories, caches, virtual environments, compiled outputs, secrets
and other nested ZIPs are excluded. The CERTIFICATION_EVIDENCE archive holds actual
Lean execution logs, kernel replay, axioms and environment inventory, gate results,
source bindings and historical failures when available. It separates optional bridge
and Comparator status from the default build. NUMERICAL_EVIDENCE records observed
CPU regressions and external input provenance. Distinct flags cover each validation
stage, working-baseline acceptance and scientific qualification.

Each archive self-describes its exact-byte file coverage through ARTIFACT_MANIFEST.json.
The manifest excludes its own bytes. SOURCE and REVIEW supplement exact hashes with
LF-normalized hashes. COMPLETE embeds exactly the three authoritative component ZIPs
plus metadata, acceptance and reviewer documentation. EXPORT_INDEX and SHA256SUMS
are sidecars and cannot form recursive hashes. ZIP entries are checked before
extraction, including cross-platform ambiguous names, links and unsafe paths.
The exact SHA-256 of SOURCE is recorded before and after the certification extraction
is used. The launcher retains actual logs and records failures alongside their
process exit statuses. Linux builds record peak resident memory when GNU time is
available. An online claim requires the pinned Lean and Lake packages, configured
network access when caches are absent, Git, and Python with requirements-release.txt.
Reusing a pinned dependency cache preserves a clean project build. It does not
establish offline dependency reconstruction. Any separate Ubuntu, WSL or native
Windows status is reported from the actual execution.

Use Python 3.12 or newer. Install Python requirements using
`python -m pip install -r requirements-release.txt`.
With elan installed, `elan toolchain install` takes the exact value in lean-toolchain.
From an extracted SOURCE, run `python -B Verification/certify.py --bootstrap --report
<out>/CERTIFICATE.json --evidence-dir <out>`. The Lake manifest pins remote revisions,
and the bootstrap obtains Mathlib build cache for those revisions. EulerBridge has a
separate lock, source and verification instructions in EulerBridge/README.md. The
root archive and the bridge use the same pinned Lean and Mathlib. Run optional upstream
Comparator independently through the upstream verification instructions. Review
WORKBENCH and Integration source pins for access, attribution and acquisition details.

Working baseline acceptance requires source-bound certification and passing SOURCE
and REVIEW regressions. Independent scientific review and the existing per-requirement
qualification policy govern RELEASE_QUALIFIED. Optional verification and unavailable
historical evidence remain explicitly labelled. Preserve any historical evidence that
is available only in the original distribution.
