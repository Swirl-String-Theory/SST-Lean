# Reproduce the release

Extract SOURCE into a clean directory. Install the toolchain named in lean-toolchain and use Python 3.12 or newer with requirements-release.txt. Execute python -B Verification/certify.py --bootstrap --report <out>/CERTIFICATE.json --evidence-dir <out> to build and replay the default library. Run the wrapper's --test-isolated on SOURCE and REVIEW to check the Python regressions. Network or prepopulated exact dependency caches are required. Offline reconstruction has status NOT_RUN. EulerBridge has its own instructions and locks.

No standalone SST-Lean license file was available in the frozen source. Preserve existing attributions and consult the release owner about redistribution.
