# Reproduce Checkpoint B

Extract RC8_CHECKPOINT_B_SOURCE.zip (or the SOURCE archive under export/) into a clean directory. Install the toolchain named in lean-toolchain and Python 3.12+ with requirements-release.txt. Run:

  python -B Verification/certify.py --report <out>/CERTIFICATE.json --evidence-dir <out>

Use the companion run_checkpoint_b.py against the frozen SOURCE/DELTA pair for reconstructability. GPU and G7–G9 remain NOT_RUN unless executed.
