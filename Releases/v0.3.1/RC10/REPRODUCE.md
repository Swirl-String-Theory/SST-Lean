# Reproduce RC10 Linux certification

1. Extract `SST-Lean_v0.3.1-RC10_SOURCE.zip`.
2. Install pinned Lean toolchain and `numpy==2.5.3`.
3. `export LEAN_NUM_THREADS=1`
4. `python -B Verification/certify.py --bootstrap --report out/CERTIFICATE.json --evidence-dir out`

Windows leanchecker historically failed reading Mathlib oleans on this host;
use Linux/WSL for kernel replay. G7–G9 remain NOT_RUN.
