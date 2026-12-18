# Reproduce / inspect broken RC10 package

1. Extract `SST-Lean_v0.3.1-RC10_SOURCE.zip`.
2. Inspect Lean proofs under `SST/FiniteCore/` (self-linking / helicity / energy).
3. Do **not** treat `CERTIFICATION_EVIDENCE` as a PASS certificate.
4. To attempt a real final certificate later, re-run Windows/Linux
   `export_release.py --certify-candidate` against a freshly prepared candidate
   with an isolated Mathlib dependency cache (no shared IDE junction), then
   promote only if `execution_status=PASS`.

G7–G9 remain deferred. Scientific status: EXPLORATORY_NOT_CERTIFIED.
