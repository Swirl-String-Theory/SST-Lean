# SST-Lean research EPIC v0.1.0

Start with **EPIC.plan.md**. It integrates the complete, unchanged seven paper plans from 2026-12-26 through 2026-12-30; the latest P03 version is active, with its predecessor in archive/. DEPENDENCY_GRAPH.md gives execution order, THEOREM_CANDIDATES.md deduplicates mathematical obligations, VALIDATION_GATES.md specifies stop conditions, SOURCE_MANIFEST.json records hashes and provenance, SHA256SUMS.txt verifies archive contents. evidence/ contains reproducible exact P07 reference calculations (SymPy, not Lean proof). The original PDF sources remain outside the ZIP.

Extract to a private planning directory. First run `sha256sum -c SHA256SUMS.txt` from the extracted directory; then read EPIC.plan.md and the selected individual plan. Repo baseline is audited metadata only; recheck current repo before any implementation. No automatic changes, theorem-ID allocation or publication.
