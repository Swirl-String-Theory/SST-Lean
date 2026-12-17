# RC10 Lean declaration dependency audit (PO-PROV-LEAN-DEP)

**Issued:** 2026-12-17T12:49:14Z
**Status:** evidence for provisional provenance; **PROPOSED_NOT_APPLIED**

This audit scans Lean sources that host sampled registry declarations for
calibrated-constant tokens. It does **not** mutate `THEOREM_REGISTRY.json`
and is **not** a global blocker for target-free symbolic mathematics.

## Summary

- Families audited: 3
- No calibrated tokens in sampled sources: 3
- Calibrated tokens present: 0
- Unresolved sources: 0

## SST_T015 (`INDEPENDENT_CANDIDATE`)

- Lean audit status: **NO_CALIBRATED_TOKENS_IN_SAMPLED_SOURCES**
- Sampled decls: 40 / 174
- Source files: SST/FiniteCore/BiotSavartVelocity.lean, SST/Vorticity/SelfHelicity.lean

## SST_T036 (`INDEPENDENT_CANDIDATE`)

- Lean audit status: **NO_CALIBRATED_TOKENS_IN_SAMPLED_SOURCES**
- Sampled decls: 40 / 771
- Source files: SST/FiniteCore/RubanAnalytic.lean, SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean, SST/FiniteCore/RubanFiniteCoreGeometry.lean, SST/FiniteCore/RubanGeometry.lean, SST/FiniteCore/RubanTubularCovariance.lean
- Missing in scan (sample): SST.FiniteCore.RubanFiniteCoreGeometry.aStar_lt_reach, SST.FiniteCore.RubanFiniteCoreGeometry.a_lt_reach, SST.FiniteCore.RubanFiniteCoreGeometry.a_pos, SST.FiniteCore.RubanFiniteCoreGeometry.hb0, SST.FiniteCore.RubanFiniteCoreGeometry.hb1, SST.FiniteCore.RubanFiniteCoreGeometry.supportDisk_subset_tubeDisk

## SST_T058 (`INDEPENDENT_CANDIDATE`)

- Lean audit status: **NO_CALIBRATED_TOKENS_IN_SAMPLED_SOURCES**
- Sampled decls: 7 / 7
- Source files: SST/FiniteCore/CurrentMoment.lean
