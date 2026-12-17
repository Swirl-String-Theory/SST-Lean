# RC10 S9 — Interim evidence pack

**Issued:** 2026-12-17  
**Status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED=false` · no CURRENT advance  
**G7–G9:** deferred to v0.4.0 (`NOT_RUN`; do not invent PASS)

## Scope

Package honest evidence for landed RC10 Lean+numerical endpoints under G0–G6
discipline. This is **not** a release-qualified certification pack.

## Landed KERNEL_VERIFIED (selected)

| Story | Obligation | Endpoint / claim |
|-------|------------|------------------|
| S1 | PO-S1-KE-* | Kinetic energy nonneg/pos/scaling |
| S2 | PO-S2-T056-WIDTH | Uniform normal separation / safe width |
| S2 | PO-S2-INC-01 | `Lk(Y_m)=Lk(Y_0)+m·Lk(M_ε)` |
| S2 | PO-S2-MER-01 | Odd-`q` meridian `+1` |
| S2 | PO-S2-SL-FINAL | Odd-`q` `SL_m=m−pq` |
| S3 | PO-S3-H-T23 | T(2,3) `H=Γ²(m−6)` reuse |
| S3 | PO-S3-H-GEN | Odd-`q` `H=Γ²(m−pq)` (T015 + SL) |
| S4–S6 | (PARTIAL cores) | Moments / Euler obstruction / `j_corr` geometry as previously recorded |

## Open / PARTIAL / DEFERRED (do not upgrade)

- Even-`q` meridian +1 / SL / H (NT)
- S4 carrier-specific velocity decay; boost inertia DEFERRED
- S5 concrete `curl(u×ω)≠0` residual witness
- S6 physical EM/spin coupling for `j_corr`
- S7 symplectic/spin DEFERRED
- S8 anomaly independence UNRESOLVED
- **PO-S9-CERT-01** final combined G0–G6 pack: **BLOCKED** until remaining PARTIALs are closed or explicitly scoped out; G7–G9 stay deferred

## Checkpoints

- `.lake/rc10-checkpoints/20261217-s1-energy-moments/`
- `.lake/rc10-checkpoints/20261217-s2-normal-width/`
- `.lake/rc10-checkpoints/20261217-s2-meridian-odd/`
- `.lake/rc10-checkpoints/20261217-s2-sl-m-sub-pq/`
- `.lake/rc10-checkpoints/20261217-s3-h-gen-odd/`

## Certify / CI

- Targeted: `lake build SST.FiniteCore.TorusSelfLinkingIncrement` — PASS (SL/H land)
- Full `python -B Verification/certify.py` G0–G6 replay for the SL/H delta: **NOT_RUN** in this interim pack
- G7–G9: **NOT_RUN** (deferred)

## References

- Queue: `Integration/RC10_PROOF_OBLIGATION_QUEUE.json`
- Epic: `.cursor/plans/✅done/✅epic_rc10_electron_closure_proof/✅epic.plan.md`
- VALIDATION: `VALIDATION.md` (RC10 odd-q SL/H section)
