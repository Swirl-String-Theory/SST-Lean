---
name: S2 General Torus Self-Linking
overview: "T(p,q) reach, ribbon width, self-linking SL_m=m−pq — close T056 mathematical opens."
todos:
  - id: derive
    content: Exact claim + Lean statements + hypotheses
    status: completed
  - id: implement
    content: Lean endpoints (or explicit DEFERRED/BLOCKED)
    status: completed
  - id: numerical
    content: Pre-registered numerical gate if claimed
    status: completed
  - id: verify
    content: Kernel/certify + status vocabulary update
    status: completed
isProject: true
---

# S2 General Torus Self-Linking

Parent: [✅epic.plan.md](✅epic.plan.md). RC10 proof-execution tranche (not documentation-only).

## Exact mathematical claim

Under coprime (p,q) and uniform positive width/reach hypotheses, rotated-ribbon self-linking equals m−pq; meridian linking +1.

## Proposed Lean theorem-statements

  - `theorem torus_rotated_ribbon_safe_width ...` — KERNEL_VERIFIED
  - `theorem torusLk_meridian_eq_one ...` — KERNEL_VERIFIED (odd q)
  - `theorem torusLk_twisted_eq_m_sub_pq_odd` / `torusWoundRibbon_selfLinking_eq_m_sub_pq_odd` — KERNEL_VERIFIED (odd q)

## Minimal hypotheses

Coprime windings; R0>0; 0<b<1; explicit ε-reach; no electron targets.

## Existing Lean prerequisites

SST_T054–T056 inventory modules; RubanSelfLinkingIncrement pattern

## Named source modules

`SST/FiniteCore/TorusNativeLinking.lean`, `SST/FiniteCore/TorusSelfLinkingIncrement.lean`

## Numerical tests

`Verification/rc10_torus_linking_numerical.py` — CPU PASS on T(3,5) windings

## Acceptance criteria (pre-registered)

KERNEL_VERIFIED on the three endpoints; else PARTIAL

## Stop rules / blockers

Do not transfer T(2,3) certificates; BLOCKED if width proof invents PASS

## Physical application status

NOT_APPLICABLE / PHYSICAL_UNRESOLVED

## Work

- [x] Freeze claim + Lean names
- [x] Implement or mark BLOCKED/DEFERRED with evidence (odd-q MER+SL KERNEL_VERIFIED; even-q NT open)
- [x] Run numerical gate if claimed (else leave NOT_RUN and do not claim NUMERICAL_PASS)
- [x] Kernel/certify for landed Lean (`lake build SST.FiniteCore.TorusSelfLinkingIncrement` green; INC+MER+SL)
- [x] Update Trace status honestly (odd-q SL landed; even-q remains PARTIAL)

## Trace

| Field | Value |
|--------|--------|
| Status | PARTIAL (even-q meridian NT open) |
| Proof status | Width/INC/odd-q MER/odd-q SL_m=m−pq KERNEL_VERIFIED; even-q NT open |
| Numerical | CPU PASS (`rc10_torus_linking_numerical.py` SL; `rc10_torus_meridian_numerical.py` Lk≈1 on (2,3)/(3,5)/(4,5)) |
| Checkpoint | `.lake/rc10-checkpoints/20261217-s2-sl-m-sub-pq/` |
| Commit | owner-requested only |
