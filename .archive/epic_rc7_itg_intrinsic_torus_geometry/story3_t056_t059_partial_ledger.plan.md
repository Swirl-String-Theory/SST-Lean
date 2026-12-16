---
name: Story 3 T056-T059 Partial Ledger
overview: Register T056–T059 as PARTIAL families with explicit proof obligations and minimal declaration stubs only where analytically ready; no false kernel-checked claims.
todos:
  - id: t056-sl
    content: "T056: native outward push-off + SL=m-pq strategy; no T(2,3) reach transfer"
    status: pending
  - id: t057-gear
    content: "T057: q|ell*m stabilizer criterion; reuse T053 under explicit lattice hypotheses"
    status: pending
  - id: t058-nogo
    content: "T058: classical current-moment no-go + correction-current criterion"
    status: pending
  - id: t059-anomaly
    content: "T059: conditional a_geom coefficients via T055; keep QED discrepancy; no fitting"
    status: pending
isProject: true
---

# Story 3 — T056–T059 PARTIAL ledger

Parent: [epic.plan.md](epic.plan.md). After Story 2 for T059 coefficient dependence; T056–T058 may proceed in parallel as ledger-first work.

## Goal

Capture the handoff analytics as **explicit registry obligations** and, where Lean-ready, minimal sorry-free definitional stubs. Default status: PARTIAL / open proofs. Do not mark families kernel-checked without evidence.

## Family endpoints (from ProofSpec)

| ID | Target | Hard forbid |
|---|---|---|
| T056 | `SL = m − pq` via native outward `b ↦ b+ε/R0` | Transferring `reach(T(2,3))` |
| T057 | Exact `C_ℓ` stabilizer ⇒ `q ∣ ℓ m` | Claiming Euler dynamics selects sectors |
| T058 | Proportional current ⇒ `g=1`; correction-current identity | Identifying hydrodynamic twist with physical `g` |
| T059 | Conditional `a_geom` series vs QED second-order coeff | Fitting `b` or corrections to α / anomaly |

## Verify

- [ ] Registry entries exist with unresolved obligations listed
- [ ] Any Lean added is sorry-free or explicitly unregistered
- [ ] Complementary ledger / VALIDATION note updated; no RELEASE_QUALIFIED change

## Trace

| Field | Value |
|---|---|
| Commit | |
| Status | PARTIAL expected |
