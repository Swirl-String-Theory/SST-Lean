---
name: Story 2 T055 Sixth-Order Remainder
overview: Allocate SST_T055 and prove the thin-torus twist expansion through b^4 with an explicit uniform sixth-order remainder bound on every compact window |b|≤β<1.
todos:
  - id: allocate-t055
    content: Add SST_T055 to THEOREM_REGISTRY with exact names and open obligations
    status: pending
  - id: evenness-moments
    content: Prove odd-term vanishing and angular moments of cos^2 / cos^4
    status: pending
  - id: coefficients
    content: Prove A2/A4 pointwise and averaged expansion through b^4
    status: pending
  - id: remainder-bound
    content: Prove sixth-derivative identity and uniform |R6| ≤ q C(k,β) |b|^6
    status: pending
  - id: numerical-parity
    content: Run handoff itg_twist_numerical diagnostics; record CPU evidence
    status: pending
isProject: true
---

# Story 2 — T055 asymptotics with explicit sixth-order remainder (priority)

Parent: [epic.plan.md](epic.plan.md). After Story 1 (needs Tw0 identification for scientific closure; coefficient algebra may compile against the scalar integrand earlier if carefully scoped).

## Goal

Formalize

```text
Tw0 = -q [ 1 + (1-k²)b²/2 + 3(1-4k²+k⁴)b⁴/8 ] + R6
|R6| ≤ q C(k,β) |b|^6
```

with `k = q/p` and explicit `C(k,β)` from the ProofSpec (Pochhammer form). Do **not** replace Taylor + integral remainder by ring-algebra candidates alone.

## Mandatory endpoints

1. Smoothness of `f(b,c) = [1+2bc+(c²+k²)b²]^(-1/2)` on the compact window
2. Exact A2 / A4 coefficients; angular means `⟨c²⟩=1/2`, `⟨c⁴⟩=3/8`
3. Odd coefficients vanish under `t ↦ t+π/q`
4. Uniform bound on `|f^(6)|/6!` → integrated remainder
5. New module under `SST/FiniteCore/` (or dedicated ITG module imported via `SST.lean`)
6. Registry family `SST_T055` with exact declaration names

## Numerical (non-substituting)

- Import `itg_twist_numerical.py` + tests from handoff
- Record CPU PASS as diagnostic evidence only

## Verify

- [ ] Lean theorems compile; no `sorry` on registered endpoints
- [ ] SymPy checks from handoff retained as evidence notes, not Lean substitutes
- [ ] Numerical suite PASS (or failures pasted)
- [ ] Registry entry present; axioms allowlist unchanged (`propext`, `Classical.choice`, `Quot.sound`)

## Trace

| Field | Value |
|---|---|
| Commit | |
| Lean endpoints | |
| Numerical | |
