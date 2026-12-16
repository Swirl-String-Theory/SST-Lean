---
name: Story 2 T055 Sixth-Order Remainder
overview: Allocate SST_T055 and prove the thin-torus twist expansion through b^4 with an explicit uniform sixth-order remainder bound on every compact window |b|≤β<1.
todos:
  - id: allocate-t055
    content: Add SST_T055 to THEOREM_REGISTRY with exact names and open obligations
    status: completed
  - id: evenness-moments
    content: Prove odd-term vanishing and angular moments of cos^2 / cos^4
    status: completed
  - id: coefficients
    content: Prove A2/A4 pointwise and averaged expansion through b^4
    status: completed
  - id: remainder-bound
    content: Prove sixth-derivative identity and uniform |R6| ≤ q C(k,β) |b|^6
    status: completed
  - id: numerical-parity
    content: Run handoff itg_twist_numerical diagnostics; record CPU evidence
    status: completed
isProject: true
---

# Story 2 — T055 asymptotics with explicit sixth-order remainder (priority)

Parent: [✅epic.plan.md](✅epic.plan.md). Unified source-scope and authorization rules are normative. After Story 0 and availability of the scalar integral; prioritize Story 1 first. If its actual Ribbon bridge is blocked, the scalar Taylor theorem may still be proved, but the geometric identification stays OPEN. No scientific closure follows from either.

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

- [x] Lean theorems compile; no `sorry` on registered endpoints
- [x] SymPy checks from handoff retained as evidence notes, not Lean substitutes
- [x] Numerical suite PASS (or failures pasted)
- [x] Registry entry present; axioms allowlist unchanged (`propext`, `Classical.choice`, `Quot.sound`)

## Trace

| Field | Value |
|---|---|
| Commit | See `Integration/RC8_Story2_T055.md` |
| Lean endpoints | `SST/FiniteCore/TorusTwistAsymptotics.lean`; registry `SST_T055` (14 theorems) |
| Numerical | Handoff CPU suite PASS (70 cases); `.lake/release-runs/rc8-story2-t055-20261215/windows/CERTIFICATE.json` |

## Explicit remainder (from handoff)

For k=q/p, 0≤β<1, |b|≤β, c∈[-1,1], set D=1+k², L=1−β, H=2(1+Dβ).

```text
C(k,β) = Σ_{j=0}^3 (1/2)_{6-j} H^(6-2j) D^j / ((6-2j)! j! L^(13-2j))
|R6| ≤ q C(k,β) |b|^6
```

Use the actual sixth derivative bound and Taylor through degree five; cancel averaged odd terms, then integrate the uniform bound. Record scalar vs actual Ribbon endpoints separately. β=0 is trivial; no thin-limit embedding claim at b=0 for p>1.
