---
name: S0 Minkowski Lorentz
overview: Implement SST/Relativity/Minkowski.lean with Minkowski form, Lorentz boosts, light-cone invariance, time dilation and collinear velocity composition; register SST_T081.
todos:
  - id: derive
    content: Exact claim + Lean statements + hypotheses
    status: completed
  - id: implement
    content: Lean endpoints in SST/Relativity/Minkowski.lean
    status: completed
  - id: registry
    content: THEOREM_REGISTRY SST_T081 + SST.lean import + README bullet
    status: completed
  - id: verify
    content: lake build Relativity module + Python suite
    status: completed
isProject: true
---

# Story S0 · Minkowski / Lorentz

Parent: [epic.plan.md](✅epic.plan.md).

## Exact mathematical claim

On `Fin 4 → ℝ` with signature `(−,+,+,+)`:

1. Minkowski inner product is bilinear and symmetric.
2. A map preserving the form preserves the light cone (`⟪v,v⟫ = 0`).
3. The standard boost of rapidity parameter `β` (`|β| < 1`) preserves the form.
4. `γ(β) · √(1 − β²) = 1` for `|β| < 1` (time-dilation factor identity).
5. Collinear boost composition `β ↦ (β₁+β₂)/(1+β₁β₂)` stays in `(-1,1)` and matches boost composition.

## Work

- [x] Author `SST/Relativity/Minkowski.lean`
- [x] Import from `SST.lean`
- [x] Register `SST_T081`
- [x] README Formal foundations bullet for T081
- [x] `lake build SST.Relativity.Minkowski` PASS
- [x] `Verification/test_minkowski_sr_s0.py` PASS (5 tests)

## Trace

- Epic: [epic.plan.md](✅epic.plan.md)
- Commit: `a60da9ab` — Add SST_T081 Minkowski SR Story S0 scaffolding.
