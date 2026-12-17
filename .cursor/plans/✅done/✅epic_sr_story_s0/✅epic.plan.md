---
name: Epic SR Story S0
overview: Hand-rolled Minkowski/Lorentz scaffolding on ℝ⁴ (no Lorentzian mathlib dependency); first SR theorem family SST_T081 after Electron Closure contract band T060–T080.
todos:
  - id: story00
    content: Story S0 Minkowski/Lorentz Lean + registry + build gate
    status: completed
isProject: true
---

# Epic · SR Story S0 (Minkowski / Lorentz)

## Goals

- Establish a Lean special-relativity starter module under `SST/Relativity/` without waiting on Lorentzian geometry in mathlib.
- Prove light-cone invariance for form-preserving maps, concrete boost preservation, time-dilation γ-identity, and collinear velocity composition.
- Register **SST_T081** (do not allocate T060–T080; those remain Electron Closure contracts).

## Story index

| Story | Plan | Status |
|-------|------|--------|
| S0 Minkowski / Lorentz | [✅story00_minkowski_lorentz.plan.md](✅story00_minkowski_lorentz.plan.md) | completed |

## Trace

- Parent decision: owner plan `RC10 publish, then SR Story S0` (chat execute).
- Verify: `lake build SST.Relativity.Minkowski` PASS; `Verification.test_minkowski_sr_s0` 5/5 PASS.
- Commit: `a60da9ab` — Add SST_T081 Minkowski SR Story S0 scaffolding.

## Out of scope

- Madelung QuantumBridge port
- GR / Christoffel / Bianchi
- RC10 recertify / CURRENT promotion
- Allocating T060–T080 into the live registry
