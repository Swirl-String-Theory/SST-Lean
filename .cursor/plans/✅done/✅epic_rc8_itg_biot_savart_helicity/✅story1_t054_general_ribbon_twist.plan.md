---
name: Story 1 T054 General Ribbon Twist
overview: Discharge the open T054 obligation by constructing an actual ThinTube.Ribbon for general coprime (p,q) and proving twistDensity equals the native reciprocal-speed density, connecting to torusNativeTwistIntegral.
todos:
  - id: centerline-embed
    content: Smooth regular embedded C_p,q centerline; positivity v_p,q; no transferred reach
    status: completed
  - id: native-frame
    content: Native U,H,T,B; prove B·U' = -pq/v on angular parameter
    status: completed
  - id: ribbon-instance
    content: Actual ThinTube.Ribbon on unit interval; twistDensity(s) = -pq/v(2πs)
    status: completed
  - id: integral-adapter
    content: Ribbon.twist = torusNativeTwistIntegral; framing increment via T047 reuse
    status: completed
  - id: registry-t054
    content: Update SST_T054 declarations/status; leave unresolved items explicit
    status: completed
isProject: true
---

# Story 1 — T054 general native ribbon twist (priority)

Parent: [✅epic.plan.md](✅epic.plan.md). Unified source-scope and authorization rules are normative. After Story 0 source intake and integration audit. No general tubular reach required for this Ribbon result.

## Goal

Close the geometric bridge that the thin-limit scalar theorem does **not** provide: an actual `ThinTube.Ribbon` for coprime `p,q ∈ ℕ>0`, `R0>0`, `0<b<1`, with

```text
twistDensity(s) = -pq / v_{p,q}(2π s)
Tw0 = torusNativeTwistIntegral p q b
```

Reuse T(2,3) machinery in [`RubanTwistedRibbon.lean`](../../../SST/FiniteCore/RubanTwistedRibbon.lean) as the template; generalize rather than duplicate the T036 proof body blindly.

## Mandatory endpoints

1. Centerline embedding / regularity for general coprime `(p,q)` (Bezout argument from ProofSpec)
2. Native frame identities → `B · U' = -pq / v`
3. Unit-interval Ribbon instance + continuous/integrable density
4. `Ribbon.twist = torusNativeTwistIntegral`
5. Framing: `Tw_m = Tw_0 + m` via existing T047 / winding connection (no new family)
6. Registry: extend `SST_T054` with exact Lean names; keep thin-limit theorem; mark remaining opens honestly

## Out of scope

- T055 Taylor remainder (Story 2)
- Self-linking / reach transfer (Story 3 / T056)
- Registering uncompiled `TorusTwistAlgebra` as production proof

## Verify

- [x] `lake build` modules importing the new/extended FiniteCore files
- [x] No `sorry` / `admit` / custom axioms in production path
- [x] Registry reverse-coverage / declaration kinds updated for new names
- [x] `python -B Verification/certify.py` scoped evidence dir for this story, or document `NOT_RUN` if deferred to Story 5

## Trace

| Field | Value |
|---|---|
| Commit | See Story 1 ledgers (centerline / frame / ribbon tranches, 2026-12-15) |
| Lean endpoints | `SST/FiniteCore/TorusRibbon.lean` (+ centerline/frame modules); registry `SST_T054` |
| Cert | `Integration/RC8_Story1_Centerline.md` · `RC8_Story1_NativeFrame.md` · `RC8_Story1_Ribbon.md` · `.lake/release-runs/rc8-story1-*-20261215/` |

## Additional exact scope

Prove regularity and injectivity modulo 2π (not on all ℝ), smooth periodic actual native Ribbon for p,q positive coprime integers, R0>0, 0<b<1. The scalar integral may allow wider real parameters; keep that separate. Prove the unit-interval measure change and scale invariance. Framing increment requires a smooth phase with the stated total increment. Do not infer twisted-edge separation or a finite-core certificate.
