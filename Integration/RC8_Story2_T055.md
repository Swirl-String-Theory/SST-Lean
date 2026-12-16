# RC8 Story 2 · Uniform sixth-order twist remainder

The [Lean module](../SST/FiniteCore/TorusTwistAsymptotics.lean) proves the
scalar T054 twist expansion for positive longitudinal frequency `p`, positive
integer meridional frequency `q`, `k = q/p`, and `|b| ≤ β < 1`.

```text
Tw0 = -q [1 + (1-k²)b²/2 + 3(1-4k²+k⁴)b⁴/8] + R6
|R6| ≤ q C(k,β) |b|⁶
```

The code differentiates the reciprocal square root through order six on
the open positive-radicand domain. The square-root denominator is at
least `1-β` on the entire compact window. The explicit four-term
Pochhammer constant bounds the sixth derivative divided by `6!`. The
pointwise estimate applies Mathlib's Lagrange remainder theorem through
degree five. Rescaling the angular variable reduces the positive-integer
winding integral to one turn. A half-turn changes the cosine sign, cancels
the odd terms and gives evenness in the amplitude. The cosine-square and
cosine-fourth means are `1/2` and `3/8`.

| Story 2 obligation | Lean or diagnostic evidence |
|---|---|
| `allocate-t055` | [T055 theorem registry](../THEOREM_REGISTRY.json) |
| `evenness-moments` | `torusTwist_integral_odd_cos`, `torusNativeTwistIntegral_even`, `torusTwist_integral_cos_sq`, `torusTwist_integral_cos_four` |
| `coefficients` | `torusTwistTaylorFive_eq_taylorWithinEval`, `torusTwistTaylorFive_integral` |
| `remainder-bound` | `torusTwistIntegrand_contDiffAt`, `torusTwistIntegrand_sixthDerivative`, `torusTwistRemainderConstant_eq_sum`, `torusTwistIntegrand_sixthDerivative_bound`, `torusTwistIntegrand_taylor_bound`, `torusNativeTwistIntegral_fourthOrder_remainder` |
| `numerical-parity` | [Handoff runner](../Verification/itg_twist_numerical.py), [CPU results](../.lake/release-runs/rc8-story2-t055-20261215/T055_CPU.json) |

T055 concerns the scalar integral. The [T054 ribbon theorem](RC8_Story1_Ribbon.md)
identifies that integral with the actual native ribbon twist in its geometric
domain. The scalar estimate also holds at `b = 0`.

## Numerical and symbolic evidence

The handoff archive matched SHA-256
`97c1ba842aae3023c9379637199df07cb4e3ce30872e5d72a41905f17c62078f`.
The imported numerical runner and symbolic log matched their individual
manifest entries. The CPU runner passed all six checks across 70 cases
with 2,048 and 4,096 angular samples. The archive contained no dedicated
numerical test module. The local [regression tests](../Verification/test_itg_twist_numerical.py)
check the two reference coefficients, the evaluated remainder constant,
and the complete CPU scan. The handoff
[SymPy log](../.lake/release-runs/rc8-story2-t055-20261215/T055_SYMBOLIC_CHECK.log)
records symbolic coefficient and derivative checks. These are supplementary
diagnostics.

## Validation

The full Windows certification with `LEAN_NUM_THREADS=4` passed on 2026-12-15.
Lean replayed 95 modules, and the registry and axiom audits covered 1,442
declarations across 55 families. T055 has 14 kernel-checked declarations.
All 147 Python regressions passed, including the three numerical tests.
The two Lean smoke examples imported `SST` and instantiated the result
for `T(3,2)` at a negative amplitude and at the degenerate window
`β = b = 0`.

G0–G4 and G6 passed, and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this story.
[Windows certificate](../.lake/release-runs/rc8-story2-t055-20261215/windows/CERTIFICATE.json) ·
[Lean smoke source](../.lake/release-runs/rc8-story2-t055-20261215/T055Smoke.lean)

**Story 2 is complete.** The next story opens with the general native Gauss
linking obligation under T056.
