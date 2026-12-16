# RC8 Story 1 · Unit-interval ribbon and twist

The [Lean module](../SST/FiniteCore/TorusRibbon.lean) packages the verified
centerline and native frame as an actual `ThinTube.Ribbon` on `[0,1]`.
The constructor proves regularity, unit normal, orthogonality and simplicity
with only the seam labels identified. The centerline and normal are smooth
periodic lifts. The angular map `t = 2πs` rescales the derivative and cancels
the `2π` in the Ribbon density. The resulting density is continuous and
integrable. The twist equals `torusNativeTwistIntegral p q b` and is
independent of the positive scale `R0`.

The framed variant rotates the native normal by a smooth real phase with
endpoint increment `2πm`. The rotated frame adds the angular phase rate to
the density. Changing variables and integrating the phase derivative gives
`Tw_m = Tw_0 + m`. The uniformly wound ribbon specializes this result to
`χ(t) = mt`.

| Story 1 obligation | Lean evidence |
|---|---|
| `centerline-embed` | `torusCenterline_deriv_ne_zero`, `torusCenterline_period_multiple`, `torusCenterlineCircle_isClosedEmbedding` |
| `native-frame` | `torusNativeBinormal_decompose`, `torusNativeBinormal_inner_deriv_normal` |
| `ribbon-instance` | `torusNativeRibbon`, `torusNativeRibbon_smooth_periodic`, `torusNativeRibbon_twistDensity`, `torusNativeRibbon_twistDensity_continuous`, `torusNativeRibbon_twistDensity_integrable` |
| `integral-adapter` | `torusNativeRibbon_twist_eq_integral`, `torusNativeRibbon_twist_scale_invariant`, `torusFramedRibbon_twistDensity`, `torusFramedRibbon_twist_eq_native_add_winding`, `torusWoundRibbon_twist_eq_integral_add_winding` |
| `registry-t054` | 31 kernel-checked declarations, including `torusNativeTwistIntegral_tendsto_thin`, in the [theorem registry](../THEOREM_REGISTRY.json). |

## Validation

The focused Lean check with warnings treated as errors passed. The full
Windows certification with `LEAN_NUM_THREADS=4` passed on 2026-12-15. It
replayed 94 modules, checked 1,428 registered declarations, and passed all
144 regressions. All 241 normalized inputs matched the final certificate.
Two smoke examples imported `SST` and instantiated the actual ribbon for
`T(3,5)` with a varying smooth phase and with uniform winding `−2`.
[Smoke result](../.lake/release-runs/rc8-story1-ribbon-20261215/SMOKE_RESULT.json) ·
[Final certificate](../.lake/release-runs/rc8-story1-ribbon-20261215/windows-retry/CERTIFICATE.json)

The initial certification passed kernel replay and failed reverse theorem
coverage. It identified two Lean-generated congruence lemmas from the native
and framed constructors. The retry passed with these names recorded as
generated in the exact coverage manifest.
[Initial certificate](../.lake/release-runs/rc8-story1-ribbon-20261215/CERTIFICATE.json)

G0–G4 and G6 passed, and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this story.

**Story 1 is complete.** The next story concerns the uniform sixth-order
remainder of the scalar torus twist integral.
