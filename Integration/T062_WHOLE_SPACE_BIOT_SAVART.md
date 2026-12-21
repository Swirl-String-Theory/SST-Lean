# T062 · Whole-space Biot–Savart velocity

The [T062 contract](RC9_T061_T065_CONTRACTS.json) reuses the registered family
`SST_T015`. The construction and the new similarity theorems use the
unregularized free-space kernel on all of Euclidean three-space.

## What Lean proves

| Result | Verified hypotheses |
| --- | --- |
| Absolute integrability of the kernel slice at each point, continuous velocity, finite kinetic energy, and velocity decay of order `‖x‖⁻²` | Continuous, compactly supported vorticity |
| `Cⁿ` velocity and differentiation through the convolution | Compactly supported `Cⁿ` vorticity |
| `div u = 0` | Compactly supported `C¹` vorticity |
| `curl u = ω`, zero integral of `ω`, and the improved `‖x‖⁻³` velocity decay | Compactly supported `C¹` vorticity with `div ω = 0` everywhere |
| Exact translation and positive dilation of the velocity, and the transformed kinetic-energy integral | A translation `a ∈ ℝ³` and `s > 0` for dilation. Continuity and compact support give finite kinetic energy. |
| The whole-space integral of `u · ω` equals `Helicity.total` and is invariant under the normalized similarity | Compactly supported `C¹` vorticity with `div ω = 0` everywhere |

The construction and the first four rows are in
[BiotSavartVelocity.lean](../SST/FiniteCore/BiotSavartVelocity.lean).
[BiotSavartSimilarity.lean](../SST/FiniteCore/BiotSavartSimilarity.lean)
proves that for `ωₐ,ₛ(y) = s⁻² ω(s⁻¹(y−a))`,

\[
u_{a,s}(x) = s^{-1} u(s^{-1}(x-a)),\qquad
H[u_{a,s}] = H[u],\qquad E[u_{a,s}] = s\, E[u].
\]

The vorticity factor is the reciprocal of the cross-sectional area factor.
Lean proves preservation of smoothness and compact support, and computes
`div ωₐ,ₛ(y) = s⁻³ div ω(s⁻¹(y−a))`. The transformed curl therefore follows
by applying T015 to `ωₐ,ₛ`. In the helicity integral the product of velocity
and vorticity contributes `s⁻³` and the change of volume contributes `s³`.
The change from Cartesian product measure to Euclidean space uses the
measure-preserving coordinate equivalence.

## Ruban dependencies

- **T036.** The finite-core certificate supplies the native embedded tube
  and smooth compactly supported solenoidal vorticity. Its geometry uses
  `R₀ > 0`, `3/20 ≤ b ≤ 39/250` and
  `0 < aStar < a < 0.140385 R₀`. Its cross-section flux is the supplied
  real circulation `Γ`. The phase is smooth with periodic derivative.
- **T015.** The actual Biot–Savart field, the cross-section circulation
  result and the finite-width coherent-strand self-helicity give the
  analytical bridge from the T036 source. Time independence here is the
  choice of a spatial lift used to evaluate T010's total helicity.
- **T061 and T056.** With the phase increment `χ(q+2π) = χ(q)+2πm`,
  `m ∈ ℤ`, T061 identifies the actual Ruban helicity with `Γ²` times the
  Gauss self-linking of the T056 `(2,3)` reference ribbon. The new
  `similarVelocity_totalHelicity_eq_torus_linking` transports this value
  to every translated and positively dilated velocity. T056 gives
  `m−6` on the common interval of sufficiently small positive reference
  widths. That reference width and the vorticity support radius are
  separate parameters.

## Open obligations

- A uniqueness statement for the whole-space div–curl problem with a
  specified class at infinity is outside this proof. Extending the
  Biot–Savart results to noncompact or less regular vorticity requires
  additional estimates and a suitable function space.
- Steady Euler requires a pressure whose gradient satisfies the
  momentum equation. A compatible time-dependent Euler flow is needed
  for material transport or stability conclusions. The time-independent
  lift and the helicity value alone supply neither.
- General coprime T056 torus knots still require a matching finite-core
  carrier and coherent strand-current realization. The formula for the
  reference ribbon is geometric and applies under its own hypotheses.
- Absolute velocity moments require stronger, carrier-specific decay
  than the proved `‖x‖⁻³` bound. The circulation, phase and core size
  remain model inputs.
