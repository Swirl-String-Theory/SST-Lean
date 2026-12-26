# SST_T090 · Berry holonomy and material swirl-tonic circulation

The local connection is `Im ⟨ψ,dψ⟩` on a normalized finite complex state.
A phase change `ψ ↦ exp(iχ)ψ` adds `dχ`. The exponentiated period is
invariant when the phase lift changes by an integer multiple of `2π`.
The mixed-derivative calculation gives the connection curvature and T012
supplies rectangular Stokes with its counterclockwise orientation.

The spin-half calculation uses the physical convention `i ⟨ψ,dψ⟩`, the
negative of the preceding imaginary-part convention. The two normalized
north-chart sections are eigenvectors of T076 `pauliVec` with eigenvalues
`+1` and `−1`. Their latitude phases are `∓Ω/2` for polar cap area
`Ω = 2π(1 − cos θ)`. On the equator both exponentiated phases agree with
the central `−1` of the T075 spin lift.

## Canon connections and hypotheses

- `eq:material_swirl_tonic_stokes` and `eq:material_swirl_tonic_holonomy`.
  Polar Stokes gives the circulation-normalized flux for a smooth planar
  disk with its induced orientation. Physical normalization uses the
  calibrated nonzero circulation scale `Γ₀`.
- `eq:material_swirl_tonic_nogauge`. A smooth gradient addition preserves
  the local curl. At positive density, a nonzero added gradient with
  nonnegative inner product with the original velocity raises kinetic
  energy. At that point a single parametrized path cannot have both
  material tangent velocities.
- `eq:canon_gauge_dimension_guard`. The dimension calculation uses real
  tangent coordinates for relative director rotations and traceless
  skew-Hermitian gauge coordinates. Right Maurer–Cartan uses a common
  mixed derivative and the product-rule identities for a local inverse.
  Emergence of interacting gauge fields and identification of a physical
  state bundle remain open.

[Berry and material Lean module](../SST/GeometricPhase/BerryHolonomy.lean) ·
[Spin-half Lean module](../SST/GeometricPhase/SpinHalfBerryPhase.lean) ·
[Theorem registry](../THEOREM_REGISTRY.json)
