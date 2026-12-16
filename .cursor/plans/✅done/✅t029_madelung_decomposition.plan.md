# T029 Madelung Decomposition

## Claim
On the smooth positive-amplitude locus `F > 0`, prove the Madelung norm decomposition `‖∇(F exp(iθ))‖² = ‖∇F‖² + F² ‖∇θ‖²`, define hydrodynamic velocity `u = κ ∇θ`, record the quantum-pressure structure, prove local patch compatibility (`θ₁ - θ₂ ∈ 2πℤ`), and obstruct a global phase when a loop has nonzero winding.

## Lean module
`SST/FiniteCore/MadelungDecomposition.lean`

## Declarations
1. `madelungWave` — `ψ = F * exp(I * θ)` (complex scalar on ℝ³ / spacetime slice)
2. `madelung_norm_sq` — gradient norm identity on `F > 0`
3. `hydroVelocity` — `u = κ ∇θ`
4. `quantumPressure_density` — formal quantum-pressure term from amplitude
5. `phase_patch_compatible` — difference of phases is multiple of `2π`
6. `no_global_phase_of_nonzero_winding` — link to T026 period obstruction
7. `madelung_dimensions` — T001 check

## Related theorems
- `SST_T001` dimensions
- `SST_T017` kinetic energy density
- `SST_T026` `no_global_potential_of_nonzero_period` / circulation periods

## Assumptions
- Smooth real amplitude `F` and phase `θ` on an open set where `F > 0`
- Global phase requires zero winding on every closed loop in the domain

## Unresolved
- Treatment of nodal set / vortex-line singularities
- Global single-valued phase on a punctured exterior
