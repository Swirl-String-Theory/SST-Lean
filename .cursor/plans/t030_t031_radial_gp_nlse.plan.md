# T030–T031 Single-Modulus and Radial GP/NLSE

## Claim
Assume an effective complex-field energy with cylindrical radial reduction. Derive the radial Euler–Lagrange equation by compactly supported variations away from the core singularity `r > 0`, state radial regularity and boundary hypotheses, and keep `ξ² = κ/λ` and any physical-radius identification as separate inputs (not derived conclusions).

## Lean module
`SST/FiniteCore/RadialGP.lean`

## Declarations
1. `radialEnergy` — effective 1D energy density in radius `r`
2. `radialEnergy_variation` — Gateaux / directional derivative under compactly supported `η`
3. `radial_eulerLagrange` — EL equation from vanishing first variation
4. `healingLength` — `ξ² = κ / λ` as a definitional input
5. `healingLength_not_radius` — explicit non-identification statement / lemma separating `ξ` from core radius
6. `radialGP_dimensions` — T001 check

## Related theorems
- `SST_T001` dimensions
- `SST_T019`–`SST_T020` radial energy / stationarity structure
- `SST_T029` Madelung decomposition of the radial ansatz

## Assumptions
- Variations supported in `{r > 0}`; singularity at `r = 0` excluded from the variation class
- Effective energy coefficients `κ, λ` are model inputs
- Identification of `ξ` with a physical core radius is external calibration

## Unresolved
- Full existence/regularity theory for singular cores
- Matching to exterior harmonic data (deferred to T032)
