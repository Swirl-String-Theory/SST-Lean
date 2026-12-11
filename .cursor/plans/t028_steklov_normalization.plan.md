# T028 Steklov Normalization

## Claim
Define an abstract exterior Dirichlet-to-Neumann (DtN) operator with explicit sign, prove symmetry and nonnegativity via the T026 Green identity, treat the constant zero mode, define the spectral quantity `M_max`, and state a conditional principal-symbol / heat-kernel normalization with an explicit error bound. Keep `N_RT = M_max L_cert²` unresolved as a physical/numerical normalizer.

## Lean module
`SST/FiniteCore/SteklovNormalization.lean`

## Declarations
1. `DtN` — abstract DtN map `φ ↦ ∂_n φ` with sign convention documented
2. `DtN_selfAdjoint` — symmetry from Green second identity (T026)
3. `DtN_nonneg` — nonnegativity for exterior harmonic potentials with suitable decay
4. `DtN_zeroMode` — constants map to zero (or are quotiented)
5. `M_max` — spectral quantity (definition / max retained mode count placeholder)
6. `heatKernel_normalizer_error` — conditional `|N_heat - N_symbol| ≤ ε` hypothesis form
7. `routeB_normalizer_unresolved` — statement that physical ID of `N_RT` is unresolved
8. `steklov_dimensions` — T001 check

## Related theorems
- `SST_T001` dimensions
- `SST_T026` Green identities and Neumann compatibility
- `SST_T027` scale covariance of DtN and `N_RT`

## Assumptions
- Exterior harmonic potentials with stated boundary regularity
- Zero-mode treatment explicit (quotient or projection)
- Principal-symbol / heat-kernel identification requires an error bound before use

## Unresolved
- Concrete spectrum for a knot complement
- Certified heat-kernel vs principal-symbol error for Route-B BEM
