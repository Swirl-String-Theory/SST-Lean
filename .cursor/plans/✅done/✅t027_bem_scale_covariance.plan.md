# T027 BEM Scale Covariance

## Claim
Under a positive uniform dilation `x ↦ λx` (`λ > 0`), prove continuous transformation laws for surface area (`λ²`), outward normals (invariant), harmonic gradients (`λ⁻¹`), and circulation-normalized kinetic energy. Separate continuous identities from discretization hypotheses. Encode the archived BEM scale roles: `r_c ≡ R_horn`, `a_tube = R_horn / χ_h`, `ℓ_K^phys = 2 a_tube L_cert`, `N_RT = M_max L_cert²`.

## Lean module
`SST/FiniteCore/BEMScaleCovariance.lean` (imported from `SST.lean`)

## Declarations
1. `dilate` / `dilateVector` — point and vector dilation by `λ`
2. `surfaceArea_scale` — area scales as `λ²`
3. `normal_invariant` — unit outward normal is dilation-invariant
4. `grad_scale` / `harmonicGradient_scale` — gradients scale as `λ⁻¹`
5. `circulation_scale` — circulation scales as `λ` under velocity scaling `λ⁰` (or document the chosen convention)
6. `normalizedEnergy_scale` — `E/(ρ Γ² L)` is dilation-invariant under consistent scaling
7. `a_tube_of_horn` — `a_tube = R_horn / χ_h`
8. `physicalLength_of_certified` — `ℓ_K^phys = 2 a_tube L_cert`
9. `routeB_normalizer` — `N_RT = M_max L_cert²` (definition; physical status unresolved)
10. `bemScale_dimensions` — T001 dimension check

## Related theorems
- `SST_T001` dimensions
- `SST_T002` circulation
- `SST_T017` kinetic energy
- `SST_T026` exterior harmonic / cut-domain energy

## Assumptions
- Continuous identities on smooth surfaces; no BEM mesh assumed
- Scale roles follow archived `BEM_SCALE_ROLE_CONVENTION.md` (not yet SHA-pinned)
- Horn-effective `N_eff` excluded unless a separate scan is declared

## Unresolved
- Pin RouteB_BEM archive SHA-256
- Discrete BEM quadrature / mesh convergence (`NOT_RUN`)
