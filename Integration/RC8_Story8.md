# RC8 Story 8 · A1–A7 whole-space Biot–Savart velocity

**Status:** EXECUTE complete · A1–A7 `PROOF_DECLARED` (no PARTIAL block) · certify `PASS`  
**Date:** 2026-12-16  
**Parent:** RC8 epic · Story 6 `KEEP_VERIFIED` + `RC8 EXECUTE` · Story 7 P0 field certificate (PASS)  
**Registry:** 116 new declarations under existing `SST_T015` (no new family, no exclusions)  
**Scientific status:** `EXPLORATORY_NOT_CERTIFIED` · `RELEASE_QUALIFIED=false` · G7–G9 `NOT_RUN`

## Locked definition

```text
u(x) = (1/(4π)) ∫ ω(y) × (x − y) / ‖x − y‖³ dy      over EulerSpace3 (Lebesgue/Bochner)
```

Lean: `SST.FiniteCore.biotSavartVelocity` in
[`SST/FiniteCore/BiotSavartVelocity.lean`](../SST/FiniteCore/BiotSavartVelocity.lean).
Representations proved without extra hypotheses:

- `biotSavartVelocity_eq_integral_biotSavartKernel`: reuses the T011 filament kernel,
  `u(x) = ∫ biotSavartKernel y (ω y) x dy`.
- `biotSavartVelocity_eq_convolution`: `u = K ⋆ ω` (Mathlib convolution) with the Newtonian kernel
  `K(z) = z/(4π‖z‖³)` and the pairing `(k, w) ↦ w × k`.

## Modules

| Module | Role |
|---|---|
| [`SST/FiniteCore/NewtonianKernel.lean`](../SST/FiniteCore/NewtonianKernel.lean) | `newtonKernel`, local integrability, Plummer regularization, weak `curl K = 0` and `div K = δ₀` |
| [`SST/FiniteCore/BiotSavartVelocity.lean`](../SST/FiniteCore/BiotSavartVelocity.lean) | Locked definition, A1–A5, A7, A6 flux side, RC7 certificate application |
| [`SST/FiniteCore/BiotSavartCirculation.lean`](../SST/FiniteCore/BiotSavartCirculation.lean) | Polar Stokes identity, Ruban frame orientation, A6 boundary circulation |

All three are imported from `SST.lean` directly after `RubanFiniteCoreFieldCertificate`.
Reused assets: `ThinTube.biotSavartKernel` / `ThinTube.cross` (FilamentLinking),
`Helicity.div` / `Helicity.curl` / `ThinTube.vorticity`, `rubanFiniteCoreTimeIndependentLift`,
`rubanFiniteCore_div_x`, `RubanFiniteCoreFieldCertificate`, the V5 circulation identity and the
RC7 frame lemmas.

## Analytic route (no differentiation of the singular kernel)

1. **Derivative transfer.** `HasCompactSupport.hasFDerivAt_convolution_right` /
   `contDiff_convolution_right` put every x-derivative on the compactly supported smooth source:
   `∂ᵥu(x) = ∫ ∂ᵥω(x − t) × K(t) dt` (`fderiv_biotSavartVelocity_apply`). The kernel only needs
   local integrability (`locallyIntegrable_newtonKernel`, radial integration of `1/r²`).
2. **Singular contributions.** Two weak kernel identities against `ψ ∈ C¹_c(ℝ³)`:
   - `integral_inner_newtonKernel_mul_fderiv_symm`: `∫ ⟪w, K⟫ ∂ᵥψ = ∫ ⟪v, K⟫ ∂_wψ` (weak `curl K = 0`);
   - `integral_fderiv_apply_newtonKernel`: `∫ ∇ψ · K = −ψ(0)` (weak `div K = δ₀`).
3. **Controlled regularization.** Both are proved for the smooth Plummer kernel
   `K_ε(t) = t/(4π(‖t‖² + ε²)^{3/2})` by whole-space integration by parts
   (`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`). `ε_n = 1/(n+1) → 0` uses
   dominated convergence with the ε-uniform locally integrable majorant `‖w‖ ‖K‖ |φ|`
   (`abs_regKernelComp_le`). The δ-mass comes from `div K_ε = η_ε`, the scaling `η_ε = ε⁻³ η₁(·/ε)`
   and the exact normalization `∫ η₁ = 1` (`integral_regDelta_one`), from
   `EuclideanSpace.volume_ball_fin_three` and the radial primitive `y³/(3(y²+1)^{3/2})`.
4. **Assembly.** Coordinate coefficients `biotSavartCoeff ω x i j k = ∫ Kₖ(t) ∂ⱼωᵢ(x − t) dt`
   satisfy symmetry in `(j, k)`, the δ-trace `Σⱼ I(i,j,j) = ωᵢ(x)` and, for `div ω = 0`,
   `Σᵢ I(i,i,k) = 0`. Divergence and curl are linear combinations of these coefficients.

## Endpoints

| Block | Claim | Lean endpoint(s) | Hypotheses |
|---|---|---|---|
| A1 | Measurability and absolute integrability of the integrand in `y` | `integrable_biotSavartIntegrand`, `integrable_biotSavartKernel_slice`, `integrable_cross_newtonKernel` | `ω` continuous, compact support |
| A2 | Regularity of `u` | `biotSavartVelocity_contDiff` (`C^n` for `ω ∈ C^n_c`, any `n : ℕ∞`), `biotSavartVelocity_continuous`, `hasFDerivAt_biotSavartVelocity`, `fderiv_biotSavartVelocity_apply` | `ω ∈ C^n`, compact support |
| A3 | `div u = 0` | `biotSavartVelocity_helicity_div_eq_zero` (Helicity convention), `biotSavartVelocity_div_coords` | `ω ∈ C¹`, compact support (no `div ω` hypothesis) |
| A4 | `curl u = ω` | `biotSavartVelocity_helicity_curl`, `biotSavartVelocity_curl_eq` (function equality of `Helicity.curl` components), `biotSavartVelocity_vorticity` (`ThinTube.vorticity`, the T015 interface) | `ω ∈ C¹`, compact support, `∀ y, rubanFiniteCore_div_x ω y = 0` |
| A5 | Far-field decay and finite energy | `norm_biotSavartVelocity_le` (explicit `‖crossCLM‖/π · ‖ω‖_{L¹}/‖x‖²` for `‖x‖ ≥ 2R`), `biotSavartVelocity_decay` (`O(‖x‖⁻²)`), `integrable_norm_sq_biotSavartVelocity` (`‖u‖² ∈ L¹`), `integral_eq_zero_of_div_x_eq_zero` (`∫ω = 0`), `norm_newtonKernel_sub_le`, `norm_biotSavartVelocity_le_cube`, `biotSavartVelocity_decay_cube` (`O(‖x‖⁻³)`) | `O(‖x‖⁻²)`/energy: continuous + compact support. `∫ω = 0` and `O(‖x‖⁻³)`: additionally `C¹` and `div ω = 0` |
| A6 | Stokes circulation on admissible cross-sections, matching V5 `Γ` | `circulation_polar_eq_curl_flux` (general polar Stokes on a flat disk), `rubanTorusNormal_cross_binormal` (`N × B = T`), `hasDerivAt_rubanCrossSectionLoop`, `RubanFiniteCoreFieldCertificate.velocity_vorticity_flux_eq_Gamma`, `RubanFiniteCoreFieldCertificate.velocity_boundary_circulation_eq_Gamma` | `u ∈ C¹`; Ruban: V0 geometry, cross-section radius `aStar`, any `t` |
| A7 | Linearity and positive homothetic scaling | `biotSavartVelocity_smul` (unconditional), `biotSavartVelocity_add` (continuous, compact support), `biotSavartVelocity_homothety`: `ω_s(y) = ω(y/s)`, `s > 0` ⇒ `u_s(x) = s · u(x/s)` (unconditional) | as listed |

Compact support of `u` is **not** claimed. Only decay is proved.

## Application to the RC7 field certificate

For every `c : RubanFiniteCoreFieldCertificate` (native, angular and equal-arclength phases),
`c.velocity := biotSavartVelocity c.omega` satisfies, with all hypotheses discharged from the
Story 7 certificate:

- `velocity_integrand_integrable`, `velocity_eq_integral_biotSavartKernel` (A1)
- `velocity_contDiff : ContDiff ℝ ∞ c.velocity`, `velocity_continuous` (A2)
- `velocity_helicity_div_eq_zero` (A3)
- `velocity_curl_eq_omega`, `velocity_vorticity_eq_omega` (A4)
- `velocity_decay`, `velocity_decay_cube`, `velocity_energy_integrable`, `omega_integral_eq_zero` (A5)
- `velocity_vorticity_flux_eq_Gamma`, `velocity_boundary_circulation_eq_Gamma` (A6)
- `velocity_smul`, `velocity_homothety` (A7)

## Open obligations (not claimed here)

| Item | Owner |
|---|---|
| Strand current `RepresentsCurrent`, `SelfRealization` witness and coherent-ribbon homotopies for the RC7 field | Complete in Story 9 (B1–B5) |
| Exact finite-core helicity `H = Γ²(m − 6)` | Complete in Story 9 (B4–B5) |
| Euler stationarity, Electron Closure, any physical closure | Not in scope (explicit non-claims) |
| Compact support of `u` | Not claimed (false in general); decay only |
| Circulation around loops other than the RC7 normal cross-section boundary of radius `aStar` | Not claimed |
| Independent numerical diagnostics of the near-singular quadrature | Complete for the reference CPU lane in Story 10 |

The T015 registry entry records the Story 9 obligation explicitly.

## Integrity constraints observed

- No `sorry`, `admit`, custom axioms or uncompiled production stubs. The axiom audit allows only
  `propext`, `Classical.choice` and `Quot.sound`.
- No α, anomaly or radius fitting. No toolchain or Mathlib change. No RC7 archive edits.
- No git commit or push. Series pointers unchanged.
- No new theorem family; `SST_T015` extended (related theorems now include `SST_T036`).

## Verification

| Check | Result |
|---|---|
| Focused `lake build` of the three modules | PASS (no warnings in the new modules) |
| Full `lake build` | PASS (3179 jobs) |
| Certify evidence dir | `.lake/release-runs/rc8-story8-biot-savart-20261216/windows/` (`certify.log`, `kernel-replay.log`, `axiom-audit.json`) |
| Certify `execution_status` | `PASS` (online source pins, `LEAN_NUM_THREADS=4`) |
| Certificate SHA-256 | `9852a3cf78dfdd9f582a430d276f06a39c8a03b017b3daeea12a254f9df27b7f` (`CERTIFICATE.json` = `certification-report.json`) |
| G0 registry | PASS · 59 IDs · 1607 declarations |
| G2 kernel | PASS · 103 modules (adds NewtonianKernel, BiotSavartVelocity, BiotSavartCirculation) |
| G3/G4 audit | PASS · 1607 registered · UNCLASSIFIED 0 · substantive_proofs 1032 · 0 unregistered public theorems · 0 stale exclusions |
| G1 / G5 | PASS · 48 inventory entries · dependency audits executed (routes unchanged: TARGET_DEPENDENT / UNRESOLVED) |
| G6 regressions | PASS · 161 tests |
| G7–G9 | `NOT_RUN` |
