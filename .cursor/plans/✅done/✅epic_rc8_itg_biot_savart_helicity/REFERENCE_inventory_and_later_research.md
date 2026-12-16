## Source inventory and reusable signatures

### RC7 finite-core field (preserve; do not duplicate theory)

| Asset | Module | Role |
|---|---|---|
| `RubanFiniteCoreGeometry` + `aStar` | [`SST/FiniteCore/RubanFiniteCoreGeometry.lean`](../../../SST/FiniteCore/RubanFiniteCoreGeometry.lean) | V0 admissible geometry |
| `rubanFiniteCoreRho/F/G` bump | [`RubanFiniteCoreProfile.lean`](../../../SST/FiniteCore/RubanFiniteCoreProfile.lean) | V1 radial profile |
| `rubanFiniteCoreW`, `rubanFiniteCore_div_p_eq_zero` | [`RubanFiniteCoreFlux.lean`](../../../SST/FiniteCore/RubanFiniteCoreFlux.lean) | V2 parameter flux |
| `rubanParam_div`, `rubanFiniteCore_div_p_eq_param_div`, `rubanFiniteCore_div_x` | [`RubanFiniteCorePiola.lean`](../../../SST/FiniteCore/RubanFiniteCorePiola.lean) | V3 Piola / Cartesian div |
| `rubanFiniteCoreOmegaGlobal`, ContDiff, compact support, classical `div_x=0` | [`RubanFiniteCoreExtension.lean`](../../../SST/FiniteCore/RubanFiniteCoreExtension.lean) | V4 global ω |
| polar disk circulation `=Γ` | [`RubanFiniteCoreCirculation.lean`](../../../SST/FiniteCore/RubanFiniteCoreCirculation.lean) | V5 flux (polar adapter only) |
| phase-path linking `= m−6` | [`RubanFiniteCoreLinking.lean`](../../../SST/FiniteCore/RubanFiniteCoreLinking.lean) | V6 centerline linking |
| angular / arclength phases | Framing / TwistedRibbon / Covariance | active χ |

Key proved endpoints already available:

- `rubanFiniteCore_div_p_eq_zero` + `rubanFiniteCore_div_p_eq_param_div` discharge `hChiDiv : rubanParam_div (rubanFiniteCoreW …) = fun _ => 0`
- `rubanFiniteCoreOmegaGlobal_contDiff` / `_hasCompactSupport` / `_div_x_eq_zero`
- `rubanFiniteCoreCirculationIntegral_eq_Gamma` (polar Jacobian `r`; Cartesian disk is native)
- `rubanWindingCurve_linking_eq_winding_sub_six` / `rubanFiniteCorePhasePath_linking_eq_winding_sub_six`
- Distributional divergence: **status note only** (`rubanFiniteCoreOmegaGlobalBoundarySourceNote`); classical global div proved

### T015 / Biot–Savart reuse layer

| Asset | Module | Status |
|---|---|---|
| `biotSavartKernel`, `Tube`, `Profile`, `inducedVelocity`, `gaussLinking` | [`SST/Vorticity/FilamentLinking.lean`](../../../SST/Vorticity/FilamentLinking.lean) | proved defs / T011 limits |
| `RepresentsCurrent` | [`ThinTubeHelicity.lean`](../../../SST/Vorticity/ThinTubeHelicity.lean) | predicate (hypothesis) |
| `RibbonPairDeformation`, `CoherentRibbon`, `SelfRealization`, `total_eq_ribbonSelfHelicity` | [`SelfHelicity.lean`](../../../SST/Vorticity/SelfHelicity.lean) | conditional T015 |
| `integrable_selfBiotSavart_of_spatial_density`, `SelfRealization.of_spatial_density` | same | density criterion proved; realization still open |
| `gaussLinking_eq_of_smooth_deformation` | [`LinkingInvariance.lean`](../../../SST/Vorticity/LinkingInvariance.lean) | T013 proved |
| `Helicity.div` / `curl` / `total` | [`Helicity.lean`](../../../SST/Vorticity/Helicity.lean) | Cartesian convention |
| Ruban `SL(m)=m−6` | T036 twisted-ribbon theorems | proved |
| Filament energy asymptotics | [`BiotSavartAsymptotics.lean`](../../../SST/FiniteCore/BiotSavartAsymptotics.lean) | T023; **not** curl recovery |

**Absent today (this campaign’s core gap):** whole-space
`u(x)=1/(4π)∫ (ω(y)×(x−y))/‖x−y‖³ dy` with proved measurability, regularity, `div u=0`, `curl u=ω`, decay/energy, and a concrete Ruban `SelfRealization` so that `Helicity.total = Γ²(m−6)` is no longer forbidden.

**Mathlib note:** pinned Mathlib tree has no `PotentialTheory` package surface usable here. Analytic route is hand-built Newtonian / weak-fundamental-solution / controlled regularization on top of existing Mathlib measure and calculus APIs (same style as inverse-square integrability in SelfHelicity).

### Architecture bridge

`Velocity := SpaceTime → EulerSpace3`, and `vorticity u := curl(components u)`. Story A must produce a (time-independent) velocity whose curl recovers RC7 `ω`, so that T015’s `Helicity.total` and `RepresentsCurrent` apply to the **same** field pair `(u,ω)`.

```mermaid
flowchart LR
  omega[RC7_omega_global] --> BS[wholeSpace_BiotSavart]
  BS --> u[velocity_u]
  u -->|curl| omega
  omega --> current[RepresentsCurrent]
  u --> induced[eq_inducedVelocity]
  current --> SR[SelfRealization]
  induced --> SR
  SR --> H[total_eq_ribbonSelfHelicity]
  H --> target["H = Gamma^2 * (m-6)"]
  T036[T036_SL_eq_m_minus_6] --> target
```

## Later research ledger (non-mandatory; after B+N)

Retain as PLAN_ONLY ledger items — **not** initial Biot–Savart gate scope:

- Actual affine twist-energy coefficients (T046 reuse context)
- Weighted enstrophy-minimizing phase gradient
- Homothetic energy/impulse scaling
- Tube-volume and Ruban ropelength no-go
- Euler material transport; pressure Hessian; relative equilibria/stability
- Independent physical radius selection
- Prior Canon-derived research notes already tracked under Integration / TwistedCore / Route B ledgers

## Estimated complexity and blockers

| Block | Effort | Blocker risk |
|---|---|---|
| P0 adapters/certificate | M | Low |
| A1–A3, A7 | M–H | Medium (integrability bookkeeping) |
| A4 curl recovery | VH | **Highest** — no Mathlib PotentialTheory; regularization justification |
| A5 decay/energy | H | Medium (moment lemmas) |
| B1 Tube/Profile measures | H | Medium (2π factor, plane embedding, atomlessness) |
| B2 RepresentsCurrent | H | High (depends on A4 + CoV) |
| B3 CoherentRibbon homotopy | H | Medium–High |
| B4–B5 packaging | M | Low if priors hold |
| Numerics near-singular BS | H | Medium (quadrature, not Lean) |

ITG reuse: T036 native integral, T054 thin-limit, T047 framing increment, T053 lattice minima, actual ThinTube.Ribbon. The integrated epic supersedes the earlier blanket ITG PLAN_ONLY restriction for current research; frozen historical records stay unchanged. See Story 6 for inclusion in RC8.
