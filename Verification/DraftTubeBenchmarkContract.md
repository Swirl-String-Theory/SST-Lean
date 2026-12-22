# Draft-tube instability benchmark · v1

This contract pins three laminar incompressible Navier–Stokes cases from Gesla,
Pitaval and Yim. Its evidence is the reported numerical study. The companion
Lean module checks exact arithmetic on the printed figures and deductions from
explicit enclosures. An independent CFD rerun is `NOT_RUN`. This is a
model-scoped benchmark for the T080 research contract and the applicability
boundary of T065. [Preprint v1, §§2–7 and Appendix A](https://arxiv.org/html/2612.21929v1) ·
[Lean checks](DraftTubeBenchmark.lean) · [T080 research contract](../Integration/RC9_Story17_T079_T080.md)

The arXiv v1 PDF matches the supplied source pin, SHA-256
`0b8dcd28f409d86b06587f1986f9d9ec944b55ff83b3877ae2cace4a4893ed14`.
[Pinned PDF](https://arxiv.org/pdf/2612.21929v1)

## Physical model and conventions

- The domain consists of an axisymmetric conical diffuser followed by a cylinder,
  revolved for the 3D calculations. Reference dimensions from Fig. 1 are
  `R₁ = 1.063`, `R₂ = 1.6`, `L₁ = 3.58` and outlet coordinate `z = L₂ = 15`.
  The nominal opening angle is `8.5°`. In a varying geometry use
  `R₂ = R₁ + L₁ tan(γ)`. The source rounds its reference dimensions and angle.
  Record the actual geometry used when comparing runs.
- Length, time, velocity and pressure use scales `R₀`, `Ω⁻¹`, `R₀Ω`
  and `ρR₀²Ω²`. Use `Re = ΩR₀²/ν`. Report nondimensional growth and
  angular frequency in inverse nondimensional time. Multiply by `Ω` for
  the corresponding dimensional rates.
- Prescribe the inlet components from equations (2)–(6), with wall
  regularization parameter 50 and axis prescription (6). Keep the solid wall
  no-slip. Use the fitted parameters from Table 1 and interpolate each fitted
  parameter by equation (40). The `α = 0` and `α = 1` endpoints correspond
  to 0.92 and 0.98 BEP. The `α = −0.4` case extrapolates those parameters.
- FreeFEM++ uses triangular Taylor–Hood P2–P1 elements, a stationary
  axisymmetric base flow, the natural outlet condition
  `((1/Re)∇u − pI)n = 0`,
  and a generalized eigenvalue problem with homogeneous perturbation boundary
  conditions and the odd-mode axis condition (13). OpenFOAM uses full 3D
  time integration with BDF2 and a zero-gradient outlet condition as described
  in §2. Keep the two outlet operators tied to their respective solvers.
- The eigenmode convention is `exp(i m θ + λ t)`. Track the single-helical
  branch with `m = 1` and use `σ = Re(λ)` for growth. Preserve the signed
  imaginary part when tracking the branch. For its comparison to the positive
  FFT angular frequency use `−Im(λ)` on the reported negative-frequency branch.

[Model, equations and boundary conditions](https://arxiv.org/html/2612.21929v1#S2) ·
[Inlet interpolation and Table 1](https://arxiv.org/html/2612.21929v1#S6.SS1)

## Frozen reported cases

| Case | Geometry and inflow | Solver evidence | Reported values and locators |
|---|---|---|---|
| Reference linear onset | Fig. 1 reference, `α = 0` | FreeFEM++ mesh parameter `n = 30`, 43,156 triangles. Appendix A.1 also reports a finer `n = 35` result. | At `Re = 2340`, `σ = −0.00064353`. At `Re = 2350`, `σ = 0.0018009`. First secant gives `Re_c ≈ 2342.63` (20)–(21), Fig. 7 and Table 2. At `n = 35`, `Re_c ≈ 2336.96`. |
| Fixed-Re geometry scan | `α = 0`, `Re = 2500`, `L₁ ∈ [0.50, 7.00]` step 0.25, `γ ∈ [3°, 13°]` step 0.5° | FreeFEM++ global scan at `n = 30`, 567 geometries. A separate local continuation varies Re at the selected geometry. | Largest reported growth `σ ≈ 0.0546` at `L₁ = 2`, `γ = 8°`, `R₂ ≈ 1.344`. The selected geometry's local neutral estimate is `Re_c ≈ 2303`, with signed frequency `−1.25721` at neutrality. See (31)–(36), §5.2 and Fig. 15. |
| Extrapolated 3D time series | Fig. 1 reference, `α = −0.4` | FreeFEM++ `n = 30` linear onset and OpenFOAM BDF2 with `Δt = 0.05` through `t = 2000`. Table 3 gives baseline 1,816,500 cells, coarsened 780,520 and refined 4,220,040 at `Re = 2000`. | Linear `Re_c ≈ 1519.5`. The probe at `(0.2,0,1)` is reported steady at 1500 and oscillatory at 1600 and 2000. At `Re = 2000`, FFT `ω = 0.9294` and linear `−Im(λ) = 0.9202`. The separate amplitude-squared fit gives `Re_c ≈ 1522.2`. See §§6.3–6.5, (45), (52)–(54), Figs. 18–20 and Table 3. |

Use the axial velocity probe for the FFT on the reported `1000 < t < 2000`
window, sampled every tenth step. Use the fluctuation RMS on the later
`t > 1600` window for the amplitude observable. The paper reports slow
modulation close to onset at 1600. Assess stationarity of the envelope before
using that case for a quantitative saturation fit.

The fixed-Re maximum and the minimum of the critical curve concern different
observables. The separate fixed-length study uses the reference `L₁` and
finds a minimum near `γ = 7.85°` at finer resolution. Each reported scalar
above is a decimal observation or estimate. Printed digits and mesh changes
provide no rigorous enclosing interval for the continuum observable.

[Reference onset](https://arxiv.org/html/2612.21929v1#S3) ·
[Geometry scan](https://arxiv.org/html/2612.21929v1#S5.SS2) ·
[Transient probes and frequency](https://arxiv.org/html/2612.21929v1#S6.SS5) ·
[Mesh studies](https://arxiv.org/html/2612.21929v1#A1)

## Acceptance rules for a future independent run

Apply the following v1 tolerances before inspecting a rerun. They are
benchmark acceptance choices, with units as above. They do not assign
uncertainty to the paper or imply a rigorous enclosure.

1. **Outlet screen.** Use the minimum axial velocity on the outlet as in
   equations (29)–(30). Reject the operating point for this outlet formulation
   if the minimum is below −0.02. For an enclosing interval, reject when its
   upper endpoint is below −0.02, pass the screen when its lower endpoint is
   at least −0.02, and leave the screen unresolved when it straddles the
   threshold. Check steady base flow and the retained transient sampling
   window as applicable. A passed numerical screen still needs a
   domain-extension check for outlet artefacts.
2. **Track the same branch.** Refine the linear mesh from `n = 30` to at least
   35 and repeat with the outlet displaced downstream by 25% of the original
   cylinder length, keeping the diffuser and inflow fixed. Match the
   `m = 1` eigenmode by continuation, the same signed frequency branch and
   absolute normalized velocity-mode overlap `≥ 0.90` after interpolation
   to a common grid in the original domain, omitting the last unit of axial
   length. Use the meridional `r dr dz` inner product. Record energy
   localization and reject a switch to an outlet-localized mode. Check
   `‖Aq−λBq‖/(‖Aq‖+|λ|‖Bq‖) ≤ 10⁻⁸` with a positive denominator.
3. **Linear observables.** For the reference and the selected scan geometry,
   require each reproduced `Re_c` within 10 of its reported value and a
   change of at most 10 under each refinement and extension comparison.
   At the selected geometry and fixed `Re = 2500`, require the reproduced
   growth within 0.005 of 0.0546 and a change of at most 0.005 in those
   comparisons. A claim about the full scan maximum also needs the full
   grid, its mode tracking and its outlet exclusions. A single-geometry run
   can pass the local benchmark.
4. **Transient observables.** Compare the baseline against mesh refinement,
   `Δt = 0.025` with sampling cadence held fixed, and the same outlet
   extension. Require a steady probe at 1500 and a persistent helical
   oscillation with a nonzero spectral peak at 1600 and 2000. At 2000 require
   the FFT peak within 0.02 of 0.9294, the FFT-versus-linear frequency
   difference at most 0.02, and the FFT shift under each of those variations
   at most 0.02. Record the RMS and the fitted threshold independently of
   these frequency checks.
5. **Evidence record.** Save source and solver versions or commits, case
   dictionaries, effective inlet parameters, mesh description and hashes,
   eigenpair and eigenresidual, outlet diagnostics, time step, unrounded
   probe series, FFT window and sampling cadence with the run. Use
   `PASS` when all applicable checks and evidence are present, `FAIL` for
   an observed applicable criterion violation, and `UNRESOLVED` for missing
   data, inconclusive enclosures or an unestablished branch match. An outlet
   exclusion is a model-domain result and supplies no eigenmode stability
   verdict for that point.

## What Lean checks

- The positive/negative endpoint signs, exact secant bracket and rounding to
  2342.63 for the reference case, and the ordering of the selected-geometry
  and reference thresholds against fixed `Re = 2500`.
- The placement of 1519.5 between 1500 and 1600, the reported fitted-minus-linear
  difference of 2.7, the FFT-versus-linear difference of 0.0092 and the
  sampling arithmetic for the 1000-unit FFT window.
- For an explicit enclosure covering a real growth rate, a strictly positive
  lower endpoint certifies growth and a strictly negative upper endpoint
  certifies decay of the tracked mode. A closed interval containing zero
  yields `unresolved`. The analogous outlet implications use the empirical
  cutoff −0.02.

Solver agreement and the observed amplitude trend remain numerical evidence.
Deriving a Hopf bifurcation would require a separate Navier–Stokes spectral
and nonlinear argument. [Lean checks](DraftTubeBenchmark.lean)
