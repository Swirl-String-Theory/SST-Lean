# RC10 Ruban P1 · Native carrier and pressure residual

**Verdict (`PO-S5-EU-01`):** **OBSTRUCTED across all `EulerRigidMotion` in `SE(3)`** (stationary, all uniform translations `d ∈ ℝ³`, the bounded `z`-axis rotation class `|λ| ≤ 1, |dᵢ| ≤ 1`, all `z`-axis rotations, and every arbitrary 3D rigid motion) for the fixed native-phase (`χ ≡ 0`), unit-circulation (`Γ = +1`), circular-core (`aStar = 28077/800000`) Ruban carrier.

## Fixed carrier

The verification fixture instantiates the T061/T062 construction from the T065 archive pinned in P0. All 118 archived `SST/` Lean modules, `lean-toolchain`, and `lake-manifest.json` remain byte-for-byte identical to the T065 archive (`git diff --stat -- SST/ lean-toolchain lake-manifest.json` is empty). The fixture imports T064 and T061 directly without altering `SST/`. [P0 baseline](RC10_RUBAN_P0_SOURCE_BINDING.md) · [Lean fixture](../Verification/RubanPressureResidual.lean)

| Parameter | Exact choice |
|---|---|
| Centerline | `rubanCenterline 1 (77 / 500)`, parameter `t ∈ [0, 2π)` with the existing oriented normal frame |
| Geometry | `rubanFiniteCoreGeometry_halfReach`, `R₀ = 1`, `b = 77/500` |
| Tube and support radii | `a = 28077/400000`, `aStar = a/2 = 28077/800000` |
| Phase and circulation | `rubanFiniteCoreFieldCertificate_native geometry 1`, `χ(t) = 0`, `Γ = +1` |
| Profile | `rubanFiniteCoreRho(ξ) = expNegInvGlue(1 − ξ)`, `Z = ∫₀¹ ρ(ξ) dξ`, `G(ξ) = Γ ρ(ξ)/(π aStar² Z)` at `ξ = (u² + v²)/aStar²` |
| Velocity | `carrier.velocity = biotSavartVelocity carrier.omega` |
| Zero control | Same geometry and phase with `Γ = 0`: both vorticity and whole-space velocity vanish (`[0, 0]`). |

Lengths are in units of `R₀ = 1` and circulation in units of `Γ = +1`, so velocities are in units of `Γ / R₀` without using any fitted physical observable.

## Motion classes and Lean constructors

- **Stationary:** `EulerRigidMotion.translation 0`.
- **Uniform translations:** `EulerRigidMotion.translation d` for arbitrary `d ∈ ℝ³`.
- **Rotation class (`z`-axis + drift):** formalized as `zAxisRigidMotion (d : E) (lam : ℝ) : EulerRigidMotion` in [RubanPressureResidual.lean](../Verification/RubanPressureResidual.lean), with `rotation t = zRot (lam * t)`, `origin t = ∫₀ᵗ Q(s) d ds` (closed form via `(sin(λt)/λ, (1 - cos(λt))/λ, t)` for `λ ≠ 0` and `t • d` for `λ = 0`), `drift = d`, and `spin x = lam • (e₃ × x)`. Covers both the bounded class `|λ| ≤ 1, |dᵢ| ≤ 1` and arbitrary `(d, λ) ∈ ℝ³ × ℝ`.
- **Full rigid-motion group `SE(3)`:** arbitrary `M : EulerRigidMotion`, where `spin_skew` and `spin_eq_cross` prove that `M.spin` is skew-symmetric and `M.spin x = spinVec M × x`.

## Key mathematical discovery: exterior vanishing & boundary-tangency obstruction

### 1. Tautological vanishing at exterior observation points

For any smooth divergence-free `v` with `curl v = ω` and any `M : EulerRigidMotion`, `pressureForm_antisymm_eq_helmholtz` proves the exact Helmholtz vorticity-curl identity everywhere on `ℝ³`:

```text
D(M.pressureForm v)(y)[w, z] − D(M.pressureForm v)(y)[z, w]
  = −⟨Dω(y)[v(y) − d − B y] − Dv(y)[ω(y)] + B(ω(y)), w × z⟩.
```

Consequently (`pressureForm_antisymm_eq_zero_of_not_mem_supportSet`), outside the compact vorticity support `rubanFiniteCoreSupportSet geometry`, `ω ≡ 0` on an open neighborhood, so `M.pressureForm carrier.velocity` is locally exact for **every** `EulerRigidMotion`. In particular, `observationPoint_not_mem_supportSet` and `observationPoint_residual_eq_zero` prove formally in Lean that all four originally pinned exterior points `(0,0,0)`, `(1,0,0)`, `(0,1,1/8)`, `(1/8,1/4,1/8)` lie strictly outside `rubanFiniteCoreSupportSet geometry`, so all 12 original rows vanish identically for every rigid motion and cannot distinguish equilibria from non-equilibria.

### 2. Support-boundary tangency & two-point antipodal normal strain theorem

Inside the support tube, T064 closedness forces the steady Helmholtz equation `Dω(v − d − By) − Dv(ω) + Bω = 0` (`helmholtz_eq_zero_of_pressure`). Because the compactly supported profile satisfies `ρ'(ξ)/ρ(ξ) = −(1 − ξ)⁻² → −∞` as `ξ → 1⁻`, multiplying the Helmholtz equation by `(1 − s²)² / G(s²)` along the radial ray `s → 1⁻` and projecting along `rubanUnitTangent` eliminates the bounded `Dv(ω)` and `Bω` terms and forces `Dξ(y⋆)[v(y⋆) − d − B y⋆] = 0` everywhere on the support boundary torus `Σ = {Φ(t, aStar cos θ, aStar sin θ)}`.

Moreover, `radial_orthogonal_longitudinal` proves `cos θ ⟨N, ∂ₜΦ⟩ + sin θ ⟨B, ∂ₜΦ⟩ = 0` identically, so the surface normal is purely radial (`boundaryNormal_eq_smul_radialUnit`: `boundaryNormal t θ = J • radialUnit t θ`). Thus `radialBoundaryTangency_of_pressure` and `boundaryTangency_of_pressure` prove that global T064 closedness forces:

```text
⟨radialUnit t θ, carrier.velocity (boundaryPoint t θ) − M.drift − M.spin (boundaryPoint t θ)⟩ = 0
```

for all `t, θ ∈ ℝ`. Evaluating at an antipodal pair `(t, θ)` and `(t, θ + π)` on the same cross-section `t` gives `radialUnit t (θ + π) = −radialUnit t θ` and `y₊ − y₋ = 2 aStar • radialUnit t θ`. Because `M.drift` cancels and `⟨eᵣ, M.spin eᵣ⟩ = 0` by skew-symmetry (`spin_skew`), `no_rigidMotion_pressure_of_antipodal_strain` proves:

```text
⟨radialUnit t θ, carrier.velocity (boundaryPoint t θ) − carrier.velocity (boundaryPoint t (θ + π))⟩ ≠ 0
  ⟹  ∀ M : EulerRigidMotion, ¬ ∃ p, ContDiff ℝ ∞ p ∧ IncompressibleEulerOn (M.velocity carrier.velocity) p univ univ.
```

A single certified nonzero antipodal radial-velocity difference on `Σ` simultaneously obstructs stationary motion, every uniform translation, every `z`-axis rotation, and every rigid motion in `SE(3)`. Physically, the Biot–Savart flow of the circular-cross-section Ruban trefoil exhibits a nonzero quadrupole normal strain on `Σ` that deforms the circular core cross-section; no rigid motion can cancel this deformation.

### 3. Lean theorems verified (`Verification/RubanPressureResidual.lean`)

`lake env lean -DwarningAsError=true Verification/RubanPressureResidual.lean` exited `0` with zero warnings (SHA-256 `1FEE0A52DF8375D231E896037BB1013A039DC07C174AA24D6207D1EE82CF70A8`). All 17 checked endpoints depend exclusively on `[propext, Classical.choice, Quot.sound]`:

- `spin_skew`, `spin_eq_cross`, `zAxisRigidMotion`
- `pressureForm_antisymm_eq_helmholtz`, `helmholtz_eq_zero_of_pressure`
- `pressureForm_antisymm_eq_zero_of_not_mem_supportSet`, `observationPoint_not_mem_supportSet`, `observationPoint_residual_eq_zero`
- `radialBoundaryTangency_of_pressure`, `boundaryTangency_of_pressure`, `boundaryTangency_linear_eq`
- `no_rigidMotion_pressure_of_antipodal_strain`, `no_stationary_pressure_of_boundary_witness`, `no_translation_pressure_of_boundary_infeasible`, `no_zAxis_pressure_of_boundary_infeasible`, `no_rigidMotion_pressure_of_boundary_infeasible`
- `carrier_velocity_coord_eq_periodDisk_integral` (exact support-tube change of variables bridging `carrier.velocity y i` directly to the `[0, 2π) × closedDisk aStar` integral with Jacobian cancellation).

## Validated interval witness and error budget

Using `carrier_velocity_coord_eq_periodDisk_integral`, the radial boundary velocity `⟨eᵣ, v(y⋆)⟩` is enclosed by [ruban_p1_interval_witness.mjs](../Verification/ruban_p1_interval_witness.mjs) (SHA-256 `F8877D5EDAECA17BB90D96A54858004865BB9649290220CD1E157C42A9FFE56F`) running on `Deno 2.9.9` (`V8 15.8.62.23-rusty`). Full raw output is saved in [RC10_RUBAN_P1_INTERVAL_WITNESS.json](RC10_RUBAN_P1_INTERVAL_WITNESS.json) (SHA-256 `0E378C05B712061A90AB15DD2D35B2055EEB1D0DA7A0E3657929829EBF6F5D0C`, exit code `0`, `"status": "PASS"`, total elapsed `118.72 s`).

### Error budget and validated method

1. **Outward-rounded IEEE-754 binary64 arithmetic:** exact bit-level `nextUp`/`nextDown` via `Float64Array`/`BigUint64Array`, with 4-ulp outward padding on transcendental primitives (`sin`, `cos`, `exp`, `sqrt`) and interval enclosures for `π`.
2. **Profile normalization `Z = ∫₀¹ exp(−1/(1 − ξ)) dξ`:** monotone Riemann lower/upper sums (`M = 100,000` subintervals) yield `Z ∈ [0.14849366737982309, 0.1484973461781455]` (halfwidth `1.84 × 10⁻⁶`).
3. **Domain decomposition (`s_cut = 123/128 = 0.9609375`):**
   - **Inner core (`s ∈ [0, s_cut]`):** strictly separated from the boundary observation point `y⋆ ∈ Σ` (`s = 1`), so the Biot–Savart kernel is smooth on every subbox. Enclosed using adaptive first-order interval automatic differentiation (`Jet`) and the Mean-Value Midpoint Integration Theorem (`∫_B f ∈ f(m) vol(B) + ∑ᵢ [-hᵢ/2, hᵢ/2] ∂ᵢf(B) vol(B)`).
   - **Outer shell (`s ∈ [s_cut, 1]`):** contains the integrable `1/r²` kernel singularity at `y⋆`. Bounded rigorously via the Hardy–Littlewood symmetric radial rearrangement inequality `‖v_shell(y⋆)‖ ≤ M_shell R_shell`, where `R_shell = (3 V_shell / (4π))^(1/3)`, `J ∈ [1.41593, 2.71145]`, `‖∂ₜΦ‖/J ≤ 1.45812`, `ρ(s_cut²) ≤ 2.13941 × 10⁻⁶`, giving `‖v_shell(y⋆)‖ ≤ 5.77790 × 10⁻⁴`.
4. **Zero control (`Γ = 0`):** evaluates to `[0, 0]`.

### Observed enclosures and resolution ladder

| Witness / Pair | Points `(t₀/π, θ₀/π)` | Boxes | Core enclosure | Total enclosure (incl. shell) | Excludes `0`? |
|---|---|---:|---|---|---|
| Stationary | `(1/3, 1/2)` | `120,000` | `[+0.803179, +1.309633]` | `[+0.802601, +1.310211]` | **YES** (`> +0.802`) |
| Pair 1 coarse (`+`) | `(1/6, 1/4)` | `120,000` | `[+0.385515, +0.805900]` | `[+0.384937, +0.806478]` | YES |
| Pair 1 coarse (`−`) | `(1/6, 5/4)` | `120,000` | `[-0.977146, -0.510347]` | `[-0.977723, -0.509769]` | YES |
| Pair 1 coarse strain | `y₊ − y₋` at `t = π/6` | `120,000` | — | `[-0.592786, +0.296710]` | no (under-resolved) |
| **Pair 1 fine (`+`)** | `(1/6, 1/4)` | `900,000` | `[+0.545367, +0.644835]` | `[+0.544789, +0.645412]` | YES (nests in coarse) |
| **Pair 1 fine (`−`)** | `(1/6, 5/4)` | `900,000` | `[-0.795839, -0.686907]` | `[-0.796416, -0.686329]` | YES (nests in coarse) |
| **Pair 1 fine strain** | `y₊ − y₋` at `t = π/6` | `900,000` | — | **`[-0.251628, -0.040917]`** | **YES** (`< -0.0409`) |
| **Pair 2 fine (`+`)** | `(1/4, 1/4)` | `900,000` | `[+0.791902, +0.894872]` | `[+0.791324, +0.895449]` | YES |
| **Pair 2 fine (`−`)** | `(1/4, 5/4)` | `900,000` | `[-1.034972, -0.926274]` | `[-1.035550, -0.925696]` | YES |
| **Pair 2 fine strain** | `y₊ − y₋` at `t = π/4` | `900,000` | — | **`[-0.244226, -0.030247]`** | **YES** (`< -0.0302`) |

Both fine antipodal pairs independently certify `⟨radialUnit t θ, v(y₊) − v(y₋)⟩ < 0` strictly bounded away from `0` (margins `> 0.0409` and `> 0.0302`, more than `70×` the outer-shell error bound `5.78 × 10⁻⁴`), and the coarse and fine enclosures for Pair 1 strictly nest (`pair1_plus_overlaps = true`, `pair1_minus_overlaps = true`).

## Scope of obstruction and T049 material-transport follow-up conditions

1. **Exact scope of the obstruction:** The obstruction holds for the **exact** pinned native-phase (`χ ≡ 0`), unit-circulation (`Γ = +1`), circular-cross-section (`aStar = 28077/800000`), `R₀ = 1`, `b = 77/500` Ruban finite-core Biot–Savart carrier across **all** `EulerRigidMotion` in `SE(3)`.
2. **Formal/numerical bridge status:** Lean proves the conditional theorems (`no_stationary_pressure_of_boundary_witness`, `no_rigidMotion_pressure_of_antipodal_strain`, `carrier_velocity_coord_eq_periodDisk_integral`) with zero `sorry` and standard axioms only. The numerical inequality `⟨radialUnit t θ, v(y₊) − v(y₋)⟩ ≠ 0` is certified by the standalone outward-rounded interval computation (`RC10_RUBAN_P1_INTERVAL_WITNESS.json`), not yet replayed inside the Lean kernel (`G7–G9` remain deferred).
3. **What is NOT obstructed:** Any modified candidate—such as a non-native twist phase `χ(t) ≢ 0`, a deformed (elliptical/free-boundary) vortex core cross-section, a different centerline `b` or aspect ratio `aStar/R₀`, or a non-rigid time-dependent Euler flow—is outside the scope of this obstruction and requires its own registered comparison.
4. **T049 material-transport follow-up conditions (`EulerBridge/SSTEulerBridge/RelativeEquilibrium.lean`):** Because no `M : EulerRigidMotion` closes the T064 pressure form for this native carrier, `rubanRelativeEquilibrium_cauchyTransport` is **not triggered** for this candidate. For any future positive relative-equilibrium candidate `(c, M)` (e.g., after shape/phase relaxation), activating T049 Cauchy vorticity transport on `[0, T]` requires discharging four explicit proof obligations:
   - `hClosed`: global closedness `∀ y w z, D(M.pressureForm c.velocity) y w z = D(M.pressureForm c.velocity) y z w` (equivalently global Helmholtz vanishing `Dω(v − d − By) − Dv(ω) + Bω = 0` including boundary tangency on `Σ`);
   - `hOrigin`: `M.origin 0 = 0`;
   - `hRotation`: `M.rotation 0 = LinearIsometryEquiv.refl ℝ Space`;
   - `A` & `hfield`: constructing a finite-horizon `SmoothTimeField (Icc 0 T) Space Space` matching `M.velocity c.velocity (r, x)` on `[0, T]` so `(flowData T hT A).forward` exists and transports `c.omega`.
