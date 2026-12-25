# Story 02 · Material Energy–Impulse Derivative, Weak-Pressure Converse, and Concrete Candidate Test

- **Story plan:** [✅story02_materiele_energievariatie_en_druk.plan.md](../.cursor/plans/✅done/✅epic_archiefopvolging/✅story02_materiele_energievariatie_en_druk.plan.md)
- **Lean research module:** [Verification/MaterialEnergyPressure.lean](../Verification/MaterialEnergyPressure.lean) (1,381 lines; LF/raw SHA-256 `34dd3effe8c34bd694a70b400b1632e5bd4fd6bf2033d6f596e1216d4ee4d7e6`)
- **Numerical probe script:** [Verification/story02_candidate_pressure_probe.py](../Verification/story02_candidate_pressure_probe.py)
- **Numerical probe ledger:** [Integration/STORY02_CANDIDATE_PRESSURE_PROBE.json](STORY02_CANDIDATE_PRESSURE_PROBE.json)
- **Status of concrete equilibrium existence:** `OPEN` (explicitly separated from the proved Lean variational bridges below)
- **Registry policy:** Focused verification module under `Verification/`; no new `SST_T…` theorem ID is allocated in `THEOREM_REGISTRY.json`.

---

## 1. Summary of Proved Lean Results (`Verification/MaterialEnergyPressure.lean`)

All 25 public definitions and theorems in `SST.Verification.MaterialEnergyPressure` compile with `lean -DwarningAsError=true` (zero errors, zero warnings, zero `sorry`), pass standalone kernel replay (`leanchecker Verification.MaterialEnergyPressure --verbose`), and depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

### 1.1 Nonlinear T049 material push-forward energy–impulse derivative (`material-derivative`)

Previous RC10 P4/P5 work (`Verification/IsovorticalEnergyPairing.lean`) proved differentiation of the constrained energy–impulse functional `E(ω) - ⟨d, P(ω)⟩ - ⟨Ω, J(ω)⟩` along the affine test line `ω₀ + s • δ_η ω₀`. Story 02 closes the nonlinear transition to an actual finite-time material push-forward in the uniform compact-support topology `C⁰(B̄_R)`:

1. **Uniform `C⁰(B̄_R)` continuity bounds:**
   - `exists_biotSavart_kineticEnergy_bound`: for any support radius `R > 0`, there exists `C ≥ 0` (depending only on `R`) such that `kineticEnergy g ≤ C * M²` for all continuous `g : ℝ³ → ℝ³` supported in `closedBall 0 R` with `‖g x‖ ≤ M`.
   - `abs_biotSavartCrossEnergy_le`: Cauchy–Schwarz bound `|biotSavartCrossEnergy f g| ≤ 2 √(E(f)) √(E(g))` proved directly from nonnegativity of the quadratic Biot–Savart energy polynomial `E(f + t g) ≥ 0`.
   - `norm_hydrodynamicImpulse_le_of_support_ball` and `norm_hydrodynamicAngularImpulse_le_of_support_ball`: uniform `C⁰(B̄_R)` bounds controlling both `hydrodynamicImpulse` (`P`) and `hydrodynamicAngularImpulse` (`J`).
2. **Differentiation along nonlinear `C⁰(B̄_R)` paths:**
   - `UniformTangentPath` captures a nonlinear family `path : ℝ → ℝ³ → ℝ³` of continuous vorticities uniformly supported in `closedBall 0 R` with uniform `o(s)` remainder `‖path s x - path 0 x - s • δ x‖ ≤ ε |s|`.
   - `kineticEnergy_hasDerivAt_of_uniformTangent`, `hydrodynamicImpulse_hasDerivAt_of_uniformTangent`, `hydrodynamicAngularImpulse_hasDerivAt_of_uniformTangent`, and `constrainedEnergyImpulse_hasDerivAt_of_uniformTangent` prove exact differentiation of whole-space Biot–Savart kinetic energy, linear impulse, angular impulse, and the constrained functional at `s = 0`.
3. **Specialization to smooth finite-time T049 material flows:**
   - `MaterialPushForward η` bundles a finite-time material flow `(Φ, Ψ)` (`ContDiff ℝ 2 Φ`, `ContDiff ℝ 1 Ψ`, `Φ(0, x) = x`, `Ψ(0, y) = y`, `Φ(s, Ψ(s, y)) = y`, `∂_s Φ(0, x) = η.eta x`) and defines the T049 Cauchy push-forward `F.vorticity ω₀ s y = D_x Φ(s, Ψ(s, y)) (ω₀(Ψ(s, y)))`.
   - `MaterialPushForward.vorticity_hasDerivAt_zero` proves `∂_s|_{s=0} F.vorticity ω₀ s y = isovorticalVariation ω₀ η.eta y = Dη(y) ω₀(y) - Dω₀(y) η(y)` via Schwarz symmetry of `D²Φ`.
   - `MaterialPushForward.toUniformTangentPath` proves uniform `o(s)` control on `[-1, 1] × B̄_R` by compactness + uniform continuity + Mean Value Theorem (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`).
   - **Main endpoint (`materialPushForward_constrainedEnergyImpulse_hasDerivAt_zero`):** for any `ω₀ ∈ C^∞_c(ℝ³)` with `div ω₀ = 0`, any `F : MaterialPushForward η` keeping `F.vorticity ω₀ s` supported in `closedBall 0 R`, and any `(d, Ω) ∈ ℝ³ × ℝ³`:
     `HasDerivAt (fun s => constrainedEnergyImpulse (F.vorticity ω₀ s) d Ω) (∫ x, ⟪biotSavartVelocity ω₀ x - d - Ω × x, η.eta x × ω₀ x⟫_ℝ) 0`.

**Explicit hypotheses preserved:** `ContDiff ℝ ∞ ω₀`, `HasCompactSupport ω₀`, `div ω₀ = 0`, `ContDiff ℝ 2 Φ`, `ContDiff ℝ 1 Ψ`, and uniform support containment `∀ s x, R < ‖x‖ → F.vorticity ω₀ s x = 0`. Global ODE flow construction from a given `η` (Picard–Lindelöf / Grönwall) is factored into the `MaterialPushForward η` interface rather than assumed axiomatically.

### 1.2 Exact weak-pressure converse on `ℝ³` (`weak-pressure-converse`)

Story 02 proves the full converse from weak solenoidal stationarity to a global smooth T064 pressure and classical whole-space Euler solution:

1. **Compactly supported solenoidal curl-bump tests (`curlBumpVariation`):**
   - For any `x₀ ∈ ℝ³`, `r > 0`, and coordinate axis `k ∈ Fin 3`, `curlBumpVariation x₀ hr k : SolenoidalVariation` builds `η = spatialCurl (φ • e_k)` from Mathlib's `ContDiffBump x₀` (`rIn = r/2, rOut = r`), proving `ContDiff ℝ ∞`, `HasCompactSupport`, and `div (curl q) = 0` (`div_spatialCurl_eq_zero`).
2. **Whole-space integration by parts (`integral_inner_spatialCurl_smul_axis`):**
   - For `F ∈ C¹(ℝ³, ℝ³)` and `φ ∈ C¹_c(ℝ³, ℝ)`, `∫ ⟨F, curl(φ e_k)⟩ = ∫ φ · (curl F)_k`.
3. **Weak-to-pointwise curl vanishing (`spatialCurl_eq_zero_of_weak_solenoidal`):**
   - If `∫ ⟨F, η⟩ = 0` for all `η : SolenoidalVariation`, then `spatialCurl F x = 0` for every `x ∈ ℝ³` (by sign contradiction against `curlBumpVariation`).
4. **Global smooth potential (`exists_smooth_potential_of_spatialCurl_eq_zero`):**
   - Applies Mathlib's convex Poincaré lemma (`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`) on `univ : Set ℝ³` to produce a global `C^∞` potential `Φ : ℝ³ → ℝ` with `dΦ = ⟨F, ·⟩`.
5. **Main equivalence endpoints:**
   - `bodyPressure_iff_weak_relativeLamb_zero`: for smooth `v, ω` with `curl v = ω` and any `M : EulerRigidMotion`, existence of a global `C^∞` T064 body pressure `P` on `ℝ³` is **equivalent** to `∀ η : SolenoidalVariation, ∫ ⟨relativeLambVector M v ω, η⟩ = 0`.
   - `eulerPressure_iff_variational_stationarity`: for smooth compactly supported solenoidal `ω₀` and any `M : EulerRigidMotion` with `M.spin x = Ω × x`, existence of a global `C^∞` Euler pressure `p` solving `IncompressibleEulerOn (M.velocity (biotSavartVelocity ω₀)) p univ univ` is **equivalent** to stationarity of the P4 (and hence nonlinear T049 material) energy–impulse functional on all `η : SolenoidalVariation`.

### 1.3 Concrete candidate theorems and P1 control (`candidate-pressure-test`)

- **P1 baseline control upgraded (`exists_nonzero_firstVariation_of_no_eulerPressure`, `p1Control_exists_nonzero_variation_of_antipodal_strain`):**
  Whenever the P1 native circular-core (`m = 0`) carrier has nonzero antipodal normal strain at any `(t, θ)`, there is not only no global smooth Euler pressure for any `M ∈ SE(3)`, but also an explicit `η : SolenoidalVariation` with strictly nonzero energy–impulse first variation.
- **Concrete Candidate 1 (`twistedCandidate`, P3 `m = 3` angularly twisted Ruban `T(2,3)`):**
  Pins `R₀ = 1`, `b = 77/500`, `a = 28077/400000`, `aStar = 28077/800000`, `Γ = 1`, `χ(t) = 3t` (`rubanFiniteCoreFieldCertificate_angular geometry 1 3`). Proves `twistedCandidate_vorticity_ne_zero`, `twistedCandidate_helicity_eq_neg_three` (`H = -3`), and instantiates the exact T064 variational–pressure equivalence (`twistedCandidate_eulerPressure_iff_variational_stationarity`).
- **Concrete Candidate 2 (P4A quadrupole-deformed Ruban `T(2,3)` at `ε = 3/250 = 0.012`, `φ₀ = 0`):**
  Proves the exact containment bound `quadrupoleCandidate_exp_bound` (`exp |3/250| · aStar < a`), certifying global tubular injectivity (`quadrupoleCandidate_tube_injective`) and nonvanishing Jacobian (`quadrupoleCandidate_jacobian_ne_zero`) everywhere on the deformed tube.

---

## 2. Exploratory Numerical Candidate Pressure-Residual Probe

Using [Verification/story02_candidate_pressure_probe.py](../Verification/story02_candidate_pressure_probe.py) (`coarse = (360, 18, 28)` vs `fine = (520, 24, 36)`, 2.74 s, deterministic Piola Biot–Savart quadrature; **not interval-certified**), we evaluated the `SE(3)`-invariant antipodal boundary normal-strain functional `R(t₀, θ₀) = ⟨e_n(t₀, θ₀), v(y₊) - v(y₋)⟩` across six boundary points on the P1 control and both concrete candidates:

| Candidate | `t=0, θ=π/4` | `t=π/6, θ=π/4` | `t=π/4, θ=π/4` | `t=π/3, θ=π/4` | `t=π/6, θ=0` | `t=π/6, θ=π/2` | Max `|Δ_res|` | Residual status |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| **Control (P1 native, `m=0, ε=0`)** | `-0.071051` | `-0.146203` | `-0.137185` | `-0.101323` | `-0.026155` | `-0.000640` | `5.1e-5` | Nonzero across all 6 probes (sign-stable) |
| **Candidate 1 (`twistedCandidate`, `m=3, H=-3, ε=0`)** | `-0.071049` | `-0.146651` | `-0.137619` | `-0.101323` | `-0.026608` | `-0.001082` | `4.1e-5` | Nonzero across all 6 probes (sign-stable) |
| **Candidate 2 (P4A quadrupole, `m=0, ε=3/250, φ₀=0`)** | `+0.086409` | `+0.012390` | `+0.021962` | `+0.058048` | `-0.026456` | `-0.000591` | `6.2e-3` | Cancels `t=π/6, θ=π/4` by 91.5%, but leaves sign-stable residuals at `t=0, π/4, π/3` and `θ=0` |
| **Candidate 2b (P4A quadrupole, `m=0, ε=0.08, φ₀=0`)** | `+0.969439` | `+0.901524` | `+0.914241` | `+0.951686` | `-0.028215` | `-0.000331` | `4.2e-2` | Strongly overshoots at `θ=π/4`; `θ=0` unchanged (`-0.028215`) |

### Scientific interpretation (honest residual reporting)

1. **Circular-core twist (`m = 3`) does not remove the P1 boundary-tangency obstruction:** although longitudinal twist lowers Biot–Savart kinetic energy (P3), the boundary normal-strain residual changes by less than `0.4%` (`-0.146651` vs `-0.146203` at `t = π/6, θ = π/4`).
2. **A `t`-independent `n = 2` quadrupole (`ε = 3/250, φ₀ = 0`) is insufficient globally:** it nearly zeroes the dominant strain at the single P4A checkpoint `t = π/6, θ = π/4` (dropping from `-0.1462` to `+0.0124`, crossing zero near `ε ≈ 0.011`), yet leaves clear, resolution-stable nonzero residuals at other toroidal stations (`+0.0864` at `t = 0`, `+0.0580` at `t = π/3`) because Ruban `T(2,3)` curvature and torsion vary strongly with `t`, and leaves the `θ = 0` dipolar/odd-harmonic residual (`-0.0265`, `Δ_res = 2.7e-5`) essentially unchanged.
3. **Equilibrium existence remains `OPEN`:** resolving the full free-boundary T064 pressure condition on a knotted `T(2,3)` core requires at least a `t`-dependent cross-sectional deformation `(ε(t), φ₀(t))` coupled with odd/higher azimuthal harmonics (`n = 1, 3, …`) and an explicit nonlinear existence/fixed-point theorem (or interval-certified negative obstruction if no smooth compactly supported profile exists in the fixed ansatz).

---

## 3. Verification Commands and Audit Summary

- **Focused module compile (`-DwarningAsError=true`):** `PASS` (`Verification/MaterialEnergyPressure.lean`, exit `0`).
- **Focused kernel replay:** `leanchecker Verification.MaterialEnergyPressure --verbose` → `PASS` (exit `0`).
- **Axiom audit (`#print axioms` on all 25 public declarations):** strictly `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms.
- **Numerical probe:** `python -B Verification/story02_candidate_pressure_probe.py` → `PASS` (exit `0`, 2.74 s).
- **Historical archives untouched:** `git diff --stat -- Releases/` → empty.
- **Standard library certification (`G0–G6`):** recorded in [VALIDATION.md](../VALIDATION.md).
- **Unexecuted gates:** `G7–G9`, Linux certification, and optional `EulerBridge` checks remain `NOT_RUN`.
