# Story 05 · Same-State Current Coupling, Physical Rotation Action / Spinor Obligations, and Independent Anomaly Testing

- **Story plan:** [✅story05_onafhankelijke_stroom_spin_anomalie.plan.md](../.cursor/plans/✅done/✅epic_archiefopvolging/✅story05_onafhankelijke_stroom_spin_anomalie.plan.md)
- **Lean research module:** [Verification/SameStateEmSpinAnomaly.lean](../Verification/SameStateEmSpinAnomaly.lean) (1,531 lines; LF/raw SHA-256 `d343d7cda5470b80a1c2cad063c4167491b30fce41a6b9bcac52793fcbdb385d`)
- **Prerequisite modules:** [Verification/EulerImpulseReduction.lean](../Verification/EulerImpulseReduction.lean), [Verification/IsovorticalEnergyPairing.lean](../Verification/IsovorticalEnergyPairing.lean), [Verification/EmIndependenceAudit.lean](../Verification/EmIndependenceAudit.lean), [SST/FiniteCore/CurrentMoment.lean](../SST/FiniteCore/CurrentMoment.lean), [SST/FiniteCore/TorusAnomalyCoefficients.lean](../SST/FiniteCore/TorusAnomalyCoefficients.lean), [SST/ElectronClosure/IndependentMassScale.lean](../SST/ElectronClosure/IndependentMassScale.lean), [SST/FiniteCore/RouteB/IndependentFineStructureClosure.lean](../SST/FiniteCore/RouteB/IndependentFineStructureClosure.lean)
- **Registry policy:** Focused verification module under `Verification/`; no new `SST_T…` theorem ID is allocated in `THEOREM_REGISTRY.json`.

---

## 1. Summary of Proved Claims Across All Three Story 05 Obligations

All **47** audited public definitions and theorems in `SST.Verification.SameStateEmSpinAnomaly` compile cleanly under `lean -DwarningAsError=true` (zero errors, zero warnings, zero `sorry`), pass standalone kernel replay (`leanchecker Verification.SameStateEmSpinAnomaly --verbose`), and depend solely on `[propext, Classical.choice, Quot.sound]`.

### 1.1 Part 1 — Same-State Current Coupling, Derived `L = ρ J_hd`, Full T058 Vector Test & Biot–Savart Drift Projection (`same-state-current`)

1. **Exact whole-space Lamb–Saffman moment identifications with vanishing boundary cutoffs:**
   - `linearMomentum_eq_rho_hydrodynamicImpulse_of_decay`: for every `v ∈ C¹(ℝ³)` with compactly supported curl `ω = spatialCurl v` and inverse-fourth decay `‖v x‖ ≤ C (1 + ‖x‖)⁻⁴`, scaled smooth cutoffs (`scaledBump n`) drive the explicit boundary integral to `0` by dominated convergence, proving `∫ (ρ • v) = ρ • P_hd(ω)`.
   - `momentumAngularMoment_eq_rho_hydrodynamicAngularImpulse_of_decay`: under the exact `BiotSavartMoments` angular decay threshold `‖v x‖ ≤ C (1 + ‖x‖)⁻⁵`, the cutoff boundary term vanishes identically at infinity, **deriving** `L = momentumAngularMoment volume (fun x => ρ • v x) = ρ • J_hd(ω)` rather than postulating it.
   - `not_integrable_norm_mul_inv_one_add_norm_pow_four`: proves `‖x‖ * ((1 + ‖x‖) ^ 4)⁻¹` is not integrable on `ℝ³`, certifying `O((1 + ‖x‖)⁻⁵)` as the sharp integer decay threshold separating linear from angular absolute velocity moments.
2. **Same-state constitutive current (`SameStateEmSystem`) coupling Story 02, Story 04, and P6:**
   - Bundles on ONE smooth compact solenoidal carrier `ω₀`: Story 02's `EulerRigidMotion` with smooth global Euler pressure (`IncompressibleEulerOn`), `O((1 + ‖x‖)⁻⁵)` velocity decay, explicit un-fitted `ρ > 0`, `M_phys > 0`, `Q ≠ 0`, `J_hd(ω₀) ≠ 0`, and constitutive current `j = (Q / M_phys) • (ρ • v) + isovorticalCurrentCorrection ω₀ η κ`.
   - `SameStateEmSystem.momentumAngularMoment_eq_rho_J`: derives `L = ρ • J_hd(ω₀)` on the carrier.
   - `SameStateEmSystem.totalCurrent_div_free`: proves the stationary continuity equation `div j = 0` everywhere on `ℝ³`.
   - `SameStateEmSystem.t058_full_vector_criterion`: proves the exact full-vector T058 equivalence
     `magneticCurrentMoment volume j = (g Q / (2 M)) • L`
     `↔ (2 κ) • ∫ (η × ω₀) = ((Q / M) (g - 1) ρ) • J_hd(ω₀)`.
   - `SameStateEmSystem.g_eq_one_of_mem_tangentKernel`: strengthens P6's line-relabeling test via Story 04's **full kernel** `tangentKernel ω₀` — every generator in `tangentKernel ω₀` (including exterior solenoidal bumps) forces `g = 1`.
   - `SameStateEmSystem.biotSavart_drift_projection_law`, `t058_drift_projection_balance`, and `pure_translation_g_factor_formula`: combines Story 02's pressure stationarity with T058 to prove
     `(Q / (2 M)) (g - 1) ρ ⟪d, J_hd(ω₀)⟫ = κ (E_×(ω₀, δ_η ω₀) - ⟪Ω, J_hd(δ_η ω₀)⟫)`,
     yielding an explicit `g - 1` formula under pure translation (`Ω = 0`, `⟪d, J_hd(ω₀)⟫ ≠ 0`).
   - `SameStateEmSystem.parallel_axis_origin_constraint`: proves that origin invariance of the full T058 vector law for `g ≠ 1` holds iff `x₀ × P_hd(ω₀) = 0`.

### 1.2 Part 2 — Physical Rotation Action from Story 04's KKS Reduction, Independent Quantization, and Separate Spinor/Exchange Obligations (`spin-action`)

1. **KKS Hamiltonian rotation moment map on Story 04's reduced quotient:**
   - Constructs `axisRotationCutoff Ω hR : SolenoidalVariation` equal to `Ω × x` on `ball 0 (R + 1)` (`axisRotationCutoff_eq_cross`).
   - `kksQuotient_rotation_hamiltonian_identity`: proves `ρ * kksQuotientForm hω hdiv [axisRotationCutoff Ω hR] [ζ] = ρ * ⟪Ω, J_hd(δ_ζ ω₀)⟫`, establishing `ρ • ⟪Ω, J_hd⟫` as the exact Hamiltonian moment map of `SO(3)` rotations on Story 04's reduced symplectic quotient `(ReducedIsovorticalTangent ω₀, ρ • Ω̄_ω₀)`.
2. **Physical `2π`-rotation action & independent action-quantum specification:**
   - `physicalRotationAction ρ ω₀ k := 2π ρ ⟪e3 k, J_hd(ω₀)⟫`, conserved along every `WholeSpaceEulerVorticityClass` flow (`physicalRotationAction_conserved`), with exact parallel-axis shift `physicalRotationAction_origin_shift`.
   - `IndependentActionQuantization` explicitly requires `rhoProvenance ≠ .targetCalibrated` and `hbarProvenance ≠ .targetCalibrated`; `halfIntegerAction_iff_spinMagnitude` proves `|physicalRotationAction ρ ω₀ k| = π ħ ↔ ρ |J_k| = ħ / 2`.
3. **Separate, formally sharp spinorial and exchange-statistics obligations:**
   - `rotAxis_two_pi` and `classicalVorticityRotation_not_spinorial`: proves that classical `SO(3)` vorticity rotation has strict period `2π` and therefore **never** produces a `2π` sign flip (`rot(2π) ω = ω ≠ -ω` for every `ω ≠ 0`).
   - `SpinorialLiftObligation`: separate algebraic proof obligation requiring `U(0) = Id`, `U(θ₁ + θ₂) = U(θ₁) ∘ U(θ₂)`, and `U(2π) = -Id`, proving `rep_four_pi_id` (`U(4π) = Id`) and `not_two_pi_periodic` (`U(2π) ψ ≠ ψ` for `ψ ≠ 0`).
   - `ExchangeStatisticsObligation`: separate multi-object fermionic exchange obligation (`P₁₂² = Id`, `P₁₂ Ψ = -Ψ`), proving `fermionic_exchange_implies_pauli_exclusion` (`P₁₂ Ψ = Ψ ⇒ Ψ = 0`). Both obligations remain explicitly `UNRESOLVED` for physical SST states.

### 1.3 Part 3 — General `(p, q)` Geometry Expansion, Universal `T(p, 2)` Exclusion & Pre-Registered Joint Physical Gate (`anomalous-coefficient`)

1. **Pre-pinned general `(p, q)` geometric anomaly expansion (zero `α` input):**
   - `torusGeometricAnomaly p q b := (|torusNativeTwistIntegral p q b| - q) / 2` with exact leading/quartic coefficients `c₂(p, q) = q (1 - (q/p)²) / 4` and `c₄(p, q) = 3 q (1 - 4(q/p)² + (q/p)⁴) / 16` and scale-free invariant `C₂_geom(p, q) = c₄ / (4 c₂²)`.
   - `torusGeometricAnomaly_general_fourthOrder_remainder`: lifts T055's 6th-order remainder bound to arbitrary `p > 0, q ≠ 0` (`torusGeometricAnomaly_32_eq`, `torusAnomalyCoeffs_32_and_23`).
2. **Concrete topology diagnostics and universal `T(p, 2)` QED-window exclusion:**
   - `torus23_geometricAnomaly_neg_of_small`: for every `0 < |b| ≤ 1/20`, the native P1/P4/P5 `T(2, 3)` scalar twist anomaly is strictly negative (`c₂(2, 3) = -15/16 < 0`), ruling out a direct same-state `+x/2` scalar match on `T(2, 3)`.
   - `torus_q2_no_pure_quadratic_qed_match`: **for every natural number `p > 0`**, no `T(p, 2)` torus knot under pure quadratic scaling `b² = a₁ x` can simultaneously satisfy `c₂(p, 2) > 0` and land `C₂_geom(p, 2)` inside `qedSecondOrderWindow = [-0.328479, -0.328478]` (`p ≤ 2` gives `c₂ ≤ 0`; `p = 3` gives `-141/200 < -0.328479`; `p ≥ 4` gives `k = 2/p ≤ 1/2 ⇒ 1 - 4 k² + k⁴ > 0 ⇒ C₂ > 0`).
   - `torus32_general_expansion_leading_and_window`: for any pre-declared `b² = a₁ x + a₂ x²` on `T(3, 2)`, matching `x/2` uniquely forces `a₁ = 9/5` (algebraic inverse of `2 c₂(3, 2)`, not hydrodynamically forced), and the QED window is equivalent to `a₂ ∈ [1.3554756, 1.3554792]`.
3. **Pre-registered Fan et al. (2023) interval gate, uncertainty budget, and joint-closure blocker:**
   - Pins `fan2023AeCentral = 115965218059 / 10^14`, `fan2023AeSigma = 13 / 10^14`, `fan2023AcceptanceInterval`, `UncertaintyBudget`, `ComparisonVerdict`, and `evaluateIntervalVerdict_spec` (exact equivalence of `accepted` with interval containment and `rejected` with disjointness).
   - `torus32_taylor_diagnostics_against_fan2023`: demonstrates both interval verdicts under T055's conservative 6th-order remainder — `b = 1/10` evaluates to `ComparisonVerdict.rejected` (lower bound `> 0.0024 > a_e + 3σ`), whereas the frozen Story 03 radius `b = 77/500` evaluates to `ComparisonVerdict.inconclusive` because the conservative 6th-order Taylor remainder (`> 0.012`) dominates the quartic signal (`≈ 0.00647`).
   - `JointSameStateClosureContract` & `jointClosure_blocked_by_current_unresolved_gates`: links T033 (`MassProvenanceStatus.unresolved`), T045 (`no_automatic_merge`), T059 (`t059ClosureStatus = .targetDependent`), and Story 04 (`¬ ClassicalImpulseImpliesQuantumSpinHalf`), certifying why joint physical electron closure remains **`NOT_RUN` / `UNRESOLVED`**.

---

## 2. Explicit Scope Boundaries and Remaining Open Physical Gates

- **Closed in Story 05 (formal mathematical & diagnostic tranche):** whole-space `L = ρ J_hd` and `P = ρ P_hd` derivations with vanishing cutoff boundary terms and sharp `O((1 + ‖x‖)⁻⁵)` exponent, full same-state T058 vector & drift-projection theorems on Story 02's class, Story 04 KKS rotational moment map & conserved physical rotation action, formal `SO(3)` non-spinorial obstruction plus typed `SpinorialLiftObligation` & `ExchangeStatisticsObligation`, general `(p, q)` anomaly expansion, `T(2, 3)` sign obstruction, universal `T(p, 2)` pure-quadratic QED-window exclusion, and the pre-registered Fan et al. (2023) uncertainty-budget gate.
- **Explicitly remaining `OPEN` / `UNRESOLVED` / `NOT_RUN`:**
  1. Concrete nonzero pressure-admissible relative Euler equilibrium in Story 02's class (`OPEN`).
  2. Independent physical normalizations of `ρ`, `m_e` (T033), `Q`, `α` (T045), `ħ`, and physical constitutive selection of `(η, κ)` (`UNRESOLVED`).
  3. Physical construction of a `SpinorialLiftObligation` and `ExchangeStatisticsObligation` (`UNRESOLVED`).
  4. Prospective physical `a_e` and joint same-state Electron Closure comparison against Fan et al. (2023) (`NOT_RUN` until items 1–3 and full model uncertainty budgets exist on one common state).

---

## 3. Verification Commands and Audit Summary

- **Focused module compile (`-DwarningAsError=true`):** `PASS` (`Verification/SameStateEmSpinAnomaly.lean`, exit `0`, 0 warnings, 0 errors, 0 `sorry`).
- **Focused kernel replay:** `leanchecker Verification.SameStateEmSpinAnomaly --verbose` → `PASS` (exit `0`).
- **Axiom audit (`#print axioms` on all 47 public declarations):** strictly `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms.
- **Historical archives untouched:** `git diff --stat -- Releases/` → empty.
- **Standard library certification (`G0–G6`):** recorded in [VALIDATION.md](../VALIDATION.md).
- **Unexecuted gates:** `G7–G9`, Linux certification, prospective physical `a_e` / joint closure comparison, and optional `EulerBridge` checks remain `NOT_RUN`.
