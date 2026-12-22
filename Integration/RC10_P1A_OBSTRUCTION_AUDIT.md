# RC10 P1A · Generalized Antipodal Obstruction & Evidence-Binding Audit

## 1. Reusable Lean Machinery (`Verification/AntipodalObstruction.lean`)

The P1 antipodal normal-strain obstruction has been factored into four explicit layers under `SST.Verification.AntipodalObstruction` without modifying any frozen `SST/` module or allocating any `SST_T…` registry ID (candidate proposal only):

| Layer | Lean Declarations | Dependencies / Scope |
|---|---|---|
| **Layer 1: Pure `SE(3)` cancellation** | `spin_skew`, `spin_diag_zero`, `antipodal_rigidMotion_cancellation` | **Zero geometry hypotheses.** Pure skew-symmetry of `M.spin` cancels `M.drift` and `M.spin` for any `yPlus - yMinus = c • e` and any `M : EulerRigidMotion`. |
| **Layer 2: Dimensionless obstruction norm** | `antipodalStrain`, `dimensionlessObstructionNorm`, `dimensionlessObstructionNorm_nonneg`, `dimensionlessObstructionNorm_scale_invariant`, `dimensionlessObstructionNorm_homothety_invariant`, `antipodalStrain_ne_zero_of_norm_pos` | Defines `N = (L / \|Γ\|) · \|⟨e, v(y₊) − v(y₋)⟩\|`, proved invariant under circulation scaling `(v, Γ) ↦ (r v, r Γ)` and circulation-preserving homothety `(v, y±, L) ↦ (s⁻¹ v(s⁻¹·), s y±, s L)`. |
| **Layer 3: General Helmholtz & boundary tangency** | `spatialCurl`, `general_pressureForm_antisymm_eq_helmholtz`, `general_helmholtz_eq_zero_of_closed`, `general_boundaryTangency_of_expNegInvGlue`, `general_antipodal_obstruction` | **Curve- and tube-agnostic.** Applies to any smooth divergence-free `v` with `curl v = ω` and any local `expNegInvGlue(1 - ξ)` support boundary. |
| **Layer 4: Kernel vs. external evidence** | `ExternallyValidatedIntervalBound` (`kernelReplayed : Prop := False`), `externallyValidated_excludes_zero_implies_ne` | Explicitly separates Lean kernel-verified conditional implications from externally validated interval bounds. |

## 2. Interval-to-Lean Evidence-Binding Audit (`ruban_p1_interval_witness.mjs`)

Line-by-line verification of [ruban_p1_interval_witness.mjs](../Verification/ruban_p1_interval_witness.mjs) against `SST/FiniteCore/*` and `Verification/RubanPressureResidual.lean`:

1. **Exact parameter & formula parity:**
   - `R0 = 1`, `b = 77/500`, `aStar = 28077/800000`, `Γ = 1`, `χ ≡ 0` match `geometry_parameters` and `carrier`.
   - `frameIV` / `frameJet` match `rubanCenterline`, `rubanVelocity`, `rubanAcceleration`, `rubanSpeedSq = 4(1 + b cos 3t)² + 9b²`, `rubanUnitTangent`, `rubanTorusNormal`, `rubanBinormal = T × N`, and `rubanLongitudinal = V + u Nt + v Bt`.
2. **Exact integral prefactor & sign parity (`carrier_velocity_coord_eq_periodDisk_integral`):**
   - Starting from `v(y) = (1/(4π)) ∫_{[0,2π) × D(aStar)} G(u,v) (Dt × (y - X)) / ‖y - X‖³ du dv dt`, substituting `G = Γ ρ(s²) / (π aStar² Z)` (`Γ = 1`), polar coordinates `du dv = aStar² s ds dφ`, and `t = t₀ + 2π τ`, `φ = θ₀ + 2π ψ` (`dt dφ = 4π² dτ dψ`) cancels `(4π² aStar²) / (4π² aStar² Z) = 1 / Z` exactly.
   - Sign of `cross(Dt, y - X)` matches `ThinTube.cross (rubanLongitudinal ...) (y - rubanTubularLift ...)` in `BiotSavartVelocity.lean`.
3. **Outward rounding & transcendental error budget:**
   - IEEE-754 binary64 bit-level `nextUp`/`nextDown` (`Float64Array`/`BigUint64Array`), 1-ulp outward padding on elementary ops, 4-ulp outward padding on `sin, cos, exp, sqrt, cbrt` (V8 fdlibm ≤ 1 ulp), startup bracket self-test on `π, exp(-1), √2, sin(1), cos(1)`.
4. **Normalization `Z`:**
   - Since `ρ(ξ) = exp(-1/(1-ξ))` is strictly decreasing on `[0, 1)`, left/right Riemann sums on `M = 100,000` uniform intervals strictly bracket `Z ∈ [0.14849366737982309, 0.1484973461781455]`.
5. **Singular outer-shell tail (`s ∈ [123/128, 1]`):**
   - Bounded by the exact Hardy–Littlewood symmetric radial rearrangement inequality: `‖v_shell(y)‖ ≤ M_shell R_shell` with `R_shell = (3 V_shell / (4π))^(1/3)`, `V_shell ≤ 2π J_max π aStar² (1 - s_cut²)`, `M_shell ≤ (ρ(s_cut²) / (π aStar² Z)) · max(‖Dt‖ / J)`.
   - Gives `‖v_shell‖ ≤ 5.778 × 10⁻⁴`, verified over 256 intervals in `t` with `(u, v) ∈ [-aStar, aStar]²`.
6. **Epistemic boundary:**
   - **Lean kernel verified:** `AntipodalObstruction.lean` and `RubanPressureResidual.lean` (conditional theorems, zero `sorry`, `[propext, Classical.choice, Quot.sound]` only).
   - **Externally validated interval evidence:** `RC10_RUBAN_P1_INTERVAL_WITNESS.json` (Deno 2.9.9 outward-rounded binary64 interval arithmetic; **not** replayed in the Lean kernel).
   - **Dimensionless obstruction norm for P1 native Ruban `T(2,3)`** (with `L = R₀ = 1`, `Γ = 1`):
     - Pair 1 (`t = π/6, θ = π/4`): `N ∈ [0.040916, 0.251628]` (midpoint `0.1463`, strictly `> 0`).
     - Pair 2 (`t = π/4, θ = π/4`): `N ∈ [0.030246, 0.244226]` (midpoint `0.1372`, strictly `> 0`).

## 3. Candidate Registry Proposal (Not Allocated)

Proposed candidate family (for owner review only; `THEOREM_REGISTRY.json` unchanged):
- `CANDIDATE_RC10_P1A_ANTIPODAL_OBSTRUCTION` — `SST.Verification.AntipodalObstruction.antipodal_rigidMotion_cancellation`, `dimensionlessObstructionNorm`, `general_pressureForm_antisymm_eq_helmholtz`, `general_boundaryTangency_of_expNegInvGlue`, `general_antipodal_obstruction`.
