# T085 · Einstein–Æther `c₁₃ = 0`, Bernoulli–Swirl-Clock Locking, Weak-Field PPN Optical Metric, Light Deflection, Shapiro Delay & Cassini Falsifier

## Mathematical summary

`SST/Relativity/OpticalMetricPPN.lean` formalizes weak-field relativistic optics and PPN tests
anchored in Canon v0.8.36 (`eq:eaether_tensor_speed`, `eq:c13_constraint`, `eq:c13_internal_identity`,
`eq:canonical_emg_clock_optical_closure`, `eq:canonical_pressure_optical_locking`), linking
directly to `T001`, `T004`, `T033`, `T080`, and `T084`. Empirical gates `G7–G9` remain `NOT_RUN`
and first-principles derivation of spatial curvature `γ_PPN = 1` remains `UNRESOLVED`.

1. **Einstein–Æther tensor-mode speed (`GW170817`).**
   - `eaether_tensor_speed_luminal_iff_c13_zero` proves `c² / (1 - (c₁ + c₃)) = c² ↔ c₁ + c₃ = 0`.
2. **Canon Bernoulli–Swirl-Clock optical locking.**
   - `canonical_bernoulli_swirlClock_optical_locking` proves the exact quartic locking residual
     `(n_γ - 1) - (-δp / (ρ_f c²)) = (v/c)⁴ (2 + S) / (2 S (1 + S)²) ≥ 0` and uniform bound
     `≤ (3 / 2) (v/c)⁴` on `|v| ≤ c / 2`.
3. **Weak-field PPN light deflection & GR vs. Clock-Only factor-of-2 separation.**
   - `ppn_lightDeflection_exact_integral_and_clockOnly_factor_two` proves the exact finite-span
     Born integral, its `L → ∞` limit `(1 + γ_PPN) (2 G M / (c² b))`, and exact separation between
     GR (`γ_PPN = 1 → 4 G M / (c² b)`) and pure scalar Swirl-Clock optics (`γ_PPN = 0 → 2 G M / (c² b)`).
4. **Exact Shapiro time-delay integral, far-field bounds & Cassini PPN falsifier (`T080`).**
   - `ppn_shapiroDelay_exact_integral_and_farField` proves the exact FTC Shapiro integral on
     `[-x_E, x_R]` via `ln(x + √(x² + b²))` together with exact positive lower and `b² / (4 x²)`
     upper bounds relative to `ln(4 x_E x_R / b²)`.
   - `cassini_ppn_falsifies_clockOnly_gamma_zero`, `opticalMetricPPN_provenance_unresolved`, and
     `opticalMetricPPN_si_dimensions` formally reject clock-only `γ_PPN = 0` against Cassini's `3σ`
     window via `T080` while accepting GR `γ_PPN = 1` within `1σ`.
