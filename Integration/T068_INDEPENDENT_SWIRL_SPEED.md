# T068 · Independent swirl speed, Galilean frame freedom, D3 causal dispersion, and `T001–T081` back-mapping

## Mathematical summary

`SST/ElectronClosure/IndependentSwirlSpeed.lean` formalizes the mathematical
obligations of the RC9 Story 08 `T068` (`IndependentSwirlSpeed`) and Story 10
(`D3` causal propagation) contracts while directly linking back to fourteen
earlier `SST_T0xx` theorem families (`T001–T009`, `T024`, `T033`, `T066`,
`T067`, `T081`). No physical electron mass (`T070`) or electromagnetic
fine-structure identification (`T074`) is claimed.

1. **Classical Euler Galilean frame freedom (`frame choice`) and speed non-selection (`T002`, `T009`, `T066`, `T067`).**
   - Unforced constant-density incompressible Euler on `ℝ × E` is invariant
     under every constant Galilean boost `u_V(t, x) = u(t, x - t • V) + V`,
     `p_V(t, x) = p(t, x - t • V)` (`galileanBoost_incompressibleEulerOn`).
   - Boosting both velocity and co-moving loop preserves closed-loop
     circulation (`galileanBoost_preserves_closed_circulation`) while shifting
     pointwise lab-frame velocity by `+V` (`galileanBoost_shifts_pointwise_velocity`).
   - Combined with T066 fixed-geometry rescaling (`s = 1`), any nonzero Euler
     solution realizes every positive speed `v > 0` (`euler_swirlSpeed_not_selected_by_scale_invariance`)
     and admits exact superluminal solutions above any ceiling `c > 0`
     (`euler_admits_superluminal_scale_witness`), proving why incompressible
     Euler has no intrinsic causal speed ceiling and motivating `D3`.

2. **D3 causal dispersion relation and `T004` / `T005` / `T081` bridge.**
   - Under the explicit constitutive isotropic hyperbolic D3 dispersion
     `ω(k) = √(c_s² k² + m₀²)`, proves `dω/dk = v_g = c_s² k / ω(k)`
     (`hasDerivAt_causalDispersionOmega`), strict subluminality `|v_g| < c_s`
     for `m₀ ≠ 0` (`causalDispersion_groupSpeed_abs_le`), gapless low-frequency
     acoustic limit `v_phase = v_group = c_s` (`causalDispersion_low_freq_limit`),
     and `v_phase · v_group = c_s²` (`causalDispersion_phase_mul_group_eq_sq`).
   - `causalGroupSpeed_swirlClock_and_lorentz` directly links the D3 group
     velocity to `T004` (`swirlClock v_g c_s = |m₀| / ω(k)`), `T081`
     (`lorentzGamma (v_g / c_s) = ω(k) / |m₀|` and reciprocal law), and `T005`
     quartic weak-swirl clock bounds.
   - `subluminal_boost_vs_galilean_addition` contrasts `T081` Einstein boost
     composition (`|c · composeBoost (v₁/c) (v₂/c)| < c`) with Galilean
     velocity addition violating `c`.

3. **Non-circular speed recovery across earlier `T0xx` families.**
   - **`T004` / `T081` Swirl Clock inversion (`independentSwirlSpeed_of_swirlClock`):**
     `S ∈ [0, 1]` and `c > 0` uniquely recover `v = c √(1 - S²)` and
     `lorentzGamma (v / c) = S⁻¹` (for `S > 0`).
   - **`T002` + `T003` radius elimination (`independentSwirlSpeed_of_circulation_and_frequency`):**
     `Γ = 2π r_c v` and `ω_c = v / r_c` eliminate `r_c` to uniquely determine
     `v = √(Γ ω_c / (2π))`, `r_c = √(Γ / (2π ω_c))`, and the `T004` ratio `v / c`.
   - **`T024` / `T066` / `T067` stationary core radius (`independentSwirlSpeed_of_profile_radius`):**
     `v = (|Γ| / a) √(A / (2 α))`, reducing at uniform Option-B (`f ≡ 1`) to
     `v = |Γ| / (2π a)`.
   - **`T066` / `T067` full-rank observables:** `v_char = Γ / L` uniquely
     recovered from `(E, H)` (`independentSwirlSpeed_of_energy_and_helicity`)
     and from `(P, J)` via `c_J³ P⁴ / (c_P⁴ J³)` (`independentSwirlSpeed_of_impulse_and_angularImpulse`).
   - **`T006` / `T004` swirl energy density (`independentSwirlSpeed_of_swirlEnergyDensity`):**
     `ε = ρ v²` recovers `v = √(ε / ρ)`, with subluminality `v ≤ c` equivalent
     to `massEquivalentDensity ε c ≤ ρ` and `swirlClock v c = √(1 - (ε/c²)/ρ)`.

4. **Non-identifiability (`T007`/`T008`), calibrated Canon contrast, provenance, and `T001` dimensions.**
   - `swirlSpeed_not_identifiable_from_mass_and_radius_alone`: fixed `(m, r, c)`
     in `T007`/`T008` leave every `v' > 0` admissible via `ρ' = ρ (v / v')²`.
   - `calibratedSwirlSpeed_clock_and_compton_bridge`: links Canon's target-calibrated
     `v_* = α c / 2` to `swirlClock = √(1 - α² / 4)` (`T004`), `v_* / r_c = m_e c² / ħ`
     (`T003`), and `2π r_c v_* = π α² ħ / (2 m_e)` (`T066`).
   - `independentSwirlSpeed_provenance_unresolved` (`T033`) and
     `independentSwirlSpeed_dimensions` (`T001`).

## Open obligations

- Derive a concrete D3 hyperbolic/causal wave-propagation PDE and its
  characteristic speed `c_s` from SST medium dynamics without imposing a
  Lorentz patch on Euler energy.
- Supply an independent non-circular physical source for swirl speed via
  `(Γ, ω_c)`, `(E, H)`, `(P, J)`, Swirl Clock `S`, or `(ε, ρ)` without
  importing measured `α` or `m_e`.
- Resolve physical rest-frame selection for a localized vortex equilibrium and
  execute D3 dispersion, anisotropy, and low-frequency limit falsifiers.
