# T066 · Independent circulation scale, Euler similarity non-selection, and identifiability

## Mathematical summary

`SST/ElectronClosure/IndependentCirculation.lean` formalizes the mathematical
obligations of the RC9 Story 08 `T066` (`IndependentCirculation`) contract
without claiming physical closure, absolute electron mass (`T070`), or
electromagnetic fine-structure identification (`T074`).

1. **Classical Euler two-parameter similarity and non-selection.**
   Unforced constant-density incompressible Euler on `ℝ × E` is invariant under
   spatial translation `a`, nonzero spatial dilation `s`, and circulation
   rescaling `λ`:

   \[
   u_{a,s,\lambda}(t,x)=\frac{\lambda}{s}\,u\!\left(\frac{\lambda}{s^2}t,\,s^{-1}(x-a)\right),
   \qquad
   p_{a,s,\lambda}(t,x)=\left(\frac{\lambda}{s}\right)^2 p\!\left(\frac{\lambda}{s^2}t,\,s^{-1}(x-a)\right).
   \]

   The oriented circulation along `θ ↦ a + s γ(θ)` scales by exactly `λ`
   (`circulationAlong_eulerScaledVelocity`). Hence any whole-space Euler
   solution with a nonzero loop circulation `Γ₀` generates exact classical
   Euler solutions realizing every nonzero `Γ` and every spatial scale `s`
   (`euler_circulation_not_selected_by_scale_invariance`).

2. **Whole-space Biot–Savart observables and Ruban `T(2,3)` witness.**
   Under `circulationScaledVorticity a s λ ω := λ • fluxNormalizedVorticity a s ω`:
   - velocity scales by `λ / s`,
   - kinetic energy scales by `λ² s`,
   - helicity scales by `λ²`,
   - centered linear hydrodynamic impulse `∫ x × ω` scales by `λ s²`,
   - centered angular hydrodynamic impulse `∫ ‖x‖² ω` scales by `λ s³`.

   Both `H / Γ²` and `E / (Γ² L)` are invariant (`dimensionlessInvariants_circulationScaledVorticity`).
   Applying this to any certified Ruban finite-core field (`c.Γ ≠ 0`) constructs
   smooth compactly supported divergence-free fields with exact Biot–Savart
   cross-sectional circulation equal to any nonzero `Γ` and identical
   dimensionless helicity and energy shape factors
   (`ruban_realizes_arbitrary_circulation_with_same_invariants`).

3. **TC07 / D2 scale identifiability and rank-2 observable inversion.**
   - The single kinematic identity `Γ = 2π r v` leaves a continuous family
     `(μ r, v / μ)` at fixed `Γ` (`circulation_radius_speed_nonidentifiable`),
     and does not identify the horn-envelope radius `r_c` with a local core
     radius `a_core` (`hornRadius_coreRadius_separation`).
   - Full-rank observable pairs `(E, H)` (determinant `2`), `(E, P)`
     (determinant `-3`), and `(E, J)` (determinant `-5`) uniquely determine
     both `Γ > 0` and `L > 0` given their dimensionless shape factors.
   - Circulation-only pairs `(Γ, H)` (determinant `0`) leave `L` unidentifiable
     (`circulation_and_helicity_not_length_identifiable`).

4. **D4 / T029 / T026 quantized phase-winding selection.**
   Along a loop where the tangential velocity matches Madelung `κ θ'` for a
   differentiable phase with integer winding `θ(2π) - θ(0) = 2π n`, circulation
   equals `2π n κ` (`quantizedCirculation_of_phaseWinding`). Fundamental winding
   `n = ±1` fixes `|Γ| = 2π κ` (`fundamentalWinding_abs_circulation`), any
   nonzero `κ, n` obstructs a global `C¹` scalar potential via T026
   (`quantizedCirculation_obstructs_global_potential`), and combining `Γ = 2π n κ`
   with an independent speed `v > 0` fixes the T024 Option-B stationary core
   radius to `|n| κ / v` (`quantizedCirculation_selects_t024_radius`).

5. **D0 / T007 / T033 calibrated contrast and provenance guard.**
   The Canon calibrated circulation `Γ₀ = 2π r_c v_*` cancels `c` identically
   and reduces to `π α² ħ / (2 m_e)` (`calibratedCirculation_eq_alpha_sq_hbar_div_electronMass`),
   exposing its algebraic dependence on `α` and `m_e`. Physical provenance
   remains `UNRESOLVED` (`independentCirculation_provenance_unresolved`).

## Open obligations

- Supply an independent non-circular physical source for either the circulation
  quantum `κ` (D4) or a full-rank pair of absolute physical observables
  `(E, H)`, `(E, P)`, or `(E, J)` without importing measured `m_e` or `α`.
- Derive a physical scale-breaking mechanism beyond unforced incompressible
  Euler equations.
- Execute TC07 identifiability and D2 numerical/empirical validation once
  independent physical inputs exist.
