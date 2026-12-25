# T083 · Continuum 3D Vortex Lie–Poisson Structure, KKS Symplectic Reduction & Helicity Casimir Invariance

## Mathematical summary

`SST/Symplectic/VortexLiePoisson.lean` promotes the 3D continuum incompressible vortex
Lie–Poisson and Marsden–Weinstein / Kirillov–Kostant–Souriau (KKS) symplectic structure into
the production `SST/` library directly on `T001`, `T002`, `T004`, `T009`, `T010`, `T015`,
`T033`, `T064`, and `T082`, together with Canon v0.8.36 Chronos–Kelvin loop transport
(`eq:chronos_kelvin_basic`, `eq:chronos_kelvin_clock`) and the `A004_EulerGen` evidence ceiling.

1. **Solenoidal Lie algebra `SolenoidalField` & Jacobi identity.**
   - `isovorticalTangent_eq_curl_cross` proves `Dη(ω) - Dω(η) = curl(η × ω)` for smooth
     divergence-free `ω` and compactly supported solenoidal `η`.
   - `vortexLieBracket_skew_and_jacobi` proves skew-symmetry and the exact pointwise Jacobi
     identity for `[η₁, η₂] = curl(η₁ × η₂)`.
2. **KKS symplectic quotient reduction & exact Cartan closedness (`dΩ_ω = 0`).**
   - `kksTwoForm_skew_and_relabeling_degenerate` proves skew-symmetry of `Ω_ω` and exact
     degeneracy along vortex-line relabelings `η = f • ω`.
   - `kksQuotientForm_nondegenerate_and_cartan_closed` descends `Ω_ω` to
     `ReducedVortexTangent ω = SolenoidalField ⧸ kksTangentKernel ω`, proving skew-symmetry,
     strict non-degeneracy via `ContDiffBump` curl-bump test fields, and exact Cartan closedness
     `dΩ_ω(η₁, η₂, η₃) = 0`.
3. **Helicity Casimir Theorem (`T010` + `T015`).**
   - `biotSavartHelicity_is_kks_casimir` proves that the linearized first variation of whole-space
     Biot–Savart kinetic helicity vanishes identically along every isovortical tangent
     `δω = curl(η × ω)`, establishing helicity as an exact Casimir invariant of the 3D vortex
     Lie–Poisson bracket.
4. **3D impulse origin invariance, Chronos–Kelvin transport, provenance & SI audit.**
   - `vortexImpulse3_origin_invariant_and_chronos_kelvin` proves spatial origin invariance of
     `P_hd` for compact solenoidal `ω` (`∫ ω = 0`) and Chronos–Kelvin circulation invariance
     under `(r, v) ↦ (λ r, λ⁻¹ v)` with `T004` Swirl-Clock response.
   - `vortexLiePoisson_provenance_unresolved` and `vortexLiePoisson_si_dimensions` enforce
     `UNRESOLVED` physical provenance (`G7–G9 = NOT_RUN`) and 7-component `T001` SI dimensions.
