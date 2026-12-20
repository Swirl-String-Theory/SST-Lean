# T061 finite-core vorticity realization

T061 reuses the established T036 field and T015 velocity and helicity families.
The new results are registered under `SST_T015`. The material Euler part of
the T061 contract remains open.

| Input or result | Lean evidence |
| --- | --- |
| Certified T036 Ruban tube with `R₀ > 0`, `3/20 ≤ b ≤ 39/250` and `0 < aStar < a < rubanReachCandidate R₀` | `RubanFiniteCoreGeometry` and its `smoothDiffeomorphism` |
| Smooth phase `χ` with `2π`-periodic derivative, normalized radial bump, and prescribed real circulation `Γ` | `RubanFiniteCoreFieldCertificate`; `omega_contDiff`, `omega_hasCompactSupport`, `omega_div_x_eq_zero`, and `circulation_eq_Gamma` |
| Smooth free-space velocity, exact curl recovery, zero divergence and square-integrable velocity | `velocity_contDiff`, `velocity_curl_eq_omega`, `velocity_helicity_div_eq_zero`, and `velocity_energy_integrable` |
| Vanishing of the global vorticity exactly at `Γ = 0`, and positive whole-space kinetic energy exactly at `Γ ≠ 0` | `omega_eq_zero_iff_circulation_eq_zero` and `kineticEnergy_pos_iff_circulation_ne_zero` |
| Concrete coherent strands and same-tube realization for `χ(s + 2π) = χ(s) + 2πm` with integer `m` | `strandTube_selfRealization` and `strandTube_coherentRibbon` discharge the T015 witnesses for this field and this profile |
| Actual linking and helicity compared with T056 at `(p,q) = (2,3)` | `strandRibbon_and_helicity_eq_torus_linking` specializes `torusWoundRibbon_selfLinking_eq_m_sub_pq`. Both ribbon linkings equal `m − 6` and the whole-space helicity equals `Γ²(m − 6)` |

The concrete strand reference has width `aStar/3`. The T056 reference uses a
possibly different width on an existential interval shared by all integer
windings. The proof compares the actual Gauss integrals through their signed
values. Angular and equal-arclength phases satisfy the required integer
increment for their respective field certificates.

## Open assumptions and obligations

- The T036 construction uses the specified Ruban profile, positive tube and
  support radii, and the certified range of torus amplitudes. General T056
  torus knots still need their own finite-core chart, profile and field witnesses.
- The time-independent Biot–Savart lift is a kinematic realization. A
  stationary Euler solution at nonzero `Γ` needs a compatible pressure and the
  momentum equation. The existing obstruction `velocity_stationaryEuler_obstruction`
  applies upon proving a nonzero component of `curl(u × ω)` for a candidate.
  That component has yet to be certified for a concrete winding.
- Material transport of the strands, relative equilibrium and stability require
  further dynamical results. The circulation and support radius are model inputs.

[New proofs](../SST/FiniteCore/RubanVorticityRealization.lean) ·
[T036 field certificate](../SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean) ·
[T015 strand realization](../SST/FiniteCore/RubanStrandCurrent.lean) ·
[T056 linking](../SST/FiniteCore/TorusMeridionalLinking.lean)
