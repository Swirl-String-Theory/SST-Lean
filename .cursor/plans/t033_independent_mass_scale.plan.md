# T033 Independent Mass Scale

## Claim
Fix admissible independent inputs and acceptance criteria before any mass target. Propagate provenance and quantitative bounds through independent circulation and energy normalizations and `E/c²` to a mass interval `[m_lo, m_hi]`. Classify missing inputs or unbounded corrections as `UNRESOLVED`. Do not use measured electron mass as an input on this route.

## Lean module
`SST/ElectronClosure/IndependentMassScale.lean`

## Declarations
1. `IndependentMassInputs` — structure of admissible inputs (Γ, E or ρ,v,r, c, corrections)
2. `massInterval_of_energy` — `[m_lo, m_hi]` from energy bounds via T006
3. `mass_interval_nonempty_of_bounds` — nonempty when bounds are ordered
4. `reject_missing_input` — unresolved when a required field is absent / zero where forbidden
5. `reject_unbounded_correction` — unresolved when correction envelope is infinite
6. `independent_vs_calibrated` — contrast with T007 hornDensity route (no `m_e` input)
7. `independentMass_dimensions` — T001 check

## Related theorems
- `SST_T001` dimensions
- `SST_T006` `E/c²`
- `SST_T007`–`SST_T008` calibrated horn contrast / rescaling
- `SST_T024` target-free radius and open Γ,v provenance
- `SST_T025` cavitation exclusion
- `SST_T027` scale laws
- `SST_T032` matched energy

## Assumptions
- Acceptance criteria fixed before looking at a mass target
- Independent route forbids measured `m_e` as an input
- Correction terms must carry explicit finite envelopes

## Unresolved
- Concrete independent numerical sources for Γ, v, E
- Closure against experimental electron mass (G9)
