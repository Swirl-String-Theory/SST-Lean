# T032 Matched Energy

## Claim
Partition a measurable domain into disjoint interior and exterior regions, require compatible velocity/flux traces on the interface, prove additivity `E_tot = E_in + E_out + E_int` with each kinetic term counted once, and prove independence of the matching surface up to a stated error order `O(δ)`.

## Lean module
`SST/FiniteCore/MatchedEnergy.lean`

## Declarations
1. `matchedPartition` — `Ω = Ω_in ∪ Ω_out`, disjoint
2. `energy_add_of_partition` — integral additivity (T017-style)
3. `compatibleTraces` — interface velocity/flux compatibility hypothesis
4. `matched_energy_eq` — `E_tot = E_in + E_out + E_int`
5. `matched_surface_independence` — changing interface within distance `δ` changes energy by at most `C δ`
6. `matchedEnergy_dimensions` — T001 check

## Related theorems
- `SST_T017` Euler kinetic energy additivity
- `SST_T019` radial reduction / physical vs model energy
- `SST_T026` exterior harmonic energy
- `SST_T029`–`SST_T031` interior / Madelung / radial GP energy

## Assumptions
- Measurable partition with integrable densities
- Interface term `E_int` is either zero or explicitly bounded
- Surface-independence bound requires a modulus of continuity hypothesis on the energy density

## Unresolved
- Concrete modulus for a trefoil / horn geometry
- Full transmission conditions for GP–harmonic matching
