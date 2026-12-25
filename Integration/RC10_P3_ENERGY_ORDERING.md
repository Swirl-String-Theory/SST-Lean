# RC10 P3 · Full Finite-Core Biot–Savart Energy Ensembles

**Policy:** Energy ordering is claimed **only** between strictly disjoint intervals. Neither `pq` nor helicity alone is used to infer energy ordering. Zero control (`Γ = 0`) yields `E = 0`. All Lean energy scaling laws (`kineticEnergy_nonneg`, `kineticEnergy_smul`, `kineticEnergy_fluxNormalizedHomothety`) are kernel-verified in `SST/FiniteCore/BiotSavartKineticEnergy.lean`; numerical evaluations below are deterministic multi-resolution quadrature (`64×4×6` → `96×5×8`) with conservative discretization error bars (`2 |E_fine − E_coarse| + 0.005 E_fine`), **not** interval-certified or Lean-replayed.

- Script: [rc10_p3_energy_ensembles.mjs](../Verification/rc10_p3_energy_ensembles.mjs)
- Raw data: [RC10_P3_ENERGY_ENSEMBLES.json](RC10_P3_ENERGY_ENSEMBLES.json)

## 1. Comparative Topologies Across Three Separately Controlled Ensembles

All 8 topologies share uniform `R₀ = 1`, `aStar = 1/50`, `Γ = 1` in the fixed-radius ensemble; fixed-length rescaling applies the exact Lean homothety law `E(L_ref) = (L_ref / L) E(1)` with `L_ref = 2π`.

| Topology | Length `L` | `\|H_native\|` | Fixed-radius `E` (`aStar=1/50`) | Fixed-length `E` (`L=2π`) | Helicity-normalized `E / \|H\|` |
|---|---:|---:|---|---|---|
| **Unknotted ring** | `6.283` | `0` | `[1.926, 4.038]` | `[1.926, 4.038]` | `UNDEFINED` (`H = 0`) |
| **`T(2,3)` Ruban trefoil** | `12.901` | `6` | `[5.052, 15.374]` | `[2.460, 7.488]` | `[0.842, 2.562]` |
| **`T(3,2)` swapped trefoil** | `18.950` | `6` | `[10.032, 33.092]` | `[3.326, 10.972]` | `[1.672, 5.515]` |
| **`T(2,5)` cinquefoil** | `13.475` | `10` | `[5.157, 16.451]` | `[2.405, 7.671]` | `[0.516, 1.645]` |
| **`T(5,2)` swapped cinquefoil** | `31.476` | `10` | `[27.100, 90.997]` | `[5.410, 18.164]` | `[2.710, 9.100]` |
| **`T(3,4)` torus knot** | `19.247` | `12` | `[10.094, 33.931]` | `[3.295, 11.077]` | `[0.841, 2.828]` |
| **Hopf link (2 rings)** | `12.566` | `2` | `[3.852, 8.077]` | `[1.926, 4.038]` | `[1.926, 4.038]` |
| **Borromean rings (3 ellipses)** | `14.533` | `0` | `[4.046, 7.775]` | `[1.749, 3.362]` | `UNDEFINED` (`Lk_pair = 0`) |

### Strictly Separated Orderings Observed (Disjoint Intervals Only)

1. **Fixed-radius ensemble:** `unknotted_ring` (`[1.93, 4.04]`) < `T(2,3)` (`[5.05, 15.37]`) and `T(2,5)` (`[5.16, 16.45]`) < `T(5,2)` (`[27.10, 91.00]`). Crucially, `T(2,3)` (`pq=6`) and `T(2,5)` (`pq=10`) **overlap**, while `T(3,2)` (`pq=6`, midpoint `21.56`) has higher energy than `T(2,5)` (`pq=10`, midpoint `10.80`) due to arc length (`18.95` vs `13.47`). This demonstrates empirically that `pq` alone cannot determine energy ordering.
2. **Fixed-length ensemble (`L = 2π`):** `borromean_rings` (`[1.75, 3.36]`), `unknotted_ring` (`[1.93, 4.04]`), and `hopf_link` (`[1.93, 4.04]`) are strictly below `T(5,2)` (`[5.41, 18.16]`), while `T(2,3)` (`[2.46, 7.49]`) and `T(2,5)` (`[2.40, 7.67]`) overlap.
3. **Helicity-normalized ensemble (`E / |H|`):** `T(2,5)` (`[0.516, 1.645]`) is strictly below `T(3,2)` (`[1.672, 5.515]`), `hopf_link` (`[1.926, 4.038]`), and `T(5,2)` (`[2.710, 9.100]`). `unknotted_ring` and `borromean_rings` are excluded from `E / |H|` because their pairwise linking helicity is `0`.

## 2. Winding Sectors `m ∈ {-3, 0, 3, 6, 9, 12}` of `T(2,3)` (`aStar = 28077/800000`)

The T061 Piola vorticity `W_m = G (∂ₜΦ + m (−v N + u B))` is affine in `m`, so `E(m)` is quadratic in `m`:

| `m` | `SL = m − 6` | `E_coarse` | `E_fine` | Conservative interval |
|---:|---:|---:|---:|---|
| `-3` | `-9` | `8.586407` | `7.262934` | `[4.580, 9.946]` |
| `0` | `-6` | `8.583308` | `7.260233` | `[4.578, 9.943]` |
| `3` | `-3` | `8.581817` | `7.258864` | `[4.577, 9.941]` |
| `6` | `0` | `8.581935` | `7.258827` | `[4.576, 9.941]` |
| `9` | `+3` | `8.583661` | `7.260122` | `[4.577, 9.944]` |
| `12` | `+6` | `8.586996` | `7.262749` | `[4.578, 9.948]` |

Because the `O(aStar² m²)` twist energy variation (`~ 4 × 10⁻³`) is much smaller than the total self-energy discretization uncertainty (`± 2.68`), the **absolute** energy intervals overlap across all `m`.

### Direct Quadratic-Difference Estimator (`ΔE(m) = m c₁ + m² E₁`)

Using the Lean-verified identity `biotSavart_affine_energy_increment` in [WindingEnergyBridge.lean](../Verification/WindingEnergyBridge.lean), [rc10_p3_winding_diff.mjs](../Verification/rc10_p3_winding_diff.mjs) (SHA-256 `9A94D587ABB8E71A7AEB5D8147B75EF0BBC0F712B6355194249291540A5233C4`) evaluates `c₁` and `E₁` directly on a three-level resolution ladder (`64×4×6 → 96×5×8 → 128×6×10`; raw data in [RC10_P3_WINDING_DIFF.json](RC10_P3_WINDING_DIFF.json), SHA-256 `4971A361527B7B6A58FE76D037B5E0AABCDDF5419EE1D631948EE6E95568AC5C`):

- `c₁ ∈ [-0.000744, -0.000486]` (strictly negative), `E₁ ∈ [+0.0000399, +0.0000856]` (strictly positive).
- **Strictly separated ordering vs. native sector `m = 0`:** `ΔE(3) ∈ [-0.001874, -0.000689] < 0`, `ΔE(4) ∈ [-0.002339, -0.000576] < 0`, and `ΔE(5) ∈ [-0.002724, -0.000292] < 0`, separating `m ∈ {3, 4, 5}` strictly below `m = 0`.
- Continuous minimizer `m* = -c₁ / (2 E₁) ∈ [2.84, 9.32]` (midpoint `4.90`, trending along `4.28 → 4.58 → 4.90`; pairwise ordering among `m ∈ {3..9}` remains overlapping and honestly open).
