# RC10 P2 · Comparative Topology Obstruction Study

**Epistemic policy:** `OBSTRUCTED` is assigned **strictly** when an outward-rounded interval enclosure of the antipodal normal strain `⟨eᵣ, v(y₊) − v(y₋)⟩` strictly excludes `0`. No universal circular-core obstruction is inferred from finitely many examples. All Lean conditional implications (`Verification/AntipodalObstruction.lean`) are kernel-verified; all numerical enclosures below are externally validated interval evidence (`Deno 2.9.9`, `s_cut = 125/128`, `shell_bound < 2.2 × 10⁻⁷`, **not** replayed in the Lean kernel).

## Evidence Artifacts

- Engine: [rc10_p2_topology_witness.mjs](../Verification/rc10_p2_topology_witness.mjs)
- 8-topology parallel run: [RC10_P2_TOPOLOGY_WITNESS.json](RC10_P2_TOPOLOGY_WITNESS.json) (`total_elapsed_s = 94.42 s`, `J_min > 0` certified on every component)
- P1 `T(2,3)` fine witness (`900k` boxes/point): [RC10_RUBAN_P1_INTERVAL_WITNESS.json](RC10_RUBAN_P1_INTERVAL_WITNESS.json)
- `T(3,2)` fine witness (`900k` boxes/point): [RC10_P2_T32_FINE_WITNESS.json](RC10_P2_T32_FINE_WITNESS.json) (recorded when completed)

## Comparative Results Table

| Topology | Parameters (`R₀ = 1`, `Γ = 1`) | Witness `(t₀/π, θ₀/π)` | `J_min` lower | Strain enclosure `[lo, hi]` | Dimensionless norm `N` (`L = R₀`) | Status |
|---|---|---|---:|---|---|---|
| **Unknotted ring (control)** | `aStar = 1/10` | `(0, 1/4)` (`900k` tot) | `0.8600` | **`[+0.000533, +0.072710]`** | `[0.00053, 0.07271]` | **`OBSTRUCTED`** |
| **`T(2,3)` Ruban trefoil** | `b = 77/500`, `aStar = 28077/800000` | `(1/6, 1/4)` (`1.8M` P1 fine) | `1.4159` | **`[-0.251628, -0.040917]`** | `[0.04092, 0.25163]` | **`OBSTRUCTED`** (P1 fine; `300k` P2 scan `[-0.373, +0.080]` nests) |
| **`T(3,2)` swapped trefoil** | `b = 77/500`, `aStar = 28077/800000` | `(1/6, 1/4)` (`1.8M` fine) | `2.1818` | **`[-0.275631, -0.084526]`** | `[0.08453, 0.27563]` | **`OBSTRUCTED`** (nests in `600k` scan `[-0.387, +0.027]`) |
| **`T(2,5)` cinquefoil** | `b = 77/500`, `aStar = 1/40` | `(1/10, 1/4)` | `1.4332` | `[-252.58, +193.88]` | `[0, 252.58]` | `INCONCLUSIVE` (near-strand box widening at `b = 0.154`) |
| **`T(5,2)` swapped cinquefoil** | `b = 77/500`, `aStar = 1/40` | `(1/10, 1/4)` | `3.5239` | `[-0.313056, +0.318172]` | `[0, 0.31817]` | `INCONCLUSIVE` |
| **`T(3,4)` torus knot** | `b = 77/500`, `aStar = 1/50` | `(1/12, 1/4)` | `2.1881` | `[-0.569429, +0.375048]` | `[0, 0.56943]` | `INCONCLUSIVE` |
| **Hopf link (2 circles)** | `aStar = 1/16`, `d_min = 1` | `(1/4, 1/4)` | `0.8989` | `[-0.077233, +0.109588]` | `[0, 0.10959]` | `INCONCLUSIVE` |
| **Borromean rings (3 ellipses)** | `A = 1, B = 1/2`, `aStar = 1/40` | `(1/4, 1/4)` | `0.4476` | `[-0.166535, +0.234683]` | `[0, 0.23468]` | `INCONCLUSIVE` |

## Key Findings

1. **Unknotted vortex ring control is certified `OBSTRUCTED`:** Even an axisymmetric circular vortex ring with circular cross-section (`aStar = 1/10`) has strictly nonzero antipodal normal strain (`[+0.000533, +0.072710]`) at `θ = π/4`, confirming that circular cross-section obstruction is a curvature/self-induction effect (consistent with Fraenkel–Norbury vortex-ring theory) and not unique to knottedness.
2. **Honest status discipline:** For `T(2,5)`, `T(5,2)`, `T(3,4)`, `Hopf link`, and `Borromean rings`, the enclosures at the executed box budget still contain `0`, so their status remains strictly `INCONCLUSIVE` until higher-resolution or better-targeted witness points certify a nonzero enclosure.
3. **Kernel tubular certificates (`SST/` & `Verification/`):** `SST/FiniteCore/RubanTubularCertificate.lean` provides the frozen Lean-kernel embedded tubular certificate for `T(2,3)`. Quantitative local Jacobian/frame certificates, Piola vorticity (`T049`), and `T056`/`T015` helicity linkage for `T(3,2)` and `T(2,5)` are formalized in [TorusTubularCertificates.lean](../Verification/TorusTubularCertificates.lean) (keeping global metric-reach `IsUniqueNearestPt` explicitly separated).

## Back-Mapping to `SST_T001`–`SST_T059`

(`THEOREM_REGISTRY.json` contains families `SST_T001`–`SST_T059`, `SST_T063`–`SST_T065`, and `SST_T081`; `T060` is not an allocated ID and `T037` is `UNRESOLVED`.)

| P2 Component | Existing Family(ies) | Exact Linkage & Boundary |
|---|---|---|
| Safe ribbon width & `SL = m − pq` for `T(3,2)`, `T(2,5)`, `T(5,2)`, `T(3,4)` | **`T056`** (83 decls), **`T054`**, **`T057`** | `T056` proves existential `∃ a > 0` and `gaussLinking = 1` for all positive coprime `(p, q)` on `torusCenterline`. P2 supplies quantitative radii and `J > 0` bounds for `T(3,2)` and `T(2,5)`. |
| Normal tubular chart & positive Jacobian `J > 0` | **`T036`** (797 decls), **`T047`** | `T036` is the `(2, 3)` blueprint (`RubanEmbeddedTubularCertificate`). `TorusTubularCertificates.lean` transfers the frame, `J > 0`, and admissible radii to `(3, 2)` and `(2, 5)`. `T047` records the circular-boundary frame symmetry tested by P1/P2. |
| Finite-core Piola vorticity & meridional flux `Γ` | **`T049`** (10 decls), **`T002`–`T003`**, **`T009`** | `T049` supplies local flux normalization and `div(curl) = 0`. `T002`, `T003`, `T009` apply directly to the unknotted ring control and all closed material loops. |
| Actual helicity (knots & links) | **`T011`–`T016`** (`T015`: 208 decls) | `T015` gives `H = Γ² SL` for coherent realized tubes (`m = pq` zero-linking and `Γ = 0` controls). `T011` and `T016` give the multi-component link split for the Hopf link (`Lk = ±1`) and explain why Borromean rings (`Lk_pair = 0`) have zero pairwise cross-helicity. |
| Scalar `(3,2)` geometric response & anomaly | **`T055`** (14 decls), **`T059`** (3 decls) | `T059` compares the scalar `(3,2)` response from `T055` against the anomaly relation; a quantitative `T(3,2)` tubular certificate provides the 3D finite-core foundation beneath `T055`/`T059`. |
| Energy & sector selection (via P3/P4) | **`T017`–`T018`**, **`T046`**, **`T053`** | General Euler energy/helicity bounds (`T017`–`T018`), affine twist quadratic (`T046`), and integer lattice minimum (`T053`). |
| Untouched by P2 | `T001`, `T004`–`T008`, `T019`–`T035`, `T037` (`UNRESOLVED`), `T038`–`T045`, `T048`, `T050`–`T052`, `T058` | SI/relativity chain, hollow-horn/BEM/GP models, spectral counterexamples, and Bochner current moments (`T058`, belongs to P5/P6). |

## Clarification on Native Phase Twist & Borromean Higher-Order Branch

- **Native twist (`χ ≡ 0`):** Total framed twist satisfies `Tw_framed = Tw_native + m`. Setting `χ ≡ 0` (`m = 0`) means zero *added* phase winding, not zero total geometric twist (`Tw_native` can be nonzero).
- **Borromean rings higher-order branch:** For coherent thin tubes, `H = ∑ᵢ Γᵢ² SLᵢ + 2 ∑ᵢ<ⱼ Γᵢ Γⱼ Lkᵢⱼ`. Because pairwise `Lk₁₂ = Lk₂₃ = Lk₃₁ = 0`, standard `T056`/`T016` helicity does not detect Borromean linkage. A candidate third-order topological quantity `H₃ = Γ₁ Γ₂ Γ₃ μ̄₁₂₃` (dimension `m⁶ s⁻³`, Milnor triple invariant `μ̄₁₂₃ = ±1`) is recorded as a separate open research branch beyond `T056`.
