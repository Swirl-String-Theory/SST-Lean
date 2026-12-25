# Story 03 · Quantitative Torus Tube Geometry for `T(3, 2)` (Even `q = 2`)

- **Story plan:** [✅story03_kwantitatieve_torusbuisgeometrie.plan.md](../.cursor/plans/✅done/✅epic_archiefopvolging/✅story03_kwantitatieve_torusbuisgeometrie.plan.md)
- **Lean research module:** [Verification/QuantitativeTorusGeometry.lean](../Verification/QuantitativeTorusGeometry.lean) (1,246 lines; LF/raw SHA-256 `965775abd5dff6dd4b9463f3147b9e548c1fdc4b5bd69621016fdbdccca61d5f`)
- **Prerequisite chart module:** [Verification/TorusTubularCertificates.lean](../Verification/TorusTubularCertificates.lean)
- **Registry policy:** Focused verification module under `Verification/`; no new `SST_T…` theorem ID is allocated in `THEOREM_REGISTRY.json`.

---

## 1. Frozen Geometry and Explicitly Separated Quantitative Radii

Story 03 freezes the positive coprime torus knot **`T(3, 2)`** (`p = 3`, **even `q = 2`**, `Nat.Coprime 3 2`) at `R₀ = 1`, `b = 77/500`. In line with the Story 03 separation requirement, ribbon width, tubular chart radius, Federer metric reach, and T015 coherent-tube thickness are registered as distinct named claims (`T32_radii_hierarchy`):

| Quantity | Lean constant | Exact rational value | Decimal approx. | Role / Claim boundary |
| --- | --- | :---: | ---: | --- |
| Coherent reference ribbon width | `T32_coherentRibbonWidth` | `28077 / 2400000` | `0.01169875` | Reference width `aStar / 3` inside `CoherentRibbon` for T015 |
| Coherent tube support radius | `T32_supportRadius` | `28077 / 800000` | `0.03509625` | Transverse profile support `aStar = a / 2` (`T32_profileGeometry_aStar`) |
| Tubular chart radius | `T32_tubeRadius` | `28077 / 400000` | `0.07019250` | Jacobian `J > 0` on `closedDisk` + global injectivity on `[0, 2π) × openDisk` |
| Certified metric reach lower bound | `T32_reachRadius` | `28077 / 400000` | `0.07019250` | Federer `HasReachAtLeast` (`IsUniqueNearestPt`) on `torusCenterlineImage 3 2 1 (77/500)` |
| Constructive safe ribbon width | `T32_safeRibbonWidth` | `28077 / 400000` | `0.07019250` | Explicit width for normal separation, all push-offs, path homotopies, and `SL = m - 6` |
| Even-`q` meridian axial gap | `T32_meridianGap` | `1 / 8` | `0.12500000` | Explicit axial gap (`|t| ≥ π/6`) certifying `Lk(C, M_ε) = +1` for all `ε ∈ (0, 1/8)` |
| Native push-off clearance | `T32_R0 * (1 - T32_b)` | `423 / 500` | `0.84600000` | Explicit outward-normal clearance for native linking `Lk(C, Y₀) = -6` |

---

## 2. Four Separately Proved Lean Claims

All 21 audited public declarations in `SST.Verification.QuantitativeTorusGeometry` compile under `lean -DwarningAsError=true` (zero errors, zero warnings, zero `sorry`), pass standalone kernel replay (`leanchecker Verification.QuantitativeTorusGeometry --verbose`), and depend solely on `∅` or `[propext, Classical.choice, Quot.sound]`.

### 2.1 Claim 1 — Genuine Federer metric reach (`HasReachAtLeast`, `IsUniqueNearestPt`)

- `T32_far_chord_trig_ge` and `T32_far_chord_ge`: exact 4-interval 1D trigonometric chord bound giving `‖C(s) - C(t)‖ ≥ 2 · (28077/400000)` for all `1/10 ≤ |s - t| ≤ π`.
- `T32_near_chord_sq_ge`: exact near-diagonal quadratic chord lower bound `‖C(s) - C(t)‖² ≥ 4 (423/500)² (20/21)² |s - t|²` for `|s - t| ≤ 1/10`.
- `T32_normal_nearest_point_strict`: combines the near chord bound with double-MVT (`abs_of_double_mvt`) and the certified acceleration bound `‖A(t)‖ ≤ 6733/500` (`norm_torusCenterlineAccel_le`), plus `rubanNormal_nearest_of_chord` in the far region, proving `‖n‖² < ‖C(s) + n - C(t)‖²` for every normal vector `n ⊥ V(s)` with `‖n‖ < 28077/400000` and `0 < |s - t| ≤ π`.
- **`T32_reach_ge_certifiedRadius`:** proves `HasReachAtLeast (torusCenterlineImage 3 2 T32_R0 T32_b) T32_reachRadius` via compactness of `[0, 2π]`, periodic reduction, and Fermat's theorem — every point within distance `28077/400000` of the `T(3, 2)` centerline has a **unique nearest point** (`IsUniqueNearestPt`).

### 2.2 Claim 2 — Tubular chart Jacobian & global injectivity (kept separate from reach)

- `T32_tubular_jacobian_claim`: `0 < torusTubularJacobian 3 2 1 (77/500) t u v` on `closedDisk (28077/400000)` (from `cert_T32.J_pos`).
- `T32_tubular_injective_claim`: global injectivity of `torusTubularMap 3 2 1 (77/500)` on `[0, 2π) × openDisk (28077/400000)` (from `T32_tubularMap_injective`).

### 2.3 Claim 3 — Constructive safe ribbon width & even-`q` T056 self-linking (`SL = m - 6`)

Reuses the general T056 linking machinery (`SST/FiniteCore/TorusMeridionalLinking.lean` and `SST/FiniteCore/TorusSelfLinkingIncrement.lean`) for **even `q = 2`** while eliminating every existential width `∃ a > 0`:

- `T32_uniform_normal_separation`: constructive normal separation `C(s) ≠ C(t) + n` for all `s, t ∈ ℝ` and all `n ⊥ V(t)` with `0 < ‖n‖ < 28077/400000`.
- `T32_center_circle_gap_explicit`: constructive 4-interval elementary trigonometric proof that for every `t ∈ [-π, π]` with `|t| ≥ π/6`, both `C_{3,2}(t)₀` and `torusCirc` lie at least `T32_meridianGap = 1/8` behind the outer equator `1 + b`.
- `T32_meridian_linking_eq_one_explicit`: proves `gaussLinking (torusAngularCore 3 2 1 (77/500)) (torusMeridianCore 3 2 1 (77/500) ε) = 1` for every `ε ∈ Ioo 0 (1/8)` via the smooth straight-line homotopy to the round circle.
- **`T32_woundRibbon_selfLinking_explicit`:** for every integer winding `m : ℤ` and every `ε ∈ Ioo 0 (28077/400000)`, verifies all three pieces simultaneously:
  1. native outward push-off `torusLk ... (fun t => torusNormalCircle ... ε t 0) = -6`,
  2. meridian factor `torusLk ... (fun φ => torusNormalCircle ... ε 0 φ) = 1`,
  3. covering-plane straight-line homotopy (`torusLk_path_homotopy`), L-path splitting (`torusLk_L_path`), and exact wound-ribbon self-linking `(T32_woundRibbon m).selfLinking ε = (m : ℝ) - 6`.
- `T32_woundRibbon_selfLinking_zero_control`: explicit zero-linking control `(T32_woundRibbon 6).selfLinking ε = 0` on the full interval `Ioo 0 (28077/400000)`.

### 2.4 Claim 4 — Concrete `CoherentRibbon` strand tube for `T(3, 2)` and T015 realization

- `T32_strandTube m : Tube`: concrete smooth tube on the `T(3, 2)` centerline with rotated native frame `(cos(mt) N + sin(mt) B, -sin(mt) N + cos(mt) B)` and transverse support radius `T32_supportRadius = 28077/800000`.
- `T32_strandProfile : Profile`: atomless planar bump profile (`rubanStrandProfile T32_profileGeometry`, `T32_profileGeometry_aStar : aStar = 28077/800000`).
- **`T32_strandTube_coherentRibbon`:** proves `CoherentRibbon (T32_strandTube m) T32_strandProfile (T32_woundRibbon m) (28077/800000) (28077/2400000)` by proving disjointness of distinct transverse labels from `T32_tubular_injective_claim` and constructing the explicit `RibbonPairDeformation` inside the unit label disk.
- **`T32_coherentTube_total_helicity`:** applies T015 (`total_eq_ribbonSelfHelicity`) together with `rubanStrandProfile_measure_singleton`, `T32_strandTube_coherentRibbon`, and `T32_woundRibbon_selfLinking_explicit` to prove
  `Helicity.total u region t = Γ² * ((m : ℝ) - 6)`
  for any velocity field `u` satisfying `SelfRealization u region t (T32_strandTube m) T32_strandProfile Γ (28077/800000)`, without any existential width, abstract atomless profile, or abstract `CoherentRibbon` hypothesis.
- Explicit controls: `T32_coherentTube_helicity_zero_circulation` (`Γ = 0 ⇒ H = 0`) and `T32_coherentTube_helicity_zero_linking` (`m = 6 ⇒ H = 0`).

---

## 3. Scope Boundaries and Remaining Open Items

- **Explicitly closed for `T(3, 2)` (`R₀ = 1, b = 77/500`):** constructive safe ribbon width (`28077/400000`), even-`q` meridian homotopy (`1/8`), genuine Federer metric reach (`28077/400000`), tubular chart Jacobian & injectivity (`28077/400000`), and concrete `CoherentRibbon` tube + T015 helicity identity (`aStar = 28077/800000`, `width = 28077/2400000`).
- **Remaining separate open obligations (not claimed here):**
  1. Constructing a full whole-space Biot–Savart `SelfRealization` instance from a `T(3, 2)` Piola vorticity field (the `T(3, 2)` counterpart of RC8's `RubanVorticityRealization` for `T(2, 3)`).
  2. Closed-form symbolic width and metric-reach bounds uniform across all coprime `(p, q)` simultaneously (beyond concrete frozen choices such as `T(2, 3)` and `T(3, 2)`).
  3. Exact (sharp) metric reach value (only a certified lower bound `28077/400000` is claimed).

---

## 4. Verification Commands and Audit Summary

- **Focused module compile (`-DwarningAsError=true`):** `PASS` (`Verification/QuantitativeTorusGeometry.lean`, exit `0`).
- **Focused kernel replay:** `leanchecker Verification.QuantitativeTorusGeometry --verbose` → `PASS` (exit `0`).
- **Axiom audit (`#print axioms` on all 21 public declarations):** strictly `∅` or `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms.
- **Historical archives untouched:** `git diff --stat -- Releases/` → empty.
- **Standard library certification (`G0–G6`):** recorded in [VALIDATION.md](../VALIDATION.md).
- **Unexecuted gates:** `G7–G9`, Linux certification, and optional `EulerBridge` checks remain `NOT_RUN`.
