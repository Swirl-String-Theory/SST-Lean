# RC4 T012 Hopf non-vacuity declaration-by-declaration review

This is a local statement and proof review of the RC4 additions to SST_T012. It extends the RC3 record and does not replace it. [RC3 T011–T016 review](T011_T016_ProofReview_v0.3.1-rc3.md) · [Non-vacuity summary](T011_T016_NonVacuityReview.md)

G7 requires a separate independent reviewer. Scientific status remains **EXPLORATORY / NOT CERTIFIED**. No G7–G9 promotion follows from this review.

Names below are relative to `SST.ThinTube`. The RC4 modules are [`GaussDegreeWitness.lean`](../SST/Vorticity/GaussDegreeWitness.lean) (namespace `Witness`), [`HopfCore.lean`](../SST/Vorticity/HopfCore.lean) (namespace `Hopf`) and one extracted lemma in [`GaussDegree.lean`](../SST/Vorticity/GaussDegree.lean). Both new modules build with the pinned Lean 4.34.0-rc2 and Mathlib `85e3a25e…` toolchain, without `sorry`. The RC4 kernel replay and axiom audit of the frozen RC4 source are `NOT_RUN` until the final RC4 certificate (`rc4-t012-hopf-final.json`) exists. The pre-edit baseline replay failed with an out-of-memory panic on this host. [RC4 baseline note](RC4BaselinePreEdit.md)

## Configuration and orientation

The Hopf cores use θ = 2πs and φ = 2πt:

- C(s) = (cos θ, sin θ, 0), the unit circle in the xy-plane about the origin.
- D(t) = (1 + cos φ, 0, sin φ), the unit circle in the xz-plane about (1, 0, 0).

The Gauss difference is D(t) − C(s). With T = cos φ − cos θ (1 + cos φ) and P = (1 − cos θ)(1 + cos φ), the module proves ‖D − C‖² = 3 + 2T = 1 + 2P and J = 4π² T / ‖D − C‖³.

The Lean names `yPlus` and `yMinus` denote **+e₀ and −e₀**, the positive and negative x-directions on the unit sphere. This review calls them the positive-x and negative-x regular values. With this orientation the selected signed counts equal −1.

The shifted cores `hopfShiftC` and `hopfShiftD` reparametrize both circles by +1/4. Their ±e₀ preimages then lie in the open square (0, 1)², away from the parameter seams.

## Evidence status summary

Status values: `PROVED` (kernel-checkable Lean statement in the RC4 tree), `NOT_PROVED` (claim not made in Lean), `UNRESOLVED` (open registry obligation). `PROVED` refers to the Lean statement only. The RC4 kernel certificate for these declarations is still `NOT_RUN`.

| ID | Claim | Status | Lean evidence and scope limit |
|---|---|---|---|
| RC4-H01 | Degree-zero `GaussDegreeData` inhabitant | PROVED | `Witness.coplanarData`, `Witness.coplanarData_degree`. Uses 4π times a Dirac mass at the north pole for `area`. This is not the spherical surface-area measure. `n = 0`, so the sheet fields hold vacuously. |
| RC4-H02 | Hopf `Core` instances | PROVED | `Hopf.hopfCoreC`, `Hopf.hopfCoreD`, `Hopf.hopfShiftC`, `Hopf.hopfShiftD` satisfy every `Core` field, including closure and derivatives. |
| RC4-H03 | Positive separation | PROVED | `Hopf.hopf_separated`, `Hopf.hopfShift_separated` with δ = 1, from ‖D − C‖² = 1 + 2P and P ≥ 0. |
| RC4-H04 | Exact Jacobian | PROVED | `Hopf.hopf_jacobian_eq`, `Hopf.hopf_jacobian_eq_P`, plus four exact point values and four shifted point values. |
| RC4-H05 | Exact critical-set characterization | PROVED | `Hopf.hopf_jacobian_zero_iff`: J = 0 exactly on cos θ (1 + cos φ) = cos φ. `Hopf.hopf_jacobian_pos_iff` gives the positive region. |
| RC4-H06 | Fold singularity type on the critical set | NOT_PROVED | No Lean statement classifies the singularities on J = 0. The module docstring states this explicitly. |
| RC4-H07 | Negative-x regular fiber | PROVED | `Hopf.hopf_fiber_yMinus` on [0,1)² gives exactly (0, 1/2) with J = −4π². `Hopf.hopfShift_fiber_yMinus` on the closed square gives exactly (3/4, 1/4), which is interior and regular. |
| RC4-H08 | Positive-x regular fiber | PROVED | `Hopf.hopf_fiber_yPlus` gives exactly (0,0), (1/2,0), (1/2,1/2). `Hopf.hopfShift_fiber_yPlus` gives exactly (3/4,3/4), (1/4,3/4), (1/4,1/4). All are regular, and the shifted points are interior. |
| RC4-H09 | Signed and unsigned multiplicity at the selected values | PROVED | Signed counts −1 at both values, for the unshifted and shifted cores. Unsigned counts 1 at −e₀ and 3 at +e₀. |
| RC4-H10 | Noninjectivity witness | PROVED | `Hopf.hopf_gaussMap_not_injOn` on [0,1)² and `Hopf.hopfShift_gaussMap_not_injOn` on (0,1)². |
| RC4-H11 | Conditional degree identification | PROVED | `Hopf.degree_eq_signedFiberCount` (generic) and `Hopf.hopfShift_degree_of_regularValue`. If `GaussDegreeData` for the shifted cores with regular value ±e₀ is supplied, its degree is −1 and `gaussLinking = −1`. |
| RC4-H12 | Full nontrivial Hopf `GaussDegreeData` | UNRESOLVED | No inhabitant with the spherical area measure, a nontrivial measurable sheet decomposition, sheet-wise change of area and a.e. count constancy. Registry obligations remain open. |
| RC4-H13 | Unconditional global integral-degree identity | UNRESOLVED | `gaussLinking hopfCoreC hopfCoreD = −1` (or the shifted analogue) is not proved without assuming `GaussDegreeData`. The numerical integral ≈ −1 is resolution-limited evidence only. |

## Extracted lemma in `GaussDegree.lean`

| Declaration | Kind | Statement, proof route and boundary of the result |
|---|---|---|
| `gaussJacobian_eq_zero_of_coplanar_pointwise` | identity | For cores at one height with horizontal tangents, the third coordinates of the displacement and both tangents vanish. Hence the triple product and the Jacobian vanish at every point of the closed parameter square. RC3's `gaussLinking_eq_zero_of_coplanar` now uses this lemma. Its statement is unchanged. |

## Degree-zero abstract inhabitant (`Witness`)

Classification: **DEGREE_ZERO_ABSTRACT_INHABITANT**. The two unit circles have centres (0,0,0) and (3,0,0) in the plane z = 0.

| Declaration | Kind | Statement, proof route and boundary of the result |
|---|---|---|
| `Witness.circles_separated` | substantive_proof | The x-coordinate gap is at least 3 − 2 = 1. The norm dominates a coordinate, which gives `Separated … 1`. |
| `Witness.circles_gaussJacobian_eq_zero` | identity | Specialization of the extracted coplanar lemma to the two circles via `circleCore_coplanar`. |
| `Witness.coplanarData_degree` | substantive_proof | The structure `coplanarData` has `n = 0`, so the sheet count is an empty sum and the degree is 0. The supporting fields are as follows. `area_total` and `area_supported` hold for 4π·δ_northPole. `source_coverage` holds because J ≠ 0 never occurs on the square. `regular_fiber` holds vacuously because the Gauss map has zero z-component and never reaches the north pole. Every sheet field indexed by `Fin 0` is vacuous. |
| `Witness.coplanar_gaussLinking_eq_degree` | conditional_reduction | Direct application of RC3 `gaussLinking_eq_degree` to the inhabitant. It shows that the interface is jointly satisfiable without weakening and that the reduction applies end to end. |
| `Witness.coplanar_gaussLinking_eq_zero` | substantive_proof | Combines the two preceding results to obtain `gaussLinking = 0`. This agrees with the RC3 coplanar theorem and is obtained through the degree route. |

The inhabitant establishes that the `GaussDegreeData` fields are not jointly contradictory. It does not exercise `bijective`, `change_area`, non-empty `source_coverage` or `count_constant` with overlapping images. It provides no spherical-area witness.

## Hopf cores: separation, distance and Jacobian

| Declaration | Kind | Statement, proof route and boundary of the result |
|---|---|---|
| `Hopf.hopf_separated` | substantive_proof | `hopfDist_ge_one` follows from ‖D − C‖² = 1 + 2(1 + cos φ)(1 − cos θ) ≥ 1. Every parameter pair is at distance ≥ 1. |
| `Hopf.hopfDiff_normSq` | identity | Coordinate expansion with sin² + cos² = 1 for both angles. |
| `Hopf.hopfDiff_normSq_eq_T` | identity | Ring rearrangement of the preceding identity into 3 + 2T. |
| `Hopf.hopfDiff_normSq_eq_P` | identity | Ring rearrangement into 1 + 2P. |
| `Hopf.hopfT_eq_P_sub_one` | identity | T = P − 1 by ring. |
| `Hopf.hopf_jacobian_eq` | identity | Uses RC3 `gaussJacobian_eq_kernel` and `gaussKernel_eq_triple`. The explicit triple product `hopf_triple` equals 4π²T, and the nonzero norm allows `field_simp`. This is the exact closed form for the actual SST radial-derivative Jacobian. |
| `Hopf.hopf_jacobian_eq_P` | identity | Rewrites the cube of the norm as (1 + 2P)^{3/2} through `rpow` with a nonnegative base. |
| `Hopf.hopf_jacobian_zero_iff` | substantive_proof | The denominator is positive and 4π² ≠ 0, so J = 0 ⇔ T = 0 ⇔ cos θ (1 + cos φ) = cos φ. This fully characterizes the critical set (zeros of J). It makes no claim about the singularity type. |
| `Hopf.hopf_jacobian_pos_iff` | substantive_proof | Same reduction with strict inequality: J > 0 ⇔ cos θ (1 + cos φ) < cos φ, equivalently P > 1. |
| `Hopf.hopf_gaussMap_quadrant` | substantive_proof | On (0, 1/2)² both sines are positive. The Gauss map's y-component −sin θ/‖d‖ is negative and its z-component sin φ/‖d‖ is positive. |
| `Hopf.hopf_jacobian_reflect_s` | substantive_proof | cos(2π(1 − s)) = cos(2πs) and the norm is reflection-invariant, so J(1 − s, t) = J(s, t). This is domain reindexing, not orientation reversal. |
| `Hopf.hopf_jacobian_reflect_t` | substantive_proof | Same argument in t. |
| `Hopf.hopf_jacobian_zero_half` | identity | Evaluation through `hopf_jacobian_of_cos` with cos values (1, −1) and r = 1 gives −4π². |
| `Hopf.hopf_jacobian_zero_zero` | identity | Evaluation with cos values (1, 1) and r = 1 gives −4π². |
| `Hopf.hopf_jacobian_half_zero` | identity | Evaluation with cos values (−1, 1) and r = 3 gives 4π²/9. |
| `Hopf.hopf_jacobian_half_half` | identity | Evaluation with cos values (−1, −1) and r = 1 gives −4π². |

## Exact regular fibers, counts and noninjectivity (unshifted)

| Declaration | Kind | Statement, proof route and boundary of the result |
|---|---|---|
| `Hopf.hopf_fiber_yMinus` | substantive_proof | `unit_eq_yMinus_iff` reduces g = −e₀ to sin θ = sin φ = 0 with 1 + cos φ < cos θ. On [0,1)² the sine zeros are {0, 1/2}. Case analysis leaves only (0, 1/2). The domain is the torus fundamental domain, so the seam duplicates at s = 1 or t = 1 are excluded by construction. |
| `Hopf.hopf_fiber_yPlus` | substantive_proof | Same reduction with cos θ < 1 + cos φ, which leaves exactly (0,0), (1/2,0), (1/2,1/2). |
| `Hopf.hopf_yMinus_preimage_regular` | substantive_proof | J(0, 1/2) = −4π² ≠ 0. |
| `Hopf.hopf_yPlus_preimages_regular` | substantive_proof | All three +e₀ preimages have nonzero J (−4π², 4π²/9, −4π²). |
| `Hopf.hopf_signedCount_minus` | substantive_proof | `signedFiberCount` over {(0, 1/2)} is sign(−4π²) = −1. |
| `Hopf.hopf_signedCount_plus` | substantive_proof | Sum of signs −1 + 1 − 1 = −1 over the three-point fiber. |
| `Hopf.hopf_unsignedCount_minus` | identity | The singleton has cardinality 1. |
| `Hopf.hopf_unsignedCount_plus` | identity | The three explicit points are distinct, so the cardinality is 3. |
| `Hopf.hopf_gaussMap_not_injOn` | substantive_proof | (0,0) and (1/2,0) are distinct points of [0,1)² with the same image +e₀. |

## Shifted cores: interior regular fibers

| Declaration | Kind | Statement, proof route and boundary of the result |
|---|---|---|
| `Hopf.hopfShift_separated` | substantive_proof | Inherits δ = 1 from `hopfDist_ge_one` at shifted parameters. |
| `Hopf.hopfShift_jacobian_threeQ_quarter` | identity | Through `hopfShift_jacobian` (definitional) and cos values (1, −1): −4π². |
| `Hopf.hopfShift_jacobian_threeQ_threeQ` | identity | cos values (1, 1): −4π². |
| `Hopf.hopfShift_jacobian_quarter_threeQ` | identity | cos values (−1, 1), r = 3: 4π²/9. |
| `Hopf.hopfShift_jacobian_quarter_quarter` | identity | cos values (−1, −1): −4π². |
| `Hopf.hopfShift_fiber_yMinus` | substantive_proof | On the **closed** square [0,1]², sin(2π(s + 1/4)) = 0 ⇔ s ∈ {1/4, 3/4}. The −e₀ fiber is exactly (3/4, 1/4). |
| `Hopf.hopfShift_fiber_yPlus` | substantive_proof | The +e₀ fiber on [0,1]² is exactly (3/4,3/4), (1/4,3/4), (1/4,1/4). |
| `Hopf.hopfShift_regular_yMinus` | substantive_proof | Every −e₀ preimage in the closed square lies in (0,1)² with J ≠ 0. This matches the seam-avoiding hypotheses of `GaussDegreeData.regular_fiber`. |
| `Hopf.hopfShift_regular_yPlus` | substantive_proof | Same for the three +e₀ preimages. |
| `Hopf.hopfShift_signedCount_minus` | substantive_proof | Signed count −1. |
| `Hopf.hopfShift_signedCount_plus` | substantive_proof | Signed count −1 + 1 − 1 = −1. |
| `Hopf.hopfShift_unsignedCount_minus` | identity | Cardinality 1. |
| `Hopf.hopfShift_unsignedCount_plus` | identity | Cardinality 3. |
| `Hopf.hopfShift_gaussMap_not_injOn` | substantive_proof | (1/4,3/4) and (1/4,1/4) are interior points with the same image +e₀. |

## Conditional degree identification

| Declaration | Kind | Statement, proof route and boundary of the result |
|---|---|---|
| `Hopf.degree_eq_signedFiberCount` | conditional_reduction | Generic in C and D. Suppose a finset F is exactly the closed-square fiber over `data.regularValue`. Each sheet sign is matched to the Jacobian sign at its unique fiber point through `signed_jacobian`, `unit_sign` and `regular_fiber`. The filtered sheet sum is then transported along `regularFiberEquiv`, so `data.degree` equals the signed count of F. It assumes `GaussDegreeData`. |
| `Hopf.hopfShift_degree_of_regularValue` | conditional_reduction | For any `GaussDegreeData hopfShiftC hopfShiftD` with regular value ±e₀, the exact fibers (`mem_hopfShiftFiberMinus` / `mem_hopfShiftFiberPlus`) give degree −1. RC3 `gaussLinking_eq_degree` then gives `gaussLinking = −1`. **The existence of such data is not asserted.** |

## Excluded helpers

The non-registered public helpers in both modules are listed with justifications in [`PublicTheoremExclusions.json`](../Verification/PublicTheoremExclusions.json). There are 50 in `Hopf` and 8 in `Witness`. They include coordinate `simp` lemmas, sine-zero enumerations, unit-vector characterizations, reflection components, fiber-membership bridges and definitional unfoldings. They support the registered statements and carry no separate claims. The RC4 inventory probe listed them as public, unregistered declarations of `SST.Vorticity.HopfCore` and `SST.Vorticity.GaussDegreeWitness`. The final guard check is part of the pending RC4 certificate.

## Numerical evidence (separate from the Lean proofs)

`Verification/test_hopf_gauss_map.py` contains 9 independent regressions. It recomputes the Jacobian from the SST radial-derivative definition and compares it with both closed forms, which agree to 1e-10. It also checks the exact fiber values, the orientation reversal and the domain reflection, the phase-shift invariance, the zero Jacobian of the coplanar pair, and the midpoint-rule integral. That integral is ≈ −1 at N = 800 to two decimals, with positive and negative parts ≈ 0.0945 and ≈ 1.0945. A reduced-resolution triangulation reproduces the Claude multiplicity probe. All 9 passed locally (`.lake/certification/rc4-hopf-python.log`, `Ran 9 tests … OK`). These are resolution-limited checks. They do not prove RC4-H12 or RC4-H13. The original Claude script is preserved unchanged as [`hopf_gauss_map_check.py`](../Verification/hopf_gauss_map_check.py) and in [`.archive/claude-artifacts-rc4-t012/`](../.archive/claude-artifacts-rc4-t012/README.md).

## Open obligations retained in the registry (SST_T012)

- Construct the required area and degree data for general disjoint embedded curves (RC3, unchanged).
- Canonical sphere area measure for nontrivial Hopf `GaussDegreeData`.
- Nontrivial measurable sheet decomposition of the Hopf Gauss map.
- Sheet-wise absolute-Jacobian change of area for the Hopf Gauss map.
- Global a.e. signed regular-fiber count constancy for the Hopf Gauss map.
- Regular-value degree and pullback-integral bridge for the Hopf configuration.
- Full nontrivial Hopf `GaussDegreeData` inhabitant (not merely conditional on data).
- Unconditional global integral-degree identity `gaussLinking = −1` for the Hopf cores without assuming `GaussDegreeData`.

The RC3 statement still holds. A concrete Ruban realisation of `GaussDegreeData`, `CoherentRibbon` and the associated Eulerian fields remains open. The Hopf benchmark does not instantiate a physical vortex configuration.
