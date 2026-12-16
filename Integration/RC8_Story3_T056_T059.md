# RC8 Story 3 · T056–T059

**Proof outcome · PARTIAL.** The bounded proof work for all four families is
complete. T056 proves the general native Gauss linking. Its rotated-ribbon
endpoint remains open. The registry records the exact declarations and the
remaining mathematical and physical obligations.
[Story 3 plan](../.cursor/plans/epic_rc8/✅story3_t056_t059_partial_ledger.plan.md) ·
[Proof specification](ITG_T054_T060_ProofSpec.md) ·
[Theorem registry](../THEOREM_REGISTRY.json)

## T056 · Actual native Gauss linking

`torusNativeRibbon_selfLinking_eq_neg_mul` proves `SL_native = -p*q` for
coprime natural windings with `q ≠ 0`, `R0 > 0`, `0 < b < 1` and
`0 < ε < R0(1-b)`. The outward push-off lies on the torus of amplitude
`b + ε/R0`. Distinct poloidal radii separate the actual curves. The proof
collapses the inner curve through disjoint closed cores to a `p`-covered
circle, rescales and adjusts the outer curve through separated pairs, and
uses the Gauss row integral to cancel the longitudinal term. The remaining
integral is the oriented Hopf integral with covering multiplicities `p`
and `q`. [Lean proof](../SST/FiniteCore/TorusNativeLinking.lean)

`torusCenterline_eventually_ne_normalPlane` proves a separate local result
for rotated push-offs. Projecting the curve onto its velocity at a regular
parameter gives a scalar derivative equal to the positive squared speed.
Consequently, a punctured neighborhood of that parameter misses its entire
affine normal plane, uniformly in the angle of the chosen normal there.
The neighborhood can depend on the base parameter.

### Open T056 obligations

- Prove an explicit positive width valid for every normal angle and for
  every pair of labels on the periodic centerline, including across the seam.
  The local normal-plane result controls nearby labels at a fixed base point.
  A width proof needs control uniform over the base parameter and separation
  for nonlocal pairs.
- Prove that the actual positively oriented meridian has Gauss linking `+1`
  with the general torus centerline at a justified width. The existing
  `rubanMeridian_linking_eq_one` is specific to `T(2,3)`.
  [Existing meridian proof](../SST/FiniteCore/RubanMeridionalLinking.lean)
- Construct the disjoint winding homotopy or an equivalent Gauss-integral
  decomposition and deduce `SL_m = m - p*q` for the actual rotated ribbon.

## T057 · Poloidal symmetry and winding lattice

The centerline and native tangent, normal and binormal transform by the
rotation `R_z(2πp/q)` under the shift `2π/q`. Speed has that parameter period.
Both angular and normalized arclength phases advance by `2πm/q`. The actual
oriented material normal is equivariant iff `q ∣ m`. For a profile whose
rotational stabilizer is exactly `C_ℓ`, the criterion is `q ∣ ℓ*m`, which is
equivalent to `m ∈ (q/gcd(q,ℓ))ℤ`. Inclusion of `C_ℓ` gives sufficiency, and
an axisymmetric profile admits every winding. The two T053 results give the
unique minimizer and adjacent midpoint minimizers for a specified affine
lattice and fixed quadratic energy with positive quadratic coefficient.
These are static conditional statements about admissibility and energy.
[Lean proof](../SST/FiniteCore/TorusPoloidalSymmetry.lean)

## T058 · Classical current moments

The definitions use the actual vector-valued integrals of `x × j` and
`x × p`. If `j = (Q/M)p` almost everywhere, `M > 0`, `Q ≠ 0`, and `L ≠ 0`,
the signed collinear moment relation gives `g = 1`. Nonzero `L` and
proportionality ensure integrability of both first cross moments. With
integrable first cross moments, the general signed relation is equivalent to
`∫ x × (j - (Q/M)p) = (Q/M)(g - 1)L`. A physical charge current, full spin
and electromagnetic realization, and their coupling remain open.
[Lean proof](../SST/FiniteCore/CurrentMoment.lean)

## T059 · Conditional geometric coefficients

For `T(3,2)`, `a_geom = (|Tw_native| - 2)/2` has expansion
`(5/18)b² - (47/216)b⁴` with the explicit uniform T055 sixth-order bound.
Under `b² = (9/5)x`, the expansion is `x/2 - (141/200)x²` with the bound
`C(2/3, β)((9/5)x)³`. For the comparison `x = α/π`, Lean checks the strict
inequality between `-141/200 = -0.705` and the proof specification's fixed
QED benchmark `-0.328478965579`. The calculation uses the hypothesized
amplitude relation directly. An independent radius law and a physical
relation to `g` remain open. [Lean proof](../SST/FiniteCore/TorusAnomalyCoefficients.lean)

## Validation

Full Windows certification passed on 2026-12-15 with the pinned toolchain
and `LEAN_NUM_THREADS=4`. The kernel replayed 99 modules. Reverse public
theorem coverage and the axiom audit checked 1,471 declarations across 59
registered IDs, including all 29 new declarations. The checkout matched all
248 certificate input hashes. All 147 Python regressions passed.

Five warning-as-error Lean smoke examples imported `SST` and checked native
`T(3,5)` linking `−15`, the winding lattice for `(q, ℓ) = (6, 4)`, an
equivariant `T(3,5)` material normal, the signed current-moment theorem for
negative charge, and the conditional scalar coefficient bound at `b = 1/4`.
The initial certification stopped during build on a T057 inner-product
symmetry equality. The proof correction passed the full rerun. Two smoke
examples required explicit integer casts and the `SST` namespace in the
smoke file, then all five passed together.

G0–G4 and G6 passed, and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this story.
The accepted release pointer still identifies RC6.5.2 with
`RELEASE_QUALIFIED=false`. [Windows certificate](../.lake/release-runs/rc8-story3-t056-t059-20261215/windows-retry/CERTIFICATE.json) ·
[Windows certification log](../.lake/release-runs/rc8-story3-t056-t059-20261215/windows-retry/certify.log) ·
[Lean smoke source](../.lake/release-runs/rc8-story3-t056-t059-20261215/Story3Smoke.lean)
