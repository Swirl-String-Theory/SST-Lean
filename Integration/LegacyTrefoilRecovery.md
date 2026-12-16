# Legacy trefoil recovery and proof obligations

The variational theorems use an explicit scalar model with free circulation `Γ`, positive speed `v`, and fixed length `L` and density `ρ` during variation. The radius coordinate is `y = a v / |Γ|`. The same normalization gives `D = d_min v / |Γ|` and `ell = L v / |Γ|`. The binding between a physical boundary speed and the circulation is a separate application hypothesis. [Source manifest](LegacyTrefoilSources.json)

## Phase 1 provenance

- **T019–T020.** The two old stability scripts have matching functional and derivative forms and supply one model lineage. Minimization with the assumed quadratic core term gives `a_* = |Γ| sqrt(A/π) / v` on `a > 0`. The open and closed cutoff results specify when the positive stationary solution is feasible and when a closed endpoint minimizes the energy.
- **T021.** The positive legacy contact barrier yields a unique interior minimum on `0 < y < D/2` for `A, λ, D > 0` and real `p ≥ 1`. Here `D` is an input to the mathematical statement. The archived discrete distance estimate has its own geometric qualification.
- **T022.** Subtracting the tangent line of a convex barrier gives a nonnegative remainder with zero value and derivative at its anchor. An anchor at the calibrated radius prescribes the local behavior there.
- **T025.** In χE-v8 the horn aspect ratio is one, so `Ξ_cav = 1/4` and `χ_cav = 4π² Ξ_cav = π²`. Including the whole term and a nonnegative kinetic term implies `χ_E ≥ π² > 2π`, so the T006 `E/c²` mass strictly exceeds the T007 `massFromHorn` closure and cannot be rescaled away by T008. The package also defines other energy accounting modes. The theorem covers the positive-cavity mode.

### Input audit

- **Circulation.** `Γ` is free in the variational theorem. The Option-B script can take circulation as an input and also defines a canonical numeric benchmark and a back-solved required circulation. A value obtained from `Γ₀ = 2π r_c v_*` inherits the calibration of `r_c`. Kelvin conserves an assigned material circulation under its hypotheses.
- **Radius.** The Canon radius `αℏ/(2m_e c)` inherits the measured electron mass. A check at that radius, a target-selected stationary branch and a penalty centered there all retain this dependence.
- **Density.** Historical `rho_f = 7.0e-7 kg m^-3` is a reference fixture with invalidated physical provenance. The Canon's `rho_eff` is an open response coefficient, `rho_sub` is material density, and `rho_horn` is an electron-calibrated envelope normalization. A resolved local `rho_core` needs its own definition and independent origin. Substituting one density for another changes the physical model.
- **Speed.** The Canon's reduced `v_* = αc/2` cancels the explicit electron mass in that formula. An independent dynamical determination of the physical speed remains open. Fixing speed and circulation while varying the model radius is an assumption of this scalar functional.

The expressions checked in Lean are algebraic or conditional mathematical theorems. Values reported in the archive are historical numerical evidence. A choice of the interior core energy, the cavity work, the physical speed boundary condition or a prescribed framing supplies a model input. A claim of independent prediction requires independent circulation, energy and density normalization.

### T019 cylindrical energy reduction

The shell model uses volume element `2π r L dr` and the physical T017 kinetic density `ρ |u|²/2`. A constant shell mean square `v²` on `0 ≤ r ≤ a` gives the core energy `(π/2) ρ v² a² L`. On the straight annulus `0 < a ≤ r ≤ L`, the T002 circular integral gives the signed relation `2π r w(r) = Γ` for constant tangential speed on each circle and the same circulation across circles. The radial integral gives `ρ Γ² L log(L/a)/(4π)`. [Shell integrals](../SST/FiniteCore/RadiusReduction.lean) · [Maggioni et al., equation 13](https://www.renzoricca.com/wp-content/uploads/2022/08/41-2009-Maggioni-Alamri-Barenghi-Ricca.pdf#page=10)

In the pinned Trefoil Stability source, `A_K` and `a_K` are fitted from the discretized, regularized Biot–Savart energy. Lean represents this fitted law through a factor `4π A` on the reference annulus and a radius-independent offset `ρ Γ² L B`, with `A = A_K` and `B = a_K`. The finite branch adds the prescribed penalty `ρ Γ² L λ (2a/(d−2a))^p` on `0<a` and `2a<d`. The archived infinite value outside this domain is represented by `⊤`. The radial integral requires `a≤L`. The clearance `d` is an input to the contact model. T023 supplies the continuum exterior log coefficient and a uniform remainder given the stated geometric bounds. [Pinned source manifest](LegacyTrefoilSources.json) · [Finite and infinite branches](../SST/FiniteCore/RadiusReduction.lean)

T001 fixes the length, circulation, speed and density dimensions, so each dimensional term is in joules. T017 gives the physical energy by multiplying its normalized volume energy by a constant material mass density. T019 proves that this energy equals the kinetic radius functional when a disjoint, integrable core and exterior have the assumed radial energy reductions. T006 supplies a separate energy-to-mass conversion. The calibrated closures in T007–T008 concern a different choice of inputs. In the archived first run the physical scale uses `Γ = 2π r_c v`; using that value inherits the electron-mass calibration of `r_c`. Lean keeps `Γ` free and proves that enforcing this circular boundary law with the same nonzero `v` and `Γ` at two trial radii forces them to coincide. Kelvin's T009 theorem preserves circulation in time on a material loop. The trial radii in the scalar variational problem are configurations at fixed parameters. [Euler and circulation comparisons](../SST/FiniteCore/RadiusReduction.lean) · [T017 energy](../SST/Vorticity/EulerEnergy.lean)

Under T018's upper curl estimate with scale `Λ`, an absolute approximation error at most `δ` between the physical volume energy and the kinetic radius model gives `ρ |H|/(2Λ) ≤ E_radius(a) + δ`. Exact radial realization gives `δ = 0`. A nonnegative contact term preserves this lower bound in the admissible domain. T010 conserves the Euler helicity under its flux hypotheses. T011–T016 identify the helicity in the thin-tube limit when the disjointness, profile, framing and degree assumptions hold. Using that limit in an energy bound still requires T018's uniform curl estimate and convergence of the Euler energy. [Finite-radius helicity estimate](../SST/FiniteCore/RadiusReduction.lean) · [T018 thin-tube limit](../SST/Vorticity/HelicityEnergyBounds.lean)

### Historical run audit

- v9.3 sets `PREFERRED_FIT_METHOD = "plateau_0.8"` while the listed windows use identifiers such as `plateau_0.08`. Rows selected under the preferred identifier can be absent, leading to the fallback. Both sorting branches of `select_best_row` favor proximity to `A_req` and `a_nc/r_c = 1` before resolution. Keep that selection historical. Predeclare window, refinement rules, stopping and uncertainty independently of the expected coefficient.
- Earlier scalar solves call `brentq` on a radius measured in meters. v9.3 searches a dimensionless radius, including the `targeted_x_nc` branch and fallback anchored near the contact-free root. A continuation result studies a selected branch. A global model comparison needs enumeration or an argument covering all admissible extrema. The T021 uniqueness proof covers the stated scalar barrier.
- v9.3 approximates nonlocal separation by excluding near-index vertices in a discrete point set. A positive computed distance alone gives no reach, embedded-tube or thickness certificate. Fit and discretization uncertainty, cutoff dependence, off-diagonal bounds and a finite-core remainder belong in the analytic or numeric acceptance result. The shift-free postcheck deliberately flattens the barrier at the anchor.
- χE-v8's `sst_trefoil_biot_py.py:196` adds a squared penalty centered at `a/r_c = 1`. The `simulate_trefoil_biot_closure.py:93` CLI default is 10 and the underlying function default is zero. A run classified as independent would need the recorded argument, geometry, effective coefficients and selection procedure. Historical percentages remain regression references.
- The patched χ-phase v10B–v16B package supplies conditional normalization and core-envelope material. Equality of coefficients after choosing the coherence length supplies a conditional model identity. FFS v4 sets `extra_k = target_sl - lk0_round` and `tw_target = target_sl - wr` in its framing script. Its trefoil `SL=7` result is a constructed target framing. Dynamical selection of the framing needs separate evidence.
- The supplied RouteB_BEM archive contains the spectral v16, v17 and v18 Python sources, the v19 geometry parser, the scale-role correction patch, and a distinct Horn Neumann BEM package. Keep scale-role definitions from the correction patch through formal specification. Presence and CRC integrity of these members establish acquisition only.

### T020 contact-free stationary radius

For `ρ,L,A,v>0`, signed `Γ≠0` and any real offset `B`, vary only `a>0`. The derivative is `ρL(πv²a−Γ²A/a)`, so a stationary radius satisfies `πv²a²=Γ²A`. Strict convexity gives the unique global minimum, with curvature `2πρLv²` at that radius. The energy gap is at least `(π/2)ρLv²(a−a_*)²`. It follows from the exact gap after separating this square and the logarithmic remainder `ρΓ²LA(x−1−log x)` for `x=a/a_*`. The coefficients `ρ,L,B` affect the energy or its normalization. The stationary formula uses `Γ,A,v`. [Stationary and gap proofs](../SST/FiniteCore/EnergyFunctional.lean)

For a closed upper cutoff `0<a≤R`, the unique minimum is at `min(a_*,R)`. For an open cutoff `0<a<R`, the minimum is attained exactly when `a_*<R`. The shell model of T019 has the closed cutoff `R=L` and Lean transfers its minimization pointwise from the contact-free energy. The geometric clearance `2a<d`, when imposed as an open cutoff, uses `R=d/2`. T021 handles the additional contact energy when it is included. [Cutoff proof](../SST/FiniteCore/EnergyFunctional.lean) · [Shell minimizer](../SST/FiniteCore/RadiusReduction.lean)

T001 and T019 give the dimensionless radius `a_*v/|Γ|=sqrt(A/π)`. If T002 supplies `Γ=2πrv` at a positive reference radius `r`, the relation `a_*=r` is equivalent to `A=1/(4π)`. The archived Option B script uses that coefficient as a benchmark. Choosing the Canon radius for the reference inherits its electron-mass calibration, as in the T007–T008 provenance analysis. T009 preserves an assigned material circulation over time. Holding circulation fixed across the trial configurations is an input to T020. [Reference-radius equivalence](../SST/FiniteCore/EnergyFunctional.lean) · [Pinned Option B source](https://raw.githubusercontent.com/Swirl-String-Theory/SST-Workbench/a55c9144faabb4f85cc67947e48eb7dcdabf5f67/09_archive/trefoil_closure/archive/sst_trefoil_optionB_sweep.py)

The T019 radial reduction links this scalar energy to the physical T017 volume integral under its core and exterior assumptions. T010 and T017 concern conservation along Euler evolution. T018 gives an additional lower bound at an admissible minimizing configuration if its curl and approximation-error hypotheses hold. In a thin-tube application T011–T016 supply the helicity with their realization, degree and framing conditions. T020 gives minimization within the prescribed one-parameter family. Dynamical stability of a trefoil and the finite-core Biot–Savart error require separate results. [Physical energy and helicity links](../SST/FiniteCore/RadiusReduction.lean)

### T021 v9.3 contact barrier

The archived `legacy` branch adds `λρΓ²L g(x)` to the T019 energy. Here `x=a/r`, `β=d/r` and `g(x)=(2x/(β−2x))^p`. The source uses `r=r_c`, while the Lean rescaling holds for any `r>0`. It preserves both the ratio `2a/(d−2a)` and the domain `0<a<d/2`. T001 makes the ratio dimensionless and gives `ρΓ²L` in joules. The physical radius filter in `E_K_phys` uses that open interval even when the strength is zero. [Pinned v9.3 source](https://raw.githubusercontent.com/Swirl-String-Theory/SST-Workbench/a55c9144faabb4f85cc67947e48eb7dcdabf5f67/09_archive/trefoil_closure/archive/sst_ideal_trefoil_robustness_sweep_v9_3.py) · [Lean rescaling](../SST/FiniteCore/ContactBarrier.lean)

For `q=2x/(β−2x)`, Lean computes `q'=2β/(β−2x)²` and `q''=8β/(β−2x)³`. The second derivative of the barrier is `p(p−1)q^(p−2)(q')² + p q^(p−1)q''`. With fixed `β>0`, `0<x<β/2` and real `p≥1`, the first term is nonnegative and the second is positive. This proves strict convexity, including `p=1`. The `barrier_flat_at_rc` branch subtracts `g(1)+g'(1)(x−1)`. The source formula is recovered with `β>2` so the anchor belongs to the domain. The affine subtraction preserves strict convexity. T022 proves the value and derivative at the anchor and the nonnegativity of the tangent remainder. [Lean curvature and tangent subtraction](../SST/FiniteCore/ContactBarrier.lean)

The physical legacy total adds a convex penalty of nonnegative strength to the strictly convex T020 kinetic energy. With the stated positive parameters and positive contact strength, the normalized legacy energy has a unique interior stationary point and global minimum. Its stationarity equation and the positive barrier derivative put the minimizing radius strictly below the T020 contact-free radius in the same normalization. The fitted `A`, clearance and strength are held fixed in this comparison. [Physical convexity and normalized stationary point](../SST/FiniteCore/ContactBarrier.lean)

T002 supplies a circulation under its circular-flow hypotheses, and T009 conserves material circulation. T011–T016 describe helicity and linking for realized tubes, with disjointness and framing conditions. T017–T019 connect the kinetic term to Euler energy and its helicity bounds under their realization and curl hypotheses. The contact term is a model input in addition to that kinetic term. Applying the scalar result to an embedded trefoil requires a clearance justified for its tube geometry. The archived discrete distance remains a historical estimate. [T019 energy reduction](../SST/FiniteCore/RadiusReduction.lean) · [Source and geometry audit](LegacyTrefoilSources.json)

### T022 anchored contact energy

The v9.3 postcheck uses the tangent remainder at `x=1`. Its finite interval is `0<x<β/2`, with `β>2` so the anchor lies inside. Subtracting the tangent gives zero value and zero derivative there. T021 convexity gives nonnegativity on the whole interval for real `p≥1`, and strict convexity makes 1 its only zero. In physical radius units a nonnegative multiple of the corresponding anchored penalty preserves a T020 minimum of the T019 energy when the anchor equals that admissible minimizer. Choosing the canonical radius as the anchor is an external calibration. [Lean proof](../SST/FiniteCore/ContactBarrier.lean)

### T023 continuum Biot–Savart log coefficient

The archived NumPy kernel sums ordered pairs with unit-tangent dot product divided by Euclidean chord distance, arclength weights on both indices, the strict mask `dist > a`, and the factor `1/(8π)`. The fit uses `E_vals / L_dimless` against `-log(a_scan)`. Lean defines its continuum counterpart using a base point over one period and forward and backward arclength offsets from zero to half a period. Reinserting physical units multiplies the normalized exterior energy by `ρΓ²L`. [v9.3 source pin and locators](LegacyTrefoilSources.json) · [Lean integral and theorems](../SST/FiniteCore/BiotSavartAsymptotics.lean)

Fix a periodic unit-speed curve of length `L` with Lipschitz tangent constant `K`. Choose `0 < h ≤ L/2` with `K h ≤ 1/2`. At offsets from `h` through `L/2` in either direction, require a uniform positive lower bound `d` on the chord. Here `d` bounds the far part of the integral. The separate clearance used for the T021 contact model needs its own justification.

For chord cutoff `κa` with fixed `κ > 0` and `0 < 2κa ≤ h`, the result is

```text
E_norm(κa) = log(L/a)/(4π) + Rκ(a)
|Rκ(a)| ≤ [2 + 4Kh + L/(2d) + |log(h/(2L))| + |log κ|] / (4π).
```

The mean-value estimate for the centreline gives a chord error of at most `K u²`. For `2κa < u ≤ h`, the mask therefore admits the pair and the signed kernel differs from `1/u` by at most `4K`. The masked region up through `2κa` contributes at most 2 per direction. The far integral contributes at most `L/(2d)` per direction. Integrating `1/u` on both sides gives the factor 2, and integration over base points cancels the normalizing length. The resulting limit of `E_norm(κa)/log(L/a)` is `1/(4π)`.

The dimensional corollary compares this continuum exterior plus the quadratic T019 core with the T019 model at `A=1/(4π), B=0`. Adding the same T021 contact or T022 tangent-subtracted penalty preserves the error bound. An arbitrary constant model offset can be absorbed into the bounded remainder. Applying the T020 stationarity test to the full continuum energy would additionally require control of the radius derivative of that remainder. Numerical convergence of the v9.3 mesh and finite-window fit, and certification of the geometric constants for a specific trefoil, remain open.

### T024 target-free dimensionless radius

The Option B archive gives the dimensional derivative in lines 203–212 and uses the scale `Γ₀/v_swirl` and the contact-free comparison `a0 = sqrt(A_K/π) Γ₀/v_swirl` in lines 256–266 for positive circulation. The Lean model permits signed circulation and uses `|Γ|` in the radius scale. The theorem `dimensionlessRadius_targetFree_of_BiotSavart` applies T023 directly. If the model coefficient is chosen as the continuum log limit, uniqueness of that limit fixes the coefficient in the T020 stationary-radius formula. This applies to the log-only exterior approximation. [Option B source pin](LegacyTrefoilSources.json) · [Lean continuum-to-model corollary](../SST/FiniteCore/TargetFreeRadius.lean)

Specializing the contact-free T019/T020 normalized energy `E_norm(y) = A(log ℓ - log y) + B + (π/2) y²` to the Option B / T023 continuum log coefficient `A = 1/(4π)` gives a unique positive stationary point and global minimizer `y_* = √(A/π) = 1/(2π)`. The route combines T019 (shell core coefficient `π/2`), T020 (strict convexity and uniqueness of `√(A/π)`), and T023 (asymptotic justification of `A = 1/(4π)`). No measured electron mass or Canon reference radius enters the dimensionless statement; in contrast to T020's `stationaryRadius_eq_reference_iff`, the dimensional form `a_* = |Γ|/(2π v)` still requires independent provenance for `Γ` and `v` before claiming an absolute radius. [Lean proof](../SST/FiniteCore/TargetFreeRadius.lean)

Corrections and constraints shift or clip this root in explicit ways: a positive T021 contact penalty moves every admissible stationary point strictly below `1/(2π)`; a closed upper cutoff `R` clips the minimizer to `min(1/(2π), R)` while an open cutoff attains a minimum iff `1/(2π) < R`; and a T022 shift-free contact barrier anchored at `1/(2π)` preserves the contact-free minimum when `1/(2π) < D/2`. For the full continuum energy `normalizedEnergy + R`, the stationarity lemma `stationary_shift_of_remainder` gives a sharper statement: if `|R'| ≤ ε` uniformly on `(0, ∞)`, every stationary point lies within `ε/π` of `1/(2π)` (`targetFree_continuum_shift`). The argument uses only the convexity modulus `π` of the contact-free energy. **T034** closes the absolute-remainder route: if `|R| ≤ δ` uniformly and `y` is a global minimizer, then `|y - 1/(2π)| ≤ 2 √(δ/π)` without differentiability of `R`. **T035** names the continuum remainder and packages admissible/global `|R'|` hypotheses that feed T024, but does **not** discharge a hard-cutoff Biot–Savart derivative bound. Exact stationarity at `1/(2π)` for the continuum energy is not claimed.

### T026 exterior harmonic circulation and energy

On a spatial exterior domain, `HarmonicVelocityOn` requires `C¹` velocity components with zero divergence and zero curl. Any `C²` harmonic scalar potential (`laplacian φ = 0`) generates a harmonic velocity (`curl_grad_eq_zero`, `harmonic_of_harmonic_potential`), and adding a constant shifts neither `∇φ` nor cut-surface jumps (`potential_gauge_shift_preserves_grad`). Pointwise and box Green identities (`green_first_local`, `green_second_local`, `green_first_box`) give Neumann compatibility (`neumann_compatibility_box`) and express the kinetic energy as half the boundary flux of `φ u` (`energy_eq_half_boxBoundaryFlux_of_potential`, `energy_eq_zero_of_zero_boxBoundaryFlux`). On a general exterior region with tube, cut-surface and infinity boundary contributions, `green_energy_general_region` and `cut_domain_energy_of_period_and_flux` yield `(1/2) ρ Γ Φ_cut` under zero tube flux and vanishing far-field flux, with power-law decay `O(R^{-δ})` (`δ > 0`) proved sufficient in `far_field_flux_vanishes_of_decay`. Finally, `spatialCirculation_exact_closed_eq_zero` and `no_global_potential_of_nonzero_period` separate nonzero circulation periods from exact global potentials, while `cohomology_period_linearity` prescribes arbitrary generator periods from a dual cohomology basis. Constructing the smooth curved-tube divergence theorem and cohomology basis for a concrete knot complement remains open. [Lean proof](../SST/FiniteCore/ExteriorHarmonic.lean)

### T027 BEM scale covariance

Continuous dilation identities for area (`lam²`), unit normals, harmonic gradients (`lam⁻¹`) and filament-normalized energy are verified, together with Route-B scale roles `a_tube = R_horn/χ_h`, `ℓ_K^phys = 2 a_tube L_cert` and `N_RT = M_max L_cert²`. Horn-effective `N_eff` is proved distinct from the certified normalizer when `χ_h ≠ 1`. A P1 CPU BEM smoke reports numerical `L_cert`/`M_max` without promoting `N_RT`; mesh-convergence production grids remain open. [Lean proof](../SST/FiniteCore/BEMScaleCovariance.lean) · [Sub-plan](../.cursor/plans/✅t027_bem_scale_covariance.plan.md) · [P1 summary](P1_DiscreteTrefoilCampaign_v0.1.0-outputs/summary.json)

### T028 Steklov normalization

An abstract exterior DtN energy form has symmetry, nonnegativity and a constant zero mode. The Green flux identity recovers twice the kinetic energy. `N_RT = M_max L_cert²` is defined via T027 and kept unresolved as a physical normalizer; heat-kernel versus principal-symbol agreement is conditional on an explicit error bound. [Lean proof](../SST/FiniteCore/SteklovNormalization.lean) · [Sub-plan](../.cursor/plans/✅t028_steklov_normalization.plan.md)

### T029 Madelung decomposition

The algebraic/complex Madelung identity `|∇F|² + F²|∇θ|²`, hydrodynamic velocity `κ ∇θ`, phase-patch invariance under `2πℤ` shifts, and the nonzero-winding obstruction (linked to T026) are verified. Nodal-set regularity remains open. [Lean proof](../SST/FiniteCore/MadelungDecomposition.lean) · [Sub-plan](../.cursor/plans/✅t029_madelung_decomposition.plan.md)

### T030–T031 Radial GP/NLSE

Radial energy, first variation and EL residual away from `r = 0` are verified. Healing length `ξ² = κ/lam` is a model input and is not identified with a physical core radius. T031 isolates the single-modulus centrifugal term and positivity of `ξ²`. [Lean proof](../SST/FiniteCore/RadialGP.lean) · [Sub-plan](../.cursor/plans/✅t030_t031_radial_gp_nlse.plan.md)

### T032 Matched energy

Disjoint measurable partitions add kinetic energy without double counting. Surface independence holds up to `2 C δ` when each side changes by at most `C δ`. Exterior cut-domain and radial GP energies may supply `E_out` and `E_in`. [Lean proof](../SST/FiniteCore/MatchedEnergy.lean) · [Sub-plan](../.cursor/plans/✅t032_matched_energy.plan.md)

### T033 Independent mass scale

Independent mass intervals from energy bounds via `E/c²` are formalized with missing-input and unbounded-correction rejection. The route is contrasted with calibrated T007, uses T024/T025/T027/T032 links, and forbids measured electron mass as an input. Concrete independent numerical sources remain unresolved (G9 `NOT_RUN`). [Lean proof](../SST/ElectronClosure/IndependentMassScale.lean) · [Sub-plan](../.cursor/plans/✅t033_independent_mass_scale.plan.md)

### T034 uniform-remainder minimizer shift

With the T020 quadratic gap modulus `π`, a uniform absolute remainder `|R| ≤ δ` forces every global minimizer of `normalizedEnergy + R` on `(0, ∞)` into `|y - √(A/π)| ≤ 2 √(δ/π)` (Option B: near `1/(2π)`). v0.2.1 adds admissible-set and oscillation forms (`R(y₀)-R(y) ≤ ω ⇒ |y-y₀| ≤ √(2ω/π)`) and the physical↔dimensionless pullback `a = y|Γ|/v`. This does not require `|R'|` and does not by itself prove continuum stationarity. [Lean proof](../SST/FiniteCore/TargetFreeRadius.lean)

### T035 continuum remainder and conditional `|R'|`

Names `continuumLogRemainder`, records the T023 absolute envelope, and defines `AdmissibleRemainderDerivative` / `GlobalRemainderDerivative` packages that feed **pointwise** `targetFree_continuum_shift_at` (local package actually used). Ruban absolute `δ≈2.30539` yields T034 shift ≫ `1/(2π)` and is insufficient for precision radius; see [T035_RemainderBoundResearchSpec.md](T035_RemainderBoundResearchSpec.md). Hard-cutoff differentiability remains open. [Lean proof](../SST/FiniteCore/ContinuumRemainder.lean)

### T036 Ruban geometry certificate

Lean `RubanGeometryCertificate` plugs T023 hypotheses for the frozen Ruban seed SHA-256 `127de915…`, bundled at [fixtures/ruban_t23/](fixtures/ruban_t23/). Scale roles and `intrinsicNormalizedLength_scale_invariant` formalize diameter-normalized `L_cert`; Gilbert unit-`D` convention is the Lean identity `physicalLength = 2 a_tube L_cert`. `DiscreteToSmoothFilamentGap` replaces the trivial acknowledgment. Numeric estimates in [RubanT023GeometryCertificate.json](RubanT023GeometryCertificate.json) stay `REFERENCE_NOT_PROMOTED`. [Lean interface](../SST/FiniteCore/RubanGeometry.lean)

### T037 fine-structure and Route-B target independence

FineStructure and executable Route-B α audits for target `fine_structure_constant`: calibrated geometry/`v_*`/`r_c` paths are `TARGET_DEPENDENT`; candidates stay `UNRESOLVED`. `NO_DECLARED_TARGET_PATH` is explicitly not verified provenance. `soft_index_count=4` and unit-ball normalization are historical model choices. [FineStructure](FineStructureDependencies.json) · [RouteBAlpha](RouteBAlphaDependencies.json) · inventory companion: [RouteBSpectralDependencies.json](RouteBSpectralDependencies.json) · Phase B specs: [PhaseB_T038_T039_ProofSpec.md](PhaseB_T038_T039_ProofSpec.md)

## Phase 2 open numerical obligations

Fixed backlog order ([priority plan](../.cursor/plans/open_obligations_priority.plan.md) · [roadmap](../ROADMAP.md)):

1. **P0 · Provenance inventory.** Catalog independent vs calibrated vs missing sources for `Γ`, `v` and `E` in [IndependentMassProvenance.json](IndependentMassProvenance.json) (filled with concrete Workbench/Canon paths and digests; calibrated `v_*`/`Γ₀` excluded; independent `Γ`,`v`,`E` still missing). Blocks absolute mass/radius claims and G9.
2. **P1 · Discrete BEM / trefoil campaign (CPU reference executed).** Artifacts in [P1_DiscreteTrefoilCampaign_v0.1.0-outputs](P1_DiscreteTrefoilCampaign_v0.1.0-outputs/); `A`-fit vs `1/(4π)`, remainder proxies and BEM `M_max`/`L_cert` recorded without promoting `N_RT`.
3. **P2 → T035 (partial).** Absolute `|R|` + T034 minimizer route closed; concrete hard-cutoff `|R'|` for continuum stationarity remains conditional.
4. **T036 · Ruban cert.** Pinned numeric + Lean interface shipped; smooth realization still open.
5. **T037 · α-audit.** Dual mass/α dependency gates executable; independent α route unresolved.
6. **P3 · Knot exterior / spectrum (Phase B blocked).** Tubular exterior divergence theorem and concrete spectrum inputs for T026/T028 after review.
7. **P4 / P5.** Topological leftovers (T012/T014) and evidence gates G7–G9 (G9 only after P0+P1).

## Numerical validation plan

Use the historical Gilbert ideal trefoil as its own archival benchmark. The modern lane uses the byte-verified 2048-point equal-arclength Ruban seed in the canonical frozen A075 basis with Framework 1.1.2 and Euler Trajectory Resolution Generator 0.4.0. The proposed controls are a unit circle traversed counterclockwise in the `xy` plane, the A068-provided Boocher `4_1` equal-polyline-arclength fixture `A004_LIBRARY_PAYLOAD/data/twist_4_1_m2_boocher_uniform_s_polyline_N2400.xyz` in the archived A068 v0.4.4 payload at the manifest's Workbench commit (raw SHA-256 `31886c83b2aa50648d56a0339b2eed4342a82b46f726b835ff408ff5ee886094`), and the Ruban seed reflected by `(x,y,z) → (-x,y,z)` with point order preserved. Freeze generated control bytes, orientations and refinement schedule before any fit. Compare the coefficient in the same dimensionless conventions, and compare geometry-specific residuals and corrections separately.

The P1 CPU reference lane is executed via [Verification/p1_discrete_trefoil_campaign.py](../Verification/p1_discrete_trefoil_campaign.py): frozen fixture ledger, NumPy discrete A-fits on unit circle / Ruban / Boocher, and BEM v8→v13 smoke on Gilbert `3:1:1` reporting `L_cert` and `M_max` without promoting `N_RT`. A separate GPU parity lane and high-resolution production grids remain `NOT_RUN`. The attached A054 DD32 pilot is archived evidence, with SHA-256 sidecar agreement and ZIP integrity checked here. Its run summary records evaluator completion and no promoted scientific status, and its CPU/GPU endpoint comparison contains seven records. [Source manifest](LegacyTrefoilSources.json) · [P1 summary](P1_DiscreteTrefoilCampaign_v0.1.0-outputs/summary.json)
