# RC10 P4A & P4B · Free-Boundary `n = 2` Correction & Variational Euler Bridge

## 1. P4A · Controlled Free-Boundary `n = 2` Perturbation

### Lean Kernel-Verified Machinery ([FreeBoundaryCorrection.lean](../Verification/FreeBoundaryCorrection.lean))

Compiled with `lake env lean -DwarningAsError=true` (exit `0`, SHA-256 `6B81B881D6F8D2475A401C95D5F1E06D02A6039BD0F9BAA69D14E13D7CE929FC`); all 9 audited endpoints use only `[propext, Classical.choice, Quot.sound]`:

- **Area-preserving `n = 2` Fourier map:** `quadrupoleMap ε φ₀ = R(φ₀) diag(e^ε, e^{-ε}) R(-φ₀)`, with exact determinant `1` (`quadrupoleMap_det_eq_one`), exact inverse (`quadrupoleMap_inv_left`, `quadrupoleMap_inv_right`), and `C^∞` regularity (`quadrupoleMap_contDiff`).
- **Exact `n = 2` Fourier boundary identity (`quadrupoleMap_norm_sq_circle`):**
  `‖Ψ(ε, φ₀)(r cos θ, r sin θ)‖² = r² (cosh(2ε) + sinh(2ε) cos(2(θ − φ₀)))`.
- **Sufficient tubular injectivity condition (`quadrupoleMap_mem_openDisk_of_exp_bound`, `perturbedTube_injective`, `perturbedTube_jacobian_ne_zero`):**
  Whenever `exp |ε(t)| · aStar < a` for all `t`, the perturbed support disk stays strictly inside `openDisk a`, the perturbed tubular map is globally injective on `AddCircle (2π) × closedDisk aStar`, and `J_Ψ ≠ 0` everywhere. For the P1 Ruban tube (`a = 2 aStar`), this holds for all `|ε| < ln 2 ≈ 0.693`.
- **Profile positivity, support, and Piola divergence-free construction:** `perturbedProfile_nonneg`, `perturbedProfile_pos_of_mem_openDisk`, `perturbedProfile_eq_zero_outside`, `perturbedPiola_div_param_eq_zero`.

### Numerical Response Scan ([RC10_P4A_FREE_BOUNDARY_SCAN.json](RC10_P4A_FREE_BOUNDARY_SCAN.json))

**Frozen thresholds (fixed before evaluation):** `≥ 30%` reduction or sign crossing for the unknotted ring control (`|ε| ≤ 0.08`); `≥ 20%` reduction or sign crossing for Ruban `T(2,3)` (`|ε| ≤ 0.15`). Exploratory two-resolution quadrature (not interval-certified):

- **Unknotted ring control (`R₀ = 1, aStar = 0.1, φ₀ = 0`):** `strain` moves smoothly from `+0.036614` (`ε = 0`) to `-0.150623` (`ε = -0.04`), exhibiting a **clean sign crossing near `ε ≈ -0.0078`** (matching the classical Fraenkel–Norbury oblate elongation direction). **Frozen threshold MET.**
- **Ruban `T(2,3)` (`t₀ = π/6, θ₀ = π/4, φ₀ = 0`):** `strain` moves from `-0.146162` (`ε = 0`) to `+0.812698` (`ε = +0.08`), exhibiting a **clean sign crossing near `ε ≈ +0.012`** (well inside the certified injective tube `|ε| < 0.693`). **Frozen threshold MET.**

## 2. P4B · Variational Euler Equilibrium Bridge

### Lean Kernel-Verified Machinery ([VariationalEulerBridge.lean](../Verification/VariationalEulerBridge.lean))

Compiled with `lake env lean -DwarningAsError=true` (exit `0`, SHA-256 `A85C727A33E4CBFFD80591FDB71DFC49B41FF5D480DA9918E75B46926070FBFD`); all 5 audited endpoints use only `[propext, Classical.choice, Quot.sound]`:

- **Admissible isovortical variations:** `SolenoidalVariation` (compactly supported smooth divergence-free `η`), `isovorticalVariation` (`δω = Dη(ω) − Dω(η)`), and compact support preservation (`isovorticalVariation_hasCompactSupport`).
- **Constrained energy–impulse functional:** `hydrodynamicImpulse`, `hydrodynamicAngularImpulse`, `constrainedEnergyImpulse`, and integrability (`constrainedEnergyImpulse_integrable`) reusing `SST.FiniteCore.kineticEnergy` and `BiotSavartMoments`.
- **Exact rotating-frame Lamb-vector identity (`bodyAcceleration_eq_bernoulli_add_lamb`):**
  `⟪M.bodyAcceleration v y, w⟫ = D(½‖v‖² − ⟨v, d + By⟩)(y)[w] + ⟪ω(y) × (v(y) − d − By), w⟫`.
- **Variational–T064 equivalence (`bodyPressure_iff_lamb_is_gradient`):**
  A smooth `v` with `curl v = ω` admits a global smooth T064 body pressure `P` **if and only if** the relative Lamb vector `ω × (v − d − By)` is a global smooth gradient `∇Φ`.

### Scope, Open Obligations, and Separate Research Route

1. **Necessary vs. sufficient:** Cancelling the `n = 2` antipodal normal strain (P4A) removes one necessary obstruction at a single cross-section, but is **strictly insufficient** for Euler equilibrium; full global Bernoulli–Lamb exactness `ω × (v − d − By) = ∇Φ` (equivalently global Helmholtz vanishing) is required.
2. **Open equilibrium obligation:** Global existence of a smooth non-circular free-boundary critical point `(ω*, d*, Ω*)` in the isovortical orbit of `T(2,3)` remains **OPEN**.
3. **Separate research route (relative periodic / breathing solutions):** Time-periodic shape-oscillating ("breathing") vortex tubes modulo `SE(3)` are tracked as an independent research route. Their existence is **not** inferred from T065 finite-time stability.
4. **Candidate registry proposals (not allocated):** `CANDIDATE_RC10_P4A_QUADRUPOLE_TUBE` and `CANDIDATE_RC10_P4B_VARIATIONAL_LAMB_BRIDGE` (`THEOREM_REGISTRY.json` unchanged).

## 3. P4 · First variation and weak Euler pressure test

The [Lean verification module](../Verification/IsovorticalFirstVariation.lean) uses smooth compactly supported solenoidal generators η on all of ℝ³. For smooth compactly supported ω it proves that the infinitesimal transport direction δ = Dη·ω − Dω·η is likewise smooth and compactly supported. The affine test F(ω + sδ; d, Ω) uses the linear and angular impulse conventions above. Both moment densities are integrable by compact support. The Biot–Savart energy and its cross term use the whole-space integrability already established for this class. For an actual volume-preserving material flow with these initial data, T049 supplies the transport identity. Circulation, helicity and strand linking use the separate hypotheses of Kelvin, T010 and T063, respectively. Finite points of the affine test carry no material-transport certificate. Linear and angular impulse enter through multipliers and are not imposed as invariants of every test direction.

- `constrainedEnergyImpulse_isovortical_hasDerivAt_zero` differentiates the actual functional at s = 0. Its derivative is the whole-space velocity cross pairing E×(ω, δ) minus ⟨d,P(δ)⟩ and ⟨Ω,J(δ)⟩. This reuses the P3 quadratic identity. `firstVariation_eq_zero_of_affine_localMin` proves that this coefficient vanishes at a local minimum along the two-sided affine test.
- `integral_relativeLambVector_eq_zero_of_bodyPressure` applies the T064 pressure equivalence to smooth v with curl v = ω. It proves that the integral of ⟨ω × (v − d − Bx), η⟩ vanishes for every admissible test field. The whole-space integration by parts in `integral_fderiv_solenoidal_eq_zero` uses compact support of η and its derivative, so the scalar potential itself needs no support or decay hypothesis. A nonzero weak pairing rules out a smooth body pressure for the prescribed rigid velocity.
- At the initial P4 checkpoint, identifying the two expressions required the curl identity δ = curl(η × ω) for solenoidal ω and η, the whole-space cross-energy identity ∫BS(ω) · BS(δ) = ∫BS(ω) · (η × ω), and the corresponding linear and angular impulse pairings with η × ω. Connecting the affine derivative to a nonlinear material orbit requires differentiating an actual volume-preserving push-forward in a topology controlling the energy and moment pairings. A converse from weak tests to a global smooth pressure requires a separate gradient characterization.

**P5 follow-up.** P5 proved the curl identity and both impulse pairings for the smooth compact solenoidal class. At that checkpoint, the cross-energy identification, differentiation on an actual material path, and the converse pressure characterization were still open. [P5 proof and hypotheses](RC10_P5_P6_IMPULSE_EM_AUDIT.md#5-story-p5--isovortical-impulse-and-the-story-p4-derivative)

**Energy-pairing follow-up.** The whole-space cross-energy identification for this same compact test class is now proved. [Proof and remaining scope](#4-whole-space-biot-savart-pairing-for-the-p4-variation)

### Comparison with the pinned Ruban state

For the P1 baseline use the native phase χ ≡ 0, R₀ = Γ = 1, b = 77/500 and aStar = 28077/800000. The [P1 report](RC10_RUBAN_P1_PRESSURE_RESIDUAL.md) records the across-rigid-motions obstruction with a Lean implication and an externally validated interval witness. The P4A sign crossing probes one cross-section for a deformed shape. The [P3 direct-difference scan](RC10_P3_ENERGY_ORDERING.md) gives exploratory negative estimates of E(m) − E(0) for m = 3, 4 and 5 at the matching geometry and flux normalization. With fixed nonzero Γ and the coherent-tube hypotheses, T015/T056 distinguish their helicities. These comparisons do not supply test directions inside a fixed material sector or establish stationarity for a free-boundary candidate.

### Conditional orbital stability target above T065

For a future pressure-admissible reference velocity v* take the whole-space L² velocity distance to its orbit under a subgroup G of SE(3), acting by push-forward. On a constraint set with fixed momentum values use a subgroup preserving those values and the chosen multipliers, or formulate the constraint set and multipliers equivariantly before using the full group. Fix the helicity sector and compatible flux or material data when the relevant transport hypotheses hold. Work in a solution class where the needed quantities really are conserved and the trajectory is continuous in the selected distance.

One sufficient local Lyapunov hypothesis is a conserved, orbit-invariant functional L with L(v) − L(v*) ≥ c dist₂(v,G·v*)² for c > 0 in a neighborhood on the constraint set. Together with continuity of the initial functional gap at the orbit, a first-exit argument keeps that distance small on the solution's interval of existence. The production T065 estimate instead bounds the finite-time relative error under its stated reference-gradient and flux or whole-space hypotheses. Uniform control over the intended time horizon needs that full solution interval, an actual reference orbit, and a coercivity proof. The velocity L² distance alone gives no control of material frames or strand positions. A stronger topology controlling vorticity and the label derivatives of the flow, with estimates on actual strand displacement, is needed before applying the T049 transport comparison and the T065 linking margin. These obligations remain open for Ruban.

### Focused verification on the live source

The four modules below compiled with `lake env lean -DwarningAsError=true -o …`. The two direct `Verification` imports were compiled first into a temporary Lean module search path. With the same `LEAN_PATH`, `lake env leanchecker Verification.IsovorticalFirstVariation --verbose` exited 0. For the six public theorems in the new module, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. The exact-byte hashes refer to the current worktree at HEAD `09acdb36`.

| Module | SHA-256 |
|---|---|
| `Verification/IsovorticalFirstVariation.lean` | `06def702eb5a8421dbfc1eb58cad26600e60169c18f50156bbab5db4d188a97b` |
| `Verification/WindingEnergyBridge.lean` | `4e4af2ae2960fa6df9df29ac4539daa1536b776d47a13191fe59254753fad5ec` |
| `Verification/VariationalEulerBridge.lean` | `baa93d601a7cea080d08609fbe52ae6fc58d5311a5ae5f978ce8ffef33c7e260` |
| `Verification/FreeBoundaryCorrection.lean` | `d9fa911c11814895615ac0ce1d3a61317d45921838aaae9900c9a33c0c6e3f52` |

Focused evidence is recorded in [the source inventory](../.lake/rc10-checkpoints/p4-first-variation/focused-source.json), [the kernel replay log](../.lake/rc10-checkpoints/p4-first-variation/replay.log) and [the axiom log](../.lake/rc10-checkpoints/p4-first-variation/axioms.log). The verification module belongs to the research worktree. The P3 dependency `Verification/WindingEnergyBridge.lean` was already present as an untracked file when P4 started.

## 4. Whole-space Biot–Savart pairing for the P4 variation

Let ω and η be smooth, compactly supported solenoidal fields on ℝ³. Write u = BS(ω), q = η × ω and δ = Dη·ω − Dω·η. P5 proves δ = curl q. For the existing whole-space Biot–Savart operator and P3 cross-energy, Lean proves

\[
E_\times(\omega,\delta)=\int_{\mathbb R^3}u\cdot BS(\delta)
  =\int_{\mathbb R^3}u\cdot q .
\]

The proof uses the weak Newtonian kernel trace on the compact source. For the scalar convolution Φ = ∫K(t)·q(x−t) dt it gives BS(curl q) = q − ∇Φ. Differentiation falls on q, where the source is regular. The pairing ∫u·∇Φ vanishes by whole-space integration by parts in each coordinate and div u = 0. The requisite products are integrable by the existing Biot–Savart L² bounds. Each coordinate convolution contributing to Φ is represented as a component of a Biot–Savart field with a compact coordinate source. Applying the same estimates to differentiated sources controls the derivatives in the integration-by-parts identities. The global fields u and Φ are controlled in L², with compact support imposed on the sources. [Lean proof](../Verification/IsovorticalEnergyPairing.lean)

Using P5's P(δ) = ∫q and J(δ) = ∫x × q, the derivative of the actual P4 affine test F(ω+sδ; d, Ω) at s = 0 becomes

\[
\int_{\mathbb R^3}\bigl(u(x)-d-\Omega\times x\bigr)\cdot q(x)\,dx .
\]

For a prescribed T064 motion M with d = M.drift and M.spin(x) = Ω × x, this integral is the weak relative Lamb pairing from P4. A smooth T064 body pressure for the Biot–Savart velocity therefore forces this affine derivative to vanish for every admissible η. A nonzero derivative obstructs the corresponding pressure. The statement reuses the established recovery of ω as the curl of u.

The construction and differentiation of a nonlinear material orbit remain open, as does a converse from vanishing test pairings to global pressure. A concrete nonzero Ruban state satisfying T064, Euler impulse conservation along its evolution, symplectic reduction and coercivity modulo symmetries remain separate obligations. P1's existing obstruction for the pinned native circular-core candidate still applies. [P1 comparison](RC10_RUBAN_P1_PRESSURE_RESIDUAL.md) · [P6 current consequence](RC10_P5_P6_IMPULSE_EM_AUDIT.md#7-p6-consequence-of-the-biot-savart-energy-pairing)

The new verification module has exact-byte SHA-256 `a230fc64c4b7eb9736e0b2b1f146382f63b157cd0e7ae63caf090b78a14f7074`. Its local research dependencies were rebuilt from the recorded P6 source bytes in dependency order. The focused build used `lake env lean -DwarningAsError=true`, and the six public endpoints report only `[propext, Classical.choice, Quot.sound]`. [Source inventory](../.lake/rc10-checkpoints/p4-biot-savart-pairing/focused-source.json) · [Axiom log](../.lake/rc10-checkpoints/p4-biot-savart-pairing/axioms.log)

`lake env leanchecker Verification.IsovorticalEnergyPairing --verbose` replayed the module with exit 0. [Focused kernel log](../.lake/rc10-checkpoints/p4-biot-savart-pairing/replay.log)
