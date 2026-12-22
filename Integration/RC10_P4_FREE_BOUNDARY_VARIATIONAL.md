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
