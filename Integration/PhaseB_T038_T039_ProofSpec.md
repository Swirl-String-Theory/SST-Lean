# Phase B proof specifications — T038 / T039 (specs only)

Status: **SPECIFICATION ONLY** for SST-Lean v0.2.1 readiness. No Lean theorems, no registry IDs, no α / `N_RT` promotion.

Draws on exploratory inventory [`RouteBSpectralDependencies.json`](RouteBSpectralDependencies.json) and the T028 formal interface [`.cursor/plans/t028_steklov_normalization.plan.md`](../.cursor/plans/t028_steklov_normalization.plan.md).

## T038 — Exterior Dirichlet-to-Neumann / Steklov operator (proposed)

### Operator domain

- Exterior domain `Ω_ext = ℝ³ \ K`, where `K` is a solid tubular neighbourhood of a closed C¹ centreline (model knot complement).
- Trace space on `∂K`: proposed `H^{1/2}(∂K)` with zero-mean / orthogonal-to-constants subspace for the soft sector.

### Boundary conditions

- Interior tube wall: Neumann / impermeable wall for the exterior harmonic problem (consistent with T026 Green hypotheses).
- Far field: decay sufficient for the T026 far-field flux vanishing lemmas (`O(R^{-δ})`, `δ > 0`).
- Cut surfaces (if used): prescribed circulation periods from a cohomology basis (T026).

### Function spaces

- Velocity: `HarmonicVelocityOn` (T026) — C¹ components, `div = 0`, `curl = 0` on `Ω_ext`.
- DtN form: abstract bilinear energy form as in T028 (`DtN_form`), to be identified with `∫_Ω ∇φ · ∇ψ` for harmonic extensions.
- Soft-sector subspace: historical `soft_index_count = 4` and unit-ball normalization are **model choices**, not derived axioms.

### Kernel removal

- Remove the constant (zero) mode explicitly (`DtN_zeroMode`).
- Pair / diagonal self-interaction removal for spectral corrections is **out of scope** for T038; see T039.

### Symmetry and positivity

- Prove (or inherit) self-adjointness and nonnegativity of the concrete DtN form on the stated space (abstract versions exist in T028).
- Do **not** identify `N_RT = M_max L_cert²` with a physical soft-sector product without an independent derivation.

### Explicit non-goals

- No principal-symbol cancellation identity.
- No α prediction from `0.5 * (N_soft V_soft L_cert + ΔF_pair / N_RT)`.

## T039 — Pair subtraction / finite spectral correction (proposed)

### Operator domain

- Same exterior tubular complement as T038, plus a spectral discrete set of Steklov / heat-kernel eigenvalues on a mesh or continuum model.
- Pair-subtraction acts on ordered mode pairs after soft-sector projection.

### Boundary conditions / regularization

- Document heat-kernel versus principal-symbol regularization choices as explicit hypotheses (T028 `heatKernel_normalizer_error` is `FORMAL_INTERFACE` only).
- Subtraction scheme must be named; silent cancellation is forbidden.

### Function spaces

- Soft modes indexed up to `M_max` (diagnostic until T038 discharges spectrum existence).
- Finite correction `ΔF_pair` lives in a dimensionless spectral accounting space; provenance must be α-blind.

### Kernel removal

- Remove singular self-energy / coincident-pair contributions with an explicitly controlled remainder.
- Prove symmetry of the subtracted bilinear form and a positivity or sign bound if claimed.

### Symmetry and positivity

- Symmetry of the pair-subtracted form under mode reordering.
- Any positivity claim requires an explicit quadratic-form identity — no speculative cancellation.

### Explicit non-goals

- No implementation of speculative principal-symbol cancellation in v0.2.1.
- No promotion of α, `N_RT`, Electron Closure, or G7–G9.

## Stop condition

Lean proofs for T038–T045 begin only after an explicit Phase B implementation plan that cites these domains and keeps Route-B audits `UNRESOLVED` until α-free inputs exist.
