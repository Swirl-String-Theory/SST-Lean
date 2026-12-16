---
name: Story 10 RC8 Numerical Verification
overview: Independent spatial and strand-pair numerical validation.
todos:
- id: cpu
  content: Independent CPU diagnostics and near-singular controls
  status: completed
- id: helicity
  content: Two independent helicity routes with refinement
  status: completed
- id: lanes
  content: Record actual platform evidence and failures
  status: completed
isProject: true
---

Parent: [✅epic.plan.md](✅epic.plan.md).

## Story N — Numerical validation (Lean-repo CPU; no Workbench edits)

**Candidate:** extend/add under [`Verification/`](../../../Verification/) beside [`rc7_finite_core_vorticity_numerical.py`](../../../Verification/rc7_finite_core_vorticity_numerical.py).

**Independent CPU diagnostics:** whole-space Biot–Savart; curl recovery; velocity divergence; far-field decay; kinetic-energy integrability; cross-sectional Stokes circulation; strand-current representation; exact finite-core helicity.

**Sweep:** `b ∈ {0.150,0.152,0.154,0.156}`; multiple support-radius ratios and radial profiles; multiple positive `R0`; integer `m = -12..+12` where relevant; angular and equal-arclength phases; Γ ∈ {+1,−1,0} (and scaled positives).

**Helicity routes (both required):** (1) spatial `∫ u·ω`; (2) strand-pair Gauss linking integral. Do **not** compute H solely from `Γ²(m−6)`. Require convergence under spatial/quadrature refinement; near-singular quadrature controls mandatory.

**Lanes:** preserve separate reference CPU and Intel Arc SYCL DD32 GPU validation lanes; `GPU NOT_RUN ≠ GPU PASS`.

Numerical preparation may occur after explicit RC8 EXECUTE; acceptance requires actual appropriate formal endpoints and independently computed observables. Preserve separate formal and numerical statuses. No GPU or Workbench edits in this Lean campaign.

## Execution result

The reference CPU lane is complete. See [Story 10 evidence](../../../Integration/RC8_Story10.md) for the numerical and certification records.
