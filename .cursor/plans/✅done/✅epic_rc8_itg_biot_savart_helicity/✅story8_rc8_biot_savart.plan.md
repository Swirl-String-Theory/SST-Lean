---
name: Story 8 RC8 A1–A7 Biot–Savart
overview: Construct actual free-space velocity and rigorous curl recovery for the certified RC7 field.
todos:
- id: a1
  content: Absolute integrability
  status: completed
- id: a2
  content: Smoothness
  status: completed
- id: a3
  content: Divergence zero
  status: completed
- id: a4
  content: Curl recovery
  status: completed
- id: a5
  content: Decay and finite energy
  status: completed
- id: a6
  content: Stokes circulation
  status: completed
- id: a7
  content: Linearity and scaling
  status: completed
isProject: true
---

Parent: [✅epic.plan.md](✅epic.plan.md). Start after P0.

## Story A — Whole-space Biot–Savart velocity

**Goal:** Actual free-space velocity realization for certified compactly supported smooth ω.

**Candidate modules:** `SST/FiniteCore/BiotSavartVelocity.lean` (+ lemmas file if needed). Reuse `biotSavartKernel` from FilamentLinking where the algebraic kernel matches.

**Definition (locked):**

```text
u(x) = (1/(4π)) ∫ cross(ω(y), x−y) / ‖x−y‖³ dy
```

over `EulerSpace3` (whole-space Bochner/Lebesgue integral).

**Proposed analytic route:** Newtonian vector-potential / weak fundamental-solution identity with **controlled singularity regularization** (ε-smoothed kernels or truncated singular integrals), then pass to the limit using dominated convergence / Hardy–Littlewood–Sobolev-type bounds already compatible with Mathlib measure APIs. Do **not** differentiate the singular kernel under the integral without a justified dominated or difference-quotient argument.

**Proof blocks:**

| ID | Claim | Notes |
|---|---|---|
| A1 | Measurability + absolute integrability of the integrand in y | compact support + locally integrable `1/r²` singularity |
| A2 | Regularity of u for C∞_c ω | bootstrap from regularized kernels |
| A3 | `div u = 0` | from antisymmetry / zero mean + potential route |
| A4 | `curl u = ω` | **primary analytic blocker**; weak identity then regularity |
| A5 | Far-field decay + finite kinetic energy | prove ∫ω=0 for compactly supported div-free ω; obtain at least `O(r⁻³)` where moments hold; **do not claim compact support of u** |
| A6 | Stokes circulation recovery on admissible cross-sections | match V5 Γ |
| A7 | Linearity + positive homothetic scaling | algebraic + change of variables |

**Explicit non-claims:** compact support of u; Euler stationarity; Electron Closure.

**Complexity:** A1/A3/A7 medium; A2/A5/A6 high; **A4 very high**.

**PARTIAL stop:** If A4 cannot be closed with a justified argument, export PARTIAL with A1–A3/A5 as available; **do not** enter Stories B4–B5 helicity claims.

## Analytic refinement

The listed regularization route is a proposal, not a mandatory particular proof method. Inspect pinned APIs; a useful alternative is to transfer x derivatives to the compactly supported smooth source in the translated convolution. The Newtonian kernel fundamental-solution identity (including its singular contribution) still requires proof. Do not assert curl recovery from regularity alone or use zero mean as proof of div u. A1/A5/A7 can be recorded independently if A4 is blocked.

## Progress

- [x] A1 absolute integrability (`integrable_biotSavartIntegrand`, `integrable_biotSavartKernel_slice`)
- [x] A2 regularity (`biotSavartVelocity_contDiff`, `fderiv_biotSavartVelocity_apply`)
- [x] A3 `div u = 0` (`biotSavartVelocity_helicity_div_eq_zero`)
- [x] A4 `curl u = ω` (`biotSavartVelocity_helicity_curl`, `biotSavartVelocity_curl_eq`, `biotSavartVelocity_vorticity`) — closed rigorously; no PARTIAL stop
- [x] A5 decay `O(‖x‖⁻²)` / `O(‖x‖⁻³)`, finite kinetic energy, `∫ω = 0`
- [x] A6 polar Stokes circulation `= Γ` on RC7 normal cross-sections (`velocity_boundary_circulation_eq_Gamma`)
- [x] A7 linearity and positive homothety (`biotSavartVelocity_smul`, `biotSavartVelocity_add`, `biotSavartVelocity_homothety`)
- [x] `SST.lean` imports `NewtonianKernel`, `BiotSavartVelocity`, `BiotSavartCirculation` after the field certificate
- [x] Registry: 116 declarations under existing `SST_T015`; no exclusions needed
- [x] Ledger [`Integration/RC8_Story8.md`](../../../Integration/RC8_Story8.md)
- [x] Focused build and full `lake build` PASS
- [x] Full certify with `LEAN_NUM_THREADS=4` (PASS)

## Trace

| Item | Value |
|---|---|
| Story plan | `.cursor/plans/epic_rc8/story8_rc8_biot_savart.plan.md` |
| Ledger | `Integration/RC8_Story8.md` |
| Modules | `SST/FiniteCore/NewtonianKernel.lean`, `SST/FiniteCore/BiotSavartVelocity.lean`, `SST/FiniteCore/BiotSavartCirculation.lean` |
| Registry family | `SST_T015` (extended; no new ID; related `SST_T036` added) |
| Commit | none (owner: no commit this turn) |
| Certify | PASS · report SHA-256 `9852a3cf78dfdd9f582a430d276f06a39c8a03b017b3daeea12a254f9df27b7f` · `LEAN_NUM_THREADS=4` · `.lake/release-runs/rc8-story8-biot-savart-20261216/windows/` |
