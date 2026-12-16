# RC8 Story 7 · P0 field certificate packaging

**Status:** EXECUTE complete (packaging + adapters)  
**Date:** 2026-12-16  
**Parent:** RC8 epic · Story 6 `KEEP_VERIFIED` / combined-source PASS  
**Registry:** new decls under existing `SST_T036` (no new family)

## Goal

Package the RC7 global finite-core field endpoints into a convenient certificate
with concrete phase hypotheses and thin Cartesian / volume adapters. No
duplicate divergence or curl theory. No Biot–Savart / helicity closure claim.

## Module

`SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean`  
Imported from `SST.lean` immediately after `RubanFiniteCoreCirculation`.

## Endpoints packaged (discharged)

| Bullet | Discharge |
|---|---|
| ContDiff of `rubanFiniteCoreOmegaGlobal` | `RubanFiniteCoreFieldCertificate.omega_contDiff` → `rubanFiniteCoreOmegaGlobal_contDiff` |
| HasCompactSupport | `…omega_hasCompactSupport` |
| Global `div_x = 0` | `…omega_div_x_eq_zero` (via auto `hChiDiv`) |
| Circulation `= Γ` | `…circulation_eq_Gamma` |
| Geometry | field `g : RubanFiniteCoreGeometry` |
| `hChiDiv` | `…hChiDiv` via `rubanFiniteCore_div_p_eq_zero` + `rubanFiniteCore_div_p_eq_param_div` |

Concrete constructors:

- `rubanFiniteCoreFieldCertificate_native`
- `rubanFiniteCoreFieldCertificate_angular`
- `rubanFiniteCoreFieldCertificate_arclength`

## New substantive adapters / lemmas

**Phase `Function.Periodic (deriv χ) (2π)`:**

- `rubanNativePhase_deriv_periodic`
- `rubanAngularWindingPhase_deriv_eq` / `_deriv_periodic`
- `rubanArclengthPhase_hasDerivAt` / `_deriv_eq`
- `rubanArclengthWindingPhase_hasDerivAt` / `_deriv_eq` / `_deriv_periodic`

**Helicity.div transport (time-independent lift):**

- `rubanFiniteCoreTimeIndependentLift`
- `rubanFiniteCoreTimeIndependentLift_differentiableAt`
- `helicity_div_eq_rubanFiniteCore_div_x`
- `helicity_div_eq_rubanFiniteCore_div_x_of_contDiff`
- `RubanFiniteCoreFieldCertificate.omega_helicity_div_eq_zero`

**Named det / polar wrappers:**

- `rubanFiniteCoreVolumeJacobian_eq_fderiv_det` (identity alias of `rubanFiniteCoreJ_eq_fderiv_det`)
- `rubanFiniteCoreCrossSectionIntegrand_polarJacobian` (documents Jacobian factor `r`)

## Deferred / open (not P0 blockers)

| Item | Status |
|---|---|
| Weak IBP against arbitrary compactly supported test functions | Status note only: `rubanFiniteCoreFieldCertificateIBPNote` |
| Full tube-volume measure pushforward `∫ f(Φ) \|J\|` | Det identity packaged; measure CoV not proved |
| Whole-space Biot–Savart / curl recovery | Story 8+ |
| Helicity total / SelfRealization | Story 9+ |

## Integrity constraints observed

- No `sorry` / `admit` / custom axioms
- No new theorem family allocation
- No git commit/push in this story turn
- Series pointers unchanged

## Verification

| Check | Result |
|---|---|
| Focused `lake env lean …FieldCertificate.lean` | PASS |
| Full `lake build` SST | PASS (3136 jobs) |
| Certify evidence dir | `.lake/release-runs/rc8-story7-p0-20261216/windows/` |
| Certify `execution_status` | `PASS` (with `LEAN_NUM_THREADS=4`) |
| Certificate report SHA-256 | `f9704c1820a940710b3f98038f8e19f188d7349c360d0dcff25ae243908f595e` |
| G0 registry | PASS · 59 IDs · 1491 declarations |
| G2 kernel | PASS · 100 modules (includes FieldCertificate) |
| G3/G4 audit | PASS · 1491 registered · UNCLASSIFIED 0 · substantive_proofs 938 |
| G6 regressions | PASS · 161 tests |
| G7–G9 | `NOT_RUN` |

Note: a first certify attempt without `LEAN_NUM_THREADS=4` failed reading a Mathlib `.olean.private` during leanchecker; retry with `LEAN_NUM_THREADS=4` passed (known host flake).
