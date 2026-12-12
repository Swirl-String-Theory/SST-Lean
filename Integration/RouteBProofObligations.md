# Route B / T053 proof obligations (v0.3.1-RC2)

Scientific status: **EXPLORATORY / NOT CERTIFIED**. Status values: `PASS`, `FAIL`,
`PARTIAL`, `BLOCKED`, `UNRESOLVED`, `NOT_RUN`.

Do not mark complete because an interface or docstring exists.

| ID | Obligation | Family | Status | Notes |
|---|---|---|---|---|
| RB-T038-K | Separate kernels, multipliers, realizations; curved kernel→multiplier open | T038 | PARTIAL | Planar SL↔multiplier + Yukawa@0 PASS; curved kernel→multiplier UNRESOLVED |
| RB-T039-L | Log-det / perm covariance beyond diagonal where Mathlib allows | T039 | PARTIAL | General det/log-det + conjugacy det PASS; continuum R–T UNRESOLVED |
| RB-T040-S | Infinite-series pair subtraction under common leading + summable remainder | T040 | PARTIAL | Summable remainder series PASS; continuum identification UNRESOLVED |
| RB-T041-T | Explicit Tendsto; connect relative symbol to T038 multipliers | T041 | PASS | Tendsto r²q→-μ²/2 + log(Yukawa/Laplace) PASS; curved transfer UNRESOLVED |
| RB-T042-N | Exclude all constant-coeff linear laws; F_M/M → 0; curved normalizer open | T042 | PASS | not_const_linear + F_M/M→0 PASS; curved-boundary normalizer UNRESOLVED |
| RB-T043-K | B001 k=(ℓ−1)(ℓ+2); volume integrals; ∫sin²/cos² equipartition | T043 | PASS | Restored in RC2 SoftSectorCoefficient |
| RB-T044-D | HasDerivAt(C,L,ΔF,M); full RigorousBudgetInputs intervals | T044 | PASS | Four HasDerivAt + RigorousBudgetInputs |
| RB-T045-C | Typed contracts; use rt.normalizer; four executable dep audits | T045 | PASS | normalizer used; IndependentFineStructure* JSON |
| RB-UC-1 | Concrete unit-circle BSFilament X=(cos,sin,0) + T023 apply | T023 | PASS | UnitCircleFilament.lean |
| RB-UC-2 | Exact chord-cutoff E_norm identity 0<a<2 | T023 | UNRESOLVED | Closed-form def + Python; integral open |
| RB-UC-3 | Asymptotic E_norm through a² + O(a⁴) remainder | T023 | PARTIAL | Truncation + Tendsto; O(a⁴) open |
| RB-A008-F | Native A008 framing SL=m−6; Tw/Wr/SL benchmarks as numerical evidence | T036 | PARTIAL | Lean `slNative` + injectivity PASS; Tw/Wr numerical remain Workbench evidence |
| RB-A008-R | Analytic reach candidate ~0.140385 R0 on B0∈[0.150,0.156] | T036 | UNRESOLVED | Candidate only; not Lean evidence |
| RB-A008-X | Analytic X_b centerline periodicity + speed bound for `|b|<1` | T036 | PARTIAL | Lean `rubanCenterline_*` PASS; embeddedness/frame orthogonality UNRESOLVED |
| RB-T025-H | Assumed cavity normalization vs proved χE≠2π under hyps | T025 | PASS | Named `chiCavitation`/`chiTotal`; not Euler-derived |
| RB-T033-P | Provenance vocabulary + non-positive `c` rejection; IPV unreachable | T033 | PARTIAL | Lean enums + rejects PASS; Γ/v/E still missing |
| RB-T053-L | General lattice q0+dZ; Z and 3Z nine criteria; Triple Gear open | T053 | PASS | Lattice math PASS; Triple Gear / physical nine UNRESOLVED |
| RB-T047-F | Frame curvature co-rotation + Jacobian + A+k_tw invariance | T047 | PASS | Lean PASS; Workbench Closure issue external |
| RB-T049-A | Axis regularity / off-axis closedness ≠ global smoothness | T049 | PARTIAL | Obligations recorded; no new Model C |
| RB-T047-C | Frame rotation transforms (k1,k2) and A_new=A+χ′; A+k_tw invariant | T047 | UNRESOLVED | Closure v0.1.2 issue external |
| RB-T049-A | Axis regularity / closed forms under stated hypotheses | T049 | UNRESOLVED | No Model C implementation |
| RB-T053-L | General lattice q∈q0+dℤ; nine on ℤ and 3ℤ; label covariance | T053 | UNRESOLVED | Partial under T046 today |
| RB-T053-G | Triple Gear mechanical→Euler locking bridge | T053 | UNRESOLVED | No α fitting |

Future Workbench-only corrections (not implemented in RC2): Closure v0.1.2 frame/twist_sector issues; A008 package changes.
