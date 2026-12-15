# Route B / T053 proof obligations (v0.3.1-RC3; carried unchanged into RC4)

Scientific status: **EXPLORATORY / NOT CERTIFIED**. The RC4 T012 Hopf tranche
does not touch Route B. The RC3 and RC4 exporters read the same rows below. Status values: `PASS`, `FAIL`,
`PARTIAL`, `BLOCKED`, `UNRESOLVED`, `NOT_RUN`.

Do not mark complete because an interface or docstring exists.

| ID | Obligation | Family | Status | Notes |
|---|---|---|---|---|
| RB-T038-K | Separate kernels, multipliers, realizations; curved kernel→multiplier open | T038 | PARTIAL | Planar SL↔multiplier, Yukawa at zero screening, and exact constant-density spherical Laplace trace with polar cap error are proved. Higher spherical modes and general curved operators remain open. |
| RB-T039-L | Log-det / perm covariance beyond diagonal where Mathlib allows | T039 | PARTIAL | General det/log-det identities and full characteristic-polynomial covariance under a shared invertible basis change are proved in the finite model. Continuum relative R–T spectral theory remains open. |
| RB-T040-S | Common-leading infinite-series cancellation | T040 | PASS | With separately summable remainders and the same nonsummable scale, pair summability holds exactly when the leading coefficients agree. The harmonic scale gives a concrete witness. Curved spectral realisation remains open. |
| RB-T041-T | Explicit Tendsto; connect relative symbol to T038 multipliers | T041 | PASS | Tendsto r²q→-μ²/2 + log(Yukawa/Laplace) PASS; curved transfer UNRESOLVED |
| RB-T042-N | Exclude all constant-coeff linear laws; F_M/M → 0; curved normalizer open | T042 | PASS | not_const_linear + F_M/M→0 PASS; curved-boundary normalizer UNRESOLVED |
| RB-T043-K | B001 k=(ℓ−1)(ℓ+2); volume integrals; ∫sin²/cos² equipartition | T043 | PASS | Restored in RC2 SoftSectorCoefficient |
| RB-T044-D | Four derivatives and simultaneous interval propagation | T044 | PASS | Signed C and ΔF, uncertain L and M with strictly positive lower bounds. |
| RB-T045-C | Typed contracts and four executable branch audits | T045 | PASS | Geometry supplies L, B001 supplies C, B004 supplies ΔF and N_RT. Indexed disjointness justifies sum decomposition. |
| RB-UC-1 | Concrete unit-circle BSFilament X=(cos,sin,0) + T023 apply | T023 | PASS | UnitCircleFilament.lean |
| RB-UC-2 | Exact chord-cutoff E_norm identity 0<a<2 | T023 | PASS | Lean: `unitCircle_normalizedEnergy_eq_exact` |
| RB-UC-3 | Unit-circle expansion through a² | T023 | PASS | Exact integral, local logarithmic slope and explicit O(a⁴) bound. Cartesian quadrature is separate numerical evidence. |
| RB-A008-F | Native A008 framing SL=m−6; Tw/Wr/SL benchmarks as numerical evidence | T036 | PARTIAL | Lean `slNative` + injectivity PASS; Tw/Wr numerical remain Workbench evidence |
| RB-A008-R | Analytic reach candidate ~0.140385 R0 on B0∈[0.150,0.156] | T036 | UNRESOLVED | Candidate only; not Lean evidence |
| RB-A008-X | Analytic centerline and sampled geometry | T036 | PARTIAL | Exact derivative/speed and conditional edge error proved. Vertex match is numerical. Reach and embedding are open. |
| RB-T025-H | Assumed cavity normalization vs proved χE≠2π under hyps | T025 | PASS | Named `chiCavitation`/`chiTotal`; not Euler-derived |
| RB-T033-P | Provenance vocabulary + non-positive `c` rejection; IPV unreachable | T033 | PARTIAL | Lean enums + rejects PASS; Γ/v/E still missing |
| RB-T053-L | General affine-lattice selection | T053 | PASS | Necessary and sufficient strict selection, exactly two midpoint minimizers, interval selection and full translation covariance. |
| RB-T047-F | Frame curvature, Jacobian and connection covariance | T047 | PASS | The connection shift is derived by differentiating orthonormal vector fields. |
| RB-T049-A | Restricted divergence and flux | T049 | PARTIAL | Cartesian curl divergence and zero closed-box flux verified. Global closedness and axis regularity are open. |
| RB-T053-G | Triple Gear mechanical→Euler locking bridge | T053 | UNRESOLVED | No α fitting |

Future Workbench-only corrections (not implemented in RC2): Closure v0.1.2 frame/twist_sector issues; A008 package changes.
