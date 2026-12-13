# Formal integrity remediation ledger (v0.3.1)

**Status:** Durable ledger imported from the original independent-review Stage 4
requirements of the SST-Lean v0.3.1 Route B brief, plus mandatory amendment F.
Do **not** replace this document with a weaker paraphrased checklist.

Scientific status of the library remains **EXPLORATORY / NOT CERTIFIED** until
independent physical obligations are discharged. G7 remains `NOT_RUN` until an
external reviewer completes the packet.

---

## Original Stage 4 findings (verbatim remediation requirements)

Address all findings from the independent static audit / Stage 4 brief:

1. Registry and certification synchronization through T052.
2. Concrete unit-circle `BSFilament` witness.
3. Exact circle Biot–Savart normalization benchmark.
4. Separate aliases, definitions and substantive theorems.
5. Explicit HollowCoreNoGo assumptions.
6. Mathematically meaningful Ruban seed-to-filament obligations.
7. Separation of T033 interval theorems from provenance.
8. Review T011–T016 and other important abstract structures for non-vacuity.
9. Bidirectional registry coverage; unsafe declaration audit; Windows and Linux
   reproducibility.

Use `KERNEL_CHECKED` only when actual certification evidence exists.
Preserve unresolved entries without counting them as proved results.

---

## Amendment F — additional mandatory requirements

Require:

- `KERNEL_CHECKED` separate from Canon fidelity, theorem kind, non-vacuity and
  empirical status.
- Complete T011–T016 statement and proof review.
- Concrete witnesses or explicit unresolved witness obligations.
- Positive physical conversion speed `c` in T033.
- Meaningful Ruban polygon-to-smooth-filament relationships.
- Bidirectional registry coverage.
- Working-directory-independent certification.
- Clean source, certification and numerical evidence bundles.
- Windows and Linux certification entrypoints.
- Actual CI workflow inclusion.
- Separate counts for substantive proofs, identities, aliases and unresolved
  obligations.

Correct the unit-circle asymptotic benchmark:

```text
E_norm(a) = [log(4/a) - 2 + 3*a²/16 + O(a⁴)]/(4*pi).
```

Verify the exact normalization against T023.

---

## Current cumulative acceptance

The RC3 exporter evaluates every requirement ID below from the final source certificate, local review and archived execution evidence. Historical RC2 reports remain in the certification evidence archive. The generated JSON ledger is the authoritative per-run acceptance record.

The RC4 exporter (`Verification/export_rc4.py`) evaluates the same requirement IDs and statuses. The rows below are the RC3 record. RC4 changes none of their statuses. RC4 T012 progress is recorded separately in the next section and does not add qualification requirement IDs.

| ID | Requirement | RC3 scope | Evidence or open condition |
|---|---|---|---|
| F1 | T001–T053 registry and environment | PASS | See the final RC3 kernel/coverage report |
| F2 | Unit-circle BSFilament witness and T023 application | PASS | Explicit fixture and log-coefficient limit |
| F3 | Exact circle integral, logarithmic slope and quartic remainder | PASS | Lean and independent numerical quadrature are separate |
| F4 | Explicit declaration kinds | PASS | Unreviewed declarations remain UNCLASSIFIED |
| F5 | Explicit hollow-core assumptions | PASS | Conditional model scope; Euler realisation remains open |
| F6 | Ruban polygon to smooth geometry | PARTIAL | Proved derivative and conditional edge error; numerical vertex match. Certified match, reach and embedding open |
| F7 | T033 interval and provenance separation | PASS | No independent mass provenance claim |
| F8 | Declaration-level T011–T016 proof review | PASS | Local review with witness limits; G7 is separate |
| F9 | Bidirectional coverage and environment unsafe scan | PASS | Named exclusions checked by module against the Lean inventory |
| F10 | KERNEL_CHECKED separate from proof scope | PASS | Separate report fields |
| F11 | CWD-independent certification | PASS | Python regressions |
| F12 | Three clean archives and verified manifests | PASS | Generated index and verifier |
| F13 | Windows and Linux certification entry points | PASS | Full Windows certificate and Linux Python regressions; hosted jobs not run |
| F14 | CI workflow in SOURCE archive | PASS | Checked against the certificate hash |
| F15 | Separate declaration-kind statistics | PASS | Statistics explicitly retain UNCLASSIFIED |
| T035-GENERAL-HARD-CUTOFF | General continuum derivative estimate at the moving hard cutoff | UNRESOLVED | Circle slope is proved; general continuum derivative estimate remains open |
| RC2-T043 | B001 spectrum, volume, equipartition | PASS | RC2 proofs preserved |
| RC2-T044 | Four derivatives and complete interval propagation | PASS | All four uncertain inputs are included |
| RC2-T045 | Typed contracts, decomposition and separate provenance | PASS | Conditional observable; no physical promotion |
| RC2-T038-42 | Finite and planar operators and spectral laws | PARTIAL | T040 common-leading cancellation proved; curved continuum realisation open |
| RC2-T053 | Affine-lattice twist selection and covariance | PASS | Physical Triple Gear bridge remains open separately |
| RC2-A008 | Native winding convention and read-only A008 | PARTIAL | Label convention proved; geometric linking and reach open |
| RC2-T047 | Differentiable frame connection covariance | PASS | Actual vector-field derivative |
| RC2-T049 | Restricted Cartesian flux and global closedness | PARTIAL | Curl divergence and closed-box flux proved; global axis and manifold obligations open |
| RC2-WB | Workbench trees unchanged | PASS | Before/after SHA-256 snapshots and 310 pinned files |

Statuses use PASS / FAIL / PARTIAL / BLOCKED / UNRESOLVED / NOT_RUN accurately.
Documentation alone never yields PASS.

---

## RC4 T012 Hopf non-vacuity progress (v0.3.1-RC4)

This section records progress under F8 and the Amendment F requirement for
"Concrete witnesses or explicit unresolved witness obligations". F8 keeps its
RC3 status and scope: the local declaration-level review of T011–T016, with G7
separate. RC4 adds a T012 witness review. It does **not** close the general
T012 degree construction, and it does not count the obligations below as
proved. The rows are informational and are not qualification requirement IDs.
[RC4 Hopf review](T012_HopfReview_v0.3.1-rc4.md) · [RC4 baseline](RC4BaselinePreEdit.md)

| RC4 item | Scope | Status | Evidence or open condition |
|---|---|---|---|
| RC4-T012-WITNESS | Degree-zero abstract `GaussDegreeData` inhabitant | PROVED_LOCAL | `GaussDegreeWitness.lean`. Dirac area, `n = 0`. Not a spherical-area witness |
| RC4-T012-HOPF-EXACT | Hopf cores, separation, exact Jacobian, critical set, ±e₀ fibers, signed/unsigned counts, noninjectivity | PROVED_LOCAL | `HopfCore.lean`. Fold singularity type NOT_PROVED |
| RC4-T012-COND-DEGREE | Degree −1 and `gaussLinking = −1` given `GaussDegreeData` | PROVED_LOCAL | Conditional reduction. Existence of data not asserted |
| RC4-T012-FULL-DATA | Full nontrivial Hopf `GaussDegreeData` | UNRESOLVED | Spherical area, sheets, change of area, a.e. count constancy |
| RC4-T012-GLOBAL-DEGREE | Unconditional global integral-degree identity | UNRESOLVED | Numerical ≈ −1 only (resolution-limited) |
| RC4-T012-NUMERICS | Independent Hopf numerical regressions | PASS | `Verification/test_hopf_gauss_map.py`, 9 tests, local run (`rc4-hopf-python.log`) |
| RC4-T012-KERNEL | Kernel replay and axiom audit of the frozen RC4 source | NOT_RUN | Pre-edit baseline replay hit an out-of-memory panic. Final `rc4-t012-hopf-final.json` pending |

`PROVED_LOCAL` means a Lean statement that compiles in the RC4 tree and has
passed this local review. It becomes `KERNEL_CHECKED` only after the final RC4
certificate passes. All RC3 blockers remain in force for RC4, including F6,
the RB/RC2 `PARTIAL` and `UNRESOLVED` rows, T035-GENERAL-HARD-CUTOFF and the
pending G7 review. `RELEASE_QUALIFIED` stays `false`.

