# SST-Lean validation

## Penrose–Moussouris–Alves E6

The E6 research checks cover operational radar and independent rod calibration,
conformal and Jacobi geometry, local ray reduction, the twistor Hermitian form,
finite latent probabilities and massive Lorentz kinematics. All 12 E6 test
groups and 43 E1–E5 regression groups passed. Four E6 research modules built
with warnings treated as errors and passed kernel replay. The transitive
axiom audit covered 52 declarations and found only `propext`,
`Classical.choice` and `Quot.sound`. The scoped EG6 gate passed.

Production certification of the final E6 checkout passed G0–G6 under the
pinned Windows toolchain with 94 theorem families, 2,556 audited declarations,
159 kernel-replayed modules and 237 passing regressions. G5 audit execution
passed and physical closure remains `UNRESOLVED`. Production G7–G9 were
`NOT_RUN`. The Poincaré continuum lane P06-S12 is `DEFERRED` pending measure
normalization and stationary-phase proofs.

[EG6 evidence](.cursor/plans/SST-Lean_Penrose-Moussouris-Alves_EPIC_v0.1.0/evidence/EG6_VALIDATION.md) ·
[Production certificate](.lake/certification/penrose-eg6/CERTIFICATE-final.json)

## Constructive Euler Story 01 - Final G0–G6 certification

Windows certification of the Story 01 witness and ring-benchmark tranche
passed. The run covered 94 families, 2,556 audited declarations, 159
kernel-replayed modules and 237/237 Python tests. The constructive Euler
boundary gate axiom-checked 13 endpoints and separately replayed
`Verification.RubanPressureResidual` with `Verification.ConstructiveEulerWitness`.
G5 audit execution passed. Physical closure remains UNRESOLVED. G7–G9 were
NOT_RUN.

[Certificate](.lake/certification/euler-story01-final/CERTIFICATE.json) ·
[Witness ledger](Integration/T064_CONSTRUCTIVE_EULER_WITNESSES.md) ·
[Story plan](.cursor/plans/epic_constructive_euler_equilibrium/✅story01_witness_and_ring_benchmark.plan.md)

## Constructive Euler Story 01 - Thin-ring reference cross-check

The Windows certification passed with 430 matching source hashes, 159
kernel-replayed modules, 2,556 audited declarations and 234/234 Python tests.
G5 audit execution passed. Physical closure remains UNRESOLVED. G7–G9 were
NOT_RUN.

The separate thin-ring cross-check passed under its finer ladder and pinned
independent contour reference. A second execution reproduced the evidence
exactly, and the runner rejected modified reference bytes. The original
RING_BENCHMARK_GATE remains INCONCLUSIVE.

[Certificate](.lake/certification/euler-ring-reference-crosscheck/CERTIFICATE.json) |
[Cross-check evidence](Integration/FraenkelNorburyRingReferenceCrossCheck_Evidence.json)

## Constructive Euler Story 01 - Independent ring volume audit

The Windows certification of the original volume-audit snapshot passed. It
covered 428 matching LF-normalized source hashes, 159 kernel-replayed modules,
2,556 audited declarations and 234/234 Python tests. G5 audit execution passed
with physical closure UNRESOLVED. G7–G9 were NOT_RUN. The volume and
interface audit reported RING_BENCHMARK_GATE = INCONCLUSIVE.

[Certificate](.lake/certification/euler-ring-volume-retry/CERTIFICATE.json) |
[Volume and control results](Integration/FRAENKEL_NORBURY_RING_VOLUME_AUDIT.md)

## Constructive Euler Story 01 - Ring prequalification

Windows certification passed with 425 matching source hashes, 159 kernel-replayed
modules, 2,556 audited declarations and 230/230 Python tests. G5 audit
execution passed with physical closure UNRESOLVED. G7-G9 were NOT_RUN.

The CPU FP64 prequalification covered six ring cases and an independent rerun
reproduced the numerical output exactly except elapsed time. The complete
RING_BENCHMARK_GATE remains NOT_RUN.

[Certificate](.lake/certification/euler-ring-prequalification/CERTIFICATE.json) |
[Results and external comparison](Integration/FRAENKEL_NORBURY_RING_PREQUALIFICATION.md)

## Project audit Story 01 - Evidence baseline on `ff8035b5`

Windows certification passed on the updated T036 registry. The 94 families,
2,556 declarations, 159 kernel-replayed modules and 227/227 regressions were
checked. All 421 LF-normalized source hashes match. G5 audit execution passed
and physical closure remains UNRESOLVED. G7-G9 were NOT_RUN. The first
kernel replay was stopped under memory pressure. The passing run used
`LEAN_NUM_THREADS=2`.

[Certificate](.lake/certification/projectaudit-story01-two-threads/CERTIFICATE.json) |
[App_07 evidence contract](Integration/APP07_SST_LEAN_EVIDENCE_CONTRACT.md)

## Extended SST Epic Story 08 · Particle families (`SST_T096`, `SST_T097`)

Online Windows certification passed G0–G6 on the staged source snapshot.
The run covered 94 families, 2,556 registered declarations, 159
kernel-replayed modules and 227/227 Python tests. All 421 normalized
source fingerprints matched. G7–G9 were NOT_RUN. The physical dressing,
carrier assignments and empirical applicability remain open.

[Certificate](.lake/certification/extended-story08-windows/CERTIFICATE.json) ·
[T096 ledger](Integration/T096_TORUS_KNOT_CLASSIFICATION.md) ·
[T097 ledger](Integration/T097_PARTICLE_MASS_CHARGE_SPECTRUM.md) ·
[Archived epic](.cursor/plans/✅done/✅epic_extended_sst_t082_t097/✅epic.plan.md)


## Extended SST Epic Story 07 · Entanglement and Bell bounds (`SST_T094`, `SST_T095`)

Online Windows certification passed G0–G6 on the staged source snapshot.
The run covered 92 families, 2,517 registered declarations, 156
kernel-replayed modules and 223/223 Python tests. The snapshot retained
the original bytes of the historical release and Ruban fixtures. G7–G9
were NOT_RUN. The SST-77 physical measurement interface remains open.

[Certificate](.lake/certification/extended-story07-windows/CERTIFICATE.json) ·
[T094 ledger](Integration/T094_BIPARTITE_ENTANGLEMENT.md) ·
[T095 ledger](Integration/T095_BELL_TSIRELSON_NOSIGNALLING.md)


## Extended SST Epic Story 06 · Quantum mechanics (`SST_T092`, `SST_T093`)

Online Windows certification passed G0–G6 with 90 theorem families,
2,483 registered declarations and 153 kernel-replayed modules. The
four targeted Python checks passed and the full G6 regression suite
passed. G7–G9 were NOT_RUN. The effective bridge and bounded local Bohm
limit leave the microscopic derivation and convergence of evolving
solutions open.

[Certificate](.lake/certification/extended-story06-windows/CERTIFICATE.json) ·
[T092 ledger](Integration/T092_HILBERT_BORN_RULE.md) ·
[T093 ledger](Integration/T093_UNITARY_EVOLUTION_CLASSICAL_LIMIT.md)


## Extended SST Epic Story 05 · Berry holonomy and toroidal eigenmodes (`SST_T090`, `SST_T091`)

T090 proves the local Berry connection and curvature, integer-turn invariance of
closed-loop holonomy, material circulation and gauge guards, and the normalized
spin-half latitude phase with the T075 equatorial central element. T091 proves
Bishop reference-frame holonomy invariance, the flat-torus mode spectrum and
cyclic characters, the high-mode dispersion law, the small-gap inverse-cubic
zeta limit and phase/basis invariance of complex overlap.

Online Windows certification exited 0 with G0–G6 PASS. The run covered 88
theorem families, 2,442 declarations, 150 kernel-replayed modules and 215/215
Python tests. G0 verified the 3 pinned sources, 66 Canon locators, 48 constant
locators and 7 Workbench locators. G3/G4 used the existing allowlist with
complete public-theorem coverage. G7–G9 were NOT_RUN. The physical gauge-sector
derivation and Workbench parity remain open.

[Certificate](.lake/certification/extended-story05-windows/CERTIFICATE.json) ·
[T090 ledger](Integration/T090_BERRY_HOLONOMY.md) ·
[T091 ledger](Integration/T091_TOROIDAL_EIGENMODES.md)


## Euler vortex literature branch integration

Merge commit `116cb383` integrates the literature branch tip `9d367c2d`.
The production baseline already contained the literature proofs and registry
entries. G6 now also compiles `SolerDyadic`, `ThreeVortexCollapse` and
`DraftTubeBenchmark` with `-DwarningAsError=true`.

Online Windows certification exited 0 with G0–G6 PASS, 86 registered theorem
families, 2,388 audited declarations, 147 kernel-replayed modules and 212/212
Python tests. G7–G9 were NOT_RUN.
[Certificate](.lake/certification/euler-vortex-literature-reconciled/CERTIFICATE.json)


## Extended SST Epic Story 04 · Propagating radiation excitations, dispersion regimes, causal cone & stress–energy–momentum (`SST_T088`, `SST_T089`)

Production Wave-2 Story 04 formalizing Canon `L_rad` and the Normalization No-Go
Theorem (`eq:rad_normalization_invariance_v0832`), exact 3D plane-wave
Klein–Gordon/d'Alembert and outgoing spherical-wave PDE solutions, effective
Maxwell–Faraday identities and Material–Link Sector Separation, `A044` GRB IR
dispersion vs. Kelvin bending-wave obstruction, and backward light-cone finite
propagation speed (`SST_T088`), plus symmetric scalar-wave `T^{μν}` conservation
and dominant energy condition, Maxwell stress tensor `σ_{ij}` (`Tr(σ) = -u_EM`,
directed/isotropic radiation pressure), and pointwise & 3D box EM momentum
balance directly on `T073` `MaxwellFieldsOn` (`SST_T089`).

- **Lean modules & ledgers (zero warnings, zero `sorry`, clean axioms).**
  - [SST/Radiation/WavePropagation.lean](SST/Radiation/WavePropagation.lean) (`SST_T088`)
  - [SST/Radiation/DispersionCausalCone.lean](SST/Radiation/DispersionCausalCone.lean) (`SST_T088`)
  - [SST/Radiation/StressEnergyMomentum.lean](SST/Radiation/StressEnergyMomentum.lean) (`SST_T089`)
  - [Integration/T088_RADIATION_WAVE_DISPERSION.md](Integration/T088_RADIATION_WAVE_DISPERSION.md) · [Integration/T089_STRESS_ENERGY_MOMENTUM.md](Integration/T089_STRESS_ENERGY_MOMENTUM.md)
  - [Verification/test_extended_radiation.py](Verification/test_extended_radiation.py) (4 FP64 numerical checks: `L_rad`/`c_γ²` normalization invariance, `A044` finite-difference vs. exact group velocity and subluminality, Kelvin IR phase-speed vanishing, Maxwell stress trace `-u_EM` & plane-wave pressure).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/extended-story04-windows/CERTIFICATE.json --evidence-dir .lake/certification/extended-story04-windows`
  exited `0`: G0 (`86` theorem IDs, `2388` declarations; online verified `3` pinned files, `66` Canon locators, `48` constant locators, `7` Workbench locators), G1 (`48` checked inventory entries), G2 (`147` replayed kernel modules), G3/G4 (`2388` audited declarations, allowlisted axioms only, 0 new exclusions), G5 (all 5 dependency audits `PASS`), G6 (`BoundarySmoke.lean` + **212/212** Python tests in `17.254s`).
- **Unexecuted gates.** G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`. First-principles derivation of `c_γ = c`, absolute `ρ_eff`, and Maxwell couplings `ε₀, μ₀` remains `UNRESOLVED` and scientific status remains `EXPLORATORY_NOT_CERTIFIED` (`RELEASE_QUALIFIED = false`).

[T088 ledger](Integration/T088_RADIATION_WAVE_DISPERSION.md) ·
[T089 ledger](Integration/T089_STRESS_ENERGY_MOMENTUM.md) ·
[Certificate](.lake/certification/extended-story04-windows/CERTIFICATE.json)

## Extended SST Epic Story 03 · Swirl-density / clock-gradient gravity, SST-73 No-Monopole theorem, Newtonian limit & UFF/WEP MICROSCOPE audit (`SST_T086`, `SST_T087`)

Production Wave-2 Story 03 formalizing weak-field swirl-gradient / clock-potential
Poisson gravity, the exact 3D Newton Shell Theorem, the SST-73 Pressure-Equivalence
Lemma and whole-space IBP No-Monopole / No-Dipole theorem, triadic `1/r³`
swirl-pressure separation with Canon `δp ≠ δρ_E` guard, and the weak-field
Newtonian limit of the `T085` optical action (`SST_T086`), plus UFF/WEP (`K = 1`),
`T069` `K`-ratio Eötvös MICROSCOPE `3σ` falsifier, Canon `G_swirl` / `tan² φ_G = 1`
anti-circularity, and Euler/Archimedes buoyancy UFF obstruction (`SST_T087`).

- **Lean modules & ledgers (zero warnings, zero `sorry`, clean axioms).**
  - [SST/Gravity/SwirlGradientPotential.lean](SST/Gravity/SwirlGradientPotential.lean) (`SST_T086`)
  - [SST/Gravity/NewtonianLimit.lean](SST/Gravity/NewtonianLimit.lean) (`SST_T086`)
  - [SST/Gravity/EquivalencePrinciple.lean](SST/Gravity/EquivalencePrinciple.lean) (`SST_T087`)
  - [Integration/T086_SWIRL_GRAVITY_NEWTONIAN.md](Integration/T086_SWIRL_GRAVITY_NEWTONIAN.md) · [Integration/T087_EQUIVALENCE_PRINCIPLE_GRAVITY_AUDIT.md](Integration/T087_EQUIVALENCE_PRINCIPLE_GRAVITY_AUDIT.md)
  - [Verification/test_extended_gravity.py](Verification/test_extended_gravity.py) (4 FP64 numerical checks: Newton shell Simpson quadrature exterior/interior, SST-73 compact Gaussian stress monopole/dipole cancellation, optical Lagrangian PN remainder bound, MICROSCOPE `K = 2` rejection & `G_swirl` identity).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/extended-story03-windows/CERTIFICATE.json --evidence-dir .lake/certification/extended-story03-windows`
  exited `0`: G0 (`84` theorem IDs, `2355` declarations; online verified `3` pinned files, `66` Canon locators, `48` constant locators, `7` Workbench locators), G1 (`48` checked inventory entries), G2 (`144` replayed kernel modules), G3/G4 (`2355` audited declarations, allowlisted axioms only, 0 new exclusions), G5 (all 5 dependency audits `PASS`), G6 (`BoundarySmoke.lean` + **208/208** Python tests in `37.642s`).
- **Unexecuted gates.** G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`. First-principles derivation of a positive gravitational monopole source, universal `K = 1`, and non-circular `G` remains `UNRESOLVED` and scientific status remains `EXPLORATORY_NOT_CERTIFIED` (`RELEASE_QUALIFIED = false`).

[T086 ledger](Integration/T086_SWIRL_GRAVITY_NEWTONIAN.md) ·
[T087 ledger](Integration/T087_EQUIVALENCE_PRINCIPLE_GRAVITY_AUDIT.md) ·
[Certificate](.lake/certification/extended-story03-windows/CERTIFICATE.json)

## Extended SST Epic Story 02 · Full 3+1 Lorentz group `O(1,3)` / `SO⁺(1,3)`, worldline proper time, PPN light deflection, Shapiro delay & Cassini falsifier (`SST_T084`, `SST_T085`)

Production Wave-1 Story 02 extending `SST_T081` to the full `3+1` Lorentz group,
general 3D boosts with Thomas–Wigner non-commutativity, operational vortex-atom
radar monometricity, `C¹` timelike worldline proper time with strict Twin
Inequality (`SST_T084`), plus Einstein–Æther `c₁₃ = 0`, Canon Bernoulli–Swirl-Clock
optical locking, exact PPN light deflection & Shapiro time-delay integrals, and
the Cassini `3σ` PPN falsifier (`SST_T085`).

- **Lean modules & ledgers (zero warnings, zero `sorry`, clean axioms).**
  - [SST/Relativity/LorentzGroup.lean](SST/Relativity/LorentzGroup.lean) (`SST_T084`)
  - [SST/Relativity/WorldlineProperTime.lean](SST/Relativity/WorldlineProperTime.lean) (`SST_T084`)
  - [SST/Relativity/OpticalMetricPPN.lean](SST/Relativity/OpticalMetricPPN.lean) (`SST_T085`)
  - [Integration/T084_LORENTZ_PROPER_TIME.md](Integration/T084_LORENTZ_PROPER_TIME.md) · [Integration/T085_OPTICAL_METRIC_DEFLECTION_SHAPIRO.md](Integration/T085_OPTICAL_METRIC_DEFLECTION_SHAPIRO.md)
  - [Verification/test_extended_relativity.py](Verification/test_extended_relativity.py) (4 FP64 numerical checks: 3D boost inverse & Thomas–Wigner non-commutativity, Bernoulli–Swirl-Clock quartic locking bound, Simpson quadrature for PPN light deflection & Shapiro delay, Cassini `γ_PPN = 0` rejection).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/extended-story02-windows/CERTIFICATE.json --evidence-dir .lake/certification/extended-story02-windows`
  exited `0`: G0 (`82` theorem IDs, `2323` declarations; online verified `3` pinned files, `66` Canon locators, `48` constant locators, `7` Workbench locators), G1 (`48` checked inventory entries), G2 (`141` replayed kernel modules), G3/G4 (`2323` audited declarations, allowlisted axioms only, 0 new exclusions), G5 (all 5 dependency audits `PASS`), G6 (`BoundarySmoke.lean` + **204/204** Python tests in `36.131s`).
- **Unexecuted gates.** G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`. First-principles derivation of universal monometricity and `γ_PPN = 1` remains `UNRESOLVED` and scientific status remains `EXPLORATORY_NOT_CERTIFIED` (`RELEASE_QUALIFIED = false`).

[T084 ledger](Integration/T084_LORENTZ_PROPER_TIME.md) ·
[T085 ledger](Integration/T085_OPTICAL_METRIC_DEFLECTION_SHAPIRO.md) ·
[Certificate](.lake/certification/extended-story02-windows/CERTIFICATE.json)

## Extended SST Epic Story 01 · Symplectic structure, action–phase mass shell, Kirchhoff point vortices & 3D KKS Helicity Casimir (`SST_T082`, `SST_T083`)

Production Wave-1 Story 01 formalizing finite-dimensional canonical symplectic
mechanics, the Canon v0.8.36 action–phase mass-shell Hamiltonian, 2D Kirchhoff–Routh
point-vortex dynamics (`SST_T082`), and 3D continuum incompressible vortex
Lie–Poisson / KKS symplectic reduction with exact Helicity Casimir invariance
(`SST_T083`).

- **Lean modules & ledgers (zero warnings, zero `sorry`, clean axioms).**
  - [SST/Symplectic/CanonicalPoisson.lean](SST/Symplectic/CanonicalPoisson.lean) (`SST_T082`)
  - [SST/Symplectic/PointVortexHamiltonian.lean](SST/Symplectic/PointVortexHamiltonian.lean) (`SST_T082`)
  - [SST/Symplectic/VortexLiePoisson.lean](SST/Symplectic/VortexLiePoisson.lean) (`SST_T083`)
  - [Integration/T082_SYMPLECTIC_POISSON.md](Integration/T082_SYMPLECTIC_POISSON.md) · [Integration/T083_VORTEX_LIE_POISSON_KKS.md](Integration/T083_VORTEX_LIE_POISSON_KKS.md)
  - [Verification/test_extended_symplectic.py](Verification/test_extended_symplectic.py) (4 FP64 numerical checks: `Sp(2n)` inverse/det, fixed-`P` vs. fixed-`V` mass-shell rate, 3-vortex RK4 `E(2)` conservation of `H, Q, P, L`, Chronos–Kelvin invariance).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/extended-story01-windows/CERTIFICATE.json --evidence-dir .lake/certification/extended-story01-windows`
  exited `0`: G0 (`80` theorem IDs, `2280` declarations; online verified `3` pinned files, `66` Canon locators, `48` constant locators, `7` Workbench locators), G1 (`48` checked inventory entries), G2 (`138` replayed kernel modules), G3/G4 (`2280` audited declarations, allowlisted axioms only, 8 Lean-generated `SolenoidalField`/`kksQuotientForm` exclusions in `Verification/PublicTheoremExclusions.json`), G5 (all 5 dependency audits `PASS`), G6 (`BoundarySmoke.lean` + **200/200** Python tests in `38.207s`).
- **Unexecuted gates.** G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`. Physical provenance of `ħ` (`D4`) remains `UNRESOLVED` and scientific status remains `EXPLORATORY_NOT_CERTIFIED` (`RELEASE_QUALIFIED = false`).

[T082 ledger](Integration/T082_SYMPLECTIC_POISSON.md) ·
[T083 ledger](Integration/T083_VORTEX_LIE_POISSON_KKS.md) ·
[Certificate](.lake/certification/extended-story01-windows/CERTIFICATE.json)

## Extended SST Epic Story 00 · Governance, owner decision JSON & 46 verified `SST_CANON-v0.8.36` locators

Governance tranche establishing whole-epic authorization for the eight extended
SST research domains (`SST_T082`–`SST_T097` across four dependency waves)
directly in `SST/` without modifying `SST_T001`–`SST_T081` or the pinned Canon
commit/SHA-256 (`38fc8c3e39b2135d388b324b71fc56be491b9818`, LF SHA-256
`b3736bbf0f32d496a3fad282628b8fdd0102e2f115c8bd22f91b424ab7023419`).

- **Decision & governance artifacts.**
  - [Integration/Decisions/EXTENDED_SST_T082_T097_EXECUTE.json](Integration/Decisions/EXTENDED_SST_T082_T097_EXECUTE.json)
  - [Integration/DEFERRED_RESEARCH.md](Integration/DEFERRED_RESEARCH.md) (updates active extended roadmap `SST_T082`–`SST_T097`; keeps Many-Body Vortex Dynamics and Cosmology deferred to `SST_T098+`)
  - [Integration/Decisions/README.md](Integration/Decisions/README.md)
  - [CANON_MAPPING.json](CANON_MAPPING.json) (+46 verified `\label{...}` locators across symplectic, relativity/PPN, gravity, radiation, geometric phase, quantum bridge, entanglement, and particle families; total `66` Canon locators)
  - [Archived epic and Story plans](.cursor/plans/✅done/✅epic_extended_sst_t082_t097/✅epic.plan.md).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/extended-story00-windows/CERTIFICATE.json --evidence-dir .lake/certification/extended-story00-windows`
  exited `0`: G0 (`78` theorem IDs, `2226` declarations; online source content verified `3` pinned files, **`66` Canon locators**, `48` constant locators, and `7` Workbench locators), G1 (`48` checked inventory entries), G2 (`135` replayed kernel modules), G3/G4 (`2226` audited declarations), G5 (all 5 dependency audits `PASS`), G6 (`BoundarySmoke.lean` + **196/196** Python tests in `19.465s`).
- **Unexecuted gates.** G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`. Scientific status remains `EXPLORATORY_NOT_CERTIFIED` (`RELEASE_QUALIFIED = false`).

[Decision](Integration/Decisions/EXTENDED_SST_T082_T097_EXECUTE.json) ·
[Canon mapping](CANON_MAPPING.json) ·
[Certificate](.lake/certification/extended-story00-windows/CERTIFICATE.json)

## Dec 2026 Preprint Story 04 · Yang volumetric maximum-strain resolution gate & `T065` sharpening

Research verification tranche (no new `SST_T…` ID allocated; `SST/`, `SST.lean`,
and `THEOREM_REGISTRY.json` untouched). Sharpens `T065` relative-energy
stability from the full velocity-gradient bound to the symmetric rate-of-strain
norm, proves bounded vorticity alone does not bound strain, and builds a
low-memory volumetric Ruban strain resolution gate informed by Cheng Yang,
*Finite-Time Blow-Up with Bounded Vorticity for the Three-Dimensional
Incompressible Euler Equations* (`arXiv:2612.32830v1`, 20 Dec 2026; pinned PDF
SHA-256 `07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038`).

- **Contract & Lean module (zero warnings, zero `sorry`, clean axioms).**
  - [Verification/YangStrainResolutionContract.md](Verification/YangStrainResolutionContract.md)
    (LF SHA-256 `c796346a56d6fb257188b7bca0067028fe1867bdf18bde73c1a47fc24dc418ad`)
  - [Verification/StrainResolutionGate.lean](Verification/StrainResolutionGate.lean)
    (LF SHA-256 `6a832a6e61739dae0c749f13e9d26d2a2972cddfb9b1057e6eea6fe304cce262`)
  - `lake env lean -DwarningAsError=true Verification/StrainResolutionGate.lean`
    exited `0`. `#print axioms` audit on 23 main declarations confirmed
    `unconvergedStrain_yields_undecided` and
    `unconvergedStrain_not_singularity_proof` use `∅` and the remaining 21 use
    only `{propext, Classical.choice, Quot.sound}`:
    - Symmetric/skew decomposition (`symmetricStrain`, `skewVorticityPart`) with
      `⟪w, A w⟫ = 0`, `⟪w, D w⟫ = ⟪w, S w⟫`, and `‖S‖ ≤ ‖D‖`.
    - `T065` sharpening to symmetric strain
      (`relativeEnergy_le_exp_of_strain`,
      `ruban_relativeEnergy_stability_of_strain`) with gradient-bound recovery
      (`strain_bound_of_gradient_bound`).
    - Yang origin matrix `diag(λ, λ, -2λ)` (Eq. 3.6): trace-free, self-adjoint,
      zero skew/vorticity, exact strain op-norm `2|λ|`, and
      `bounded_vorticity_does_not_bound_strain`.
    - Riccati comparison `Z' ≥ c Z²` (`riccati_blowup_upper_bound`).
    - Formal volumetric gate + non-singularity clause
      (`evaluateVolumetricResolutionGate`,
      `unconvergedStrain_not_singularity_proof`).
- **Volumetric Ruban strain gate (`strain_resolution_gate_qualification=PASS`, 6/6 checks PASS).**
  - [Verification/volumetric_strain_gate.py](Verification/volumetric_strain_gate.py)
    (LF SHA-256 `be037a1c85845611c1490f0e592b7765ec6c0c0f623913c5dca7a7dcac64d069`)
  - [Integration/VolumetricRubanStrainGate_Evidence.json](Integration/VolumetricRubanStrainGate_Evidence.json)
    (LF SHA-256 `cf6b313cb7a02b163527a5ad1925a5fdda49de6431f1eebdfb2ac3e19df7a290`)
  - Taylor–Green analytic control (`N=32`): `ω_max = 2`, `‖S‖_op = 1`,
    `‖S‖_F = √2`, Cardano vs `eigvalsh` max err `8.88e-16`.
  - Yang zero-vorticity origin shells: `Ω(0)=0`, skew Frobenius ≈ `0`,
    `diag` ratio `z/x = -2`, and strain amplifies at fixed `‖ω‖_∞`.
  - Synthetic unconverged-strain ladder → `UNDECIDED_UNCONVERGED_STRAIN`
    (`proves_trefoil_singularity = false`).
  - Embedded-scale Ruban `σ=0.14` on coarse `N∈{16,24,32}` →
    `UNDECIDED_UNCONVERGED_BOTH` (honest under-resolution; not a singularity
    proof).
  - Smooth diffused core `σ=0.55` → `RESOLVED_WITHIN_HORIZON` (explicitly
    non-embedded relative to Story 02 reach).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/dec2026-story04-yang-windows/CERTIFICATE.json --evidence-dir .lake/certification/dec2026-story04-yang-windows`
  exited `0`: G0 (`78` IDs, `2226` decls), G1 (`48` constants), G2 (`135`
  replayed modules), G3/G4 (`2226` audited decls), G5 (all 5 dependency audits
  `PASS`), G6 (`BoundarySmoke.lean` + **196/196** Python tests in `17.845s`,
  including 5 new tests in
  [Verification/test_volumetric_strain_gate.py](Verification/test_volumetric_strain_gate.py),
  LF SHA-256 `66bc40d99498f7f724115a48662ac120036d8a6ef701a5e39b46dca5ec0c42c8`).
- **Epistemic boundary & unexecuted gates.** Unconverged strain under grid
  refinement leaves Ruban core stability undecided and is strictly a resolution
  control, never a proof of a finite-time singularity in the trefoil. Yang's
  construction is axisymmetric swirl-free with data continuous and smooth away
  from the origin (not globally smooth). G7, G8, G9, Linux CI, and GPU runs
  remain `NOT_RUN`.

[Contract](Verification/YangStrainResolutionContract.md) ·
[Lean module](Verification/StrainResolutionGate.lean) ·
[Evidence JSON](Integration/VolumetricRubanStrainGate_Evidence.json) ·
[Certificate](.lake/certification/dec2026-story04-yang-windows/CERTIFICATE.json)

## Dec 2026 Preprint Story 03 · Araya Day & Beenakker conditional Hamiltonian Krein-signature & Floquet stability gate

Research verification tranche (no new `SST_T…` ID allocated; `SST/`, `SST.lean`,
and `THEOREM_REGISTRY.json` untouched). Formalizes conditional Hamiltonian /
symplectic Krein-signature theory and Floquet linear-stability refutation, and
builds a gated parameter-sweep tracker informed by Isidora Araya Day &
C. W. J. Beenakker, *Random-matrix theory of vortex stability in a chaotic
Bose–Einstein condensate* (`arXiv:2612.36945v1`, 22 Dec 2026; pinned PDF
SHA-256 `48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5`).

- **Contract & Lean module (zero warnings, zero `sorry`, clean axioms).**
  - [Verification/KreinFloquetStabilityContract.md](Verification/KreinFloquetStabilityContract.md)
    (LF SHA-256 `a1c2f904130f17436e39e808a989c93f0d64969c5280975598ff869add4ae532`)
  - [Verification/HamiltonianKreinStability.lean](Verification/HamiltonianKreinStability.lean)
    (LF SHA-256 `466ba273715d01f18fb3968327c9f895267f59f202b64218d01be6d9ee883ca1`)
  - `lake env lean -DwarningAsError=true Verification/HamiltonianKreinStability.lean`
    exited `0`. `#print axioms` audit on all 13 main declarations confirmed
    `becPhonon_does_not_transfer_to_euler` uses `∅` and the remaining 12 use
    only subsets of `{propext, Classical.choice, Quot.sound}`:
    - Pseudo-Hermitian Krein orthogonality & zero Krein norm for non-real
      eigenvalues (`pseudoHermitian_krein_orthogonal`,
      `pseudoHermitian_complex_eigenvalue_zero_norm`, Eqs. 2.5–2.6).
    - Real symplectic embedding `Mᵀ J M = J ⇒ M_ℂᴴ (-i J_ℂ) M_ℂ = -i J_ℂ`
      (`realSymplectic_induces_krein`), symplectic Krein orthogonality
      (`symplectic_krein_orthogonal`), and zero Krein norm off `S¹`
      (`symplectic_off_unit_circle_zero_krein_norm`).
    - Formal linear-stability refutation for any `‖μ‖ > 1`
      (`floquet_multiplier_outside_unit_circle_refutes_stability`).
    - Exact `2 × 2` opposite-signature Krein collision (Eqs. 5.1–5.2):
      `krein2x2Ham_isPseudoHermitian`, `krein2x2_real_opposite_signatures`
      (`|E₁ - E₂| > 2‖w‖`), and `krein2x2_collision_complex_pair`
      (`|E₁ - E₂| < 2‖w‖`, `γ > 0`, zero Krein norm, `‖exp(-i T λ₊)‖ > 1`).
    - Conditional KKS/symplectic precondition record
      (`HamiltonianKreinPreconditions.off_unit_circle_zero_krein`) and explicit
      BEC non-transfer clause (`becPhonon_does_not_transfer_to_euler`).
- **Gated Python Krein-Floquet tracker (`tracker_qualification_gate=PASS`, 5/5 checks PASS).**
  - [Verification/krein_floquet_tracker.py](Verification/krein_floquet_tracker.py)
    (LF SHA-256 `95bdbd5827a74c31b76ad574d124f2d9bc91bf12534b7ceffb24ec695a242a65`)
  - [Integration/KreinFloquetTracker_Evidence.json](Integration/KreinFloquetTracker_Evidence.json)
    (LF SHA-256 `25d486b1992e127272d769a9264aa96c49397bf84657f44c38e37c9851b44728`)
  - Upstream Story 01 Lee Kelvin-mode gate verified (`PASS`, `14/14` checks).
  - Opposite-signature `4 × 4` symplectic sweep (`c ∈ [0, 0.30]`, threshold
    `c = 0.15`): flags opposite-signature approach (`angle_gap = 0.2236 → 0.1077`)
    and beyond threshold detects 3 reproducible off-unit-circle points
    (`max |μ| = 1.1046, 1.1746, 1.2967`, `growth_rel_diff ≤ 4.72e-5`,
    `symplectic_defect ≤ 2.80e-14`) → `LINEAR_STABILITY_REFUTED_FOR_ORBIT`.
  - Same-signature avoided-crossing control remains on `S¹` across the entire
    sweep (`ρ_Fl ≤ 9.77e-15`, `ELLIPTIC_WITHIN_SWEPT_WINDOW`).
  - Non-Hamiltonian dissipative control (`symplectic_defect = 0.1536`) is
    strictly blocked (`NOT_HAMILTONIAN_KREIN_BLOCKED`).
  - BEC model algebra reference (`Eq. B12` semicircle integral rel. error
    `4.19e-6`; `Eq. 3.6` `n_a + n_pairs = 1`) is explicitly tagged
    `BEC_MODEL_REFERENCE_NON_TRANSFERABLE` (`transfers_to_incompressible_euler = false`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/dec2026-story03-krein-windows/CERTIFICATE.json --evidence-dir .lake/certification/dec2026-story03-krein-windows`
  exited `0`: G0 (`78` IDs, `2226` decls), G1 (`48` constants), G2 (`135`
  replayed modules), G3/G4 (`2226` audited decls), G5 (all 5 dependency audits
  `PASS`), G6 (`BoundarySmoke.lean` + **191/191** Python tests in `19.638s`,
  including 5 new tests in
  [Verification/test_krein_floquet_tracker.py](Verification/test_krein_floquet_tracker.py),
  LF SHA-256 `b9e4bd5e3b641f83b083a65f471142e2e94ce897b450b1909dfbdb3a3c1341b1`).
- **Epistemic boundary & unexecuted gates.** A reproducible off-unit-circle
  pair refutes linear stability only for that specific periodic orbit; BEC
  phonon channels and `P_unstable = erf(ξ)` do not transfer to incompressible
  3D Euler dynamics. G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`.

[Contract](Verification/KreinFloquetStabilityContract.md) ·
[Lean module](Verification/HamiltonianKreinStability.lean) ·
[Evidence JSON](Integration/KreinFloquetTracker_Evidence.json) ·
[Certificate](.lake/certification/dec2026-story03-krein-windows/CERTIFICATE.json)

## Dec 2026 Preprint Story 02 · Uyar separate normal-tube injectivity certificates for Ruban `T(2,3)` and `T(2,5)`

Research verification tranche (no new `SST_T…` ID allocated; `SST/`, `SST.lean`,
and `THEOREM_REGISTRY.json` untouched). Produces **separate** Lean-kernel and
Python geometric normal-tube injectivity certificates for the Ruban trefoil
`T(2,3)` and Ruban cinquefoil `T(2,5)` (checking both local curvature/Jacobian
and nonlocal far-arc separation with hard overlap rejection), informed by Ali
Uyar, *A linear upper bound for ropelength* (20 Dec 2026; pinned PDF SHA-256
`2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951`). Uyar's
public Lean 4.37.0 repository was **not** independently rebuilt here
(`UYAR_REBUILD = NOT_RUN`).

- **Contract & Lean module (zero warnings, zero `sorry`, clean axioms).**
  - [Verification/UyarRopelengthContract.md](Verification/UyarRopelengthContract.md)
    (LF SHA-256 `dd5039f90b5d1c0515b4b98887687dc15c107c9c184b568c6556ce1758fccef4`)
  - [Verification/RubanCinquefoilTubularCertificate.lean](Verification/RubanCinquefoilTubularCertificate.lean)
    (LF SHA-256 `da34a76e63c426ac9982f9d43c757f67bff9bd95c5a70127c3a7378246cbe21b`)
  - `lake env lean -DwarningAsError=true Verification/RubanCinquefoilTubularCertificate.lean`
    exited `0`. `#print axioms` audit on all 12 main declarations confirmed only
    allowlisted `{propext, Classical.choice, Quot.sound}`:
    - Genuine Federer metric reach for `T(2,5)` at `R₀ = 1, b = 77/500`:
      `T25_reach_ge_certifiedRadius` proves `HasReachAtLeast` at radius `1/20 = 0.05`.
    - Upgraded global normal-tube injectivity `T25_tubularMap_injective_certified`
      on `[0, 2π) × openDisk (1/20)` (doubling the earlier `1/40` bound).
    - Separate records `rubanTrefoilT23Certificate` (reach `0.140385` via
      `rubanReach_ge_certifiedRadius`) and `rubanCinquefoilT25Certificate` (reach `0.05`).
    - Hard overlap rejection (`normalTube_overlap_rejects_embedding`), exact
      analytic reach ceiling & overlap above `b = 77/500 = 0.154` for every
      `T(2, 2k+1)` (`torus_two_odd_overlap_above_b`,
      `torus_two_odd_not_hasReachAtLeast_above_b`), unconditional rejection of
      A047 baseline `a = 21/50 = 0.42` on both `T(2,3)` (`T23_sigma_0p42_rejected_overlap`,
      including `SST.FiniteCore.rubanTubularMap`) and `T(2,5)` (`T25_sigma_0p42_rejected_overlap`),
      and formal Uyar non-promotion boundary
      (`uyarLinearBound_does_not_certify_seed_or_energy_or_twist`).
- **Separate Python normal-tube certificates (`T(2,3)` and `T(2,5)` / `5_1`).**
  - [Verification/ruban_tube_injectivity_certifier.py](Verification/ruban_tube_injectivity_certifier.py)
    (LF SHA-256 `95699026a173ed71c9a5f1159e9efdd333c167159b0701bff4e2b4909ae8e835`)
  - [Integration/RubanTrefoilTubeCertificate.json](Integration/RubanTrefoilTubeCertificate.json)
    (LF SHA-256 `fba9c4c5f3141242bd5c830853e71be4cf833b4fe99985c22c5801e9afef4aee`):
    pinned `RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz` has `r_loc = 0.910680`,
    conservative far-arc half-chord `0.150850`, and exact far-arc normal-disk
    overlap at `r = 0.154000` (`P* = (1, 0, 0)`, mismatch `1.92e-29`);
    `a ∈ {0.017437, 0.05, 0.140385}` pass (`CERTIFIED_DISCRETE_EMBEDDED_TUBE`),
    while `a ∈ {0.16, 0.42}` are hard-rejected (`REJECTED_OVERLAP`).
  - [Integration/RubanCinquefoilTubeCertificate.json](Integration/RubanCinquefoilTubeCertificate.json)
    (LF SHA-256 `cc6d9da6d3c31b25d93ad6a99b0619e0790042ec08b0ace8d03210f782eda4a6`):
    analytic `T(2,5)` (`N = 2048, 4096`) has `r_loc = 0.697665`, far-arc
    conservative half-chord `0.150710 / 0.152355`, exact far-arc overlap at
    `r = 0.154000` (`mismatch 1.26e-29`); `a ∈ {0.025, 0.05, 0.10}` pass while
    `a ∈ {0.16, 0.42}` are hard-rejected (`REJECTED_OVERLAP`). Optional read-only
    audit of `A003-v0.1.1` `5_1` seeds showed `torus_5_1_direct` admits `a = 0.05`
    (`r_loc = 1.1395`, `min_far_ov = 0.5645`) whereas `torus_5_1_hoste` fails
    `a = 0.05` (`r_loc = 0.0250`, `min_far_ov = 0.0326`, `REJECTED_OVERLAP`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/dec2026-story02-uyar-windows/CERTIFICATE.json --evidence-dir .lake/certification/dec2026-story02-uyar-windows`
  exited `0`: G0 (`78` IDs, `2226` decls), G1 (`48` constants), G2 (`135`
  replayed modules), G3/G4 (`2226` audited decls), G5 (all 5 dependency audits
  `PASS`), G6 (`BoundarySmoke.lean` + **186/186** Python tests including 4 new
  tests in [Verification/test_ruban_tube_injectivity.py](Verification/test_ruban_tube_injectivity.py),
  LF SHA-256 `262932eb28d45992af5f7c0a5bc9d7101977719a29fbeae840e3ec42809b7a4d`).
- **Epistemic boundary & unexecuted gates.** Uyar's existential linear
  ropelength bound certifies no specific Ruban seed, energy minimum, or twist
  sector. `UYAR_REBUILD`, G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`.

[Contract](Verification/UyarRopelengthContract.md) ·
[Lean module](Verification/RubanCinquefoilTubularCertificate.lean) ·
[Trefoil cert](Integration/RubanTrefoilTubeCertificate.json) ·
[Cinquefoil cert](Integration/RubanCinquefoilTubeCertificate.json) ·
[Certificate](.lake/certification/dec2026-story02-uyar-windows/CERTIFICATE.json)

## Dec 2026 Preprint Story 01 · Lee viscous swirling $q$-vortex benchmark & pre-Floquet Kelvin-mode gate

Research verification tranche (no new `SST_T…` ID allocated; `SST/`, `SST.lean`,
and `THEOREM_REGISTRY.json` untouched). Benchmarks Kelvin-mode identification on
Sangjoon Lee's straight, viscous swirling $q$-vortex reference case
(`arXiv:2612.33115v1`, 20 Dec 2026; pinned PDF SHA-256
`8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88`) **before**
any new Ruban-Floquet sweep, across both radial spectral collocation and a
3D-periodic A047-compatible dealiased FFT viscous linearization.

- **Contract & Lean module (zero warnings, zero `sorry`, clean axioms).**
  - [Verification/LeeSwirlingVortexContract.md](Verification/LeeSwirlingVortexContract.md)
    (LF SHA-256 `938591be01788360ee69ae0c85d0ce8ebcb2c48b91703716a0ba549264a86985`)
  - [Verification/LeeSwirlingVortexBenchmark.lean](Verification/LeeSwirlingVortexBenchmark.lean)
    (LF SHA-256 `9aacfc7c62a2acc3599af3d5797b406104d9daf3f74d5f2ce5cd3bc025e0eab5`)
  - `lake env lean -DwarningAsError=true Verification/LeeSwirlingVortexBenchmark.lean`
    exited `0`. `#print axioms` audit on all 11 main theorems confirmed only
    subsets of `{propext, Classical.choice, Quot.sound}` (`viscousScaling_does_not_predict_inviscid_ruban`
    uses `∅`; `classifyMode_rejects_domain_shift` uses `[propext]`).
- **Two-layer FP64 benchmark (`pre_floquet_kelvin_gate=PASS`, 14/14 checks PASS).**
  - [Verification/lee_q_vortex_benchmark.py](Verification/lee_q_vortex_benchmark.py)
    (LF SHA-256 `bb40b22ea256ec8102975ed3add96f32e9f5a94b3029cdbc09cb4127cf928a88`)
  - [Integration/LeeQ_Vortex_Benchmark_Evidence.json](Integration/LeeQ_Vortex_Benchmark_Evidence.json)
    (LF SHA-256 `2e2aa9a377eba27920e4f225215d0fe91fbfd694ec0aab0a9564c8dcc44e1167`)
  - Layer 1 (unbounded mapped associated-Legendre radial spectral collocation +
    finite-domain Chebyshev wall control):
    - Lamb–Oseen `(1, 1.0, ∞)` Cograde 1 at `Re = 10^4`:
      `-0.004000442005 - 1.209829377858i` (`2.93e-9` vs Lee §6.2, energy residual
      `6.59e-15`, `L`-spread `2.49e-14`, `M=80..160` grid shift `5.53e-13`,
      `Re` damping log-log slope `-0.9874`, `O(Re⁻²)` remainder slope `-1.9984`).
      Countergrade 1 reproduces Lee Table 5 remainders (`4.14e-6..4.14e-12`).
    - Batchelor `(2, 3.0, 4.0)` Cograde 1 at `Re = 10^4`:
      `-0.01232488256 - 3.14131447040i` (residual `7.15e-15`, `L`-spread
      `2.71e-14`, `Re` damping slope `-0.9826`, remainder slope `-1.9971`).
    - Critical-layer branches (`Re = 10^3..10^5`, `M = 180..320`): reproduces
      Lee Table 4 at `Re = 10^3` (`-0.35341 - 0.42242i`, `-0.46975 - 0.43044i`),
      positive splitting at every `Re`, fitted slopes `-0.3574` (left) and
      `-0.3086` (right) vs theoretical `-1/3`.
    - Pseudospectrum & rejection control: energy-norm `σ_min(-0.25 - 0.40i) = 3.82e-17`
      in `σ_p^ν` vs `0.4995` in right half-plane; pseudomode `L`-spread `0.0242`
      strictly triggers `REJECTED_GRID_OR_DOMAIN_SHIFT`. Chebyshev wall control
      (`R_max = 10`) agrees with unbounded to `5.50e-9`.
  - Layer 2 (3D-periodic A047-compatible strict 2/3-dealiased FFT viscous
    linearization): single-harmonic slice matches full 3D FFT to `2.63e-16`
    relative error; `divergence_max = 5.0e-19`, residual `3.76e-15`; transverse
    box shift shrinks monotonically from `L_perp = 6 -> 10` (`0.00391`) to
    `L_perp = 10 -> 12` (`0.00258`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/dec2026-story01-lee-windows/CERTIFICATE.json --evidence-dir .lake/certification/dec2026-story01-lee-windows`
  exited `0`: G0 (`78` theorem IDs, `2226` declarations, 3 external pins), G1
  (`48` constants), G2 (`135` replayed kernel modules), G3/G4 (`2226` audited
  declarations), G5 (all 5 dependency audits `PASS` execution, physical closure
  `UNRESOLVED`), G6 (`BoundarySmoke.lean` + **182/182** Python tests including 7
  new tests in [Verification/test_lee_q_vortex_benchmark.py](Verification/test_lee_q_vortex_benchmark.py),
  LF SHA-256 `3220ad54765756949b479d20ea0b212d2f8c6a437c258b806c7402fc0714380c`).
- **Epistemic boundary & unexecuted gates.** Viscous scaling laws (`Re⁻¹`,
  `Re⁻¹/³`, `Re⁻¹/⁴`) are **not** adopted as predictions for inviscid 3D Ruban
  knots. G7, G8, G9, Linux CI, and GPU runs remain `NOT_RUN`.

[Contract](Verification/LeeSwirlingVortexContract.md) ·
[Lean module](Verification/LeeSwirlingVortexBenchmark.lean) ·
[Evidence JSON](Integration/LeeQ_Vortex_Benchmark_Evidence.json) ·
[Certificate](.lake/certification/dec2026-story01-lee-windows/CERTIFICATE.json)

## T079–T080 · Joint electron closure (`D9`) & falsifiable predictions / six-class exclusion criteria (`D9` / `G9`) with `T001–T081` back-mapping

Lean formalizes the RC9 Story 17 endpoint contracts — `SST_T079` (`D9`:
`JointElectronClosure`, blocked until `D0–D8`) and `SST_T080` (`D9`/`G9`:
`FalsifiablePredictions`, Electron Closure roadmap endpoint) — and links them
directly back across the registered `SST_T0xx` library (`T001`, `T004`,
`T006–T008`, `T015`, `T025`, `T033`, `T036`, `T044–T045`, `T055–T056`,
`T058–T059`, `T066–T078`, `T081`). For `SST_T079`, Lean defines
`classicalElectronRadiusExpr`, `reducedComptonLengthExpr`, `bohrRadiusExpr`,
and `jointFourBoxContains`, proving single-parameter-freeze four-group
cross-consistency on ONE shared tuple `(e, M_I, E₀, ε₀, μ₀, ħ, c, g_e, r)`
under `M_I c² = E₀` (`K = 1`) and `ε₀ μ₀ c² = 1` — simultaneously closing
`M_I = E₀ / c²`, unified `T071–T074` Coulomb/impedance/`α`, the exact atomic
length hierarchy `r_e = α λ̄_C = α² a₀` with `μ_B = e c λ̄_C / 2 = e ħ c² / (2 E₀)`,
and `T076–T078` spin-½ Casimir, singlet exchange, and Zeeman splitting
(`jointElectron_fourGroup_cross_consistency`). Lean proves the full transitive
circularity obstruction across `T007`/`T066`/`T070`/`T071`/`T074`/`T078`
(`jointClosure_transitive_circularity_obstruction`), rigid coupled error
propagation under a single frozen parameter set (`α / α_ref = (1 + δ_e)²`,
`μ_B / μ_B_ref = (1 + δ_e) / (1 + δ_M)`, and `M_I / m_ref - 1` via `K`,
`single_parameter_freeze_couples_mass_and_moment_errors`), simultaneous
four-box containment falsification
(`joint_four_observable_box_containment_and_mismatch`), the `D9`
`BLOCKED → OPEN` gate across `D0–D8` (`d9JointElectronClosureGateOpen`,
`d9JointElectronClosureGate_blocked_if_any_prerequisite_missing`) with explicit
exclusion of partial sector PASS (`partial_sector_pass_not_joint_closure`),
`UNRESOLVED` provenance (`jointElectronClosure_provenance_unresolved`), and
full 7-component `T001` `SIDimension` verification
(`jointElectronClosure_si_dimensions`). For `SST_T080`, Lean defines
`combinedUncertaintyMargin`, `predictionAccepted`, `predictionRejected`,
`intervalContainmentAccepted`, `intervalDisjointRejected`,
`intervalInconclusive`, `blindPredictionProtocolValid`, and
`g9EmpiricalValidationGateOpen`, proving acceptance/rejection complementarity,
exact interval trichotomy, and refinement monotonicity
(`uncertainty_budget_trichotomy_and_monotonicity`), proving that calibration-target
reuse (`T007`/`T070`/`T074`/`T078`) has zero falsifying power
(`blind_prediction_no_target_reuse_tautology_guard`), and consolidating all six
RC9 Story 17 falsification and exclusion classes across `T001–T079`:
mathematical & numerical falsifiers (`T025`, `T056`/`T075`, `T076`, `T069`,
`T074`; `mathematical_and_numerical_falsifiers_from_T025_T044_T069_T074`),
physical & specific carrier exclusions (`K = 2`, Fan et al. 2023 `3σ` anomaly
window rejection for `a_lo ≥ 2 / 1000`, `T(2, 3)` negative sign, `T(3, 2)`
2-loop QED discrepancy;
`physical_and_carrier_exclusion_criteria_T059_T069_T070_T078`), and
constitutive & full model-class exclusions (`T058` proportional-current `g = 1`,
`T072` massive Yukawa screening, `T066`/`T070` classical Euler similarity
non-selection, and `T078` universal `T(p, 2)` exclusion across all `p ∈ ℕ⁺`;
`constitutive_and_model_class_exclusions_T058_T066_T072_T078`), linked to
`T079` joint-closure falsification
(`falsification_of_any_channel_falsifies_joint_closure`), `G9` gate blocking
(`g9EmpiricalValidationGate_blocked_if_any_prerequisite_missing`), `UNRESOLVED`
provenance (`falsifiablePredictions_provenance_unresolved`), and 7-component
dimensionless `SIDimension` homogeneity
(`falsifiablePredictions_si_dimensions`).

- **Lean modules & zero-warning build.**
  - `SST/ElectronClosure/JointElectronClosure.lean` (300 lines; raw/LF SHA-256
    `3bcd79a441dcf4560d777647a84f938fb53ba71dda847b7e9304c77271cc8e3f`)
  - `SST/ElectronClosure/FalsifiablePredictions.lean` (337 lines; raw/LF SHA-256
    `02aef2cc590d06e49d76b19ad7c9683f2b8b79a631c97b178027c2495c35bb79`)
  Both imported through `SST.lean`. `lake build SST` (3,220 jobs) and
  `lake env lean -DwarningAsError=true` on both modules **PASS** (exit `0`,
  zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t079-t080-windows/CERTIFICATE.json --evidence-dir .lake/certification/t079-t080-windows`
  exited `0`:
  - G0: 78 theorem IDs, 2,226 registered declarations (`SST_T079` adds 13:
    5 definitions and 8 theorems; `SST_T080` adds 17: 8 definitions and 9
    theorems); 3 pinned external files, 20 Canon locators, 48 constant
    locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 135 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,226 audited registered declarations (`public_theorem_count=2677`,
    `registered_public_count=2080`, `explicit_exclusion_count=597` unchanged);
    all 13 `SST_T079` declarations (8 on `[propext, Classical.choice, Quot.sound]`,
    5 on `∅`) and all 17 `SST_T080` declarations (12 on
    `[propext, Classical.choice, Quot.sound]`, 5 on `∅`) depend solely on
    allowlisted axioms; `UNCLASSIFIED=0`, zero unregistered public theorems,
    zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T079`/`SST_T080` physical provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T079 checks and
    four new T080 checks) and all **175/175** Python regression tests `PASS`.
    `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity,
  G9 empirical validation, blind/reveal (`TC09`/`TC10`), Linux certification,
  and optional EulerBridge checks remain `NOT_RUN`. Gate `D9` remains `BLOCKED`
  until `D0–D8` and scientific status remains `EXPLORATORY_NOT_CERTIFIED`.

[T079 Lean module](SST/ElectronClosure/JointElectronClosure.lean) ·
[T079 ledger](Integration/T079_JOINT_ELECTRON_CLOSURE.md) ·
[T080 Lean module](SST/ElectronClosure/FalsifiablePredictions.lean) ·
[T080 ledger](Integration/T080_FALSIFIABLE_PREDICTIONS.md) ·
[Certificate](.lake/certification/t079-t080-windows/CERTIFICATE.json)

## T078 · Electron magnetic moment (`D8`), `T058` current-moment no-go, Zeeman/Larmor response, `T059` anomaly exclusions & `T001–T081` back-mapping

Lean formalizes the RC9 Story 16 (`T078` / `D8`: `ElectronMagneticMoment`,
blocked on `D5–D7`, separating sign, leading `g ≈ 2`, and anomaly
`a_e = (g - 2) / 2` tests, forbidding fitted `μ_e` in independence claims, and
recording explicit non-claim from `T059`/`T060` diagnostics alone) and links it
directly back to nineteen registered earlier `SST_T0xx` theorem families
(`T001`, `T007`, `T015`, `T033`, `T036`, `T055`, `T058–T059`, `T066`,
`T069–T077`, `T081`). For the physical current-moment integral
`μ = ½ ∫ x × j dμ` (`T058`), Lean proves the exact origin-shift law, strict
origin invariance whenever net current vanishes (`∫ j dμ = 0`), and `T071`
`C`-parity sign reversal (`magneticCurrentMoment_origin_shift_and_invariance`),
and integrates `T058`'s `proportional_current_moment_g_eq_one`,
`currentCorrectionMoment_criterion`, and `rubanVorticityCurrentCorrection_criterion`
(`T036`) to show proportional current forces `g = 1` (`a_e = -1/2`) while
`g = 2(1 + a_e)` splits the correction cross moment cleanly into the leading
Dirac term `(Q / M) • L` plus anomalous excess `(2 a_e Q / M) • L`
(`t058_proportional_noGo_and_anomaly_split`). For weak external magnetic test
fields (`T073`/`T076`), Lean defines `bohrMagneton`, `gyromagneticRatio`,
`magneticAnomaly`, `electronMagneticMomentOp`, and `zeemanHamiltonian H_Z = -μ · B`,
proving Hermiticity, exact Zeeman spectrum `E = ±(g Q ħ ‖B‖ / (4 M))`, Bohr
magneton splitting `|g| μ_B ‖B‖`, and electron sign orientation (`E_down < E_up`
for `Q < 0`, `g > 0`, `B_z > 0`) (`zeemanHamiltonian_spectrum_and_bohr_magneton`),
together with Heisenberg Larmor precession `[S_i, H_Z] = -i ħ γ_g (B × S)_i`,
Casimir conservation, `T069` dipole torque orthogonality, Cauchy–Schwarz Zeeman
energy bounds, and `SU(2)` / `T081` `PreservesMinkowski` spatial covariance
(`magneticMoment_larmor_precession_torque_and_T081`). Back-mapping to `T059`,
`T055`, `T036`, and `T074`, Lean proves the conditional `T059` QED 2-loop
discrepancy (`-141/200` vs. `-0.328478965579`, gap `> 37/100`) alongside `T074`
non-uniqueness (`t059_conditional_anomaly_and_qed_discrepancy`), establishes
`T055`'s general `(p, q)` twist-anomaly coefficients (`torusPQLeadingCoeff`,
`torusPQQuarticCoeff`), proves `T(2, 3)` has negative leading twist
(`c₂(2, 3) = -15/16 < 0`), and proves universally that for every positive
integer `p ∈ ℕ⁺`, no `T(p, 2)` winding under pure quadratic scaling can
simultaneously satisfy `c₂(p, 2) > 0` and match the QED 2-loop window
`[-0.328479, -0.328478]` (`torus_pq_anomaly_coefficients_and_Tp2_exclusion`).
Finally, Lean proves `T069`/`T070` `K`-ratio Bohr-magneton scaling, the `T073`
`m_e / e` bridge, fitted-`g` anti-circularity, and Canon's `(α² / 4) μ_B` vs.
`g = 1` Compton ring `(1 / 2) μ_B` contrast
(`magneticMoment_mass_inertia_and_calibrated_circularity`), separate sign,
`g ≈ 2`, and `a_e` falsifiers with `|g - g_ref| = 2 |a_e - a_ref|`
(`magneticMoment_separate_g_and_anomaly_falsifiers`), the `D8` `BLOCKED → OPEN`
gate (`d8MagneticMomentGateOpen`,
`d8MagneticMomentGate_blocked_if_any_prerequisite_missing`), live `CanonV0836`
provenance audit (`canon_magneticMoment_inventory_provenance_audit`),
`UNRESOLVED` provenance (`electronMagneticMoment_provenance_unresolved`), and
full 7-component `T001` `SIDimension` homogeneity
(`electronMagneticMoment_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/ElectronMagneticMoment.lean`
  (563 lines; raw/LF SHA-256 `76982e3cb2dba37cf893424274f7660621b18ea3b8b3b6c2b0b49f69b90fae47`)
  imported through `SST.lean`. `lake build SST` (3,218 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/ElectronMagneticMoment.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t078-windows/CERTIFICATE.json --evidence-dir .lake/certification/t078-windows`
  exited `0`:
  - G0: 76 theorem IDs, 2,196 registered declarations (`SST_T078` adds 20
    declarations: 8 definitions and 12 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 133 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,196 audited registered declarations (`public_theorem_count=2660`,
    `registered_public_count=2063`, `explicit_exclusion_count=597` unchanged);
    all 20 `SST_T078` declarations depend solely on allowlisted axioms (17 on
    `[propext, Classical.choice, Quot.sound]`, 3 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T078` physical magnetic-moment provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T078 checks) and
    all **175/175** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including magnetic/spin lanes), G9 empirical validation, Linux certification,
  and optional EulerBridge checks remain `NOT_RUN`. Gate `D8` remains `BLOCKED`
  on `D5–D7` and scientific status remains exploratory; no independent
  derivation of `μ_e`, `g_e`, or `a_e` (or promotion from `T059`/`T060` alone)
  is claimed.

[Lean module](SST/ElectronClosure/ElectronMagneticMoment.lean) ·
[Hypotheses and open obligations](Integration/T078_ELECTRON_MAGNETIC_MOMENT.md) ·
[Certificate](.lake/certification/t078-windows/CERTIFICATE.json)

## T077 · Fermionic exchange statistics (`D6`), Pauli exclusion, Dirac spin-exchange identity & `T001–T081` back-mapping

Lean formalizes the RC9 Story 15 (`T077` / `D6`: `FermionicExchange`, blocked
on `D4`, explicitly separating two-carrier exchange statistics from `T076`
single-carrier spin-½ Casimir and forbidding fermion claims from ribbon framing
alone) and RC10 Story 07 (`S7`) contracts and links them directly back to
sixteen registered earlier `SST_T0xx` theorem families (`T001`, `T011`,
`T014–T016`, `T029`, `T033`, `T036`, `T056–T057`, `T066`, `T071–T072`,
`T075–T076`, `T081`). On two-body state spaces, Lean constructs
`twoCarrierSwap`, `symProjector`, `antisymProjector`, `slaterTwoBody`, and the
rigid non-coincident exchange path `exchangePathHalf` (`T057`/`T075`), proving
involutivity `P₁₂² = Id`, exact `{+1, -1}` eigenvalue dichotomy, and orthogonal
bosonic/fermionic projector decomposition
(`twoCarrierSwap_involutive_and_spectrum`), diagonal vanishing `Ψ x x = 0` and
Pauli exclusion (`fermionic_pauli_exclusion_and_diagonal_vanishing`), two-body
Slater determinant antisymmetry, linear-dependence vanishing, and the exact
`GL(2, ℂ)` determinant law (`slaterTwoBody_antisymmetric_and_gl2_det`), plus
constant-separation half-turn swapping `r ↦ -r` whose `2π` double-exchange loop
lifts to `-1 ∈ SU(2)` and contracts at `4π` via `T075`'s `diracBeltHomotopy`
(`twoCarrier_exchange_path_on_configuration_space`). On the two-spin-½ tensor
space `ℂ² ⊗ ℂ²` built on `T076`, Lean constructs `spinSinglet`,
`spinTripletUp`, `spinTripletZero`, `spinTripletDown`, `twoSpinAction`,
`twoSpinDot`, and `twoSpinTotalCasimir`, proving the exact Heisenberg–Dirac
spin-exchange identity `(S₁ · S₂) Ψ = (ħ² / 4) (2 P₁₂ Ψ - Ψ)`, its inverse
`P₁₂ = ½ (I + (4 / ħ²) S₁ · S₂)`, and total Casimir
`(S₁ + S₂)² Ψ = ħ² (Ψ + P₁₂ Ψ)` (`twoSpin_dirac_exchange_identity_and_casimir`),
the orthogonal singlet (`S_tot² = 0`, `SU(2)`-invariant) vs. triplet
(`S_tot² = 2 ħ²`, symmetric) decomposition and `P₁₂` commutation with
`twoSpinAction` (`twoSpin_singlet_triplet_decomposition_and_SU2_invariance`),
and spatial–spin antisymmetry coupling together with an explicit Story 15
counterexample (`spinTripletUp`) separating single-carrier `T076` spin-½
Casimir from two-carrier `T077` fermionic exchange
(`fermionic_spatial_spin_coupling_and_story15_separation`). Back-mapping to
earlier `SST_T0xx` modules, Lean proves `T016`/`T011`/`T015`/`T056` classical
two-vortex helicity `Γ₁² SL₁ + Γ₂² SL₂ + 2 Γ₁ Γ₂ Lk` is strictly
exchange-symmetric (`+1`, even multiple of `Γ²` for identical vortices) via
`ThinTube.sum_square_eq_diag_add_pairs`
(`vortex_mutual_helicity_symmetric_under_exchange`), proves `T072`/`T071`
repulsive Coulomb energy and Newton's third law commute with `P₁₂` and yield
the exact symmetric-vs-antisymmetric exchange splitting
`4 ∑ V(x,y) Re(conj(φ_x ψ_y) φ_y ψ_x)`
(`twoCarrier_coulomb_exchange_symmetry_and_splitting`), and contrasts
exchange-symmetric `T029` Madelung product waves against fermionic exclusion
while embedding simultaneous `SU(2)` singlet rotations into `T081`'s
`PreservesMinkowski` and `IsNull`
(`madelung_product_symmetric_vs_fermionic_and_T081_covariance`). Finally, Lean
formalizes the `D6` (`T077`) `BLOCKED → OPEN` gate (`d6FermionicExchangeGateOpen`,
`d6FermionicExchangeGate_blocked_if_any_prerequisite_missing`), guards
`UNRESOLVED` provenance (`fermionicExchange_provenance_unresolved`), and
verifies full 7-component `T001` `SIDimension` compatibility
(`fermionicExchange_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/FermionicExchange.lean`
  (596 lines; raw/LF SHA-256 `0e75bd66d74ce567ca720a3d775f7d259e262ffdc632a95ca62ad0136d9e77f7`)
  imported through `SST.lean`. `lake build SST` (3,217 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/FermionicExchange.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t077-windows/CERTIFICATE.json --evidence-dir .lake/certification/t077-windows`
  exited `0`:
  - G0: 75 theorem IDs, 2,176 registered declarations (`SST_T077` adds 26
    declarations: 13 definitions and 13 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 132 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,176 audited registered declarations (`public_theorem_count=2648`,
    `registered_public_count=2051`, `explicit_exclusion_count=597` unchanged);
    all 26 `SST_T077` declarations depend solely on allowlisted axioms (24 on
    `[propext, Classical.choice, Quot.sound]`, 2 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T077` physical fermionic-exchange provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T077 checks) and
    all **175/175** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including spin/action lanes), G9 empirical validation, Linux certification,
  and optional EulerBridge checks remain `NOT_RUN`. Gate `D6` remains `BLOCKED`
  on `D4` and scientific status remains exploratory; no physical derivation of
  fermionic exchange statistics or magnetic moment (`T078`) is claimed.

[Lean module](SST/ElectronClosure/FermionicExchange.lean) ·
[Hypotheses and open obligations](Integration/T077_FERMIONIC_EXCHANGE.md) ·
[Certificate](.lake/certification/t077-windows/CERTIFICATE.json)

## T076 · Spin-½ representation (`D6`), separate `S_z` vs. `S²` obligations, Bloch uncertainty & `T001–T081` back-mapping

Lean formalizes the RC9 Story 15 (`T076` / `D6`: `SpinHalf`, blocked on `D4`,
explicitly forbidding imposed `ħ / 2` as a derivation) and RC10 Story 07 (`S7`)
contracts and links them directly back to eighteen registered earlier
`SST_T0xx` theorem families (`T001`, `T007`, `T014–T015`, `T029`, `T033`,
`T036`, `T047`, `T056–T058`, `T066`, `T069–T070`, `T073–T075`, `T081`). On the
2D complex spin-½ representation with explicit unimposed action scale `hbar : ℝ`,
Lean constructs `pauliX`, `pauliY`, `pauliZ`, `pauliVec`, `spinOp hbar i`,
`spinCasimir hbar`, and `spinorToSU2`, proving Hermiticity, tracelessness,
determinant `-1`, Clifford anticommutation `{σ_i, σ_j} = 2 δ_{ij} I`
(`pauli_hermitian_traceless_det_and_clifford`), exact `su(2)` commutators
`[S_i, S_j] = i ħ ε_{ijk} S_k` and `S_i² = (ħ² / 4) I`
(`spinOp_su2_commutation_and_hermitian`), exact `S³ ≅ SU(2)` unitary group
isomorphism with `U(-q) = -U(q)` (`spinorToSU2_is_faithful_unitary_rep`), and
exact adjoint matching `U(q) (v · σ) U(q)ᴴ = (spinorToSO3 q v) · σ` linking
directly to `T075` (`spinorToSU2_adjoint_matches_T075_spinorToSO3`). Separating
the Story 15 spectral obligations, Lean proves the complete orthonormal `S_z`
spectrum `{±ħ / 2}` on `spinUp`/`spinDown` (`spinZ_eigenvalues_pm_hbar_half`),
the Casimir identity `spinCasimir hbar = (3 / 4) ħ² I`
(`spinCasimir_eq_three_quarters_hbar_sq`), and an explicit `(0, 0, S_z)`
counterexample showing that satisfying `S_z = ±ħ / 2` alone does not imply
`S² = (3 / 4) ħ² I` (`spinZ_spectrum_alone_does_not_imply_casimir`). Lean also
proves the directional `n · S` spectrum `{±ħ / 2}`, `SU(2)` covariance, and
`S_±` ladder algebra (`spinProj_spectrum_and_su2_covariance`), together with
Bloch-sphere purity `‖b‖² = 1`, isotropic variance sum
`Var(S_x) + Var(S_y) + Var(S_z) = ħ² / 2`, and exact Robertson uncertainty
`Var(S_x) Var(S_y) ≥ (ħ² / 4) ⟨S_z⟩²`
(`spinHalf_bloch_expectation_and_robertson_uncertainty`). Back-mapping directly
to earlier `SST_T0xx` modules, Lean matches `U_z(θ)` to `T057`'s
`torusRotateZ θ`, proves `exp(∓i θ / 2)` eigenphases and the `T057`/`T036`
`2 C₃ ≅ ℤ/6ℤ` matrix lift (`spinorRotZ_SU2_vs_T057_and_T036_binary_lift`),
proves classical Euler `(s, λ)` scaling and `T029`/`T066` integer winding
obstruct `ħ / 2` selection (`madelung_and_euler_scaling_obstruct_hbar_selection`),
links `T058`'s proportional-current `g = 1` vs. `g = 2` nonzero correction
moment and exposes Canon's calibrated `m_e v_* r_c = (α² / 4) ħ` vs.
tautological Compton `m_e c (ħ / (2 m_e c)) = ħ / 2` (`T007`/`T070`/`T074`,
`spinHalf_vs_T058_classical_g1_and_T070_compton_scale`), and proves Heisenberg
Larmor precession `[S_i, ω · S] = i ħ (ω × S)_i`, `T069` `ThinTube.cross`
orthogonality, and `T081` `PreservesMinkowski` spatial covariance
(`spinHalf_larmor_precession_and_T081_spatial_covariance`). Finally, Lean
proves RC10 S7 KKS skew-symmetry, `T047` vortex-line degeneracy, scale-freeness,
and `SO(3)` integer-representation exclusion `l (l + 1) ≠ 3 / 4`, `m ≠ ±1 / 2`
(`classical_kks_and_SO3_integer_reps_not_spin_half`), formalizes the `D6`
`BLOCKED → OPEN` gate with separate `S_z` and `S²` flags and explicit ban on
imposed `ħ / 2` (`d6SpinHalfGateOpen`,
`d6SpinHalfGate_blocked_if_any_prerequisite_missing`), guards `UNRESOLVED`
provenance (`spinHalf_provenance_unresolved`), and verifies full 7-component
`T001` `SIDimension` compatibility (`spinHalf_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/SpinHalf.lean`
  (942 lines; raw/LF SHA-256 `89bfcaab0fafbbdecf6206bf885e6cbb633f0610d86a3b8073d5a7382d55a8bf`)
  imported through `SST.lean`. `lake build SST` (3,216 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/SpinHalf.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t076-windows/CERTIFICATE.json --evidence-dir .lake/certification/t076-windows`
  exited `0`:
  - G0: 74 theorem IDs, 2,150 registered declarations (`SST_T076` adds 29
    declarations: 12 definitions and 17 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 131 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,150 audited registered declarations (`public_theorem_count=2635`,
    `registered_public_count=2038`, `explicit_exclusion_count=597` unchanged);
    all 29 `SST_T076` declarations depend solely on allowlisted axioms (27 on
    `[propext, Classical.choice, Quot.sound]`, 2 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T076` physical spin-½ provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T076 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including spin/action lanes), G9 empirical validation, Linux certification,
  and optional EulerBridge checks remain `NOT_RUN`. Gate `D6` remains `BLOCKED`
  on `D4` and scientific status remains exploratory; no physical derivation of
  `ħ / 2`, fermionic exchange (`T077`), or magnetic moment closure (`T078`) is
  claimed.

[Lean module](SST/ElectronClosure/SpinHalf.lean) ·
[Hypotheses and open obligations](Integration/T076_SPIN_HALF.md) ·
[Certificate](.lake/certification/t076-windows/CERTIFICATE.json)

## T075 · Spinor configuration space (`D6`), `SU(2) → SO(3)` double cover, `2π`/`4π` holonomy, Dirac belt null-homotopy & `T001–T081` back-mapping

Lean formalizes the RC9 Story 15 (`T075` / `D6`: `SpinorConfigurationSpace`,
blocked on `D4`) and RC10 Story 07 (`S7` spin/double-cover boundary) contracts
and links them directly back to fourteen registered earlier `SST_T0xx` theorem
families (`T001`, `T014–T015`, `T029`, `T033`, `T036`, `T047–T048`, `T054`,
`T056–T057`, `T066`, `T069`, `T081`). On the universal double cover
`SU(2) ≅ S³ → SO(3)`, Lean constructs unit-quaternion spinor multiplication
(`spinorOne`, `spinorNormSq`, `spinorMul`, `spinorConj`) and the homogeneous
3×3 rotation map `spinorToSO3`, proving associativity, unit axioms, Euler's
four-square norm multiplicativity, and `S³` conjugation inverses
(`spinorMul_assoc_unit_and_normSq`), exact special orthogonality
`Rᵀ R = 1`, `R Rᵀ = 1`, `det R = 1` (`spinorToSO3_mem_SO3`), exact group
homomorphism `R(q r) = R(q) R(r)` (`spinorToSO3_homomorphism`), and exact
2-to-1 double-cover kernel `R(-q) = R(q)` and `R(q) = 1 ↔ q = ±spinorOne`
(`spinorToSO3_double_cover_kernel`). For `2π`/`4π` holonomy and path lifting,
Lean constructs `spinorRotAxis`, proves one-parameter subgroup closure on `S³`
with `spinorRotAxis n (2π) = -spinorOne ≠ spinorOne` while projecting to
`1 ∈ SO(3)` and closing in `S³` only at `4π`
(`spinorRotAxis_holonomy_twoPi_vs_fourPi`), constructs an explicit continuous
basepoint-fixing Dirac belt null-homotopy on `S³` contracting the `4π` loop to
`spinorOne` (`diracBeltHomotopy`, `diracBeltHomotopy_contracts_fourPi_loop`),
and proves via connectedness/IVT that no continuous `S³` lift of the `2π`
`SO(3)` loop can close (`twoPi_rotation_loop_unique_lift_open`, establishing
nontrivial `2π` holonomy in `π₁(SO(3))`). Back-mapping to earlier `SST_T0xx`
modules, Lean proves exact agreement of `spinorToSO3 (spinorRotAxis e_z θ)`
with `T057`'s `torusRotateZ θ` (`spinorRotZ_matches_T057_torusRotateZ`),
computes the binary cyclic `2 C₃ ≅ ℤ/6ℤ` lift of the `T057`/`T036` Ruban
`T(2,3)` poloidal sector (`torus_poloidal_sector_spinor_lift_order`), matches
`T047`'s passive `rotatedNormalCoords`, `tubularJacobian`, and
`circularTubeSection` invariance
(`spinorRotZ_matches_T047_frame_and_preserves_jacobian`), separates `T029`'s
single-valued `2π` Madelung phase from double-valued `4π` spinor phase
(`madelung_twoPi_phase_vs_spinor_fourPi_phase`), embeds `SO(3)` into `T081`'s
`PreservesMinkowski` and light-cone preservation
(`spinorToSO3_embeds_in_T081_minkowski`), and proves Euclidean inner-product,
`T069` cross-product equivariance, and `T048` determinant covariance
(`spinorToSO3_preserves_T048_det_and_T069_cross`). Under Story 15 / RC10 S7
honesty boundaries, Lean proves that integer self-linking `m - p q ∈ ℤ` (`T056`)
never equals a half-integer and Euler helicity `(λ Γ)² SL` (`T015`/`T066`)
scales continuously without selecting `ħ / 2`
(`topology_writhe_helicity_alone_not_spin_half`), formalizes the `D6`
`BLOCKED → OPEN` gate (`d6SpinorConfigGateOpen`,
`d6SpinorConfigGate_blocked_if_any_prerequisite_missing`), guards `UNRESOLVED`
provenance (`spinorConfigSpace_provenance_unresolved`), and verifies full
7-component `T001` `SIDimension` compatibility including `ρ L⁵ T⁻¹ = ħ`
(`spinorConfigSpace_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/SpinorConfigurationSpace.lean`
  (721 lines; raw/LF SHA-256 `a9129250441c10ccc49ffff14127ae4f7386e40fa94d4f9068632fdbe052cf23`)
  imported through `SST.lean`. `lake build SST` (3,215 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/SpinorConfigurationSpace.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t075-windows/CERTIFICATE.json --evidence-dir .lake/certification/t075-windows`
  exited `0`:
  - G0: 73 theorem IDs, 2,121 registered declarations (`SST_T075` adds 25
    declarations: 8 definitions and 17 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 130 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,121 audited registered declarations (`public_theorem_count=2618`,
    `registered_public_count=2021`, `explicit_exclusion_count=597` unchanged);
    all 25 `SST_T075` declarations depend solely on allowlisted axioms (23 on
    `[propext, Classical.choice, Quot.sound]`, 2 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T075` physical spinor configuration provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T075 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including spin/action lanes), G9 empirical validation, Linux certification,
  and optional EulerBridge checks remain `NOT_RUN`. Gate `D6` remains `BLOCKED`
  on `D4` and scientific status remains exploratory; no physical spin-½
  derivation (`T076`), fermionic exchange (`T077`), or imposed `ħ / 2` is
  claimed.

[Lean module](SST/ElectronClosure/SpinorConfigurationSpace.lean) ·
[Hypotheses and open obligations](Integration/T075_SPINOR_CONFIGURATION_SPACE.md) ·
[Certificate](.lake/certification/t075-windows/CERTIFICATE.json)

## T074 · Independent fine-structure constant (`D7` / `D9` / `RC10 S8`), anti-circularity (`L03`), inverse error (`L09`), Route-B budget (`T043–T045`) & `T001–T073` back-mapping

Lean formalizes the RC9 Story 14 (`T074` / `D7` / `D9`:
`IndependentFineStructure`, forbidding calibrated `α` injection as prediction),
Story 18 (`L03`, `L05`, `L09`), and RC10 Story 08 (`S8` geometric `α`-anomaly
audit vs. `T059`) contracts and links them directly back to nineteen registered
earlier `SST_T0xx` theorem families (`T001`, `T003–T004`, `T007`, `T024`,
`T027`, `T033`, `T037`, `T043–T045`, `T055`, `T059`, `T066–T068`, `T071–T073`).
Under `L03` anti-circularity, Lean proves that all four calibrated Canon `α`
proxies (`v_* = α c / 2`, `r_c = α ħ / (2 m_e c)`, `Γ₀ = 2π r_c v_*`, and
`λ_c / (π r_c) = 4 / α`) recover injected `α` tautologically
(`calibrated_alpha_proxies_tautological`), and that `T004` Swirl Clock and
`T024` Option-B radius inherit injected `α` directly
(`calibrated_clock_and_optionB_inherit_alpha`). Under `L09`, Lean proves the
exact relative-error duality `(1 + δ_α)(1 + δ_inv) = 1`,
`δ_inv = -δ_α / (1 + δ_α)`, `|α - α_ref| = |α⁻¹ - α_ref⁻¹| / (α⁻¹ α_ref⁻¹)`
(`inverse_error_relation_exact`), the relative-error bound
`|δ_α| ≤ |δ_inv| / (1 - |δ_inv|)` for `|δ_inv| < 1`
(`inverse_relative_error_bound`), and exact positive interval inversion
(`positive_interval_inversion_bounds`). Connecting `L05` to `T027` and
`T043–T045`, Lean proves scale invariance of `geometricLeadingAlphaInv (Length / a) = (8π / 3) (Length / a)`
and exact equality with `T045`'s `conditionalObservable` at `T043`'s
`fourSectorPressureWork = 16π / 3` and `ΔF = 0` while preserving all four
unpromoted contracts and `longRangeAlphaIdentificationObligation`
(`ropelength_leading_scale_and_routeB_link`), propagates `T044`'s simultaneous
four-variable `rigorousBudgetInterval` to a two-sided `α` enclosure
(`routeB_rigorousBudget_encloses_alpha`), and transfers `T027` normalizer
scaling (`routeB_normalizer_scaling_in_alpha_budget`). For RC10 `S8`, Lean
proves that `T059`'s `b² = (9 / 5) x` is not `α`-forced (every `x ∈ (0, 5 / 9)`
admits `b = √(9 x / 5)` matching `x / 2` at leading order) while preserving
`T059`'s exact fourth-order remainder and QED order-`x²` discrepancy
(`torus32_geometric_anomaly_not_alpha_forced`). Across `T071–T073`, Lean proves
exact equivalence of the charge, Coulomb-energy, and vacuum-impedance routes to
`α` under `ε₀ μ₀ c² = 1` (`em_routes_to_alpha_equivalent`), EM unit-rescaling
invariance under `(Q, ε₀, μ₀) ↦ (λ Q, λ² ε₀, λ⁻² μ₀)`
(`em_unit_rescaling_preserves_alpha_and_wave_speed`), and the exact `D7`
long-range matching condition `Q² / (4π ε₀) = ħ c / α_geom⁻¹`
(`geometric_candidate_matches_em_alpha_iff`). Finally, Lean formalizes the
`D7`/`D9` `BLOCKED → OPEN` gate (`d7d9FineStructureGateOpen`,
`d7d9FineStructureGate_blocked_if_any_prerequisite_missing`), comparison-only
CODATA `α⁻¹` and `α` falsifier (`codata_alpha_comparison_falsifier`), live
`T001` `CanonV0836` audit (`canon_fineStructure_inventory_provenance_audit`),
`UNRESOLVED` provenance (`independentFineStructure_provenance_unresolved`), and
full 7-component dimensionless `SIDimension` verification
(`independentFineStructure_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/IndependentFineStructure.lean`
  (457 lines; raw/LF SHA-256 `0ef9cdfd4fbb60dfc3405436eac04d549ea297d28fe610bf4be4414351d03f02`)
  imported through `SST.lean`. `lake build SST` (3,214 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/IndependentFineStructure.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t074-windows/CERTIFICATE.json --evidence-dir .lake/certification/t074-windows`
  exited `0`:
  - G0: 72 theorem IDs, 2,096 registered declarations (`SST_T074` adds 20
    declarations: 3 definitions and 17 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 129 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,096 audited registered declarations (`public_theorem_count=2601`,
    `registered_public_count=2004`, `explicit_exclusion_count=597` unchanged);
    all 20 `SST_T074` declarations depend solely on allowlisted axioms (17 on
    `[propext, Classical.choice, Quot.sound]`, 3 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T074` physical fine-structure provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T074 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including EM/`α` lanes), G9 empirical validation, Linux certification, and
  optional EulerBridge checks remain `NOT_RUN`. Gates `D7` / `D9` remain
  `BLOCKED` and scientific status remains exploratory; no independent
  derivation of `α` is claimed.

[Lean module](SST/ElectronClosure/IndependentFineStructure.lean) ·
[Hypotheses and open obligations](Integration/T074_INDEPENDENT_FINE_STRUCTURE.md) ·
[Certificate](.lake/certification/t074-windows/CERTIFICATE.json)

## T073 · Electromagnetic field bridge (`D7` / `D3` / `L11`), Maxwell–Poynting balance, Lorentz covariance, vortex–EM map & `T001–T081` back-mapping

Lean formalizes the RC9 Story 14 (`T073` / `D7`: `ElectromagneticFieldBridge`,
requiring `D3` and `T071`) and Story 18 (`L11` conditional
`electromagnetic_bridge`) mathematical contracts and links them directly back
to twenty-one registered earlier `SST_T0xx` theorem families (`T001`, `T004`,
`T006`, `T009–T010`, `T015`, `T017`, `T026`, `T029`, `T033`, `T037`, `T045`,
`T049`, `T058`, `T066`, `T068–T072`, `T081`). In 3D continuum spacetime
calculus, Lean formalizes all four Maxwell equations (`MaxwellFieldsOn`),
proves that Ampère–Maxwell + Gauss imply `T071`'s local charge continuity
`∂t ρ_q + ∇·j = 0` (`maxwell_implies_chargeContinuity`), proves the local 3D
Poynting energy balance `∂t u_EM + ∇·S = -j·E`
(`maxwell_poynting_local_energy_balance`) and integral 3D box EM energy
conservation (`maxwell_poynting_box_energy_conservation`, exact `T017`
parallel), and proves magnetic zero box flux (`T049`), Faraday's law from
`B = ∇ × A`, `E = -∇φ - ∂t A`, and full electrodynamic gauge invariance under
`(φ', A') = (φ - ∂t χ, A + ∇χ)` (`T026` generalization,
`maxwell_magnetic_zero_box_flux_and_potentials`). Across `D3` / `T068` /
`T081`, Lean proves `c = (√(ε₀ μ₀))⁻¹`, vacuum impedance
`Z₀ = μ₀ c = √(μ₀ / ε₀) = (ε₀ c)⁻¹`, plane-wave equipartition
(`vacuum_em_speed_impedance_identities`), the causal Poynting energy-transport
ceiling `‖S‖ / c ≤ u_EM` and field momentum density `g_EM = S / c² = ε₀ (E × B)`
(`em_poynting_and_field_momentum_density`), massless null 4-wavevector
invariance under `T081` Minkowski maps (`em_wave_null_dispersion_and_D3_bridge`),
and exact `T081` electromagnetic Lorentz boosts (`emLorentzBoostE`,
`emLorentzBoostB`) preserving both `‖E‖² - c² ‖B‖²` and `⟪E, B⟫` with exact
group inverse `-β` and `T004` Swirl Clock link `γ(β) = (swirlClock (β c) c)⁻¹`
(`em_lorentz_boost_invariants`, `emLorentzBoost_inverse`). For the conditional
`L11` vortex–EM map, Lean proves `div B_eff = 0` and Faraday's law under
Lamb-form rotational Euler while explicitly recording the `T068` Galilean-boost
obstruction (`vortex_euler_to_maxwell_kinematic_analogy`), proves Lorentz-force
zero magnetic work and `E × B` drift cancellation
(`lorentzForce_power_and_magnetic_zero_work`), exposes Canon's calibrated
`B = (m_e / e) ω` mapping to `Φ₀ = h / (2 e)` (`T029`/`T066`) and `B_QED`
(`electromagnetic_bridge_flux_quantum_and_circulation_mapping`), couples the
bridge prefactor to `T058`/`T069`/`T070`
(`vortex_em_bridge_scale_freedom_and_T058_coupling`), and exposes calibrated
`ε₀ μ₀ c² = 1` and `Z₀ = 4π α ħ / e²` circularity
(`em_bridge_calibrated_impedance_and_c_circularity`). Finally, Lean formalizes
the `D7` `BLOCKED → OPEN` gate (`d7EmBridgeGateOpen`,
`d7EmBridgeGate_blocked_if_any_prerequisite_missing`), comparison-only
wave-speed falsifier (`em_bridge_wave_speed_falsifier`), live `T001`
`CanonV0836` audit (`canon_em_bridge_inventory_provenance_audit`), `UNRESOLVED`
provenance (`emBridge_provenance_unresolved`), and full 7-component
`SIDimension` homogeneity (`emBridge_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/ElectromagneticFieldBridge.lean`
  (986 lines; raw/LF SHA-256 `6af325668f9a69e603ea11926bff4683c5cca88575fac22ff558acefa5403001`)
  imported through `SST.lean`. `lake build SST` (3,213 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/ElectromagneticFieldBridge.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t073-windows/CERTIFICATE.json --evidence-dir .lake/certification/t073-windows`
  exited `0`:
  - G0: 71 theorem IDs, 2,076 registered declarations (`SST_T073` adds 25
    declarations: 6 definitions and 19 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 128 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,076 audited registered declarations (`public_theorem_count=2584`,
    `registered_public_count=1987`, `explicit_exclusion_count=597` unchanged);
    all 25 `SST_T073` declarations depend solely on allowlisted axioms (22 on
    `[propext, Classical.choice, Quot.sound]`, 3 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T073` physical EM-bridge provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T073 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including EM lanes), G9 empirical validation, Linux certification, and
  optional EulerBridge checks remain `NOT_RUN`. Gates `D7` / `L11` remain
  `BLOCKED` / `OPEN` and scientific status remains exploratory; no independent
  physical derivation of Maxwell electrodynamics, `c`, `Z₀`, `e`, or `α` is
  claimed.

[Lean module](SST/ElectronClosure/ElectromagneticFieldBridge.lean) ·
[Hypotheses and open obligations](Integration/T073_ELECTROMAGNETIC_FIELD_BRIDGE.md) ·
[Certificate](.lake/certification/t073-windows/CERTIFICATE.json)

## T072 · Coulomb interaction (`D7`), Newtonian potential–field calculus, screening & dipole separation, and `T001–T081` back-mapping

Lean formalizes the RC9 Story 14 (`T072` / `D7`: `CoulombInteraction`,
requiring `T071`) mathematical contract and links it directly back to seventeen
registered earlier `SST_T0xx` theorem families (`T001`, `T006–T008`, `T015`,
`T026`, `T033`, `T037–T038`, `T041`, `T045`, `T066–T071`). Building
`coulombPotential` on `T038`'s `laplaceKernel3D` and `coulombField` on `T015`'s
`newtonKernel`, Lean proves the exact 3D Fréchet gradient identity
`E(z) = -∇φ(z)` off the origin (`coulombField_eq_neg_fderiv_potential`), lifts
`T015`'s weak identities to distributional point-charge Gauss's law
`∫ ∇ψ · E = -(Q / ε₀) ψ(0)` and electrostatic irrotationality `curl E = 0`
(`coulombField_weak_gauss_and_irrotational`), and proves inverse-square decay
`‖E(z)‖ = |Q / ε₀| / (4π ‖z‖²)`, linear charge superposition
(`coulombField_norm_inverse_square_and_superposition`), and radius-independent
spherical Gauss shell flux `4π R² E_r(R) = Q / ε₀`
(`coulombField_spherical_gauss_shell_flux`). For two-body Coulomb interaction,
Lean proves Newton's third law `F₁₂(-z) = -F₂₁(z)` together with like-repel /
unlike-attract radial polarity (`coulombPairForce_newton_third_law_and_polarity`),
the conservative derivative `-dU/dr = Q₁ Q₂ / (4π ε₀ r²)`
(`hasDerivAt_coulombPairEnergy_eq_neg_radialForce`), the FTC electrostatic
work–energy integral `∫_{r₁}^{r₂} F_r dr = U(r₁) - U(r₂)`
(`coulombEnergy_two_body_work_integral`), and `T026` potential gauge-shift
invariance and far-field vanishing `φ(R), ‖E(R)‖ → 0`
(`coulombPotential_gauge_shift_and_farField_decay`). Linking `T038`, `T041`,
`T015`, and `T066`, Lean proves `yukawaKernel3D 0 r = laplaceKernel3D r` versus
strict exponential screening `yukawaKernel3D μ r / laplaceKernel3D r → 0` for
every `μ > 0` (`yukawa_screens_coulomb_and_massless_limit`), asymptotic
dominance of `1/r²` monopolar Coulomb forces over `1/r³` dipolar/vortex decay
(`coulomb_inverse_square_dominates_dipole_far_field`), and `s⁻¹` vs. `s⁺¹`
scale-exponent separation from `T066` constant-circulation Biot–Savart energy
(`coulomb_vs_euler_scale_covariance`). Connecting to `T071`, `T001`, `T007`,
`T069`, and `T070`, Lean proves `U = ±α_SI ħ c / r`
(`coulombPairEnergy_eq_siFineStructure_hbar_c_div_r`), exposes calibrated
tautologies in Canon's `Λ_SST = α ħ c`, `U_C(r_c) = 2 m_e c²`, and
`F_pp(r_c) = 4 F_swirl^max` (`canon_coulombForceAtHorn_and_softCoreCoupling_bridge`)
plus `C5` `(Q₁, Q₂, ε₀)` rescaling invariance
(`calibrated_coulombForce_circularity_C5`), and couples test-particle Coulomb
acceleration `F_r / M_I` to `K = M_I c² / E₀`
(`coulomb_acceleration_links_T069_T070`). Finally, Lean formalizes the `D7`
`BLOCKED → OPEN` gate (`d7CoulombGateOpen`,
`d7CoulombGate_blocked_if_any_prerequisite_missing`), comparison-only force
falsifier (`coulomb_force_comparison_falsifier`), live `T001` `CanonV0836`
audit (`canon_coulomb_inventory_provenance_audit`), `UNRESOLVED` provenance
(`coulombInteraction_provenance_unresolved`), and full 7-component `SIDimension`
homogeneity (`coulombInteraction_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/CoulombInteraction.lean`
  (574 lines; raw/LF SHA-256 `7af687349f085035920916a2de511fd244bb646c46db35c53df588523fa0a53a`)
  imported through `SST.lean`. `lake build SST` (3,212 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/CoulombInteraction.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t072-windows/CERTIFICATE.json --evidence-dir .lake/certification/t072-windows`
  exited `0`:
  - G0: 70 theorem IDs, 2,051 registered declarations (`SST_T072` adds 25
    declarations: 5 definitions and 20 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 127 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,051 audited registered declarations (`public_theorem_count=2565`,
    `registered_public_count=1968`, `explicit_exclusion_count=597` unchanged);
    all 25 `SST_T072` declarations depend solely on allowlisted axioms (22 on
    `[propext, Classical.choice, Quot.sound]`, 3 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T072` physical Coulomb-interaction provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T072 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including EM lanes), G9 empirical validation, Linux certification, and
  optional EulerBridge checks remain `NOT_RUN`. Gate `D7` remains `BLOCKED` and
  scientific status remains exploratory; no independent derivation of `e`,
  `ε₀`, or `α` is claimed.

[Lean module](SST/ElectronClosure/CoulombInteraction.lean) ·
[Hypotheses and open obligations](Integration/T072_COULOMB_INTERACTION.md) ·
[Certificate](.lake/certification/t072-windows/CERTIFICATE.json)

## T071 · Effective electric charge (`D7`), conserved current, Gauss flux, anti-circularity (`C5`), and `T001–T081` back-mapping

Lean formalizes the RC9 Story 14 (`T071` / `D7`: `EffectiveElectricCharge`)
mathematical contract and links it directly back to nineteen registered earlier
`SST_T0xx` theorem families (`T001`, `T006`, `T009–T010`, `T015`, `T017`,
`T026`, `T029`, `T033`, `T036–T037`, `T045`, `T049–T050`, `T058`, `T066`,
`T068–T070`). In continuum 3D spacetime calculus (`T010`/`T017`), Lean proves
that local charge continuity `∂t ρ_q + ∇·j = 0` (`ChargeContinuityOn`) yields
the exact box balance rate `dQ_box/dt = -boxBoundaryFlux j a b t`
(`hasDerivAt_enclosedCharge_box`), exact charge conservation `Q(t₁) = Q(t₀)`
under vanishing outward current flux (`enclosedCharge_conserved_on_box`),
invariance of both continuity and box current flux under arbitrary `C²` curl
magnetization/vortex currents `j ↦ j + ∇ × M` (`T049`,
`chargeContinuity_invariant_under_curl_current`), and `C`-parity sign reversal
`(ρ_q, j) ↦ (-ρ_q, -j)` (`chargeConjugation_negates_charge_and_preserves_continuity`).
Under local differential Gauss's law `∇·E = ρ_q / ε₀` (`GaussLawOn`), Lean
proves the integral box Gauss flux identity `Φ_E = Q_box / ε₀`
(`gaussFlux_eq_enclosedCharge_div_eps0`), surface independence under
charge-free box enlargement (`gaussFlux_invariant_under_sourceFree_enlargement`),
and zero monopolar Gauss charge for both `T026` harmonic velocity fields
(`HarmonicVelocityOn`) and `T049` curl fields (`curl A`,
`harmonic_and_curl_fields_carry_zero_gaussCharge`). Linking `T050`, `T066`,
`T029`, and `T026`, Lean transfers energy-even / helicity-odd chirality parity
(`chirality_parity_energy_even_helicity_odd`) and proves that unquantized
classical Euler circulation scaling produces a continuum of charges whereas
Madelung phase-winding quantization `Γ = 2π n κ` yields discrete signed integer
charge multiples `n (2π κ_Q κ)` obstructing global scalar potentials
(`euler_circulation_scaling_fails_to_quantize_charge`). Bridging to `T058`,
`T036`, `T069`, and `T070`, Lean proves the proportional-current `g = 1` no-go
together with everywhere divergence-free Ruban vorticity correction currents
(`conservedCharge_currentMoment_g_factor_bridge`) and couples `Q / M_I` to
`K = M_I c² / E₀` (`chargeToMass_ratio_links_T069_T070`). Finally, Lean records
`α = Q² / (4π ε₀ ħ c)` as a reversible SI comparison identity
(`siFineStructure_comparison_reversible`), proves `C5` calibrated-permittivity
circularity (`calibrated_permittivity_charge_circularity_C5`) and `(Q, ε₀)`
rescaling non-identifiability from dimensionless `α` alone
(`calibrated_permittivity_not_identifiable_from_alpha`), formalizes the `D7`
`BLOCKED → OPEN` gate (`d7ChargeGateOpen`,
`d7ChargeGate_blocked_if_any_prerequisite_missing`) and comparison-only charge
falsifier (`charge_comparison_falsifies_disjoint_reference`), audits live
`T001` `CanonV0836` EM constant origins (`canon_em_inventory_provenance_audit`),
records `UNRESOLVED` provenance (`effectiveCharge_provenance_unresolved`), and
verifies full 7-component `SIDimension` homogeneity
(`effectiveCharge_si_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/EffectiveElectricCharge.lean`
  (581 lines; raw/LF SHA-256 `64b82fc6911e17eb82c74a313a8cf2edf0a56e217e11627349edd034f95a5d5c`)
  imported through `SST.lean`. `lake build SST` (3,211 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/EffectiveElectricCharge.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t071-windows/CERTIFICATE.json --evidence-dir .lake/certification/t071-windows`
  exited `0`:
  - G0: 69 theorem IDs, 2,026 registered declarations (`SST_T071` adds 25
    declarations: 6 definitions and 19 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 126 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,026 audited registered declarations (`public_theorem_count=2545`,
    `registered_public_count=1948`, `explicit_exclusion_count=597` unchanged);
    all 25 `SST_T071` declarations depend solely on allowlisted axioms (22 on
    `[propext, Classical.choice, Quot.sound]`, 3 on `∅`); zero unregistered
    public theorems, zero stale exclusions, zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T071` physical electric-charge provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T071 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including EM lanes), G9 empirical validation, Linux certification, and
  optional EulerBridge checks remain `NOT_RUN`. Gate `D7` remains `BLOCKED` and
  scientific status remains exploratory; no independent derivation of `e` or
  `α` is claimed.

[Lean module](SST/ElectronClosure/EffectiveElectricCharge.lean) ·
[Hypotheses and open obligations](Integration/T071_EFFECTIVE_ELECTRIC_CHARGE.md) ·
[Certificate](.lake/certification/t071-windows/CERTIFICATE.json)

## T070 · Electron rest energy (`D5`), anti-circularity (`C1`), energy bounds, and `T001–T081` back-mapping

Lean formalizes the RC9 Story 12 (`T070` / `D5`: `ElectronRestEnergy`)
mathematical contract and connects it directly back to twenty-three registered
earlier `SST_T0xx` theorem families (`T001`, `T004–T008`, `T015`, `T018–T020`,
`T024–T026`, `T032–T033`, `T036`, `T046`, `T053`, `T066–T069`, `T081`). Under
anti-circularity `C1`, Lean proves that Canon's horn rest energy
`hornRestEnergy ρ v r = ρ · 2π v² r³` satisfies
`hornRestEnergy (hornDensity m v r c) v r = m c²` tautologically for **every**
target mass `m` (`hornRestEnergy_circular_tautology`, including Canon's
calibrated `(v_*, r_c)` in `calibratedHornRestEnergy_eq_electronRestEnergy_tautology`),
inherits `T008` scale non-identifiability (`hornRestEnergy_scale_non_identifiable`),
and is strictly exceeded by `T025` full positive-cavitation rest energy
(`hollowCore_restEnergy_strictly_exceeds_horn`). Combining `T015`/`T036`/`T061`
Ruban positivity with `T066`/`T067` similarity, Lean proves that every certified
Ruban `T(2,3)` field with `Γ ≠ 0` has strictly positive Biot–Savart kinetic
energy yet realizes **every** target rest energy `E_target > 0` at fixed
geometry with invariant dimensionless helicity ratio and energy shape factor
(`ruban_restEnergy_pos_and_similarity_unbounded`). Lean further bridges physical
rest energy to the `T018` curl-cap helicity lower bound and Beltrami identity
(`restEnergy_helicity_lower_bound`), the `T026`/`T032` matched interior +
cut-domain exterior split and surface-independence bound
(`restEnergy_matched_cut_domain_and_interface_bound`), the `T019`/`T020`/`T024`
stationary-radius equilibrium rest energy and quadratic stability gap
(`equilibrium_restEnergy_at_stationaryRadius_and_gap`), and the `T046`/`T053`
affine twist-sector excess and lattice minimality
(`twist_sector_restEnergy_minimality_and_excess`). Across `D1 ↔ D3 ↔ D5`, Lean
proves `E(p) = E₀ γ` (`T081`) with `E₀` as strict global momentum-space minimum
on the constitutive D3 hyperbolic branch
(`restEnergy_global_minimum_on_relativisticBranch`), links `T004`/`T005`/`T006`
local swirl energy density to the Swirl Clock expansion
(`swirlEnergy_restDensity_clock_bridge`), separates the mass-equivalent
benchmark `E₀ / c²` from dynamical inertial mass `M_I` via
`M_I - E₀ / c² = (K - 1) (E₀ / c²)` with an explicit `K = 2` witness
(`restEnergy_benchmark_vs_inertialMass_distinction`), and decomposes
`M_I / m_e - 1` into independent `(K - 1)` and `(E₀ / (m_e c²) - 1)` error
terms (`restEnergy_relative_error_from_K_and_mass_ratio`). Finally, Lean
formalizes the target-free `D5` budget (`RestEnergyBudgetInputs`,
`totalRestEnergyInterval`, `restEnergyMassBenchmarkInterval`, `d5GateOpen`,
`benchmarkComparisonCompatible`), exact identity with `T033`'s
`independentMassInterval` (`restEnergyBudget_matches_t033_independentMassInterval`),
`BLOCKED` falsification whenever any of `D1`, `D2`, `D3`, non-circular
provenance, or `c > 0` fails (`d5Gate_blocked_if_any_prerequisite_missing`),
the rigorous `K`-window consistency envelope
(`d5_inertia_energy_consistency_envelope`), comparison-only CODATA falsification
and combined error-budget bounds (`benchmarkComparison_falsifies_disjoint_reference`),
`UNRESOLVED` provenance (`electronRestEnergy_provenance_unresolved`), and `T001`
SI dimensions (`electronRestEnergy_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/ElectronRestEnergy.lean`
  (588 lines; raw/LF SHA-256 `fe588eb34bcc02f1021911a74c48e06028dd11731c027a0821f6cc7debaedce4`)
  imported through `SST.lean`. `lake build SST` (3,210 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/ElectronRestEnergy.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t070-windows/CERTIFICATE.json --evidence-dir .lake/certification/t070-windows`
  exited `0`:
  - G0: 68 theorem IDs, 2,001 registered declarations (`SST_T070` adds 25
    declarations: 5 definitions and 20 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 125 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 2,001 audited registered declarations (`public_theorem_count=2526`,
    `registered_public_count=1929`, `explicit_exclusion_count=597`, adding the
    three Lean-generated `RestEnergyBudgetInputs.mk.{inj,injEq,sizeOf_spec}`
    exclusions); all 25 `SST_T070` declarations depend solely on allowlisted
    axioms (23 on `[propext, Classical.choice, Quot.sound]`, 2 on `∅`); zero
    unregistered public theorems, zero stale exclusions, zero unsafe
    declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T070` physical rest-energy provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T070 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including `D1–D5` dual CPU/GPU lanes), G9 empirical validation, Linux
  certification, and optional EulerBridge checks remain `NOT_RUN`. Gate `D5`
  remains `BLOCKED` and scientific status remains exploratory; no absolute
  electron-mass prediction or physical closure is claimed.

[Lean module](SST/ElectronClosure/ElectronRestEnergy.lean) ·
[Hypotheses and open obligations](Integration/T070_ELECTRON_REST_ENERGY.md) ·
[Certificate](.lake/certification/t070-windows/CERTIFICATE.json)

## T069 · Translational inertial mass, energy–momentum Hessian, density-rescaling audit, and `T001–T081` back-mapping

Lean proves the exact D1a central-difference diagonal and mixed Hessian stencils
on symmetric quadratic energy–momentum branches (`hessianDiagStencil_exact_on_quadratic`,
`hessianMixedStencil_exact_on_quadratic`), exact `O(h²)` convergence under
quartic remainders (`hessianDiagStencil_quartic_remainder_bound`), and Legendre
kinetic duality showing that a symmetric invertible inverse-inertia Hessian `A`
yields a symmetric inertial mass tensor `M_I = ⅟A` with `M_I v = P` and
`½ ⟨v, M_I v⟩ = ½ ⟨P, A P⟩` (`legendre_kinetic_duality`). For the Euler-only
density-rescaling audit (`λ = 0.1, 1, 10`), Lean proves `E, P, M_I ∝ λ` and
`H = ∇²_P E ∝ λ⁻¹` while the dimensionless inertia–energy ratio
`K = M_I v_ref² / E₀` is strictly invariant (`densityRescaled_inertia_and_K_invariant`);
under `T066`/`T067` two-parameter Biot–Savart vorticity similarity `(s, λ_Γ)`,
hydrodynamic inertia `P_phys² / E_phys` cancels `λ_Γ` identically and scales
purely as fluid mass `ρ s³` (`similarityScaled_hydrodynamic_inertia_eq_fluid_mass_scaling`),
while `K_hyd = c_M / c_E` is pure geometry and `K_rel = K_hyd · (c / v_char)²`
cannot be fixed to `1` by Euler alone (`euler_dimensionless_K_rel_scales_with_speed`).
Linking directly back to `T006`, `T068`, `T004`, and `T081`, Lean proves
`M_I = massEquivalentDensity E₀ c ↔ K = 1` (`inertialMass_eq_restEnergyMass_iff_K_eq_one`),
separates `K = 1` (`E₀ / c²`) from the RC10 S4 excluded claim `K = 2` (`2 E₀ / c²`,
`inertialMass_one_vs_two_energy_ratios_distinct`), and on the constitutive D3
hyperbolic branch `E(p) = √(c² p² + E₀²)` (`relativisticBranchEnergy`) proves
the exact first and second derivatives (`hasDerivAt_relativisticBranchEnergy`,
`hasDerivAt_relativisticGroupSpeed`), rest-frame inertia `M_I(0) = E₀ / c²`
(`K = 1`), and moving longitudinal inertia
`M_L(p) = (E₀ / c²) · (lorentzGamma (v_g / c))³`
(`relativisticBranch_rest_hessian_and_longitudinal_inertia`). Connecting to
`T048` (`SchurComplement`), Lean proves block-Hessian Schur compression under
internal-shape elimination (`constrained_inertia_schur_compression`), scalar
internal-relaxation mass increase `M_eff ≥ M_bare` (`constrained_inertia_internal_softening`),
and axis-permutation determinant invariance (`hessian_axis_permutation_det_invariant`).
Finally, Lean proves `SO(3)` equivariance of `∫ x × ω` and `∫ ‖x‖² ω`
(`T015`/RC10 S4, `hydrodynamicMoments_orthogonal_equivariance`), collinear
effective inertial mass `ρ • P_hd = m_eff • d` and circulation invariance
(`collinear_effective_inertial_mass_law`, `collinear_effective_mass_circulation_invariant`),
the `T007`/`T008`/`T025` calibrated-horn and hollow-cavitation circularity guard
(`calibrated_horn_inertia_circularity_guard`), unresolved provenance (`T033`,
`inertialMass_provenance_unresolved`), and `T001` SI dimensions
(`inertialMass_dimensions`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/InertialMass.lean`
  (518 lines; raw/LF SHA-256 `e8fbafe53b9496d29528aed1c20f23f6d5612cf99aa98f74408632ea0281a1bf`)
  imported through `SST.lean`. `lake build SST` (3,209 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/InertialMass.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t069-windows/CERTIFICATE.json --evidence-dir .lake/certification/t069-windows`
  exited `0`:
  - G0: 67 theorem IDs, 1,976 registered declarations (`SST_T069` adds 26
    declarations: 5 definitions and 21 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 124 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 1,976 audited declarations; all 26 `SST_T069` declarations depend
    solely on allowlisted axioms (24 on `[propext, Classical.choice, Quot.sound]`,
    2 on `∅`); zero unregistered public declarations, zero stale exclusions,
    zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T069` physical inertial-mass provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T069 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity
  (including `D1a–D1d` dual CPU/GPU lanes), G9 empirical validation, Linux
  certification, and optional EulerBridge checks remain `NOT_RUN`. Scientific
  status remains exploratory; no `M_I = 2 E₀ / c²`, absolute electron mass
  (`T070`), or fine-structure identification (`T074`) is claimed.

[Lean module](SST/ElectronClosure/InertialMass.lean) ·
[Hypotheses and open obligations](Integration/T069_INERTIAL_MASS.md) ·
[Certificate](.lake/certification/t069-windows/CERTIFICATE.json)

## T068 · Independent swirl speed, Galilean frame freedom, D3 causal dispersion, and `T001–T081` back-mapping

Lean proves Galilean boost invariance of unforced constant-density
incompressible Euler on `ℝ × E` (`galileanBoost_incompressibleEulerOn`),
preserving closed-loop circulation (`T002`/`T009`,
`galileanBoost_preserves_closed_circulation`) while shifting pointwise lab-frame
velocity by any vector `V` (`galileanBoost_shifts_pointwise_velocity`), together
with fixed-geometry (`s = 1`) speed non-selection and superluminal scale
witnesses above any ceiling `c > 0` (`euler_swirlSpeed_not_selected_by_scale_invariance`,
`euler_admits_superluminal_scale_witness`). Under an explicit constitutive
isotropic hyperbolic D3 dispersion `ω(k) = √(c_s² k² + m₀²)`, Lean proves the
exact group velocity `v_g = dω/dk = c_s² k / ω(k)` (`hasDerivAt_causalDispersionOmega`),
strict subluminality `|v_g| < c_s` for `m₀ ≠ 0` (`causalDispersion_groupSpeed_abs_le`),
gapless acoustic limit `v_phase = v_group = c_s` (`causalDispersion_low_freq_limit`),
hyperbolic identity `v_phase · v_group = c_s²` (`causalDispersion_phase_mul_group_eq_sq`),
and the unified `T004`/`T005`/`T081` bridge (`causalGroupSpeed_swirlClock_and_lorentz`,
`subluminal_boost_vs_galilean_addition`). Non-circular speed recovery is proved
and back-mapped across fourteen earlier `T0xx` families: Swirl Clock inversion
`v = c √(1 - S²)` (`T004`/`T081`, `independentSwirlSpeed_of_swirlClock`),
radius-free `(Γ, ω_c)` recovery `v = √(Γ ω_c / (2π))` (`T002`/`T003`,
`independentSwirlSpeed_of_circulation_and_frequency`), profile-generalized
Option-B radius inversion (`T024`/`T066`/`T067`,
`independentSwirlSpeed_of_profile_radius`), full-rank `(E, H)` and `(P, J)`
velocity-scale recovery (`T066`/`T067`, `independentSwirlSpeed_of_energy_and_helicity`,
`independentSwirlSpeed_of_impulse_and_angularImpulse`), and local swirl energy
density `ε = ρ v²` with subluminal gate `ε / c² ≤ ρ` (`T006`/`T004`,
`independentSwirlSpeed_of_swirlEnergyDensity`). Mass–radius non-identifiability
(`T007`/`T008`, `swirlSpeed_not_identifiable_from_mass_and_radius_alone`) and the
target-calibrated Canon bridge `v_* = α c / 2` (`T003`/`T004`/`T066`,
`calibratedSwirlSpeed_clock_and_compton_bridge`) keep independent provenance
explicitly `UNRESOLVED`.

- **Lean module & zero-warning build.** `SST/ElectronClosure/IndependentSwirlSpeed.lean`
  (606 lines; raw/LF SHA-256 `2ca3d7797322347d53533a4be442e377339aa573392db9f3cec9b72e3dfb11a0`)
  imported through `SST.lean`. `lake build SST` (3,208 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/IndependentSwirlSpeed.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t068-windows/CERTIFICATE.json --evidence-dir .lake/certification/t068-windows`
  exited `0`:
  - G0: 66 theorem IDs, 1,950 registered declarations (`SST_T068` adds 25
    declarations: 4 definitions and 21 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 123 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 1,950 audited declarations; all 25 `SST_T068` declarations depend
    solely on allowlisted axioms (`[propext, Classical.choice, Quot.sound]` / `∅`);
    zero unregistered public declarations, zero stale exclusions, zero unsafe
    declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T068` physical swirl-speed provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T068 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity,
  G9 empirical validation, Linux certification, and optional EulerBridge checks
  remain `NOT_RUN`. Scientific status remains exploratory; no absolute electron
  mass (`T070`) or fine-structure identification (`T074`) is claimed.

[Lean module](SST/ElectronClosure/IndependentSwirlSpeed.lean) ·
[Hypotheses and open obligations](Integration/T068_INDEPENDENT_SWIRL_SPEED.md) ·
[Certificate](.lake/certification/t068-windows/CERTIFICATE.json)

## T067 · Independent core radius, profile-shape freedom, and identifiability

Lean proves fixed-circulation (`λ = 1`) classical Euler spatial-dilation
non-selection of absolute core radius and slenderness invariance
(`euler_coreRadius_not_selected_by_scale_invariance`,
`slendernessRatio_scale_invariant`), with a constructive Ruban `T(2,3)` witness
realizing arbitrary positive support radius `a > 0` and nonzero circulation
while preserving slenderness strictly below the certified reach fraction,
dimensionless helicity ratio, and kinetic-energy shape factor
(`ruban_realizes_arbitrary_coreRadius_with_same_slenderness`). Generalizing
T019's cylindrical core shell kinetic integral to arbitrary radial profiles
`r ↦ v f(r / a)` introduces `profileCoreFactor f = π ∫₀¹ r f(r)² dr`
(`shellKineticEnergy_profile_scaling`) with unique minimizer
`y_* = √(A / (2 α))` (`profileNormalizedEnergy_unique_minimizer`); comparing
uniform `f₁ ≡ 1` (`π / 2`, recovering T024 identically) against linear/Rankine
`f₂(u) = u` (`π / 4`, identical boundary speed `f(1) = 1`) shifts the
stationary core radius by `√2` (`profile_shape_freedom_shifts_coreRadius`),
formally certifying the RC9 T067 profile-shape residual freedom. The module
further separates horn, local core, reach, and GP healing radii with T021
contact compression, T034/T035 physical-radius uncertainty enclosures, and
healing-length ratio freedom (`coreRadius_reach_upper_bound`,
`contact_compresses_coreRadius_below_optionB`,
`coreRadius_enclosure_of_uniform_remainder`,
`coreRadius_enclosure_of_remainder_deriv`,
`healingLength_coreRadius_ratio_freedom`), proves full-rank independent recovery
from `(E, H, v)` and `(P, J)` (`L = c_P J / (c_J P)`, determinant `-1`) versus
T008 mass–speed non-identifiability (`coreRadius_not_identifiable_from_mass_and_speed_alone`),
and proves the C2/C4 circularity tautology showing T024 at Canon
`Γ₀ = 2π r_c v_*` identically returns `r_c` (`calibratedT024_recovers_input_radius`).

- **Lean module & zero-warning build.** `SST/ElectronClosure/IndependentCoreRadius.lean`
  (555 lines; raw/LF SHA-256 `85ed634f15b8268889fa7eab2f1f4fbe86b62054afd263cc727024a520a4f311`)
  imported through `SST.lean`. `lake build SST` (3,207 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/IndependentCoreRadius.lean`
  **PASS** (exit `0`, zero warnings, zero `sorry`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t067-windows/CERTIFICATE.json --evidence-dir .lake/certification/t067-windows`
  exited `0`:
  - G0: 65 theorem IDs, 1,925 registered declarations (`SST_T067` adds 25
    declarations: 4 definitions and 21 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 122 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 1,925 audited declarations; all 25 `SST_T067` declarations depend
    solely on allowlisted axioms (`[propext, Classical.choice, Quot.sound]` / `∅`);
    zero unregistered public declarations, zero stale exclusions, zero unsafe
    declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T067` physical core-radius provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T067 checks) and
    all **170/170** Python regression tests `PASS`. `Releases/` remains untouched.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity,
  G9 empirical validation, Linux certification, and optional EulerBridge checks
  remain `NOT_RUN`. Scientific status remains exploratory; no absolute electron
  mass (`T070`) or fine-structure identification (`T074`) is claimed.

[Lean module](SST/ElectronClosure/IndependentCoreRadius.lean) ·
[Hypotheses and open obligations](Integration/T067_INDEPENDENT_CORE_RADIUS.md) ·
[Certificate](.lake/certification/t067-windows/CERTIFICATE.json)

## Story 05 · Same-state current coupling, physical rotation action / spinor obligations, and independent anomaly testing

Closed the formal mathematical and diagnostic obligations of Story 05 in the
focused verification module `Verification/SameStateEmSpinAnomaly.lean`
(1,531 lines; LF/raw SHA-256
`d343d7cda5470b80a1c2cad063c4167491b30fce41a6b9bcac52793fcbdb385d`), linking
Story 02's pressure class, Story 04's KKS symplectic reduction, and P6's T058 /
T059 protocols while keeping all unresolved physical gates explicit.

- **Focused Lean build, kernel replay, and axiom audit (`PASS`).**
  - `lean -DwarningAsError=true Verification/SameStateEmSpinAnomaly.lean` exited
    `0` (0 warnings, 0 errors, 0 `sorry`).
  - `leanchecker Verification.SameStateEmSpinAnomaly --verbose` exited `0`.
  - `#print axioms` on all 47 audited public declarations depends solely on
    `[propext, Classical.choice, Quot.sound]`.
  - **Part 1 (`same-state-current`):** derives exact whole-space Lamb–Saffman
    moment identities with vanishing cutoff boundary terms
    (`linearMomentum_eq_rho_hydrodynamicImpulse_of_decay` under
    `O((1 + ‖x‖)⁻⁴)`, `momentumAngularMoment_eq_rho_hydrodynamicAngularImpulse_of_decay`
    under `O((1 + ‖x‖)⁻⁵)`, plus sharpness
    `not_integrable_norm_mul_inv_one_add_norm_pow_four`), defines
    `SameStateEmSystem` on one carrier, and proves `totalCurrent_div_free`,
    `t058_full_vector_criterion`, `g_eq_one_of_mem_tangentKernel` (full Story 04
    kernel), `biotSavart_drift_projection_law`, `t058_drift_projection_balance`,
    `pure_translation_g_factor_formula`, and `parallel_axis_origin_constraint`.
  - **Part 2 (`spin-action`):** proves `kksQuotient_rotation_hamiltonian_identity`
    (showing `ρ • ⟪Ω, J_hd⟫` is the exact Hamiltonian moment map on Story 04's
    reduced quotient), conservation and origin shift of
    `physicalRotationAction` (`physicalRotationAction_conserved`,
    `physicalRotationAction_origin_shift`), independent half-quantum action
    equivalence (`IndependentActionQuantization`,
    `halfIntegerAction_iff_spinMagnitude`), exact `SO(3)` non-spinorial
    obstruction (`rotAxis_two_pi`, `classicalVorticityRotation_not_spinorial`),
    and separate typed proof obligations `SpinorialLiftObligation` (`U(2π) = -Id`,
    `U(4π) = +Id`) and `ExchangeStatisticsObligation`
    (`fermionic_exchange_implies_pauli_exclusion`).
  - **Part 3 (`anomalous-coefficient`):** proves the general `(p, q)` fourth-order
    geometric expansion from T055 with zero `α` input
    (`torusGeometricAnomaly_general_fourthOrder_remainder`), the `T(2, 3)` sign
    obstruction (`torus23_geometricAnomaly_neg_of_small`), the universal
    exclusion of pure quadratic `T(p, 2)` models from the registered QED window
    for all `p : ℕ` (`torus_q2_no_pure_quadratic_qed_match`), algebraic forcing
    of `a₁ = 9/5` and the `a₂` window (`torus32_general_expansion_leading_and_window`),
    the Fan et al. (2023) `3σ` `UncertaintyBudget` / `ComparisonVerdict` gate
    (`evaluateIntervalVerdict_spec`, `torus32_taylor_diagnostics_against_fan2023`:
    `rejected` at `b = 1/10`, `inconclusive` at `b = 77/500`), and the explicit
    joint-closure blocker (`JointSameStateClosureContract`,
    `jointClosure_blocked_by_current_unresolved_gates`).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/story05-same-state-em-spin-anomaly/CERTIFICATE.json --evidence-dir .lake/certification/story05-same-state-em-spin-anomaly`
  exited `0`: 64 theorem IDs, 1,900 audited declarations, 121 replayed kernel
  modules, 48 checked constant entries, G5 audit execution `PASS` (independent
  physical routes `UNRESOLVED`), and **170/170** Python regression tests `PASS`.
  `git diff --stat -- Releases/` remains empty. G7–G9, Linux certification,
  prospective physical `a_e` / joint Electron Closure comparison, and optional
  EulerBridge checks remain `NOT_RUN`.

[Story 05 report](Integration/STORY05_SAME_STATE_EM_SPIN_ANOMALY.md) ·
[Story 05 plan](.cursor/plans/✅done/✅epic_archiefopvolging/✅story05_onafhankelijke_stroom_spin_anomalie.plan.md) ·
[Archived epic](.cursor/plans/✅done/✅epic_archiefopvolging/✅epic.plan.md) ·
[Certificate](.lake/certification/story05-same-state-em-spin-anomaly/CERTIFICATE.json)

## Story 04 · Whole-space Euler impulse conservation, KKS reduction, and action–inertia readiness

Closed the three Story 04 obligations in the focused verification module
`Verification/EulerImpulseReduction.lean` (2,336 lines; LF/raw SHA-256
`7b8d312f04f708a83588d06ca56e645f59edea80659b87d70d07e2ae6d27d11a`), deriving
whole-space conservation of `P_hd` and `J_hd`, the `‖x‖⁻³` decay barrier
against absolute velocity moments, the full KKS tangent kernel and symplectic
reduction on the quotient space, and dynamic/readiness laws on Story 02's
solution class.

- **Focused Lean build, kernel replay, and axiom audit (`PASS`).**
  - `lean -DwarningAsError=true Verification/EulerImpulseReduction.lean` exited
    `0` (0 warnings, 0 errors, 0 `sorry`).
  - `leanchecker Verification.EulerImpulseReduction --verbose` exited `0`.
  - `#print axioms` on all 42 audited public declarations depends solely on
    `[propext, Classical.choice, Quot.sound]` (41 declarations) or `∅`
    (`story04_preserves_spinHalf_boundary`).
  - **Part 1 (`impulse-conservation`):** defines
    `WholeSpaceEulerVorticityClass` (`IncompressibleEulerOn`, `C²` `(u, p)`,
    `C²` joint / `C^∞` spatial `ω`, uniform compact support in `closedBall 0 R`,
    whole-space Biot–Savart `u`), proves exact translation/`SO(3)` symmetries
    (`biotSavartVelocity_translate`, `kineticEnergy_translate`,
    `biotSavartVelocity_rotAxis`, `kineticEnergy_rotAxis`), Noether Lamb
    cancellations (`biotSavart_integral_cross_eq_zero`,
    `biotSavart_integral_cross_moment_eq_zero`), Helmholtz transport
    (`helmholtz_vorticity_eq`), exact conservation
    (`hydrodynamicImpulse_hasDerivAt_zero` / `hydrodynamicImpulse_conserved`,
    `hydrodynamicAngularImpulse_hasDerivAt_zero` /
    `hydrodynamicAngularImpulse_conserved`), and the decay barrier
    `not_integrable_inv_one_add_norm_cube` showing `O(‖x‖⁻³)` does not support
    absolute velocity moments (`∫ v`, `∫ x × v`).
  - **Part 2 (`kks-reduction`):** equips `SolenoidalVariation` with a Lie
    bracket `kksBracket` satisfying `kksBracket_jacobi`, characterizes the full
    kernel `tangentKernel ω = LinearMap.ker (tangentAction ω)` four ways
    (`mem_tangentKernel_iff`), proves strict containment of P5 vortex-line
    relabelings (`lineRelabeling_strictly_contained_in_tangentKernel`), descends
    the KKS 2-form to `ReducedIsovorticalTangent ω := SolenoidalVariation ⧸
    tangentKernel ω` (`kksQuotientForm`, `kksQuotientForm_skew`), and proves
    exact weak non-degeneracy (`kksQuotientForm_nondegenerate`) and Cartan
    closedness (`kksForm_directional_deriv`, `kksForm_closed_cartan`).
  - **Part 3 (`physical-action-readiness`):** proves the exact parallel-axis
    shift law (`hydroAngularImpulse_translate_eq`), KKS Hamiltonian
    characterization of Story 02's `EulerRigidMotion` class
    (`relativeEquilibrium_iff_kks_hamiltonian`), dynamical collinearity
    (`translatingEquilibrium_drift_parallel_impulse`,
    `rotatingEquilibrium_spin_parallel_impulse`), group-velocity law
    (`groupVelocity_energy_impulse_identity`), and the pinned
    `ActionInertiaReadiness` contract (`effectiveMass`,
    `physicalImpulse_eq_mass_smul_drift`, `story04_preserves_spinHalf_boundary`).
    Equilibrium existence, independent `ρ`/`m_e`, and quantum spin-½ remain
    explicitly `OPEN` / `UNRESOLVED`.
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/story04-euler-impulse-reduction/CERTIFICATE.json --evidence-dir .lake/certification/story04-euler-impulse-reduction`
  exited `0`: 64 theorem IDs, 1,900 audited declarations, 121 replayed kernel
  modules, 48 checked constant entries, G5 audit execution `PASS` (independent
  physical routes `UNRESOLVED`), and **170/170** Python regression tests `PASS`.
  `git diff --stat -- Releases/` remains empty. G7–G9, Linux certification, and
  optional EulerBridge checks remain `NOT_RUN`.

[Story 04 report](Integration/STORY04_EULER_IMPULSE_REDUCTION.md) ·
[Story 04 plan](.cursor/plans/✅done/✅epic_archiefopvolging/✅story04_euler_impulsen_en_reductie.plan.md) ·
[Certificate](.lake/certification/story04-euler-impulse-reduction/CERTIFICATE.json)

## Story 03 · Quantitative torus tube geometry (`T(3, 2)`, even `q = 2`)

Froze the positive coprime torus knot `T(3, 2)` (`p = 3`, even `q = 2`,
`R₀ = 1`, `b = 77/500`) in the focused verification module
`Verification/QuantitativeTorusGeometry.lean` (1,246 lines; LF/raw SHA-256
`965775abd5dff6dd4b9463f3147b9e548c1fdc4b5bd69621016fdbdccca61d5f`) and proved
four explicitly separated quantitative claims without conflating ribbon width,
tubular injectivity, Federer metric reach, or T015 coherent-tube realization.

- **Focused Lean build, kernel replay, and axiom audit (`PASS`).**
  - `lean -DwarningAsError=true Verification/QuantitativeTorusGeometry.lean`
    exited `0` (0 warnings, 0 errors, 0 `sorry`).
  - `leanchecker Verification.QuantitativeTorusGeometry --verbose` exited `0`.
  - `#print axioms` on all 21 audited public declarations depends solely on `∅`
    or `[propext, Classical.choice, Quot.sound]`.
  - **Claim 1 (Metric reach):** `T32_reach_ge_certifiedRadius` proves
    `HasReachAtLeast (torusCenterlineImage 3 2 1 (77/500)) (28077/400000)`
    (unique nearest point `IsUniqueNearestPt` via exact 1D chord bounds,
    double-MVT normal acceleration bound `6733/500`, periodicity, compactness,
    and Fermat's theorem).
  - **Claim 2 (Chart Jacobian & injectivity, kept separate from reach):**
    `T32_tubular_jacobian_claim` (`J > 0` on `closedDisk (28077/400000)`) and
    `T32_tubular_injective_claim` (global injectivity on
    `[0, 2π) × openDisk (28077/400000)`).
  - **Claim 3 (Constructive safe width & even-`q` T056 linking):**
    `T32_uniform_normal_separation` (`ε₀ = 28077/400000`),
    `T32_center_circle_gap_explicit` (`g = 1/8` for `|t| ≥ π/6`),
    `T32_meridian_linking_eq_one_explicit` (`Lk(C, M_ε) = +1` for all
    `ε ∈ Ioo 0 (1/8)`), and `T32_woundRibbon_selfLinking_explicit`
    (`SL = m - 6` for all `m : ℤ` and all `ε ∈ Ioo 0 (28077/400000)`, plus
    zero-linking control at `m = 6`, with no existential width witness).
  - **Claim 4 (Concrete `CoherentRibbon` & T015 realization):**
    `T32_strandTube_coherentRibbon` at `aStar = 28077/800000` and
    `width = 28077/2400000`, and `T32_coherentTube_total_helicity` giving
    `Helicity.total u region t = Γ² (m - 6)` for any `SelfRealization` (plus
    `Γ = 0` and `m = 6` controls). Full Biot–Savart `SelfRealization` for a
    `T(3, 2)` Piola vorticity field and uniform-in-`(p, q)` bounds remain
    explicitly separate open items.
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/story03-quantitative-torus-geometry/CERTIFICATE.json --evidence-dir .lake/certification/story03-quantitative-torus-geometry`
  exited `0`: 64 theorem IDs, 1,900 audited declarations, 121 replayed kernel
  modules, 48 checked constant entries, G5 audit execution `PASS` (independent
  physical routes `UNRESOLVED`), and **170/170** Python regression tests `PASS`.
  `git diff --stat -- Releases/` remains empty. G7–G9, Linux certification, and
  optional EulerBridge checks remain `NOT_RUN`.

[Story 03 report](Integration/STORY03_QUANTITATIVE_TORUS_GEOMETRY.md) ·
[Story 03 plan](.cursor/plans/✅done/✅epic_archiefopvolging/✅story03_kwantitatieve_torusbuisgeometrie.plan.md) ·
[Certificate](.lake/certification/story03-quantitative-torus-geometry/CERTIFICATE.json)

## Story 02 · Material energy–impulse derivative, weak-pressure converse, and candidate test

Closed the two open variational bridges after RC10 P4/P5 in the focused
verification module `Verification/MaterialEnergyPressure.lean` (1,381 lines;
LF/raw SHA-256 `34dd3effe8c34bd694a70b400b1632e5bd4fd6bf2033d6f596e1216d4ee4d7e6`)
and applied the resulting T064 criterion to concrete Ruban `T(2,3)` candidates.
Concrete equilibrium existence remains explicitly `OPEN`.

- **Focused Lean build, kernel replay, and axiom audit (`PASS`).**
  - `lean -DwarningAsError=true Verification/MaterialEnergyPressure.lean` exited
    `0` (0 warnings, 0 errors, 0 `sorry`).
  - `leanchecker Verification.MaterialEnergyPressure --verbose` exited `0`.
  - `#print axioms` on all 25 public definitions and theorems depends solely on
    `[propext, Classical.choice, Quot.sound]`.
  - Proves uniform `C⁰(B̄_R)` bounds (`exists_biotSavart_kineticEnergy_bound`,
    `abs_biotSavartCrossEnergy_le`, `norm_hydrodynamicImpulse_le_of_support_ball`,
    `norm_hydrodynamicAngularImpulse_le_of_support_ball`), exact differentiation
    along nonlinear `UniformTangentPath` and smooth finite-time T049
    `MaterialPushForward` flows
    (`materialPushForward_constrainedEnergyImpulse_hasDerivAt_zero`), the exact
    weak-pressure converse on `ℝ³` via `ContDiffBump` curl tests and the convex
    Poincaré lemma (`bodyPressure_iff_weak_relativeLamb_zero`,
    `eulerPressure_iff_variational_stationarity`), upgraded P1 variational
    obstruction (`p1Control_exists_nonzero_variation_of_antipodal_strain`),
    concrete `m = 3` (`H = -3`) `twistedCandidate` T064 equivalence, and
    certified tubular injectivity/Jacobian for the P4A quadrupole candidate
    (`ε = 3/250`, `φ₀ = 0`).
- **Exploratory two-resolution numerical probe (`PASS`, not interval-certified).**
  `python -B Verification/story02_candidate_pressure_probe.py` (coarse
  `360×18×28` vs fine `520×24×36`, 2.74 s) confirms nonzero antipodal normal
  strain on the P1 control (`-0.146203`, `Δ ≤ 5.1e-5`), on Candidate 1 (`m = 3`,
  `-0.146651`, `Δ ≤ 4.1e-5`), and on Candidate 2 (`ε = 3/250, φ₀ = 0`: reduces
  `t = π/6, θ = π/4` by 91.5% to `+0.012390`, but leaves sign-stable residuals
  at `t = 0` (`+0.086409`), `t = π/3` (`+0.058048`), and `θ = 0` (`-0.026456`,
  `Δ = 2.7e-5`)).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/story02-material-energy-pressure/CERTIFICATE.json --evidence-dir .lake/certification/story02-material-energy-pressure`
  exited `0`: 64 theorem IDs, 1,900 audited declarations, 121 replayed kernel
  modules, 48 checked constant entries, G5 audit execution `PASS` (independent
  physical routes `UNRESOLVED`), and **170/170** Python regression tests `PASS`.
  `git diff --stat -- Releases/` remains empty. G7–G9, Linux certification, and
  optional EulerBridge checks remain `NOT_RUN`.

[Story 02 report](Integration/STORY02_MATERIAL_ENERGY_PRESSURE.md) ·
[Story 02 plan](.cursor/plans/✅done/✅epic_archiefopvolging/✅story02_materiele_energievariatie_en_druk.plan.md) ·
[Probe JSON](Integration/STORY02_CANDIDATE_PRESSURE_PROBE.json) ·
[Certificate](.lake/certification/story02-material-energy-pressure/CERTIFICATE.json)

## Story 01 · Historical release verification (`RC6.3`, `RC6.4`, `RC6.5.2`, `RC7`, `RC8`, `RC10`)

Restored reproducible export verification across all six preserved release folders
without modifying any original archive, certificate, or acceptance file under
`Releases/` (`git diff --stat -- Releases/` is empty).

- **Historical schema compatibility without weakening new releases.**
  - `Verification/certification_report.py` accepts historical schema-2
    `formal_integrity_counts` omitting `"definitions"` only when
    `expected["definitions"] == 0` and all 15 remaining fields match identically;
    `write_report` continues to emit `"definitions"` unconditionally.
  - `Verification/release_publish.py` keeps the strict standard `check_release`
    path unchanged for standard releases (`RC6.3`, `RC6.4`, `RC6.5.2`, `RC7`, and
    all future releases) and adds explicit, source-bound verification modes for
    historical `mathematical_research_package` distributions
    (`historical_research_package_promoted` for `RC8`;
    `historical_research_package_linux_only` for `RC10`) while refusing any
    `verification_mode` release as an accepted baseline in `check_publication_parent`.
- **Per-release verification results (`export_release.py --verify-only` & `--test-isolated`).**
  - `RC6.3`, `RC6.4`, `RC6.5.2`, `RC7`: directory `--verify-only` `PASS`
    (`standard`, 0 residuals), 20/20 standalone ZIPs `PASS`, isolated Python tests
    `PASS` on both `SOURCE` and `REVIEW` (`135`, `135`, `136`, `140` tests).
  - `RC8`: directory `--verify-only` `PASS` (`historical_research_package_promoted`,
    3 documented promotion residuals), 5/5 standalone ZIPs `PASS`, isolated Python
    tests `PASS` on `SOURCE` (`161`) and `REVIEW` (`161`).
  - `RC10`: directory `--verify-only` `PASS`
    (`historical_research_package_linux_only`, 5 explicitly reported structural
    packaging residuals); standalone `SOURCE.zip` `PASS` and `--test-isolated`
    `PASS` (`167` tests); standalone `CERTIFICATION_EVIDENCE`,
    `NUMERICAL_EVIDENCE`, `REVIEW` and `COMPLETE` fail standalone `verify_zip`
    on missing `ARTIFACT_MANIFEST.json`; `RC10_REVIEW.zip` (7 metadata files,
    3,847 bytes) fails standalone self-inspection. A separate packaging-revision
    proposal (`v0.3.1-RC10-r1`, unexecuted) is recorded in the Story 01 report.
  - Sealed RC8 plan package: 13/16 files match `SHA256SUMS.txt`; the 3 differing
    files (`README.md`, `✅epic.plan.md`, `✅story11_rc8_release_certification.plan.md`)
    are reconciled against commits `de863aa3` and `de1e438e`.
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/story01-historical-verifier/CERTIFICATE.json --evidence-dir .lake/certification/story01-historical-verifier`
  exited `0`: 64 theorem IDs, 1,900 audited declarations, 121 replayed kernel
  modules, 48 checked constant entries, G5 audit execution `PASS` (independent
  physical routes `UNRESOLVED`), and **170/170** Python regression tests `PASS`
  (including tampered archive bytes, forged index fields, and schema-2 count
  regressions). G7–G9, Linux certification, and optional EulerBridge checks
  remain `NOT_RUN`.

[Story 01 report](Integration/STORY01_HISTORICAL_RELEASE_VERIFICATION.md) ·
[Story 01 plan](.cursor/plans/✅done/✅epic_archiefopvolging/✅story01_historische_releaseverificatie.plan.md) ·
[Certificate](.lake/certification/story01-historical-verifier/CERTIFICATE.json)

## T066 · Independent circulation scale, Euler similarity non-selection, and identifiability

Lean proves two-parameter `(s, λ)` similarity invariance of whole-space unforced
constant-density incompressible Euler (`eulerScaled_incompressibleEulerOn`) and
shows that circulation along a dilated curve scales by `λ`, establishing that
classical Euler dynamics alone cannot select an absolute circulation scale
(`euler_circulation_not_selected_by_scale_invariance`). For whole-space
Biot–Savart fields, velocity scales as `λ/s`, kinetic energy as `λ² s`,
helicity as `λ²`, linear hydrodynamic impulse as `λ s²`, and angular
hydrodynamic impulse as `λ s³`, leaving `H / Γ²` and `E / (Γ² L)` strictly
invariant; the certified Ruban `T(2,3)` carrier realizes every nonzero
circulation with identical dimensionless invariants. On the identifiability
side (TC07 / D2), Lean proves continuous non-identifiability of `Γ = 2π r v`,
separation of horn radius `r_c` from local core radius `a_core`, unique rank-2
recovery of `(Γ, L)` from `(E, H)`, `(E, P)`, or `(E, J)` versus rank-1
degeneracy of `(Γ, H)`, Madelung phase-winding quantization `Γ = 2π n κ` with
T026 potential obstruction and T024 stationary radius `|n| κ / v`, and the
calibrated Canon contrast `Γ₀ = π α² ħ / (2 m_e)`.

- **Lean module & zero-warning build.** `SST/ElectronClosure/IndependentCirculation.lean`
  (LF SHA-256 `6fa8c71230c303f019981cd63f9b6e1a07c0483610b0e5c4196621dd8be3ce08`)
  imported through `SST.lean`. `lake build SST` (3206 jobs) and
  `lake env lean -DwarningAsError=true SST/ElectronClosure/IndependentCirculation.lean`
  **PASS** (exit `0`, zero warnings).
- **Online Windows certification G0–G6 PASS.**
  `LEAN_NUM_THREADS=1 python -B Verification/certify.py --report .lake/certification/t066-windows/CERTIFICATE.json --evidence-dir .lake/certification/t066-windows`
  exited `0` (an initial default-thread `leanchecker` attempt hit OOM on Windows
  before rerunning with `LEAN_NUM_THREADS=1`).
  - G0: 64 theorem IDs, 1,900 registered declarations (`SST_T066` adds 26
    declarations: 3 definitions and 23 theorems); 3 pinned external files,
    20 Canon locators, 48 constant locators, and 7 Workbench locators verified.
  - G1: 48 checked constant inventory entries.
  - G2: 121 replayed kernel modules (`lake env leanchecker SST --verbose`).
  - G3/G4: 1,900 audited declarations; all 26 `SST_T066` declarations depend
    only on `[propext, Classical.choice, Quot.sound]`; zero unregistered public
    theorems, zero stale exclusions, and zero unsafe declarations.
  - G5: all five dependency audits `PASS` execution; independent physical routes
    and `SST_T066` physical circulation provenance remain `UNRESOLVED`.
  - G6: `Verification/BoundarySmoke.lean` (including four new T066 checks) and
    all 167 Python regression tests `PASS`.
- **Unexecuted gates.** G7 independent review, G8 Workbench numerical parity,
  G9 empirical validation, Linux certification, and optional EulerBridge checks
  are `NOT_RUN`. Scientific status remains exploratory; no absolute electron
  mass (`T070`) or fine-structure identification (`T074`) is claimed.

[Lean module](SST/ElectronClosure/IndependentCirculation.lean) ·
[Hypotheses and open obligations](Integration/T066_INDEPENDENT_CIRCULATION.md) ·
[Certificate](.lake/certification/t066-windows/CERTIFICATE.json)

## Plan archive audit and follow-up

- **Plan archive.** Validated the YAML, completion status and local evidence links for 98 archived plan files and the five new follow-up stories. The sealed RC8 package retains 25 link exceptions and three checksum discrepancies recorded in the audit. [Audit](.cursor/plans/✅done/✅epic_archiefopvolging/AUDIT.md) · [Archived epic](.cursor/plans/✅done/✅epic_archiefopvolging/✅epic.plan.md)
- **Historical package checks.** All 30 ZIP CRC checks and 83 exact-byte checksum entries passed for RC6.3, RC6.4, RC6.5.2, RC7, RC8 and RC10. The current directory verifier failed for each of the six release directories. The two failure groups and their observed schema or index differences are recorded in the audit.
- **Standard certification attempt.** The library build and kernel replay of 120 modules passed. During the run the working tree gained the `SST.ElectronClosure.IndependentCirculation` import. The axiom audit included that module and the earlier kernel replay did not. The mixed module inventory caused exit 1 with `Axiom audit and kernel replay module sets differ`. The remaining checks are recorded as `NOT_RUN`. This run establishes the plan audit and package observations above independently of the interrupted certification scope. [Certification report](.lake/plan-archive-audit/certification.json)

## RC10 P4 follow-up · Whole-space Biot–Savart energy pairing

- **Focused research module.** `Verification/IsovorticalEnergyPairing.lean` and its local imports compiled with `lake env lean -DwarningAsError=true` (exit 0). `lake env leanchecker Verification.IsovorticalEnergyPairing --verbose` replayed the module (exit 0). All six public endpoints use only `[propext, Classical.choice, Quot.sound]`. The P4 affine derivative equals the relative Lamb pairing by the P5 identities. A smooth T064 body pressure forces this derivative to vanish and gives the P6 drift projection identity under the same pressure hypothesis. [P4 follow-up](Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md#4-whole-space-biot-savart-pairing-for-the-p4-variation) · [P6 consequence](Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#7-p6-consequence-of-the-biot-savart-energy-pairing)
- **Standard library verification on Windows at HEAD `09acdb36`.** `python -B Verification/certify.py --report … --evidence-dir …` exited 0 with G0–G6 `PASS`, 63 registered theorem IDs, 1,874 audited declarations, 120 replayed modules and 167 passing Python regressions. Independent physical routes reported by G5 remain `UNRESOLVED`. G7–G9 were `NOT_RUN`. The focused module was kernel-replayed separately. [Certification report](.lake/rc10-checkpoints/p4-biot-savart-pairing/certification.json) · [Execution log](.lake/rc10-checkpoints/p4-biot-savart-pairing/certify.log)

## RC10 P6 · Isovortical correction current and T059 coefficient test

- **Focused research module.** `Verification/IsovorticalCurrent.lean` and its local imports compiled with `lake env lean -DwarningAsError=true` (exit 0). `lake env leanchecker Verification.IsovorticalCurrent --verbose` replayed the module (exit 0). The nine public theorems use only `[propext, Classical.choice, Quot.sound]`. The T058 vector criterion uses the P4/P5 test class. The exact T059 coefficient test uses the predeclared QED window. The physical anomaly and joint closure comparisons were `NOT_RUN`. [P6 report](Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#6-story-p6--same-state-current-test-and-independent-anomaly-protocol)
- **Standard library verification on Windows at HEAD `09acdb36`.** `python -B Verification/certify.py --report … --evidence-dir …` exited 0 with G0–G6 `PASS`, 63 registered theorem IDs, 1,874 audited declarations, 120 replayed modules and 167 passing Python regressions. Independent physical routes reported by G5 remain `UNRESOLVED`. G7–G9 were `NOT_RUN`. P6's focused module was verified separately. [Certification report](.lake/rc10-checkpoints/p6-em-anomaly/certification.json) · [Execution log](.lake/rc10-checkpoints/p6-em-anomaly/certify.log)

## RC10 P5 · Isovortical impulse and rigid generators

- **Focused research module.** `Verification/IsovorticalImpulse.lean` and its local imports compiled with `lake env lean -DwarningAsError=true` (exit 0). `lake env leanchecker Verification.IsovorticalImpulse --verbose` replayed the module (exit 0). The seven public statements use only `[propext, Classical.choice, Quot.sound]`. The curl and impulse identities use the smooth compact solenoidal P4 test class. The cross-energy identification and differentiation along an actual material path remain open. [P5 report](Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#5-story-p5--isovortical-impulse-and-the-story-p4-derivative)
- **Standard library verification on Windows at HEAD `09acdb36`.** `python -B Verification/certify.py --report … --evidence-dir …` exited 0 with G0–G6 `PASS`, 63 registered theorem IDs, 1,874 audited declarations, 120 replayed modules and 167 passing Python regressions. Independent physical routes reported by G5 remain `UNRESOLVED`. G7–G9 were `NOT_RUN`. P5's focused module was verified separately. [Certification report](.lake/rc10-checkpoints/p5-isovortical-impulse/certification.json) · [Execution log](.lake/rc10-checkpoints/p5-isovortical-impulse/certify.log)

## RC10 P4 · Isovortical first variation and weak T064 pressure test

- **Focused research module.** `Verification/IsovorticalFirstVariation.lean` and its local dependencies compiled with `lake env lean -DwarningAsError=true` (exit 0). `lake env leanchecker Verification.IsovorticalFirstVariation --verbose` replayed the module (exit 0). The six public endpoints use only `[propext, Classical.choice, Quot.sound]`. The source hashes, hypotheses, and open material-orbit and energy-to-Lamb obligations are recorded in the [P4 report](Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md#3-p4--first-variation-and-weak-euler-pressure-test).
- **Standard library verification on Windows at HEAD `09acdb36`.** `python -B Verification/certify.py --report … --evidence-dir …` exited 0 with G0–G6 `PASS`, 63 registered theorem IDs, 1,874 audited declarations, 120 replayed modules and 167 passing Python regressions. Independent physical routes reported by G5 remain `UNRESOLVED`. G7–G9 were `NOT_RUN`. The P4 research module was checked separately from this run. [Certification report](.lake/rc10-checkpoints/p4-first-variation/certification.json) · [Execution log](.lake/rc10-checkpoints/p4-first-variation/certify.log)

## RC10 Ruban P1A / P2 / P3 / P4A / P4B · Autonomous continuation

- **P1A (`Verification/AntipodalObstruction.lean`):**
  `lake env lean -DwarningAsError=true` **PASS** (exit `0`, SHA-256
  `7DC89DD66DC8B17FFC06BFFEE36CFB3108913A770428752D47790B070C89BFB6`). All 12
  audited public endpoints depend only on `[propext, Classical.choice, Quot.sound]`.
  Interval-to-Lean evidence binding, rounding, `Z` enclosure, and Hardy–Littlewood
  tail audited in [RC10_P1A_OBSTRUCTION_AUDIT.md](Integration/RC10_P1A_OBSTRUCTION_AUDIT.md).
- **P2 (`Verification/TorusTubularCertificates.lean` + comparative topology):**
  `lake env lean -DwarningAsError=true Verification/TorusTubularCertificates.lean`
  **PASS** (exit `0`, SHA-256
  `E4A237CC5671AD810786B398EE07AEBB579275EE04CA17EF49FA46094E7787E3`). All 15
  audited endpoints (including `cert_T32`, `cert_T25`, `torusCenterline_dist_sq_ge`,
  `torusTubularMap_injective_of_chord_and_rolle`, `T32_tubularMap_injective` on
  `[0, 2π) × openDisk (28077/400000)`, `T25_tubularMap_injective` on
  `[0, 2π) × openDisk (1/40)`, `torusPiola_div_param_eq_zero`,
  `T32_selfLinking_and_helicity`, `T25_selfLinking_and_helicity`) depend only on
  `[propext, Classical.choice, Quot.sound]`. Global unique-nearest-point metric
  reach (`IsUniqueNearestPt`) remains explicitly separated from these proved
  chart/injectivity bounds.
  Comparative topology run `deno run --allow-run Verification/rc10_p2_topology_witness.mjs`
  **PASS** (exit `0`, `94.42 s`, `s_cut = 125/128`,
  output [RC10_P2_TOPOLOGY_WITNESS.json](Integration/RC10_P2_TOPOLOGY_WITNESS.json),
  SHA-256 `AD77DDEFA49CDF38609404A85063BAC91AF643A148EF1FA3F0FFEA4740FC5409`).
  Unknotted ring control (`aStar = 1/10`) certified **`OBSTRUCTED`**
  (`[+0.000533, +0.072710]`); `T(2,3)` certified **`OBSTRUCTED`** in P1 fine run;
  `T(3,2)` certified **`OBSTRUCTED`** in `1.8M`-box fine run
  (`[-0.275631, -0.084526]`, [RC10_P2_T32_FINE_WITNESS.json](Integration/RC10_P2_T32_FINE_WITNESS.json),
  SHA-256 `4500807F4FE69DE0BAA51D1988A8A5F3EB32E50B4DD131E28BCB7264C8F248FA`);
  `T(2,5)`, `T(5,2)`, `T(3,4)`, `Hopf link`, and `Borromean rings` honestly
  reported **`INCONCLUSIVE`**.
  [P2 report & T001–T059 mapping](Integration/RC10_P2_COMPARATIVE_TOPOLOGY.md)
- **P3 (`Verification/WindingEnergyBridge.lean` + `rc10_p3_energy_ensembles.mjs`):**
  `lake env lean -DwarningAsError=true Verification/WindingEnergyBridge.lean`
  **PASS** (exit `0`, SHA-256
  `4E4AF2AE2960FA6DF9DF29AC4539DAA1536B776D47A13191FE59254753FAD5EC`); all 6
  audited endpoints (`integrable_biotSavartCrossEnergy`,
  `biotSavart_affine_kineticEnergy`, `biotSavart_affine_energy_increment`,
  `biotSavart_affine_unique_int_minimizer`, `energy_minimizer_eq_pq_iff`,
  `zero_circulation_energy_control`) depend only on
  `[propext, Classical.choice, Quot.sound]`.
  `deno run Verification/rc10_p3_energy_ensembles.mjs` **PASS** (exit `0`,
  `0.53 s`, [RC10_P3_ENERGY_ENSEMBLES.json](Integration/RC10_P3_ENERGY_ENSEMBLES.json),
  SHA-256 `29E8B6E430F76191E9219D4A0729B77DF38A36BE9F90DF8F353E8F8E71B71F5C`).
  Direct difference estimator `deno run Verification/rc10_p3_winding_diff.mjs`
  **PASS** (exit `0`, `0.14 s`, [RC10_P3_WINDING_DIFF.json](Integration/RC10_P3_WINDING_DIFF.json),
  SHA-256 `4971A361527B7B6A58FE76D037B5E0AABCDDF5419EE1D631948EE6E95568AC5C`):
  `c₁ ∈ [-0.000744, -0.000486]`, `E₁ ∈ [+0.0000399, +0.0000856]`, separating
  `m ∈ {3, 4, 5}` strictly below `m = 0` (`ΔE < 0`).
  [P3 report](Integration/RC10_P3_ENERGY_ORDERING.md)
- **P4A (`Verification/FreeBoundaryCorrection.lean` + `rc10_p4a_free_boundary_scan.mjs`):**
  `lake env lean -DwarningAsError=true` **PASS** (exit `0`, SHA-256
  `D9FA911C11814895615AC0CE1D3A61317D45921838AAAE9900C9A33C0C6E3F52`); all 10
  audited endpoints (including `polarFourierRadius_area_eq`) depend only on
  `[propext, Classical.choice, Quot.sound]`.
  Exploratory `n = 2` scan **PASS** (`0.10 s`,
  [RC10_P4A_FREE_BOUNDARY_SCAN.json](Integration/RC10_P4A_FREE_BOUNDARY_SCAN.json),
  SHA-256 `921AF0F5436317D26BEA1F9FA81A34D9B9471C4B4C92991E186D0818D0D6AC34`):
  frozen thresholds met via sign crossings on both unknotted ring (`ε ≈ -0.0078`)
  and Ruban `T(2,3)` (`ε ≈ +0.012`).
- **P4B (`Verification/VariationalEulerBridge.lean`):**
  `lake env lean -DwarningAsError=true` **PASS** (exit `0`, SHA-256
  `BAA93D601A7CEA080D08609FBE52AE6FC58D5311A5AE5F978CE8FFEF33C7E260`, with
  `hydrodynamicAngularImpulse` corrected to `-(1/2) ∫ ‖x‖² ω`); all 5
  audited endpoints depend only on `[propext, Classical.choice, Quot.sound]`.
  [P4A/P4B report](Integration/RC10_P4_FREE_BOUNDARY_VARIATIONAL.md)
- **P5 (`Verification/ImpulseActionSpin.lean`):**
  `lake env lean -DwarningAsError=true` **PASS** (exit `0`, SHA-256
  `A682272F8CB1EB1135A0E2A7FB46B2B3AA406F611F51B3DA3506B6E4FA71DF2E`); all 6
  audited endpoints (`hydroLinearImpulse_origin_shift`,
  `hydroLinearImpulse_origin_invariant_of_zero_mean`,
  `hydroAngularImpulse_origin_shift`, `kksForm_skew`,
  `kksForm_degenerate_along_omega`, `classicalImpulse_does_not_claim_spinHalf`)
  depend only on `[propext, Classical.choice, Quot.sound]` (or no axioms).
- **P6 (`Verification/EmIndependenceAudit.lean`):**
  `lake env lean -DwarningAsError=true` **PASS** (exit `0`, SHA-256
  `08551ED6EAB93A2FD8D5AB9E9B1C94C0FF85CF909432E261C7D7435ED599FCE6`); all 4
  audited endpoints (`no_anomalous_g_of_proportional_current`,
  `g_eq_two_iff_correction_moment_eq_orbital`,
  `correction_moment_ne_zero_of_g_ne_one`,
  `t059_second_order_falsification_gap`) depend only on
  `[propext, Classical.choice, Quot.sound]`.
  [P3/P5/P6 report & T001–T081 mapping](Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md)
- **Frozen baselines:** `git diff --stat -- SST/ lean-toolchain lake-manifest.json THEOREM_REGISTRY.json`
  is empty. `python -B Verification/certify.py` and G7–G9 remain **NOT_RUN**.

## RC10 Ruban P1 · Native carrier and pressure residual obstruction

- `lake env lean -DwarningAsError=true Verification/RubanPressureResidual.lean`
  **PASS** (exit `0`, zero warnings) on Windows with Lean 4.34.0-rc2
  (`SHA-256: 1FEE0A52DF8375D231E896037BB1013A039DC07C174AA24D6207D1EE82CF70A8`).
  Proved `spin_skew`, `spin_eq_cross`, the `zAxisRigidMotion` Lean constructor,
  the Helmholtz curl identity (`pressureForm_antisymm_eq_helmholtz`), exterior
  vanishing of all 12 original rows at `(0,0,0)`, `(1,0,0)`, `(0,1,1/8)`,
  `(1/8,1/4,1/8)` (`observationPoint_residual_eq_zero`), support-boundary
  tangency (`radialBoundaryTangency_of_pressure`), the two-point antipodal
  normal strain obstruction for all `EulerRigidMotion` in `SE(3)`
  (`no_rigidMotion_pressure_of_antipodal_strain`), and the support-tube
  integral bridge (`carrier_velocity_coord_eq_periodDisk_integral`).
- Axiom audit (`#print axioms`) on all 17 public P1 endpoints **PASS**:
  every checked endpoint depends only on `[propext, Classical.choice, Quot.sound]`
  (zero `sorryAx`, zero custom axioms).
- Sealed T065 baseline check **PASS**: `git diff --stat -- SST/ lean-toolchain lake-manifest.json`
  is empty; all 118 archived `SST/` modules, toolchain, and Mathlib manifest
  remain untouched.
- Validated interval witness `deno run --allow-run Verification/ruban_p1_interval_witness.mjs`
  (`Deno 2.9.9`, `SHA-256: F8877D5EDAECA17BB90D96A54858004865BB9649290220CD1E157C42A9FFE56F`)
  **PASS** (exit `0`, `118.72 s`), output archived at
  [RC10_RUBAN_P1_INTERVAL_WITNESS.json](Integration/RC10_RUBAN_P1_INTERVAL_WITNESS.json)
  (`SHA-256: 0E378C05B712061A90AB15DD2D35B2055EEB1D0DA7A0E3657929829EBF6F5D0C`).
  Zero control `[0, 0]`; stationary witness `(π/3, π/2)` encloses
  `[+0.802601, +1.310211]`; two independent fine (`900k` boxes) antipodal pairs
  enclose normal strain `[-0.251628, -0.040917]` at `t = π/6` (nests inside
  coarse `120k` run) and `[-0.244226, -0.030247]` at `t = π/4` (outer-shell
  bound `5.78e-4`). All five motion classes (`stationary`,
  `all_uniform_translations`, `bounded_z_rotation_class`, `all_z_axis_rotations`,
  `all_SE3_EulerRigidMotion`) are **OBSTRUCTED** for the native circular-core
  carrier.
- `python -B Verification/certify.py` is **NOT_RUN** (Windows Python launcher
  unavailable). G7–G9 remain **NOT_RUN** (deferred to v0.4.0).
  [P1 evidence](Integration/RC10_RUBAN_P1_PRESSURE_RESIDUAL.md) ·
  [Interval witness JSON](Integration/RC10_RUBAN_P1_INTERVAL_WITNESS.json)

## RC10 Ruban P0 · Source-bound verification

The P0 audit rehashed the T064 and T065 checkpoint seals and recomputed
their source, mathematical and dependency-lock fingerprints. The archived
Linux G0–G6 results and separate EulerBridge exit records were verified
against the sealed evidence. T065 is the pinned research baseline.
The current working tree differs from the T065 archive.
`python -B Verification/certify.py` could not start through the Windows
Python launcher and WSL returned access denied. Fresh G0–G6 execution for
this audit is `NOT_RUN`. [P0 evidence](Integration/RC10_RUBAN_P0_SOURCE_BINDING.md)

## Draft-tube instability benchmark · Story 04

The v1 contract pins the reference linear onset, the fixed-Re geometry scan
and the extrapolated 3D time series reported by Gesla, Pitaval and Yim.
It defines acceptance criteria for future outlet, mesh, domain-extension and
mode-tracking comparisons. The arXiv v1 PDF matches the supplied SHA-256 pin.
[Benchmark contract](Verification/DraftTubeBenchmarkContract.md)

- `lake env lean -DwarningAsError=true Verification/DraftTubeBenchmark.lean`
  PASS on Windows with Lean 4.34.0-rc2 and `LEAN_NUM_THREADS=2`. Lean checked
  the printed reference secant and rounding, the case-specific Reynolds and
  frequency comparisons, the FFT sample spacing, and deductions from
  explicit growth and outlet enclosures. The checked endpoints used only
  `propext`, `Classical.choice` and `Quot.sound`.
  [Lean module](Verification/DraftTubeBenchmark.lean) ·
  [Axiom output](.lake/certification/story04-draft-tube-windows/story04-axioms.log)
- Online Windows certification G0–G6 PASS with 120 replayed modules,
  1874 registered declarations, 48 checked constant entries and 167
  regression tests. The standalone benchmark module was typechecked
  separately from the production library replay.
  [Certificate](.lake/certification/story04-draft-tube-windows/CERTIFICATE.json)
- G7 independent review, G8 Workbench numerical parity, G9 empirical
  validation and independent FreeFEM++ or OpenFOAM reproduction are
  `NOT_RUN`. The decimal checks concern the reported values. A sign
  certificate for a solver result still requires a justified enclosure.

## Planar vortex literature · Stories 01 and 02

- Story 01 resumes the dyadic identities and inverse-square witness under
  `Verification/` and adds a conditional continuation argument from an
  explicit restart hypothesis. The contour and singular-integral estimates
  remain analytic obligations. [SolerDyadic.lean](Verification/SolerDyadic.lean)
- Story 02 adds a centred three-vortex example with effective strengths
  `(4, -3, 12)` and the two deterministic burst branches. Independent exact
  rational substitution checked all three velocities and the common
  self-similar coefficient `-6/5 + (17/5)i`. The probabilistic results
  remain outside this tranche. [ThreeVortexCollapse.lean](Verification/ThreeVortexCollapse.lean)
- On the Windows rerun, both targeted `lake env lean -DwarningAsError=true`
  checks passed sequentially with Lean 4.34.0-rc2 and `LEAN_NUM_THREADS=2`.
  The checked endpoints in both modules use only `propext`,
  `Classical.choice` and `Quot.sound`.
- `lake build` and the standalone Lean boundary examples passed. The
  standalone Python suite passed all 167 tests with Python 3.13.11 and
  the repository-pinned NumPy 2.5.3.
- Earlier attempts were blocked first at `lean.exe` and then at
  `leanchecker.exe` by Windows Code Integrity error 4551.
- Final online Windows certification G0–G6 PASS with 120 replayed modules,
  1874 registered declarations, 48 checked constant entries and 167 Python
  regression tests. G7–G9 are `NOT_RUN`. The two literature proofs live in
  `Verification/` and were checked separately with warnings treated as errors.
  [Final certificate](.lake/certification/stories01-02-windows-final/CERTIFICATE.json)

## T015 · Finite Ruban filament refinement (Kivotides, Story 03)

The Ruban certificate supplies the smooth compact vorticity and the closed
strands with phase increment `2πm`. At each resolution the projected labels
form a finite set and their weights are the original transverse probability
masses multiplied by the signed `Γ`. Lean proves weak convergence on every
continuous spatial test field to the existing whole-space current. The finite
currents vanish on gradient tests, and the weak limit also gives pointwise
convergence against each component of a fixed continuous convolution kernel.

Each retained strand crosses a complete meridional disk once per half-open
longitudinal period. For `aStar < r < a`, its boundary avoids the compact
support. Polar Stokes and the zero-vorticity annulus identify the Biot–Savart
period with the sum of all finite filament weights, exactly `Γ` at every
resolution. Nonzero circulation obstructs an exact potential along this loop.
The arguments apply to positive, negative and zero circulation. The results
concern static current convergence and circulation. Singular-kernel limits,
helicity convergence, and Euler dynamics of the refining assemblies remain
separate obligations.

- Windows `lake build +SST.FiniteCore.RubanFilamentRefinement` PASS (3121 jobs).
- Windows `lake build SST` PASS (3205 jobs).
- Direct Lean controls for positive, negative and zero circulation PASS.
  The current limit, meridional circulation and non-exactness depend only on
  `propext`, `Classical.choice` and `Quot.sound`.
- First Windows certification replayed 120 modules successfully. Reverse
  coverage flagged the generated `finiteFilamentCurrent.congr_simp` lemma.
  The explicit generated-lemma entry is now in the existing exclusion
  manifest.
- Final online Windows certification G0–G6 PASS with 120 replayed modules,
  1874 registered declarations, 48 checked constant entries and 167 Python
  regression tests. Reverse coverage has zero unregistered public theorems,
  stale exclusions, wrong-module exclusions or unsafe declarations.
- G7 independent review, G8 Workbench numerical parity and G9 empirical
  validation are `NOT_RUN`.

[Implementation](SST/FiniteCore/RubanFilamentRefinement.lean) ·
[Theorem registry](THEOREM_REGISTRY.json) ·
[First certificate](.lake/certification/story03-kivotides/CERTIFICATE.json) ·
[Final certificate](.lake/certification/story03-kivotides-final/CERTIFICATE.json) ·
[Kivotides, arXiv v1, §VI A–C](https://arxiv.org/abs/2612.16623v1)

## T065 · Finite-time stability of the Ruban vortex

Lean derives the local relative velocity-energy balance and integrates
it under explicit compact-region relative flux and gradient hypotheses.
T064 supplies the Ruban reference pressure conditional on closedness.
The whole-space optional Euler class provides the L² estimate and T049
provides a separate material vorticity bound for two flows. Small positional
perturbations also preserve the signed T061 Ruban strand linking.

- Linux G0–G6 PASS for the frozen source archive with 119 replayed
  kernel modules, 1861 registered declarations
  and 167 Python tests. The new family registers seven theorems
  and two definitions in the main project.
- Windows `lake build SST` PASS. The separately pinned EulerBridge build,
  kernel replay and axiom audit PASS, including both new comparison endpoints.
  Upstream Comparator, full Windows certification and numerical validation
  were `NOT_RUN`.
- G7–G9 were `NOT_RUN`. Release qualification remains false. Concrete pressure
  closure, compatibility of the flow classes and nonlinear orbital stability
  remain open.

[Hypotheses and open obligations](Integration/T065_VORTEX_STABILITY.md) ·
[Source receipt](.lake/rc10-checkpoints/t065-vortex-stability/SOURCE_RECEIPT.json) · [Certificate](.lake/rc10-checkpoints/t065-vortex-stability/linux/CERTIFICATE.json)

## T064 · Euler relative equilibrium of the Ruban carrier

Lean computes the body acceleration of a rigid orbit and proves existence
of a globally smooth Euler pressure exactly when the body pressure form
is closed. The Ruban specialization uses the T061/T062 velocity. T063
supplies the rigid strand-linking consequence. The optional EulerBridge
applies T049 to a matching finite-horizon particle flow conditional on
pressure closedness.

- Linux G0–G6 PASS for the frozen source archive with 118 replayed
  kernel modules, 1852 registered declarations
  and 167 Python tests. The new T064 family registers seventeen
  theorems and six definitions in the main project. The first audit identified
  nine generated structure declarations. Their exact exclusions were recorded
  and certification was rerun for the same mathematical fingerprint.
- Windows `lake build SST` PASS. The separately pinned EulerBridge build,
  kernel replay and axiom audit PASS, including the new Ruban endpoint.
  Upstream Comparator, full Windows certification and numerical validation
  were `NOT_RUN`.
- G7–G9 were `NOT_RUN`. Release qualification remains false. Pressure
  closedness for a concrete nonzero Ruban state remains open.

[Hypotheses and open obligations](Integration/T064_RELATIVE_EQUILIBRIUM.md) ·
[Source receipt](.lake/rc10-checkpoints/t064-relative-equilibrium/SOURCE_RECEIPT.json) · [Certificate](.lake/rc10-checkpoints/t064-relative-equilibrium/linux/CERTIFICATE.json)

## T063 · Material transport of Ruban twist

The geometric motion preserves Gauss linking of initially disjoint Ruban
strands at `m−6`. Kelvin preserves the T062 initial meridional circulation.
The twist–writhe exchange uses the two T014 endpoint identities and a final
normal ribbon that represents the transported edge. The optional EulerBridge
applies T049 to transport the signed local vorticity–tangent relation.

- Linux G0–G6 PASS for the frozen source archive with 117 replayed
  kernel modules, 1829 registered declarations
  and 167 Python tests. The new T063 family registers eight
  theorems and one definition in the main project.
- Windows `lake build SST` PASS. The separately pinned EulerBridge build,
  kernel replay and axiom audit PASS, including the new Ruban endpoint.
  Upstream Comparator, full Windows certification and numerical validation
  were `NOT_RUN`.
- G7–G9 were `NOT_RUN`. Release qualification remains false.

[Hypotheses and open obligations](Integration/T063_MATERIAL_TWIST_TRANSPORT.md) ·
[Source receipt](.lake/rc10-checkpoints/t063-material-twist/SOURCE_RECEIPT.json) · [Certificate](.lake/rc10-checkpoints/t063-material-twist/linux/CERTIFICATE.json)

## T062 · Whole-space Biot–Savart similarity under T015

The existing T015 field is translated and dilated at the circulation
normalization. Lean derives velocity and kinetic-energy scaling, preservation
of compact support and smoothness, the divergence transformation and invariance
of total helicity. With the T036 carrier and the T061 phase condition, the
transformed field has the T056 `(2,3)` ribbon helicity `Γ²(m−6)`.

- Linux G0–G6 PASS for the frozen source archive with 116 replayed kernel
  modules, 1820 registered declarations and
  167 Python tests. The 14 new T015 declarations are 12 theorems
  and two definitions.
- Windows `lake build SST` and three focused Lean examples PASS. Full
  Windows certification, optional EulerBridge verification and numerical
  validation were `NOT_RUN`.
- G7–G9 were `NOT_RUN`. Release qualification remains false.

[Hypotheses and open obligations](Integration/T062_WHOLE_SPACE_BIOT_SAVART.md) ·
[Source receipt](.lake/rc10-checkpoints/t062-biot-savart/SOURCE_RECEIPT.json) · [Certificate](.lake/rc10-checkpoints/t062-biot-savart/linux/CERTIFICATE.json)

## T081 · Collinear rapidity and the T004 Swirl Clock identity

The imported SR_Boost sketch is integrated into the existing T081 family.
Rapidity uses the 3+1 velocity boost at `β=tanh φ`. Its 1+1 restriction
preserves the induced Minkowski form and light cone. Composition, identity,
inverse and the inverse parametrization on `|β|<1` are certified. The scalar
Swirl Clock equals the inverse Lorentz factor at `β=v/c`, with reciprocal
cancellation when `c>0` and `|v|<c`.

- Linux G0–G6 PASS with 115 replayed kernel modules,
  1806 registered declarations and 167 Python tests.
- Windows `lake build SST`, axiom audit, bidirectional registry coverage and
  four focused Lean examples PASS. Full Windows certification was `NOT_RUN`.
- Source sketch `SR_Boost.lean`, SHA-256
  `65a4e34817e4e77846f78100470ffc9e78bab46ecc0fc6016ce2368b6cd5bf19`.
  The 25 new T081 declarations are 20 theorems and five definitions.
- The full Lorentz group, worldline proper time and dimensionful spacetime
  boosts remain open. G7–G9 were `NOT_RUN` in this tranche.

[Lean](SST/Relativity/Rapidity.lean) ·
[Source receipt](.lake/rc10-checkpoints/sr-rapidity-boost/SOURCE_RECEIPT.json) · [Certificate](.lake/rc10-checkpoints/sr-rapidity-boost/linux/CERTIFICATE.json)

## Ruban J1/J2 · Exact twisted tubular metric (T036)

The actual Cartesian and polar chart differentials are identified in the
rotated orthonormal frame. An angular longitudinal direction carries the
speed factor, and its reciprocal converts the pullback to arclength units.
Equal-arclength winding adds `2πm/L` to the connection with `L = R₀ ∫ v_b`.
The Gram determinants are `K²` and `a²K²`. Positive definiteness holds
exactly at `K ≠ 0` in Cartesian coordinates and `a ≠ 0 ∧ K ≠ 0` in polar
coordinates. At the axis the Cartesian metric is the identity and the polar
metric is `diag(1,1,0)`. These are local results with a smooth phase, positive
scale and `0 ≤ b < 1`.

- Linux G0–G6 PASS with 114 replayed kernel modules,
  1781 registered declarations and 167 Python tests.
- Windows `lake build SST`, axiom audit, bidirectional registry coverage and
  four focused Lean boundary checks PASS. Full Windows certification was `NOT_RUN`.
- The 26 T036 declarations comprise 19 theorems and seven definitions. The
  module introduces none of the project-external trust axioms. The permitted
  axioms are recorded per declaration in the Windows and Linux reports.
- New numerical comparisons and G7–G9 were `NOT_RUN` in this tranche.
  Scientific status `EXPLORATORY_NOT_CERTIFIED`, `RELEASE_QUALIFIED=false`.

[Lean](SST/FiniteCore/RubanTubularMetric.lean) ·
[Source receipt](.lake/rc10-checkpoints/ruban-j1-j2-metric/SOURCE_RECEIPT.json) · [Certificate](.lake/rc10-checkpoints/ruban-j1-j2-metric/linux/CERTIFICATE.json)

## T061 · Certified Ruban finite-core realization (T015, T036 and T056)

The T036 field vanishes exactly at zero circulation. Its T015 Biot–Savart
velocity has positive whole-space kinetic energy exactly at nonzero
circulation. For integer-increment phases the actual coherent strand ribbon
has the same Gauss self-linking as the T056 `(2,3)` torus ribbon at sufficiently
small reference width. The realized field has helicity `Γ²(m − 6)`.
The material Euler versus kinematic distinction and input assumptions are
recorded in [the T061 ledger](Integration/T061_FINITE_CORE_REALIZATION.md).

- Linux G0–G6 PASS with 113 replayed kernel modules,
  1755 registered declarations and 167 Python tests.
- Windows `lake build SST`, axiom audit and bidirectional registry coverage PASS.
  Full Windows certification was `NOT_RUN`.
- RC7 CPU field regressions PASS across 1620 field cases and
  204 phase checks. Maximum circulation quadrature error
  8.47e-11. The zero-field diagnostic returned `0`.
- The first frozen attempt passed kernel replay. Its broad simplifier generated
  an extra dependent congruence lemma flagged by the reverse registry audit.
  The final proof restricts normalization to scalar arithmetic, and the final
  coverage audit passes with the parent exclusion list.
- C++, Intel Arc, CUDA, EulerBridge and G7–G9 were `NOT_RUN` for this tranche.
  Scientific status `EXPLORATORY_NOT_CERTIFIED`, `RELEASE_QUALIFIED=false`.

[Lean](SST/FiniteCore/RubanVorticityRealization.lean) ·
[Source receipt](.lake/rc10-checkpoints/t061-vorticity-realization/SOURCE_RECEIPT.json) · [Certificate](.lake/rc10-checkpoints/t061-vorticity-realization/linux/CERTIFICATE.json) ·
[CPU report](.lake/rc10-checkpoints/t061-vorticity-realization/numerical.json)

## RC10 · General torus meridian, wound self-linking and helicity

The direct circle homotopy proves native meridian linking `+1` for positive
coprime `p,q`, `R₀ > 0` and `0 < b < 1`. The width interval is existential.
Combining the signed meridian with the existing winding split and native
`−pq` gives `SL = m − pq` at a common width for every integer `m`. The T015
consequence `H = Γ²(m − pq)` assumes `SelfRealization`, zero singleton profile
mass and `CoherentRibbon`. Quantitative reach and concrete tube realization
remain open.

- Linux G0–G6 PASS for the frozen research source, including kernel replay of
  112 modules, 1752 registered declarations and the axiom audit.
- Windows `lake build SST`, axiom audit and reverse registry coverage PASS.
  Full Windows certification was `NOT_RUN`.
- CPU meridian quadrature PASS on six cases up to order 4096. Maximum
  finest-grid absolute error versus `+1` was 3.77e-10 at tolerance 0.05.
- The first Linux run reached kernel PASS. Reverse coverage flagged one
  Lean-generated circle-core congruence lemma. The explicit generated entry
  was added before freezing and rerunning the certificate.
- C++, Intel Arc, CUDA, EulerBridge and G7–G9 were `NOT_RUN` in this tranche.
  Scientific status remains `EXPLORATORY_NOT_CERTIFIED`, `RELEASE_QUALIFIED=false`.

[Lean](SST/FiniteCore/TorusMeridionalLinking.lean) · [Receipt](.lake/rc10-checkpoints/20261220-s2-general-meridian/SOURCE_RECEIPT.json) ·
[Linux certificate](.lake/rc10-checkpoints/20261220-s2-general-meridian/linux/CERTIFICATE.json) · [CPU report](.lake/rc10-checkpoints/20261220-s2-general-meridian/numerical.json)

## RC10 · Series package under `Releases/v0.3.1/RC10` (Linux G0–G6 PASS)

Linux/WSL certify PASS with `LEAN_NUM_THREADS=1` (111 kernel modules). Series
package allocated under `Releases/v0.3.1/RC10/` (+ `RC10.zip`). Official
dual-platform `assemble()`/`publish()` was not used (Windows certify
`NOT_RUN` after earlier leanchecker olean-read failures). Prior broken
attempt retained as `RC10-BROKEN-CERTIFICATION_INCOMPLETE`.

- Allocation: `ALLOCATED_SERIES_PACKAGE`
- Final certificate: `LINUX_ONLY_ISSUED` (Linux PASS; Windows/Darwin `NOT_RUN`)
- G7–G9: `NOT_RUN` / deferred to v0.4.0
- `RELEASE_QUALIFIED=false`; `WORKING_BASELINE_ACCEPTED=false`
- `CURRENT_RELEASE.json` unchanged (`v0.3.1-RC6.5.2`)
- Scientific status: `EXPLORATORY_NOT_CERTIFIED`
- Supporting fixes in SOURCE: declaration kind `definition`; AxiomAudit
  accepts registry defs; 128 support exclusions; `.github` instruction
  allowlist for prepare

[Package](Releases/v0.3.1/RC10/) · [Bundle](Releases/v0.3.1/RC10.zip) ·
[EXPORT_INDEX](Releases/v0.3.1/RC10/EXPORT_INDEX.json) ·
[ACCEPTANCE](Releases/v0.3.1/RC10/ACCEPTANCE.json) ·
[Candidate record](Integration/ReleaseCandidates/RC10.json) ·
[Broken prior](Releases/v0.3.1/RC10-BROKEN-CERTIFICATION_INCOMPLETE/)

## RC10 S0 · Provisional provenance intake

Audit accepted as research intake (not provenance certification). Proposed registry PROPOSED_NOT_APPLIED. OPO reconciled; T056/T014 queued. Unknown provenance does not block target-free symbolic math. S1 Lean kinetic-energy module under way.
[Intake](Integration/RC10_S0_PROVISIONAL_INTAKE.md) · [OPO reconciled](Integration/RC10_OPO_RECONCILED.json).

## RC10 · S2/S3 odd-q self-linking and helicity (`SL_m = m − pq`, `H = Γ²(m − pq)`)

Odd-`q` route closed under spectral cosine gap, flatten compactness `δ`, and
uniform normal separation. Build:
`lake build SST.FiniteCore.TorusSelfLinkingIncrement` — PASS.

- **Native longitude.** `torusLk_native_eq_neg_mul` via ribbon↔`torusLk` bridge
  and `torusNativeRibbon_selfLinking_eq_neg_mul` (`−pq`).
- **Winding increment.** `torusLk_twisted_eq_native_add_winding_mul_meridian`
  (`PO-S2-INC-01`).
- **Meridian +1.** `torusLk_meridian_eq_one` / `torusLk_meridian_path_eq_one`
  (`PO-S2-MER-01`, odd `q`).
- **Self-linking.** `torusLk_twisted_eq_m_sub_pq_odd` and
  `torusWoundRibbon_selfLinking_eq_m_sub_pq_odd` (`PO-S2-SL-FINAL`).
- **Helicity.** `torus_total_helicity_eq_m_sub_pq_odd` via T015 + wound SL
  (`PO-S3-H-GEN`). Coherent-tube construction remains a hypothesis.

Even-`q` meridian/NT remains open. Status: `EXPLORATORY_NOT_CERTIFIED`;
`RELEASE_QUALIFIED=false`; G7–G9 `NOT_RUN` / deferred to v0.4.0.
Combined G0–G6 replay for this delta: `NOT_RUN` (S9 interim pack only).

[Lean](SST/FiniteCore/TorusSelfLinkingIncrement.lean) ·
[SL receipt](.lake/rc10-checkpoints/20261217-s2-sl-m-sub-pq/SOURCE_RECEIPT.json) ·
[H receipt](.lake/rc10-checkpoints/20261217-s3-h-gen-odd/SOURCE_RECEIPT.json) ·
[S9 evidence](Integration/RC10_S9_EVIDENCE_PACK.md) ·
[Queue](Integration/RC10_PROOF_OBLIGATION_QUEUE.json)

## RC10 · S2 normal width and Gauss-linking invariance, with the S3 zero-winding bridge

This checkpoint starts from the sealed first RC10 proof source on RC8
Checkpoint B. The exact predecessor certificate and source archive were
verified. The new source fingerprint is
`6e1571033bea71fda3e1981f09378e1b96efc240dd0918276be5830ff3e2500b`.
The mathematical fingerprint is
`784e5ad45eee4c491d517a19a2193ca49ad7a6b38dcc0a0641b0977f0b630af4`.
The source delta covers `TorusNativeLinking.lean`, `TorusRibbon.lean`, the
theorem registry, and the optional CPU diagnostic.

- **Uniform separation.** For coprime natural `p,q` with `q ≠ 0`, `R0 > 0`
  and `0 < |b| < 1`, T056 supplies a positive separation width shared by
  every base label and normal displacement direction. Strict monotonicity
  of the tangent projection separates nearby parameters. Compactness gives
  a positive chord bound away from the periodic diagonal. This establishes
  centerline-to-offset separation. Global normal-disk injectivity and a
  quantitative reach bound are separate geometric obligations.
- **Gauss linking.** T013 preserves the actual Gauss integral when a smooth
  phase varies within the same integer winding and the width remains in
  the interval of separation. For `0 < b < 1`, the zero-winding phase can be
  deformed to the native ribbon, so its exact value is `−pq`.
- **Conditional helicity.** T015 combines this zero-winding link with an
  actual `SelfRealization`, an atomless profile and a `CoherentRibbon`
  witness. The resulting helicity is `−Γ²pq`. The signed meridian theorem
  and the nonzero-winding increment are outstanding. They are tracked as
  `PO-S2-MER-01` and `PO-S2-INC-01`.

The Windows `lake build SST` and axiom and bidirectional registry audits
passed. The frozen source passed G0–G6 on Linux/WSL, replaying 109 modules,
auditing 1656 declarations, and passing 161 Python regressions. Its source
fingerprint matched before and after the run. The seven registry additions
include five substantive proofs, one identity and one conditional reduction.
The smooth binormal result was already available privately. Splitting the
dependent homotopy proof into smooth-motion and abstract ribbon lemmas
resolved its Lean elaboration timeout. The checkpoint retains failed attempts.
G5 audit execution passed with physical closure `UNRESOLVED`. G7–G9 were
`NOT_RUN`. The research status is `EXPLORATORY_NOT_CERTIFIED` and
`RELEASE_QUALIFIED=false`.

The CPU binary64 diagnostic ran six `T(3,5)` cases at 512 and 1024 nodes
using winding `0`, `1`, and `−2` at widths `0.065` and `0.085`. It passed
with maximum fine-grid deviation `4.81e-7` from the candidate integer
and maximum refinement change `2.82e-3`. A separate signed-meridian
diagnostic on the frozen source checked two base labels and two widths.
The maximum fine-grid deviation from `+1` was `3.17e-7`. This meridian
result is numerical evidence and the exact theorem remains open.
C++, Intel Arc, CUDA and EulerBridge were `NOT_RUN`.

[Lean proofs](SST/FiniteCore/TorusNativeLinking.lean) ·
[Run summary](.lake/rc10-checkpoints/20261217-s2-normal-width/RUN_SUMMARY.json) ·
[Source receipt](.lake/rc10-checkpoints/20261217-s2-normal-width/SOURCE_RECEIPT.json) ·
[Linking diagnostic](.lake/rc10-checkpoints/20261217-s2-normal-width/numerical.json) ·
[Meridian diagnostic](.lake/rc10-checkpoints/20261217-s2-normal-width/meridian-numerical.json)

## RC10 · First proof checkpoint for S1, S3, S4, S5 and S6

The original RC8 Checkpoint B delta was located in the historical run
directory. It reconstructs the source fingerprint
`8ed26bc877bcdd4a46b7d7895ed19269fdbebd1cf91358b8cc97c58c9959e84d`
and the mathematical fingerprint
`d2775cc753a7248293c92df3501edbcf431022a00a2e996b1aa298fa5795080e`.
The packaged RC8 SOURCE has identical project member bytes. Its archive
manifest accounts for the two ZIP identities. Both historical certificates
match the reconstructed source. The directory exporter still reports the RC8
index discrepancy. RC9 is `CONTRACT_BASELINE_ONLY`.

- **S1** proves energy-density integrability, nonnegativity and strict
  positivity given a nonzero velocity value. Scaling the vorticity by `r`
  multiplies energy by `r²`. Spatial dilation by positive `s` multiplies
  energy by `s⁵` at fixed vorticity amplitude and by `s` when the amplitude
  is scaled by `s⁻²` to preserve flux. The native Ruban example gives a
  formal counterexample to identifying this energy with signed helicity.
  [Energy proofs](SST/FiniteCore/BiotSavartKineticEnergy.lean)
- **S3** reuses the certified `Γ²(m−6)` helicity theorem under the existing
  coherent winding hypotheses. General `m−pq` requires the S2
  rotated-ribbon and meridian results.
- **S4** proves absolute integrability of both compact vorticity impulse
  densities. The separate velocity moment theorems use global decay
  envelopes of order four and five respectively. Carrier-specific decay
  and boost inertia are open. [Moment proofs](SST/FiniteCore/BiotSavartMoments.lean)
- **S5** proves that a nonzero `curl(u × ω)` component obstructs a `C²`
  stationary Euler pressure for the actual Ruban finite-core velocity.
  A certified residual witness or pressure construction remains open.
  [Euler obstruction](SST/FiniteCore/BiotSavartVelocity.lean)
- **S6** constructs a candidate correction current by scaling the certified
  Ruban vorticity. Its cross moment is integrable and satisfies the signed
  T058 criterion under the stated moment assumptions. Its physical
  amplitude, moment collinearity and electromagnetic identification are
  open. [Current moment proofs](SST/FiniteCore/CurrentMoment.lean)

The frozen RC10 working source passed G0–G6 on Linux/WSL with 109 kernel
modules, 1649 audited declarations in 59 families, and 161 Python
regressions. The native Windows checkout also passed `lake build SST`.
Earlier targeted compilation logs retain the corrected integral lemma name,
decay-bound proof goal, and derivative-composition rewrite. The registry
delta contains 12 substantive proofs, two
conditional reductions and five supporting declarations. The source
fingerprint before and after certification was
`284c608c2c098aadd14f8782907c8a7debe40009347ff602327e20f672a3461b`.
The mathematical fingerprint was
`576127d07bda4c86ef889f68f3874cbbae1e16a506d65c537129ab1178778b4f`.

The CPU binary64 energy smoke used an uncalibrated native Ruban field.
Its finest energy estimate was `4.27949295053779` in normalized units.
The final refinement difference was `4.4276%` against the preregistered
`6%` limit. The largest relative scaling error was `2.22e-16` against the
`2e-12` tolerance. Zero circulation gave zero energy. C++, Intel Arc,
CUDA and EulerBridge were `NOT_RUN`. G5 audit execution passed with physical
closure `UNRESOLVED`. G7–G9 were `NOT_RUN` and remain deferred to v0.4.0.
The source is `EXPLORATORY_NOT_CERTIFIED` with `RELEASE_QUALIFIED=false`.
The next executable obligation is the common S2 separation width for
rotated normal push-offs.

[Run summary](.lake/rc10-checkpoints/20261217-s1-energy-moments/RUN_SUMMARY.json) ·
[Source receipt](.lake/rc10-checkpoints/20261217-s1-energy-moments/SOURCE_RECEIPT.json) ·
[Proof queue](Integration/RC10_PROOF_OBLIGATION_QUEUE.json)

## RC10 S0 · RC8 provenance and circularity audit

Phase-0 audit deliverables written under `Integration/RC8_*` and `Integration/RC9_INDEPENDENT_DERIVATION_ROADMAP.md`. RC9 annotated CONTRACT_BASELINE_ONLY. SOURCE discrepancy 56e0↔09e8 explained (delta missing; exporter verify-only still OPEN). G7–G9 NOT_RUN. EXPLORATORY_NOT_CERTIFIED. No Lean/release edits. No auto-commits.
[Audit](Integration/RC8_PROVENANCE_AUDIT.md) · [Fingerprints](Integration/RC8_SOURCE_FINGERPRINT_REPORT.json) · [RC10 epic](.cursor/plans/✅done/✅epic_rc10_electron_closure_proof/✅epic.plan.md).

## RC9 Story 20 · EXECUTE gate close-out

Stories 00–19 accepted. Story 20 close-out checklist complete. Scientific status remains EXPLORATORY / NOT CERTIFIED; RELEASE_QUALIFIED=false. No Canon/CURRENT/push.
[Close-out](Integration/RC9_Story20_CLOSEOUT.md) · [Decision](Integration/Decisions/RC9_EXECUTE.json).

## RC9 Story 19 · P4 extended SST deferred

Extended SST domains inventoried as DEFERRED after T080. No new theorem IDs in this story.
[Deferred](Integration/DEFERRED_RESEARCH.md).

## RC9 Story 18 · Lean L01–L11 candidates

L01–L11 tracked as OPEN candidates. Lean implementation NOT_STARTED. No registry write.
[Candidates](Integration/RC9_L01_L11_CANDIDATES.json).

## RC9 Story 17 · T079–T080 joint closure and falsifiers

Joint closure / falsifier contracts through T080. Blind/reveal NOT_RUN. No CERTIFIED promotion.
[Contracts](Integration/RC9_T079_T080_CONTRACTS.json).

## RC9 Story 16 · T078 magnetic moment

Magnetic-moment contract recorded with explicit non-claim from T059/T060 diagnostics alone.
[Contract](Integration/RC9_T078_CONTRACT.json).

## RC9 Story 15 · Spin T075–T077

Spin/statistics contracts recorded. No imposed ħ/2 derivation; blocked until D4 readiness.
[Contracts](Integration/RC9_T075_T077_CONTRACTS.json).

## RC9 Story 14 · EM closure T071–T074

EM research contracts recorded. Conserved current precedes Q/α identification; calibrated α injection rejected.
[Contracts](Integration/RC9_T071_T074_CONTRACTS.json).

## RC9 Story 13 · Trefoil Closure TC03–TC10

Gate table seeded with all TC03–TC10 as NOT_RUN. No physical α PASS from numerical deviation alone.
[Gate table](Integration/RC9_TC03_TC10_GATE_TABLE.json).

## RC9 Story 12 · T070 rest energy / D5

Rest-energy gate remains BLOCKED on D1–D3 readiness. Calibrated horn reconstruction is rejected as an independent prediction.
[Contract](Integration/RC9_T070_CONTRACT.json).

## RC9 Story 11 · D4 symplectic action

Symplectic action contract with named blockers. No silent T081+ allocation.
[D4](Integration/RC9_Story11_D4.md).

## RC9 Story 10 · D3 causal propagation

Causal propagation contract recorded. D3 prep is not a relativistic electron proof.
[D3](Integration/RC9_Story10_D3.md).

## RC9 Story 09 · T069 inertial mass / D1

D1 research contract only. Workbench lanes NOT_RUN. Physical PASS not claimed.
[Contract](Integration/RC9_T069_CONTRACT.json).

## RC9 Story 08 · Independent scales T066–T068

Independent scale contracts with residual freedoms listed. Absolute mass and α prediction deferred to later stories.
[Contracts](Integration/RC9_T066_T068_CONTRACTS.json).

## RC9 Story 07 · T061–T065 carrier dynamics

Per-ID research contracts with T062 marked REUSE `SST_T015`. No registry writes in this tranche.
[Contracts](Integration/RC9_T061_T065_CONTRACTS.json).

## RC9 Story 06 · D0 provenance and TC00–TC02

Provenance/circularity skeleton and TC00–TC02 contracts recorded. TC00 remains UNRESOLVED without complete history. No mass prediction from closure-defined density.
[D0](Integration/RC9_Story06_D0_PROVENANCE.md) · [Skeleton](Integration/RC9_D0_provenance_skeleton.json).

## RC9 Story 05 · RC8 field foundations bridge

Authorized field inventory bridges into T061–T062 with reuse of `SST_T015` / RC7–T036 where overlap is exact. No silent allocation.
[Bridge](Integration/RC9_Story05_FIELD_BRIDGE.md).

## RC9 Story 04 · T060 diagnostics boundary

T060 remains a supplementary research-ledger diagnostic. Epic continuum does not end at T060; handoff matrix points to Stories 08–17. Official G5 integration stays NOT_RUN.
[Boundary](Integration/RC9_Story04_T060_BOUNDARY.md).

## RC9 Story 03 · ITG T054–T059 KEEP_VERIFIED reconcile

Written map from historical ITG claims to registered Lean families, including T056 opens. KEEP_VERIFIED retained. Explicit non-claims for T(p,q) transfer and physical EM/spin realization.
[Reconcile](Integration/RC9_Story03_ITG_RECONCILE.md).

## RC9 Story 02 · Claim registries and theorem-to-derivation matrix

Skeleton Formal/Physical claim registries and the fourteen-column `THEOREM_TO_DERIVATION_MATRIX` cover T054–T080 plus D0–D9 / TC00–TC10 / L01–L11 overlays. No physical validation claims. No registry allocation.
[Matrix](Integration/THEOREM_TO_DERIVATION_MATRIX.json) · [Formal](Integration/FORMAL_CLAIM_REGISTRY.json) · [Physical](Integration/PHYSICAL_CLAIM_REGISTRY.json).

## RC9 Story 00 · Intake and preservation audit

Whole-epic `RC9 EXECUTE` is in force. Story 00 freezes the intake inventory and
delivers [`Integration/ROADMAP_PRESERVATION_AUDIT.md`](Integration/ROADMAP_PRESERVATION_AUDIT.md)
without registry, Canon, or certification promotion. RC8 official directory
`--verify-only` remains OPEN (index/manifest mismatch); Checkpoint B research
digests remain PASS. GPU / G7–G9 `NOT_RUN`.
[Intake](.lake/release-runs/rc9-story00-20261216/RC9_STORY00_INTAKE.md) ·
[Preservation audit](Integration/ROADMAP_PRESERVATION_AUDIT.md).

## RC9 Story 01 · T054–T080 registry reconciliation

The source snapshot combined the tracked RC8 closure parent
`de863aa33640a39469f7ffe3afc965e428258c49` with the Story 01 reconciliation
and the Story 20 decision. The pinned Windows run used
`python -B Verification/certify.py` with a fresh project build and a private
copy of the pinned Lake dependencies. Windows copied a few dependency script
symlinks as regular files. Their pinned symlinks were restored in the isolated
dependency copies, and the tracked dependency checkouts matched their locked
revisions. The report binds 264 LF-normalized
certifier inputs. The initial kernel replay exhausted available memory.
The first retry passed kernel replay with `LEAN_NUM_THREADS=3` and stopped
when the scratch export’s line endings changed the exact-byte Ruban fixture
hash. The final run restored the fixture directly from the parent Git blob
and used `LEAN_NUM_THREADS=4`.
[Initial attempt](.lake/release-runs/rc9-story01-20261216/windows-attempt1/certify.log) · [First retry](.lake/release-runs/rc9-story01-20261216/windows-attempt2/certify.log)

| Gate | Result |
|---|---|
| G0 | PASS · Registry, Canon and pinned source contents |
| G1 | PASS · Constant inventory |
| G2 | PASS · Pinned Lean build and replay of 107 kernel modules |
| G3–G4 | PASS · Axiom and placeholder audit of 1630 declarations |
| G5 | PASS · Existing dependency audit execution. Calibrated routes remain TARGET_DEPENDENT and independent routes remain UNRESOLVED. |
| G6 | PASS · Lean boundary examples and 161 Python regressions |
| G7–G9 | NOT_RUN · Independent review, Workbench parity and empirical validation |
| Other lanes | NOT_RUN · Linux/WSL, GPU, optional bridge and Comparator, T060 official G5 integration |

Windows certificate SHA-256 `c1ed3c460d6b7bdba5a678dc1ff7e9f70d1a324fcb291ab5adb50a1eec177520`.
[Certificate](.lake/release-runs/rc9-story01-20261216/windows/CERTIFICATE.json) · [Run log](.lake/release-runs/rc9-story01-20261216/windows/certify.log) ·
[Axiom audit](.lake/release-runs/rc9-story01-20261216/windows/axiom-audit.json) ·
[Kernel replay](.lake/release-runs/rc9-story01-20261216/windows/kernel-replay.log)

All five RC8 archives match Checkpoint B by SHA-256. The RC8
release-directory verifier reproduced the SOURCE export-index mismatch,
so the format gate stays open. The accepted RC6.5.2 directory passed
verification and its pointer hash matches the intake. Scientific status
remains `EXPLORATORY_NOT_CERTIFIED` with `RELEASE_QUALIFIED=false`.

## RC8 Story 11 · Checkpoint B + series package (ALLOCATED_SERIES_PACKAGE)

Checkpoint B froze Story 10 commit `784d0100` on the KEEP_VERIFIED RC7+ITG parent,
certified G0–G6 on Windows and Linux against SOURCE fingerprint
`8ed26bc877bcdd4a46b7d7895ed19269fdbebd1cf91358b8cc97c58c9959e84d`, and packaged
the five official archive kinds under research identity `v0.3.1-RC8-CHECKPOINT-B`.
Owner later authorized series packaging of `v0.3.1-RC8` into
[`Releases/v0.3.1/RC8/`](Releases/v0.3.1/RC8/) and convenience bundle
[`Releases/v0.3.1/RC8.zip`](Releases/v0.3.1/RC8.zip)
(`39f64ea2e23df3a44e1ee49c337f0ef404a335324222f99a178ac6216c3f4991`).
Component archive digests remain byte-identical to Checkpoint B.
`CURRENT_RELEASE.json` remains `v0.3.1-RC6.5.2` (`WORKING_BASELINE_ACCEPTED=false`).

Windows certificate `d0aeeb1e…` and Linux certificate `45e665a4…` agree on gates,
theorems, kernel modules, LF source digests and formal-integrity counts
(59 IDs, 107 modules, 1630 declarations, 161 Python tests). Official numerical
export PASS includes `rc8_finite_core`. Isolated SOURCE/REVIEW regressions: 161/161.
GPU and G7–G9 remain `NOT_RUN`. Scientific status remains
`EXPLORATORY_NOT_CERTIFIED`; `RELEASE_QUALIFIED=false`;
`release_allocation=ALLOCATED_SERIES_PACKAGE`.
[Story ledger](Integration/RC8_Story11.md) ·
[Candidate](Integration/ReleaseCandidates/RC8.json) ·
[Receipt](.lake/release-runs/rc8-story11-20261216/CHECKPOINT_B_RECEIPT.json) ·
[Seal](.lake/release-runs/rc8-story11-20261216/CHECKPOINT_B_SEAL.json)
(`4cda541d41cad31b99f852c12a29e5dfd43e9e7948881b2be5c8fe7e6abeb07e`).

## RC8 Story 9 · Exact finite-core helicity

The final pinned Windows certification passed G0–G6 for B1–B5. The kernel
replayed 107 modules, the registry and axiom checks covered 1,630 declarations,
and 161 Python regressions passed. The actual RC7 vorticity and Story 8
Biot–Savart velocity realize whole-space helicity Γ²(m−6) under a common
smooth integer-winding phase, including native, angular and equal-arclength
instances with any real circulation.

G7–G9, GPU, cache bootstrap and Story 9 Linux certification are `NOT_RUN`.
Scientific status remains `EXPLORATORY_NOT_CERTIFIED`.
[Story evidence](Integration/RC8_Story9.md) ·
[Final Windows certificate](.lake/release-runs/rc8-story9-20261216/windows-final/CERTIFICATE.json) (`2ead3342e326d5f471b880a23993d3016011fbb05e29fe92a7eabd38c7dd13d6`).

## RC8 Story 10 · Independent numerical diagnostics

The reference CPU binary64 suite accepted all Story 10 diagnostics against
Story 9. Duffy integration of the spatial Biot–Savart kernel and the
profile-averaged Gauss route agree across eight signed helicity cases.
The independent pair sweep covered 204 cases. Cartesian curl recovery,
velocity divergence, Stokes circulation, strand current and the far-field
energy tail passed their numerical checks. The unchanged historical RC7
runner passed 1,620 field and 204 phase cases.

Windows certification passed G0–G6, replayed 107 modules
and passed 161 Python regressions. G7–G9, Story 10 Linux certification,
cache bootstrap, Intel Arc SYCL DD32, CUDA and C++ are NOT_RUN.
[Story evidence](Integration/RC8_Story10.md) ·
[CPU report](.lake/release-runs/rc8-story10-20261216/RC8_STORY10_CPU_ACCEPTED.json) · [Windows certificate](.lake/release-runs/rc8-story10-20261216/windows-final/CERTIFICATE.json)

## RC8 combined source through Story 8

The recorded `KEEP_VERIFIED` decision and `RC8 EXECUTE` authorization bind
the ITG proof modules from Checkpoint A. The 320-file frozen combined source
retains these modules byte for byte and includes the authorized Story 7
and Story 8 modules. All 75 retained Checkpoint A declarations are present
with the same axioms. The source fingerprint is
`93b66970e993dd3c52574241b1f87a716900073c7b967b959f39f451d60c2c1f`.

On 2026-12-16 fresh certification from the reconstructed source passed on
WSL Ubuntu 24.04. It matches Cursor's Story 8 Windows certificate on 255
normalized proof and verification inputs, the theorem and axiom inventory,
and the gate results. The historical Windows inventory also included the
generated pytest cache README. Both runs replayed 103 Lean modules,
audited 1,607 registered declarations and passed 161 Python regressions.
The fresh Linux T060 audit and all six CPU checks over 70 cases passed.
G7–G9 and GPU validation remain `NOT_RUN`. Release allocation is
`NOT_ALLOCATED`. Story 9 is now complete for the strand-current and
finite-core helicity formal witnesses.
[Combined receipt](.lake/release-runs/rc8-combined-through-story8-20261216/RC8_COMBINED_RECEIPT.json) ·
[Frozen combined source](.lake/release-runs/rc8-combined-through-story8-20261216/RC8_COMBINED_SOURCE.zip) ·
[Linux certificate](.lake/release-runs/rc8-combined-through-story8-20261216/linux/CERTIFICATE.json) ·
[Windows certificate](.lake/release-runs/rc8-story8-biot-savart-20261216/windows/CERTIFICATE.json)

## RC8 Story 8 · A1–A7 whole-space Biot–Savart velocity

On 2026-12-16 Story 8 constructed the locked whole-space velocity
`u(x) = (1/(4π)) ∫ ω(y) × (x − y)/‖x − y‖³ dy` (`biotSavartVelocity`) in
`SST/FiniteCore/NewtonianKernel.lean`, `SST/FiniteCore/BiotSavartVelocity.lean` and
`SST/FiniteCore/BiotSavartCirculation.lean`, registered under existing `SST_T015`
(no new family). All seven blocks are proved; none is PARTIAL.

- A1 absolute integrability and A2 `C^n` regularity follow from the Newtonian
  convolution form, with derivatives on the compactly supported source.
- A3 `div u = 0` and A4 `curl u = ω` (for divergence-free `ω ∈ C¹_c`) rest on
  the weak identities `curl K = 0` and `div K = δ₀`. These are proved by
  Plummer regularization, whole-space integration by parts, dominated
  convergence and the exact normalization `∫ η₁ = 1`. The singular kernel is
  never differentiated.
- A5 gives `O(‖x‖⁻²)` decay, finite kinetic energy, `∫ ω = 0` and
  `O(‖x‖⁻³)` decay. A6 is a polar Stokes identity giving circulation `Γ`
  around every RC7 normal cross-section. A7 covers linearity and positive
  homothety.
- The Story 7 field certificate instantiates every block. The certified
  velocity satisfies `ThinTube.vorticity (lift u) = ω`.

Story 9 later completed the strand-current `RepresentsCurrent`, coherent
`SelfRealization` witness and exact finite-core helicity `Γ²(m−6)` endpoints.
Compact support of `u`, Euler stationarity and physical closure remain outside
scope. Scientific status stays `EXPLORATORY_NOT_CERTIFIED` with
`RELEASE_QUALIFIED=false`.
[Story 8 ledger](Integration/RC8_Story8.md)

Full Windows certification passed with `LEAN_NUM_THREADS=4` and online source
pins. Lean replayed 103 modules and audited 1,607 registered declarations
(1,032 substantive, 0 UNCLASSIFIED, 0 unregistered public theorems). All 161
Python regressions passed. G0–G4 and G6 passed; G5 dependency audits executed
with unchanged route statuses; G7–G9 and GPU diagnostics are `NOT_RUN`.
Certificate SHA-256 `9852a3cf78dfdd9f582a430d276f06a39c8a03b017b3daeea12a254f9df27b7f`.
[Windows certificate](.lake/release-runs/rc8-story8-biot-savart-20261216/windows/CERTIFICATE.json) ·
[Certification log](.lake/release-runs/rc8-story8-biot-savart-20261216/windows/certify.log)

**Story 8 is complete.** Story 9 (B1–B5 exact finite-core helicity) is next.

## RC8 Story 7 · P0 field certificate

On 2026-12-16 Story 7 packaged the RC7 global finite-core field into
`SST/FiniteCore/RubanFiniteCoreFieldCertificate.lean` under existing `SST_T036`
(no new family). Phase `deriv`-periodicity is proved for native, angular and
equal-arclength windings. Helicity.div transport and named det/polar adapters
are proved. Weak IBP remains a status note only.
[Story 7 ledger](Integration/RC8_Story7.md)

Full Windows certification passed with `LEAN_NUM_THREADS=4`. Lean replayed 100
modules and audited 1,491 registered declarations (0 UNCLASSIFIED). All 161
Python regressions passed. G0–G4 and G6 passed; G5 dependency audits executed;
G7–G9 and GPU diagnostics are `NOT_RUN`.
[Windows certificate](.lake/release-runs/rc8-story7-p0-20261216/windows/CERTIFICATE.json)

**Story 7 is complete.** Story 8 (A1–A7 Biot–Savart) is next.

## RC8 Story 6 · KEEP_VERIFIED scope gate and combined certification

On 2026-12-16 the owner recorded `KEEP_VERIFIED` with `RC8 EXECUTE`.
The Checkpoint A receipt, seal and Windows/Linux certificate digests matched
the sealed Story 5 evidence. Live Lean files bound in the Checkpoint A
inventory had zero mathematical hash mismatches. Route B KEEP, RC7 archives
and the pinned toolchain were left untouched. The series pointer remains
`v0.3.1-RC6.5.2`. Scientific status stays `EXPLORATORY_NOT_CERTIFIED` and
`RELEASE_QUALIFIED=false`. Release allocation is not authorized.
[Decision](Integration/Decisions/RC8_KEEP_VERIFIED_EXECUTE.json) ·
[Story 6 ledger](Integration/RC8_Story6.md)

Full Windows certification of the combined RC7 + verified ITG worktree passed
with `LEAN_NUM_THREADS=4`. Lean replayed 99 modules and audited 1,471
registered declarations across 58 kernel-checked theorem families
(0 UNCLASSIFIED). All 161 Python regressions passed. The supplementary ITG
unit suite passed 17 tests. G0–G4 and G6 passed, and the existing G5
dependency audits executed successfully. G7–G9 and GPU diagnostics are
`NOT_RUN`.
[Windows certificate](.lake/release-runs/rc8-story6-keep-verified-20261216/windows/CERTIFICATE.json) ·
[Certification log](.lake/release-runs/rc8-story6-keep-verified-20261216/windows/certify.log)

**Story 6 is complete.** Story 7 (P0 field certificate) is the next authorized
RC8 mathematical tranche.

## RC8 Story 5 · Checkpoint A ITG research overlay

Checkpoint A was accepted as an ITG research snapshot on 2026-12-16.
The official exporter verified both the accepted RC6.5.2 release and
the separately frozen RC7 mathematical parent. The overlay contains 312
source files assembled from the exact RC7 archive and an explicit ITG
allowlist. Its delta contains 30 additions, four replacements and the
removal of inherited release metadata. The parent dependency locks and
unrelated RC7 source bytes were inherited verbatim. The receipt binds
the registry delta, including the recovered T036 theorem and T054–T059.

Windows and Linux under WSL Ubuntu 24.04 independently reconstructed the
same source from the archived delta in empty project directories. Both
runs passed the full pinned certification, replayed 99 Lean modules,
audited 1,471 declarations across 59 registered IDs and passed 161 Python
regressions. Both certificates cover the same 250 normalized input
hashes. The fingerprint of the entire reconstructed source was checked
before and after each run. Both supplementary T060 audits and all six
CPU checks on the 70-case twist suite passed. The two audit reports are
byte-identical. G0–G4 and G6 passed, and the existing G5 dependency audits
executed successfully. G7–G9 and GPU diagnostics are `NOT_RUN`.

The evidence ZIP contains the full source, exact old and new delta bytes,
reconstruction instructions, exit codes and raw kernel and axiom evidence.
The [checkpoint receipt](.lake/release-runs/rc8-story5-itg-overlay-20261216/CHECKPOINT_A_RECEIPT.json)
records the remaining rotated-ribbon and independent-provenance obligations.
The scientific status is `EXPLORATORY_NOT_CERTIFIED`, release allocation
is `NOT_ALLOCATED`, and `RELEASE_QUALIFIED=false`. The current series
pointer identifies RC6.5.2.
[Evidence ZIP](.lake/release-runs/rc8-story5-itg-overlay-20261216/ITG_CHECKPOINT_A_EVIDENCE.zip) ·
[Archive and receipt digests](.lake/release-runs/rc8-story5-itg-overlay-20261216/CHECKPOINT_A_SEAL.json) ·
[Windows certificate](.lake/release-runs/rc8-story5-itg-overlay-20261216/windows/CERTIFICATE.json) ·
[Linux certificate](.lake/release-runs/rc8-story5-itg-overlay-20261216/linux/CERTIFICATE.json)

**Story 5 is complete.** Story 6 recorded `KEEP_VERIFIED` and `RC8 EXECUTE`
and re-certified the combined source.

## RC8 Story 4 · T060 supplementary diagnostics

The live replay on 2026-12-16 audited the five RC7 dependency graphs
with their route contracts. All ten input files matched frozen RC7 after
newline normalization. The original audits matched the handoff results
for all ten routes, with five `TARGET_DEPENDENT` canonical routes and
five `UNRESOLVED` candidates. The supplementary audit covers eight target
families and reports ten `TARGET_DEPENDENT` and 70 `UNRESOLVED` route–target
pairs. The calibrated twist route retains its path through
`model_selection_to_alpha` to `fine_structure_constant`.

The regressions exercise transitive aliases, selection edges, cycles,
missing dependencies and contract edges, retrospective exposure, and
unverified external provenance. `NO_DECLARED_TARGET_PATH` is a graph
classification. Provenance independence and physical closure have status
`UNRESOLVED`. `SST_T060` is recorded in the research ledger as a
supplementary software diagnostic. Official T060 integration into the G5
certificate schema has status `NOT_RUN`.
[Research ledger](Integration/RC8_Story4_T060.json) ·
[Audit JSON](.lake/release-runs/rc8-story4-t060-20261215/T060_RC7_MULTITARGET_DIAGNOSTIC.json)

All 17 targeted tests passed on Windows and WSL Ubuntu 24.04. The audit
JSON was byte-identical across the two executions. The handoff twist
suite passed all six checks across 70 cases using 2,048 and 4,096 samples
on both platforms. The maximum difference between the two runs in native
twist was zero. The maximum scalar-versus-Cartesian difference on Windows
was `4.441e-16`.
[Windows tests](.lake/release-runs/rc8-story4-t060-20261215/T060_TESTS.log) ·
[WSL tests](.lake/release-runs/rc8-story4-t060-20261215/T060_TESTS_WSL.log) ·
[CPU results](.lake/release-runs/rc8-story4-t060-20261215/T055_T060_TWIST_CPU.json)

From the repository root, run the focused tests with
`python -B -m unittest discover -s Verification -p "test_itg_*.py" -v`.
Use `python -B Verification/itg_multitarget_audit.py --repo . --out` and
`python -B Verification/itg_twist_numerical.py --out` with new JSON paths in an
existing evidence directory.

Full Windows certification passed with the pinned toolchain and
`LEAN_NUM_THREADS=4`. Lean replayed 99 modules and verified 1,471
registered declarations. All 161 Python regressions passed, and the
checkout matched all 251 normalized input hashes. G0–G4 and G6 passed,
and the existing G5 dependency audits executed successfully. G7–G9,
full Linux Lean certification and GPU diagnostics are `NOT_RUN`.
[Windows certificate](.lake/release-runs/rc8-story4-t060-20261215/windows/CERTIFICATE.json) ·
[Certification log](.lake/release-runs/rc8-story4-t060-20261215/windows/certify.log)

**Story 4 complete.** The next epic checkpoint is separate ITG overlay
certification in Story 5.

## RC8 Story 3 · T056–T059

On 2026-12-15 the full Windows certification passed with the pinned
dependencies and `LEAN_NUM_THREADS=4`. The kernel replayed 99 modules.
Reverse theorem coverage and the axiom audit checked 1,471 registered
declarations, including the 29 new theorems. All 147 Python regressions and
five Lean smoke examples passed. The checkout matched all 248 normalized
certificate input hashes.

Story 3 completed its bounded proof work with outcome `PARTIAL`. General
native outward Gauss linking `−pq` is proved. The explicit safe width,
meridional linking increment and self-linking formula for the general
rotated ribbon remain open. The initial Windows run stopped on a T057 build
error, and the rerun after the proof correction passed.

G0–G4 and G6 passed, and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this story.
[Story 3 proof ledger](Integration/RC8_Story3_T056_T059.md) ·
[Windows certificate](.lake/release-runs/rc8-story3-t056-t059-20261215/windows-retry/CERTIFICATE.json)

## RC8 Story 2 · Uniform sixth-order scalar remainder

On 2026-12-15 the full Windows certification passed with the pinned
dependencies and `LEAN_NUM_THREADS=4`. The kernel replayed 95 modules.
The reverse coverage and axiom audits checked 1,442 registered declarations,
including the 14 new T055 theorems. All 147 Python regressions passed, and
the independent handoff CPU diagnostics passed all six checks across 70 cases.
Both Lean smoke examples passed with warnings treated as errors.
G0–G4 and G6 passed, and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this story.
[Story 2 completion ledger](Integration/RC8_Story2_T055.md) ·
[Windows certificate](.lake/release-runs/rc8-story2-t055-20261215/windows/CERTIFICATE.json)

## RC8 Story 1 · Unit-interval ribbon, integral and framing

On 2026-12-15 the focused Lean check and full Windows certification passed
with the pinned dependencies. The kernel replayed 94 modules. The reverse
coverage and axiom audits checked 1,428 registered declarations, including
nine new T054 ribbon theorems. All 144 Python regressions and both
`T(3,5)` Lean smoke examples passed. The checkout matched the certificate's
241 normalized input hashes.

The initial run passed kernel replay and stopped at reverse theorem coverage
on the two generated Ribbon congruence lemmas. The retry passed after the exact
generated names were entered in the coverage manifest. G0–G4 and G6 passed
and the G5 dependency audits executed successfully. G7–G9, Linux
certification and GPU diagnostics are `NOT_RUN` for this story.
[Story 1 completion ledger](Integration/RC8_Story1_Ribbon.md) ·
[Windows certificate](.lake/release-runs/rc8-story1-ribbon-20261215/windows-retry/CERTIFICATE.json)

## RC8 Story 1 · Oriented native frame

On 2026-12-15 the focused Lean check and full Windows certification passed
with the pinned dependencies. The kernel replayed 93 modules. The reverse
coverage and axiom audits checked 1,419 registered declarations, including
eleven new T054 frame theorems. All 144 Python regressions passed.
G0–G4 and G6 passed, and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this tranche.
The next T054 obligation is the unit-interval Ribbon and transport of the
angular connection density. [Frame proof ledger](Integration/RC8_Story1_NativeFrame.md) ·
[Windows certificate](.lake/release-runs/rc8-story1-native-frame-20261215/CERTIFICATE.json)

## RC8 Story 1 · General torus centerline

On 2026-12-15 the focused Lean check and full Windows certification passed
with the pinned dependencies. The kernel replayed 93 modules. The reverse
coverage and axiom audits checked 1,408 registered declarations, including
ten new T054 centerline theorems. All 144 Python regressions passed.
G0–G4 and G6 passed, and the G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this tranche.
The next T054 proof obligation is the oriented frame and its native connection
density. [Centerline proof ledger](Integration/RC8_Story1_Centerline.md) ·
[Windows certificate](.lake/release-runs/rc8-story1-centerline-20261215/CERTIFICATE.json)

## RC8 Story 0 · RC7-parent ITG intake

On 2026-12-15 the local Windows certification of the live RC7-parent T036/T054
integration passed with `LEAN_NUM_THREADS=4`. Lean replayed 92 modules and
audited 1,398 registered declarations across 54 families. Reverse coverage
accounted for all 1,841 public declarations with 443 documented exclusions.
All 144 Python regressions passed, including the four recovery tests. The
live checkout matched all 239 normalized input hashes in the final report.

The first attempt failed during kernel replay with a Windows Mathlib object
read error. The retry passed with the pinned toolchain and dependency revisions.
G0–G4 and G6 passed. The G5 dependency audits executed successfully.
G7–G9, Linux certification and GPU diagnostics are `NOT_RUN` for this intake.
[Intake and receipts](Integration/RC8_Story0_Intake.md) ·
[Windows certificate](.lake/release-runs/rc8-story0-20261215/windows-retry/CERTIFICATE.json)

## v0.3.1-RC6.5.2 · Smooth Ruban tubular diffeomorphism (CURRENT)

Story 3 Block B5 is closed in the concrete short-window circle atlas. For
`R0 > 0`, `3/20 ≤ b ≤ 39/250` and `0 < a < 0.140385 R0`, the actual
Ruban tubular map is a smooth bijection with smooth inverse between
`AddCircle (2π) × openDisk(a)` and the open metric tube. The existing
B1–B4 differential, determinant, image and inverse supply the inputs.
The normal chart is Cartesian throughout the disk, and overlapping
angular lifts differ by an integer multiple of `2π` on each connected
component. The T049 embedded tubular certificate supplies the same
smooth diffeomorphism. [Story 3 proof ledger](Integration/RC6.5.2_Story3.json)
· [Campaign report](Integration/RC6.5.2_CampaignReport.md)

The immutable RC6.5.1 SOURCE ZIP is the parent. The overlay changes only
three Lean modules and registry families T036 and T049. The frozen RC6.5.2
SOURCE ZIP has SHA-256
`f9694adefd5a7ee439c87b746eed0e2ff94a159c1f08dc9934700c4b83eaa37c` and the
certified source fingerprint is
`1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6`.

The source-bound Windows and Linux runs passed the Lean build, replay of
82 kernel modules, axiom and bidirectional registry audits, and 136 Python
regressions on each platform.
The registry records 1205 declarations, 698 substantive proofs, 76 open
obligation entries, and zero unclassified declarations. The reverse audit
found no unregistered public theorems, stale exclusions or unsafe
declarations. The B5 endpoint uses only `propext`, `Classical.choice` and
`Quot.sound`. A separate Lean check applies the endpoint at
`R0 = 1, b = 3/20, a = 1/10` and checks the chart transition from angle
`0` to `2π` on the core axis.

All five reference CPU suites passed, including all 11 tubular checks.
The inherited tubular runner tests the differential and inverse contract
of RC6.5.1. The source-bound Lean endpoint establishes B5.

Earlier Linux runs reached kernel replay and failed reverse registration
on the generated `AddCircle.openPartialHomeomorphCoe.congr_simp` lemma.
Their evidence remains in `.lake/release-runs/rc652-linux` and
`.lake/release-runs/rc652-linux-final`. The final export uses the fresh
reports for the frozen bytes from `rc652-windows-sealed` and
`rc652-linux-sealed`.

Independent review of the RC6.5.2 archives is confirmed (CRC / manifest /
checksum / Windows+Linux certification / isolated Python / tubular gates /
exporter verify-only). The COMPLETE ZIP SHA-256 is
`bc0c99c535118d871592e01a727620ca395a69ddc9d0a5566ceeb00ec9563429`.
The acceptance record binds 27 Story 3 endpoints on each platform.
`CURRENT_RELEASE` points at `v0.3.1-RC6.5.2` after RC7-P0 reconciliation.
Route B keep/strip publication blocker is **RESOLVED** by explicit KEEP
([Decisions/ROUTE_B_INTEGRATION_KEEP.json](Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json);
provenance [RouteB_IntegrationProvenance.md](Integration/RouteB_IntegrationProvenance.md)).
No Route B expansion during RC7. G7–G9 scientific qualification, EulerBridge and
the upstream Comparator are `NOT_RUN`. Scientific status is
`EXPLORATORY_NOT_CERTIFIED` and `RELEASE_QUALIFIED` is `false`.
RC7 work continues from this baseline ([RC7 changelog](Integration/RC7_CHANGELOG.md)).
RC7-P1 geometric covariance is **ACCEPTED**
([Story 1 proof ledger](Integration/RC7_Story1.json)); equal-arclength differential
covariance reuses the certified ContDiff witness
`rubanArclengthWindingPhase_contDiff`. RC7-P2 replaces the numerical `chi_arc`
proxy with the normalized integral phase; the eleven tubular gates remain green
([`rc65_ruban_tubular_numerical.py`](Verification/rc65_ruban_tubular_numerical.py)).
RC7 Story 3 (V0–V2) is **ACCEPTED**
([Story 3 proof ledger](Integration/RC7_Story3.json)): certified geometry with
`0 < aStar < a`, smooth radial profile with `F(1)−F(0)=1`, and actual
parameter-domain `div_p W = 0`.
RC7 Story 4 (V3–V5) is **ACCEPTED**
([Story 4 proof ledger](Integration/RC7_Story4.json)): local Piola identity
`(div_x ω)∘Φ = (div_p W)/J`, global ContDiff compactly supported extension with
`div_x = 0`, and exact polar disk circulation `= Γ`.

## RC7 Story 5 · V6 static field-line equations (PARTIAL)

For a nonzero longitudinal flux density `G`, normalization of the actual
parameter field gives `du/dt = −ψ′(t)v` and `dv/dt = ψ′(t)u`.
On an open preconnected longitudinal interval with differentiable active
phase, the graph has `z(t) = z(t₀) exp(i(ψ(t) − ψ(t₀)))` and constant normal
radius. The explicit phase path gives a graph from every initial point
inside the support disk when `Γ ≠ 0`. Under the certified tube hypotheses
and periodicity of the phase derivative, its spatial derivative is
`(J/G) • ω_global`. At zero circulation both fields vanish and the
parameter-field integral curves are constant.
[Lean source](SST/FiniteCore/RubanFiniteCoreWinding.lean) ·
[Proof ledger](Integration/RC7_Story5.json)

Windows passed the warning-as-error module check, the `SST` build,
the axiom and bidirectional registry audits of 1372 declarations,
and 139 Python regressions. The registry restores 106 omitted declarations
from the accepted RC6.5.2 archive and the previously verified native twist
entry. The reverse audit also accounts for 50 existing RC7 prerequisite
theorems and 15 generated or support declarations.

Linux/WSL passed full `Verification/certify.py --bootstrap` on a clean
proof snapshot. It replayed 89 kernel modules, audited 1372 registered
declarations, and passed 139 Python regressions. All ten Story 5 endpoints
use only the approved axioms. The exact-byte source fingerprint matched
before and after the run
(`0878c620833a17eda5914269bc54c5297ad17d052a26b6810dce3eaf42d32ec2`).
The receipt, certificate and logs are under
`.lake/release-runs/rc7-story5-v6/`. G7–G9, EulerBridge and GPU diagnostics
were `NOT_RUN`. G5 audit execution passed with physical closure
`UNRESOLVED`. RC6.5.2 remains the accepted release baseline.

The ribbon identification, radial and phase linking homotopies, V7 field
covariance, and V8 numerical diagnostics and RC7 release export remain open.

## RC7 Story 5 · Ribbon linking, passive covariance and V8 diagnostics

The subsequent Story 5 tranche closes the four remaining mathematical tasks.
The explicit spatial phase path is the winding curve with radius `‖z₀‖`
and the phase offset determined by `arg z₀` and the initial longitudinal
label. Its angular and equal-arclength branches are the existing ribbon edges.
The disjoint radius and phase homotopies use the full certified tube and
T013. They apply the older ribbon result only after reducing the radius to
a strictly admissible width. Increasing longitudinal orientation gives actual
Gauss linking `m − 6`. The sign of `J/G` records agreement with the signed
vorticity direction.
[V6 mathematical endpoints](SST/FiniteCore/RubanFiniteCoreLinking.lean)

For V7, the transverse radius is invariant under the passive rotation, and
`W_(ψ−χ)(G_χ(p)) = DG_χ(p) W_ψ(p)` gives equality of the global spatial
fields after the Piola map. Equality of the actual winding curves in both
frames establishes relative winding `m − k`, rotated reference linking
`k − 6`, and physical linking `(k − 6) + (m − k) = m − 6`.
[V7 mathematical endpoints](SST/FiniteCore/RubanFiniteCoreFrameField.lean)

The binary64 CPU suite passed 1620 field cases and 204 phase cases on
Windows. Maximum dimensionless reconstruction, divergence and frame
covariance errors were approximately `3.45e-10`, `8.15e-8` and `5.89e-16`.
Maximum absolute circulation error was approximately `8.47e-11`.
The observed ratios after halving the divergence stencil step were about
`0.25`. The zero-circulation check and the samples on and outside the
support boundary returned exact zero. The C++, Intel Arc and NVIDIA lanes
were `NOT_RUN`.
[V8 CPU runner](Verification/rc7_finite_core_vorticity_numerical.py)

The RC7 SOURCE delta contains twelve authorized Lean paths. It inherits the
accepted Route B mathematics with the recorded KEEP decision. The separate
local native-twist proof is deferred from this distribution and remains in
the project checkout.
[Parent SOURCE delta](Integration/RC7_ParentSourceDelta.json)

Fresh RC7 certification passed on native Windows and Linux/WSL against
the same frozen SOURCE ZIP
`e355aaeb919a742ae7a741f9b61014b6e43cb4497347a25bea00d7eb30e3f64e`.
The source fingerprint
`7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303`
matched before and after each run. Both platforms replayed 91 kernel
modules, audited 1396 registered declarations and passed 140 Python
regressions. G5 audit execution passed. G7–G9 were `NOT_RUN` and physical
closure remains `UNRESOLVED`. Optional EulerBridge and the upstream
Comparator were `NOT_RUN`.

The final SOURCE and REVIEW archives each passed 140 Python regressions from
clean extractions on Windows and Linux/WSL. All five exported archives passed
the release verifier, ZIP CRC checks and exact-byte SHA-256 checks. All 35
Story 5 endpoints passed the per-platform axiom checks. The COMPLETE archive
has SHA-256 `66d585fc77f6980bf1337c1b1aa0cc71e1fb74f0bb8f51fbcd5de0f1dbbdd157`.
The RC7 package is available for independent review. The accepted series
pointer still names RC6.5.2, and RC7 `RELEASE_QUALIFIED` is `false`.
[RC7 acceptance record](Releases/v0.3.1/_review_RC7/ACCEPTANCE.json) ·
[RC7 archive checksums](Releases/v0.3.1/_review_RC7/SHA256SUMS.txt)

## RC7 Story 6 · ITG research ledger (PLAN_ONLY)

Story 6 locks the Intrinsic Torus Geometry research ledger outside mandatory
RC7 acceptance. ITG-1A/1B/1C and ITG-2 are restored; T055 is not bundled into
ITG-1A. Under an exact `C_ℓ` stabilizer the Poloidal Symmetry Compatibility
condition is `q ∣ ℓ·m` (not a reduction of the whole investigation to
`m ∈ qℤ`). Scientific obligations (gyromagnetic no-go, frame invariance,
independent radius, multi-target audit, `|g|=|Tw₀|` exploratory, α/anomaly/
Electron Closure unresolved) remain documented research items, not RC7 gates.

The proposed `SST-Lean_v0.3.1-RC7_RESEARCH_PATCH.zip` stays
`UNVERIFIED_RESEARCH_PATCH` on parent RC6.2 (SHA-256
`2C9FE24C72F8FE03E412605B6AFFEEA499B00FC5EB8A7E438551F9341D11CA94`). Overlay
modules and torus-gyro tests are absent from the live tree; blind overlay is
forbidden. No ITG Lean/registry execution in this tranche. Future work needs
an explicit `EXECUTE_TRANCHE` after RC7 freeze/cert/export.
[Decision](Integration/Decisions/ITG_PLAN_ONLY.json) ·
[Complementary ledger](Integration/RC7_ITG_ComplementaryLedger.json) ·
[Research ledger](Integration/ITG_ResearchLedger.md) ·
[Story 6 ledger](Integration/RC7_Story6.json)

## v0.3.1-RC6.5.1 · Tubular differential closure (Story 3 follow-up) — PARTIAL

Mathematical revision of immutable `v0.3.1-RC6.5`. Parent COMPLETE
`289bb6adc0f164949fa85468ee062071ff148326ee2f1442103362f92af91559`, SOURCE zip
`74fe0276f9255cc99f47130971c93bc986224d53dcce0987505e766a1f29890a`, certified
fingerprint `f7e765e8aa72d35960424230b69e2bc1fbc7c44eec61d2e4bf38194074e20370`
verified unchanged as historical baseline.

**Discharged (B1–B4 + covariance/numerics):** actual `HasFDerivAt` / `fderiv` for
`Φ`; frame-matrix `det DΦ = σ(1−κ₁u−κ₂v)` identified with
`rubanTubularJacobianAngular` and positive/`IsUnit`; `AddCircle` injectivity;
`range(Φ) = rubanMetricTube`; metric tube open; full inverse from `x` alone with
both inverse identities; concrete `RubanEmbeddedTubularCertificate` carrying those
witnesses; pathwise `χ(t)` frame covariance, winding frames, positive scale;
strengthened FD / full-inverse / multi-scale numerical suite (all gates pass).

**Still PARTIAL (B5):** `ContinuousLinearEquiv` packaging of `DΦ` and
`ContDiffAt.to_localInverse` atlas gluing for a full smooth
`S¹ × openDisk(a) ≃ Tube_a(C)` diffeomorphism remain open
(`rubanTubularSmoothStatus`, `RubanTubularQuotientDiffeomorphismClaimed := False`).

**Acceptance distinctions:** software certification and `WORKING_BASELINE_ACCEPTED`
are not Story 3 mathematical acceptance. Source-bound ledgers:
[`Integration/RC6.4_Story2.json`](Integration/RC6.4_Story2.json),
[`Integration/RC6.5.1_Story3.json`](Integration/RC6.5.1_Story3.json),
[`Integration/RC6.5.1_Story3_PARTIAL.json`](Integration/RC6.5.1_Story3_PARTIAL.json).
`RUBAN_STORY_3.status = PARTIAL`. Route B keep/strip still unresolved before any
stronger fully ACCEPTED campaign baseline. Scientific status remains
`EXPLORATORY_NOT_CERTIFIED`. No RC7 / ITG. No auto Git push.

Packaged under `Releases/v0.3.1/RC6.5.1/` (CURRENT pointer). Observed stats:
**1183** registered declarations, **684** substantive proofs, **82** kernel modules,
**53** theorem families, **79** open obligation entries, **0** UNCLASSIFIED.
Windows certification **PASS**; Linux/Darwin **NOT_RUN**. Isolated Python: **135/135**
source and review. Strengthened tubular numerical suite gates all pass.

| Artifact | SHA-256 |
|---|---|
| COMPLETE | `6941fe9cc9ffa1911d700b7a904ec2508c1db3ab1afc751142b7899d8695cc77` |
| SOURCE zip | `3e0e5e6ce813046a39a8f700463b55debf3702652d80ae53020775b23e56c87f` |
| Certified source fingerprint | `5e1d28cc62a5f77cb1300c88246566c658403e1e8a5859bee0ac109e749b7899` |
| Parent RC6.5 COMPLETE (immutable) | `289bb6adc0f164949fa85468ee062071ff148326ee2f1442103362f92af91559` |

Historical note: while RC6.5.1 was CURRENT, Story 4 completion was blocked on
B5. B5 closed in RC6.5.2; the RC7-P0 reconciliation finishes Story 4 against
that accepted endpoint.

## Story 4 · RC6.3–RC6.5.2 campaign summary (RC7-P0 close)

Campaign mathematical sequence accepted through **RC6.5.2** (B5 smooth
tubular diffeomorphism). Historical PARTIAL markers for RC6.5 / RC6.5.1 remain
immutable compatibility records. Independent review of RC6.5.2 is confirmed.
Route B keep/strip is an explicit publication blocker (no fabricated KEEP).
RC7 kinematics open from this baseline; no physical closure promotion.

- Summary: [`Integration/RC6_3_5_CampaignSummary.md`](Integration/RC6_3_5_CampaignSummary.md)
- Per-release reports:
  [`RC6.3`](Integration/RC6.3_CampaignReport.md) ·
  [`RC6.4`](Integration/RC6.4_CampaignReport.md) ·
  [`RC6.5 PARTIAL`](Integration/RC6.5_CampaignReport.md) ·
  [`RC6.5.1 PARTIAL B5`](Integration/RC6.5.1_CampaignReport.md) ·
  [`RC6.5.2 ACCEPTED`](Integration/RC6.5.2_CampaignReport.md)
- Story 3 ACCEPTED ledger: [`Integration/RC6.5.2_Story3.json`](Integration/RC6.5.2_Story3.json)
- Route B KEEP (blocker resolved):
  [`Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json`](Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json)
  · historical discrepancy note:
  [`Integration/RouteB_PublicationBlocker.md`](Integration/RouteB_PublicationBlocker.md)
- CURRENT: `v0.3.1-RC6.5.2` (`WORKING_BASELINE_ACCEPTED=true`,
  `RELEASE_QUALIFIED=false`, `EXPLORATORY_NOT_CERTIFIED`)
- RC6 epic Trace:
  `.cursor/plans/✅epic_rc6_3_to_rc6_5_ruban_geometry/epic.plan.md`
- RC7 epic:
  `.cursor/plans/✅epic_rc7_finite_core_ruban_vorticity/epic.plan.md`
- RC7 changelog: [`Integration/RC7_CHANGELOG.md`](Integration/RC7_CHANGELOG.md)

§33 scientific limitations remain UNRESOLVED (independent mass / fine-structure /
physical twist closure, physical stability, physical finite-core realization).
KEEP does not discharge continuum Route B, α, mass, or Electron Closure.

## RC6.5 preflight · RC6.4 baseline audit (S3.0)

At Story 3 start, accepted CURRENT was `v0.3.1-RC6.4`
(`WORKING_BASELINE_ACCEPTED=true`, `RELEASE_QUALIFIED=false`,
`EXPLORATORY_NOT_CERTIFIED`). Verified fingerprints matched the Story 3 brief:

| Artifact | Expected | Observed |
|---|---|---|
| SOURCE archive SHA-256 | `fcc0d188…a8ebf21` | match |
| Certified source fingerprint | `cb02e354…2db679` | match |
| COMPLETE archive SHA-256 | `301aa484…6636151` | match |
| Parent | `v0.3.1-RC6.3.1` | match |

RC6.4 remains an immutable historical release. Live dirty `_prepare_RC6.4*` scratch
dirs are packaging leftovers only and are not part of the accepted snapshot.

### Route B scope discrepancy (historical) → KEEP authorized 2026-12-15

Relative to the **published** RC6.3.1 SOURCE archive, later accepted SOURCE packs
also contain Route B declarations outside the Ruban campaign scope:

- `SST.FiniteCore.RouteB.sphericalLaplaceConstantTrace_eq` (first in RC6.4 SOURCE)
- `SST.FiniteCore.RouteB.relativeRT_charpoly_congr` (first in RC6.4 SOURCE)
- `SST.FiniteCore.RouteB.pair_subtraction_summable_iff_leading_coeff_eq`
  (first in RC6.5.1 SOURCE; absent from RC6.4 / RC6.5 SOURCE)

**Historical unresolved state:** these were recorded as a publication blocker
during RC7-P0 (no fabricated KEEP). That narrative remains as provenance.

**Current resolution:** explicit project-owner KEEP on 2026-12-15 retains the
existing certified results as authorized library components.
Decision record: [Decisions/ROUTE_B_INTEGRATION_KEEP.json](Integration/Decisions/ROUTE_B_INTEGRATION_KEEP.json).
Provenance: [RouteB_IntegrationProvenance.md](Integration/RouteB_IntegrationProvenance.md).
No Route B expansion during RC7. `RELEASE_QUALIFIED` stays `false`. Physical
closure and G5 independence classifications are unchanged.

### S3.0 numerical remediation

- `Verification/rc64_ruban_reach_numerical.py` now distinguishes **formal**
  double-MVT / rational Lean thresholds
  (`near ≈ 0.22024 R0`, `intermediate = 0.16036 R0`, `antipodal = 0.14325 R0` at the
  window endpoints) from sharper Taylor / plan-table candidates. Historical RC6.4
  archive evidence is unchanged.
- `Verification/rc63_twist_meridian_sl_numerical.py` adds supplementary amplitude
  coverage for `b ∈ {0.150,0.152,0.154,0.156}` with `m = -12…+12` and multiple
  widths, without reopening proved RC6.3.1 endpoints.

## v0.3.1-RC6.5 · Embedded tubular geometry (Story 3) — PARTIAL

Story 3 constructs the analytic Ruban tubular map
`Φ(t,u,v) = X_b(t) + u N(t) + v B(t)` on angular labels with
`u²+v² < a²` and `0 < a < rubanReachCandidate R0` on the primary window
`3/20 ≤ b ≤ 39/250`. Discharged coordinate-level content:

- ContDiff of `Φ` and `2π`-periodicity (`RubanTubularMap.lean`)
- Unique nearest centerline point on the tube via the RC6.4 certified
  normal nearest-point inequality
- Injectivity on `Ico(0,2π) × openDisk(a)` and right-inverse normal coordinates
- Amendment F Jacobian factor `h = 1 − κ₁u − κ₂v > 0.6875` (and positive
  angular Jacobian `σ h`), using `κ ≤ 2.2251/R0` from Story 2
- T047-aligned frame covariance of the spatial point and of `h`
- Concrete `RubanEmbeddedTubularCertificate` with historical
  `EmbeddedTubularChart` adapter (`chartCertified := True`)

**Amendment G status:** full smooth manifold diffeomorphism
`S¹ × openDisk(a) → tube` remains **PARTIAL**. The release claim is
coordinate-level embedding with injectivity/Jacobian, not the completed
quotient-manifold diffeomorphism.

New modules: `RubanCurvatureComponents.lean`, `RubanTubularMap.lean`,
`RubanTubularCertificate.lean`. Registry families T036 and T049 updated.
EulerBridge Cauchy-transport compatibility is documented in
`EulerBridge/README.md` without importing upstream Euler into the default build.

Independent binary64 diagnostics
[`Verification/rc65_ruban_tubular_numerical.py`](Verification/rc65_ruban_tubular_numerical.py)
cover `a/R0 ∈ {0.01,0.05,0.10,0.14}` plus out-of-domain controls
`{0.15,0.20}` (reported as outside the proved domain). All five in-domain
gates passed (exit 0).

On 2026-12-15, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report
.lake/certification/story3-rc6_5-tubular.json` exited with status 0 on Windows.
`lake build` passed (3091 jobs). Kernel replay covered **76 modules** using only
`propext`, `Classical.choice` and `Quot.sound`. The registry audit covered
**1134** registered declarations in 53 families. All **135** Python regressions
passed. G5 family audits `audit_execution=PASS` with routes unchanged. G7–G9
were `NOT_RUN`. Scientific status remains `EXPLORATORY_NOT_CERTIFIED`. Packaging
status for this story is **PARTIAL** (Amendment G coordinate-level claim only;
full `S¹ × openDisk` diffeomorphism open). Packaged under
`Releases/v0.3.1/RC6.5/` with CURRENT pointer updated; see
[`Integration/RC6.5_Story3_PARTIAL.json`](Integration/RC6.5_Story3_PARTIAL.json).
SOURCE fingerprint `f7e765e8aa72d35960424230b69e2bc1fbc7c44eec61d2e4bf38194074e20370`.
Story 4 campaign summary written; independent review **STOPPED** (no RC7).

## v0.3.1-RC6.4 · Quantitative Ruban metric reach (Story 2)

Story 2 (RC6.4) proves a certified **metric-reach lower bound** for the analytic Ruban
centerline: for `R0 > 0` and `3/20 ≤ b ≤ 39/250` (0.150–0.156),
`reach(X_b) ≥ rubanReachCandidate R0 = 0.140385 R0`
(`SST.FiniteCore.rubanReach_ge_certifiedRadius`, Federer-style unique-nearest-point
reach). The near-diagonal region uses the Amendment D acceleration bound
`‖X_b''‖ ≤ (4+15b) R0` (`RubanAcceleration.lean`) in place of the coarse `19 R0` bound;
the intermediate/antipodal regions reuse the existing Amendment E chord estimates with
tightened radius thresholds. Periodic reduction (`RubanChordBounds.lean`, reusing the
existing generic `exists_rep_Ioc_at`) and compactness of the closed periodic centerline
image supply existence and uniqueness of the nearest point for every point within the
certified radius (Fermat's theorem gives the orthogonality of the displacement to the
tangent at the minimizer). `RubanCurvature.lean` separately certifies curvature-ratio
bounds `κ ≤ (198125/89042)/R0 ≈ 2.2251/R0` (Amendment D) and `κ ≤ 2.7/R0` (fallback,
`4+22b`) on the same window — a curvature bound alone, not the reach theorem.

New modules `SST/FiniteCore/RubanChordBounds.lean`, `RubanCurvature.lean` and
`RubanReach.lean` are wired into `SST.lean` after the existing Ruban imports. T036's
`rubanAnalyticReachObligation` is updated from `UNRESOLVED_A008_ANALYTIC_REACH_0p150_0p156`
to `CLOSED_LOWER_BOUND_A008_ANALYTIC_REACH_0p150_0p156_EXACT_REACH_OPEN`; the registry's
quantitative-reach unresolved obligation is replaced with a precise remaining item (the
exact reach value, as opposed to the certified lower bound, remains open). The generic
double-MVT helper `abs_of_double_mvt` (`RubanNormalSeparation.lean`) was un-privatized so
the Amendment D route could reuse it instead of duplicating it.

On 2026-12-14, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report
.lake/certification/story2-rc6_4-ruban-reach.json` exited with status 0 on Windows.
`lake build` passed (3088 jobs). Kernel replay (`leanchecker`) covered **73 modules**
(including the three new files) using only `propext`, `Classical.choice` and
`Quot.sound`. The registry audit covered **1094** registered declarations in 53
families. All **135** Python regressions passed. G5/G5-alpha/G5-routeB/G5-twist/G5-T045
reported `audit_execution=PASS` with their canonical/independent routes unchanged
(`TARGET_DEPENDENT`/`UNRESOLVED`). G7–G9 were `NOT_RUN`. No `sorry` in the new endpoints.
A first `leanchecker` attempt without `LEAN_NUM_THREADS` set hit the same host-level
kernel-replay OOM documented for the RC4 pre-edit baseline; setting
`LEAN_NUM_THREADS=4` made the replay succeed, consistent with that prior precedent.
Scientific status remains `EXPLORATORY_NOT_CERTIFIED`; this is a proved Lean lower bound
on the metric reach, not a numerically fitted value, not the exact reach, and not a
physical promotion of the SST core radius `r_c`.

Independent binary64 diagnostics
[`Verification/rc64_ruban_reach_numerical.py`](Verification/rc64_ruban_reach_numerical.py)
check the exact chord identity, Amendment D speed/acceleration/curvature bounds, region
thresholds versus `0.140385`, periodic-seam chords, and sampled nearest-point projection
for `b ∈ {0.150,0.152,0.154,0.156}`. All five gates passed (exit 0). Dense sampling does
not replace the Lean metric-reach theorem. The scaled lower-bound identity
`rubanReach_ge_certifiedRadius_scale` records dimensional homogeneity in `R0`.

## v0.3.1-RC6.3.1 · Equal-arclength Ruban ribbon

Story 1 is **ACCEPTED** as a mathematical revision. The source is the
published RC6.3 snapshot with an explicit Ruban overlay. Only T036 changed
in the release registry. T039 and the historical RC6.3 archives were
verified unchanged.

The actual equal-arclength `ThinTube.Ribbon` has the native pointwise
twist density plus its own label phase derivative divided by `2π`.
`rubanTwistedRibbonArclength_twist_eq_native_add_winding` integrates
this rate using the ribbon parameter measure and gives `Tw_native + m`.
`rubanTwistedRibbonArclength_selfLinking_eq_winding_sub_six` applies
the existing normal-circle path homotopy to give `m − 6`. The two
integrated twist values and the two Gauss self-linking values agree for
the angular and equal-arclength conventions. Gauss linking uses
`0 < ε < rubanSafeRadius R0 b`, with `R0 > 0`, `0 < b < 1` and
`m : ℤ`. The general T014 `hLocal` remainder, full tubular chart and
quantitative reach obligations remain open.
[Story 1 proof ledger](Integration/RC6.3.1_Story1.json)

Native Windows and Linux via WSL2 both certified SOURCE SHA-256
`32c490021fddd3396abf8c962214a6ad1048389553b5207b2166f7cd04bd9899`
with exit code 0. Both replayed 70 modules, audited 1,069 declarations in
53 theorem families, and checked ten Story 1 endpoints. These endpoints
used only `Classical.choice`, `Quot.sound` and `propext`. The Windows
run took 542.288 seconds and WSL2 took 155.560 seconds. The final SOURCE
and REVIEW each passed 135 isolated Python regressions on both platforms.
All five archives passed integrity and source-binding checks. The rejected
preflight and superseded Windows log remain under
`Releases/v0.3.1/Experiments/RC6.3.1/`.

All ten CPU diagnostic gates passed for the archived execution, including
the seven original gates. Across all 25 windings, the largest difference
between phase conventions was `7.11e-15` for integrated twist and
`1.94e-13` for Gauss linking. Grid doubling changed the Gauss values
by at most `3.79e-7`. The largest sampled local density difference was
about `1.7564`. The numerical archive records the command, runtime,
tolerances, sample resolutions, hashes and per-winding data.

G7–G9, GPU parity, EulerBridge rerun and upstream Comparator are
`NOT_RUN`. Scientific status is `EXPLORATORY_NOT_CERTIFIED` and
`RELEASE_QUALIFIED` is `false`.
[Acceptance](Releases/v0.3.1/RC6.3.1/ACCEPTANCE.json) ·
[Export index](Releases/v0.3.1/RC6.3.1/EXPORT_INDEX.json)

## v0.3.1-RC6.3 · Angular twisted ribbon SL(m)=m-6 (campaign worktree)

On 2026-12-14 the campaign worktree `campaign/rc6-ruban-from-rc62` closed
Story 1 S1.4–S1.6 for the angular packaging. `lake build` and
`python -B Verification/certify.py` passed (53 families, 1054 declarations,
70 kernel modules, 135 Python tests). G7–G9 were `NOT_RUN`.

Kernel-checked endpoints (axioms only `propext`, `Classical.choice`,
`Quot.sound`):

- `SST.FiniteCore.rubanTwistedRibbon_twist_eq_native_add_winding`
- `SST.FiniteCore.rubanMeridian_linking_eq_one`
- `SST.FiniteCore.rubanTwistedRibbon_selfLinking_eq_winding_sub_six`

for `R0 > 0`, `0 < b < 1` and `0 < ε < rubanSafeRadius R0 b`. Scientific
status remains `EXPLORATORY_NOT_CERTIFIED`. Equal-arclength twisted Ribbon
packaging was not required for these angular endpoints.
[Numerical diagnostics](Verification/rc63_twist_meridian_sl_numerical.py)

## v0.3.1-RC6.2 · Source-bound release packaging

On 2026-12-14 the unified exporter froze the original RC6.1-remediation
mathematics under the official RC6.2 identity. All 62 mathematical Lean
files match the original archive byte for byte. The later T038 work remains
in the development checkout.

The frozen SOURCE passed fresh online certification on native Windows and
Linux through WSL2. Each run built SST, replayed 60 kernel modules, audited
675 registered declarations and verified reverse registry coverage. Both ran
against the same SOURCE SHA-256
`08883be42fdc52a39e02a8b814ee36a5a10e405415121b945c1ec5cfa76d1c9a`.
The Windows run took 464.778 seconds and the Linux run took 121.466 seconds.
The accepted runs reused separately pinned dependency caches and built the
project in fresh extractions. Earlier unsuccessful Windows attempts are
preserved with the release evidence.

The final SOURCE and REVIEW archives each passed 135 isolated Python
regressions on Windows and WSL2. ZIP CRC, exact SHA-256, JSON Schema and
source-to-certificate verification passed for the published distribution.
All six original release snapshots were checked against their original
hashes. The original RC6.1 review ZIP lacks four Claude fixtures. RC6.2
contains and checks their historical copies. A packaging-only attempt to
carry the later worktree mathematics was rejected, a certification-only
freeze preserved exact SOURCE bytes, and the COMPLETE verifier rejected a
forged qualification flag with a recomputed archive manifest.

The probe classified CPU Hopf and Ruban quadratures as passing numerical
regressions. G7–G9, EulerBridge rerun, upstream Comparator, GPU validation
and offline reconstruction were `NOT_RUN`. Working-baseline acceptance is
`true` and `RELEASE_QUALIFIED` is `false`.
[Acceptance](Releases/v0.3.1/RC6.2/ACCEPTANCE.json) ·
[Export index](Releases/v0.3.1/RC6.2/EXPORT_INDEX.json)

## Historical scheduled proof positions

These positions record the checkpoint before the RC8 ITG overlay. The later
T054 general native-ribbon identification and T055–T059 proofs appear in the
RC8 entries above.

- Last ID first treated with a Lean proof or proof part is `SST_T054`,
  following `SST_T053`. The analytic thin limit is proved. The general
  geometric identification remains open.
- Last improvement ID is `SST_T036`, following `SST_T040`. The previous
  scheduled run discharged the native analytic Ruban twist integral.

## T054–T080 · Family allocation (Electron Closure roadmap)

Historical roadmap continuum **T054–T080** is scheduled under RC9
([`.cursor/plans/✅done/✅epic_rc9_electron_closure/✅epic.plan.md`](.cursor/plans/✅done/✅epic_rc9_electron_closure/✅epic.plan.md)):
P1 reconciles T054–T060. P2/P3 carry **T061–T080**, with T080 as the endpoint.
Story 01 reconciled all 27 roadmap references under the recorded owner decision.
The six registered families retain their existing scopes and open obligations.
[Reconciliation](Integration/THEOREM_REGISTRY_RECONCILIATION.json) · [Owner decision](Integration/Decisions/RC9_EXECUTE.json)

Registry status: `SST_T054`–`SST_T059` are registered theorem families.
`SST_T060` is the RC8 Story 4 supplementary ITG dependency audit (research
ledger; not a separate Lean family named `IndependentElectronAnomaly`).
`SST_T061`–`SST_T080` remain proposed Electron Closure families and are not
yet in `THEOREM_REGISTRY.json`. Roadmap column uses Electron Closure domains
D0–D9; `D1.0` is the kinematic finite-core / Biot–Savart carrier tranche.

| Familie | Onderzoeksdoel | Roadmap |
|--------|--------|--------|
| T054 RubanIntrinsicTwist | Exacte twistintegraal | D0, D4 |
| T055 TorusTwistAsymptotics | Asymptotiek en restterm | D0, D4 |
| T056 GeneralTorusLinking | Algemene torusknopen | D0, D4 |
| T057 PoloidalGearSelection | Dynamische modeselectie | D3, D4 |
| T058 GyromagneticClosure | Gyromagnetische koppeling | D8 |
| T059 GeometricAlphaAnomaly | Geometrische kandidaatcorrectie | D7, D8 |
| T060 SupplementaryITGDiagnostics | Onafhankelijke anomalie-/provenance-audit | D8, D9 |
| T061 EulerVorticityRealization | Vorticiteitsrealisatie | D1.0 |
| T062 FiniteCoreBiotSavart | Zelfgeïnduceerde snelheid | D1.0 |
| T063 MaterialTwistTransport | Materiële twistdynamica | D4 |
| T064 VortexRelativeEquilibrium | Dynamische carrier | D1.0 |
| T065 VortexStability | Operationele stabiliteit | D1.0 |
| T066 IndependentCirculation | Circulatieselectie | D2, D4 |
| T067 IndependentCoreRadius | Onafhankelijke lengteschaal | D2 |
| T068 IndependentSwirlSpeed | Onafhankelijke snelheid | D2, D3 |
| T069 InertialMass | Energie–impuls-Hessiaan | D1 |
| T070 ElectronRestEnergy | Rustenergie | D5 |
| T071 EffectiveElectricCharge | Lading | D7 |
| T072 CoulombInteraction | Elektrostatische limiet | D7 |
| T073 ElectromagneticFieldBridge | EM-veldidentificatie | D7 |
| T074 IndependentFineStructure | Onafhankelijke α | D7, D9 |
| T075 SpinorConfigurationSpace | Configuratieruimte | D6 |
| T076 SpinHalf | Spinrepresentatie | D6 |
| T077 FermionicExchange | Uitwisselingsstatistiek | D6 |
| T078 ElectronMagneticMoment | Magnetisch moment | D8 |
| T079 JointElectronClosure | Gecombineerde closure | D9 |
| T080 FalsifiablePredictions | Empirische toetsing | D9 |

The earlier Electron Closure draft name `IndependentElectronAnomaly` for T060
was not registered as a Lean family; RC8 Story 4 assigned `SST_T060` to the
multitarget dependency audit instead. [Story 4 ledger](Integration/RC8_Story4_T060.json) ·
[ITG proof spec](Integration/ITG_T054_T060_ProofSpec.md)

## T054 · Thin limit of the torus twist integral

The 2026-12-15 scheduled P1 run selected the thin-limit obligation from
section P1 of the Electron Closure roadmap supplied on 2026-12-15. The exact
attachment SHA-256 is
`5706d860e7591fb112eff5e4774beddd91f33f6959e0d136af12005fc1d4da69`.
The exporter reverified the accepted RC6.5.2 SOURCE fingerprint
`1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6` and the
separate RC7 Story 5 review snapshot fingerprint
`7a72bc8d2998ee79daf871f34fa84cf31c978c5a36666a721473df07fab3d303`.
The latter contains the V6–V8 results and is pending independent review.

For P0, the accepted RC6.5.2 sources already contain the actual smooth
`RubanEmbeddedTubularCertificate.smoothDiffeomorphism` on the open metric
tube for `R0 > 0`, `3/20 ≤ b ≤ 39/250` and `0 < a < 0.140385 R0`. The
deprecated `toEmbeddedTubularChart` adapter assigns `chartCertified := True`.
The previous local T036 proof already supplies the exact native T(2,3)
integral. The bundled XYZ seed matched its pinned SHA-256. A certified
sample-to-parameter correspondence and quantitative smooth-lift bounds are
still needed for that seed. Exact reach and the general T014 seam remainder
retain their open status.

`SST.FiniteCore.torusNativeTwistIntegral_tendsto_thin` proves that
`−pq/(2π) · ∫₀²π (√(p²(1 + b cos(qθ))² + q²b²))⁻¹ dθ` tends to `−q` as
`b → 0⁺` for any fixed real `q` and `p > 0`. Near zero, the denominator is
bounded below by `p/2` uniformly in the angle. At zero it equals `p`.
Dominated convergence gives the limit and the integral of a constant gives
its exact value. T036 identifies the native T(2,3) ribbon twist with the
specialized integral for `R0 > 0` and `0 < b < 1`. T014's geometric twist
and T047's frame-connection law supply the context for the open general
identification. The analytic limit uses no framing increment, electron
mass, radius calibration, or additional physical parameter.
[Lean proof](SST/FiniteCore/RubanIntrinsicTwist.lean)

On the Windows checkout the focused Lean check with warnings as errors,
`lake build SST`, the endpoint axiom probe through `import SST`, and 140
Python regressions passed. The checkout mathematical fingerprint for
`SST.lean` and `SST/**/*.lean` was
`7fe6ba37e3127e05660342fef2a02d1515516222e7e530fb55be94027933499f`.
The root `lakefile.toml` differs from the accepted archive only in the
package version string. The Lean toolchain and Lake dependency pins match.
The endpoint uses `propext`, `Classical.choice`, and `Quot.sound`. The
checkout axiom inventory and bidirectional public theorem audit passed for
1398 registered declarations.

An initial Linux/WSL build succeeded and its kernel replay exited 137.
The Linux kernel recorded an out-of-memory kill of `leanchecker`. That
attempt is retained in
`.lake/release-runs/scheduled-20261215-t054-thin-integral/linux-certified/`.
The next attempt passed the kernel replay for 83 modules with three Lean
workers and six logical CPUs. Its axiom audit rejected the candidate registry
entry for the integral definition. The registry now lists only the limit
theorem. The second attempt is retained in the `linux-bounded/` subdirectory.

Fresh full certification passed on Linux/WSL for an isolated RC6.5.2 SOURCE
overlay containing the new module, its `SST.lean` import, and the T054 registry
entry. The covered source fingerprint before and after the run was
`78114ad81e1e35bae5bd4c63b465ded39d35597373e36fe66de36b7ff80f17a4`.
The run replayed 83 kernel modules, audited 1206 declarations, and passed
136 Python regressions. G0–G4 and G6 passed. G5 audit execution passed and
the physical closure status remains `UNRESOLVED`. G7–G9, EulerBridge,
Comparator, and the G8 Python/C++, Intel Arc, and CUDA lanes were `NOT_RUN`.
The source receipt, certificate and logs are under
`.lake/release-runs/scheduled-20261215-t054-thin-integral/linux-verified/`.
RC6.5.2 remains the accepted release baseline. The RC7 review archive
retains its certified Story 5 source identity and `RELEASE_QUALIFIED=false`.

## T036 · Exact native Ruban twist integral

The 2026-12-15 scheduled P0 run selected the exact native twist
obligation from T036. The Ruban tube and T049 smooth certificate
are already proved in the verified RC6.5.2 baseline. The pinned
XYZ seed still lacks a certified parameter correspondence with the analytic
curve and quantitative bounds for that correspondence.

`SST.FiniteCore.rubanTwistedRibbon_native_twist_eq_integral` proves that
the native ribbon's actual T014 twist equals
`(-6 / (2π)) * ∫₀²π (rubanSpeedFactor b θ)⁻¹ dθ` for `R0 > 0` and
`0 < b < 1`. The pinned A008 normal and positive angular orientation
give the scalar triple product `⟨X′, N × N′⟩ = -6 R0`. Dividing by
the speed and changing the unit-label integral to the angular period
gives the formula. The existing winding theorems add the integer `m`
for either phase convention. At the end of that run the general T054
formula, thin limit, and T014 local remainder were still open.
[Lean proof](SST/FiniteCore/RubanTwistedRibbon.lean)

The Windows source check with warnings as errors passed. The full
Linux/WSL certification ran on a clean extraction of the accepted
RC6.5.2 SOURCE with only this proof, its registry entry and the roadmap
overlay. The covered source fingerprint
`26fb16e73c7000c2a3ff23ab448381d5b74ef608ba1e4ab66961c4a851b30f10`
matched before and after the run. The build, replay of 82 kernel modules,
axiom and bidirectional registry audits of 1206 declarations, Lean
boundary checks, and 136 Python regressions passed. The endpoint depends
on `propext`, `Classical.choice` and `Quot.sound`. G5 audit execution
passed. Physical closure remains `UNRESOLVED`. G7–G9 and EulerBridge
were `NOT_RUN` for this proof snapshot. The run is local proof evidence
and RC6.5.2 stays the accepted release baseline.
The source overlay receipt, certificate and logs are under
`.lake/release-runs/scheduled-20261215-t036-native-twist/linux/`.

The Windows checkout build also passed. The checkout already included a
concurrent RC7 covariance edit, so the Windows run was stopped during
kernel replay and supplies no certificate for this isolated proof
snapshot. The partial Windows log is retained in the parent directory
of the Linux evidence.

## T040 · Leading-coefficient criterion for paired spectral series

On 2026-12-15 the scheduled run narrowed `RB-T040-S` with
`SST.FiniteCore.RouteB.pair_subtraction_summable_iff_leading_coeff_eq`.
On a shared natural-number index, suppose the two mode lists have a common
nonsummable scale and separately summable remainders. The pair difference
is summable exactly when their leading coefficients agree. Subtracting the
summable difference of the remainders isolates the coefficient mismatch
times the common scale. If the mismatch were nonzero, rescaling would
make the common scale summable. The sufficiency direction reuses T040's
common-coefficient series theorem. A justified comparison of curved BEM
boundary modes and their actual leading coefficients remains open.
[Lean proof](SST/FiniteCore/RouteB/PairSubtraction.lean) ·
[Route B obligations](Integration/RouteBProofObligations.md)

The targeted check with `warningAsError` and the complete online Windows
`python -B Verification/certify.py` run both exited with code 0. The
SST build and replay of 76 kernel modules passed. The axiom and
bidirectional registry audits covered 1,135 declarations in 53 families.
The boundary examples and 135 Python regressions passed. G7–G9 were
`NOT_RUN`. The certificate and raw logs are under
`.lake/release-runs/scheduled-20261215-t040-leading-coeff/`. The proof
was verified in the local checkout alongside the RC6.5 baseline.

## T039 · Finite relative characteristic polynomial under a basis change

On 2026-12-14 the scheduled run narrowed `RB-T039-L` with
`SST.FiniteCore.RouteB.relativeRT_charpoly_congr`. For square real matrices
on a finite decidable index set and a common invertible basis matrix `P`,
the characteristic polynomial of the relative operator agrees before and
after the congruence `M ↦ Pᵀ M P`. Expanding the total nonsingular inverse
turns the transformed relative operator into `P⁻¹ (A⁻¹ B) P`. Cyclic
invariance of the characteristic polynomial proves equality of the whole
polynomial. This extends the family’s finite determinant covariance to all
characteristic coefficients. The continuum relative R–T spectral theory
and identification with `N_RT` remain open.
[Lean proof](SST/FiniteCore/RouteB/RelativeRTOperator.lean) ·
[Route B obligations](Integration/RouteBProofObligations.md)

The targeted Lean check with `warningAsError` and the complete online
Windows `python -B Verification/certify.py` run both exited with code 0.
The SST build and replay of 60 kernel modules passed. The axiom and
bidirectional registry audits covered 677 declarations in 53 families.
The boundary examples and all 135 Python regressions passed. G7–G9 were
`NOT_RUN`. The local certificate and raw logs are under
`.lake/release-runs/scheduled-20261214-t039-relative-charpoly/`.
RC6.2 remains the accepted release baseline.

## T038 · Constant-density spherical Laplace trace

On 2026-12-14 the scheduled run narrowed `RB-T038-K` by verifying
`SST.FiniteCore.RouteB.sphericalLaplaceConstantTrace_eq`. The concrete
criterion was to evaluate the polar-coordinate integral of the existing
3D Laplace kernel at the north pole of a sphere of radius `R > 0`, with
cap half-angle `0 ≤ a ≤ π/2`. The result is `R(1 − sin a)` for every
azimuth. It gives the full constant-density trace `R` at `a = 0` and
the exact omitted-cap contribution `R sin a`. The proof uses the actual
spherical chord and cancels the singular factor on the integration
interval away from the pole. Higher spherical modes, general curved
boundary operators and BEM approximation error remain open.
[Lean proof](SST/FiniteCore/RouteB/BoundaryOperators.lean) ·
[Route B obligations](Integration/RouteBProofObligations.md)

The focused Lean check with `warningAsError` and the complete online
WSL2 `Verification/certify.py` run passed with 60 kernel modules,
676 registered declarations and 126 Python regressions. The source
inventory of `.lake/certification/t038-spherical-trace.json` matches the
working checkout. The new proof uses only `Classical.choice`, `Quot.sound`
and `propext`. G7–G9 were `NOT_RUN`. The RC6.1 review archive passed
its verifier.

## v0.3.1-RC6.1 · Review remediation and exact Ruban self-linking

On 2026-12-14 the focused Lean checks and complete online WSL2
`Verification/certify.py --bootstrap` run passed. Lean 4.34.0-rc2 with
Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0` replayed 60 kernel
modules and audited 675 declarations in 53 families. The reverse registry
and unsafe-declaration audits passed. The Python suite passed all 126 tests
on WSL2 and Windows. The WSL2 certificate source inventory matches the
working checkout. G7–G9 were `NOT_RUN`.

The endpoint `SST.FiniteCore.rubanReferenceRibbon_selfLinking_eq_neg_six`
is kernel-checked with `Classical.choice`, `Quot.sound` and `propext`.
It evaluates the actual Gauss integral of the unmodified A008 reference
ribbon for `R0 > 0`, `0 < b < 1` and `0 < ε < R0(1-b)`. The preceding
embedding, normal, ribbon realization, separation and width-invariance
results remain registered. The numerical benchmark reproduces all four
1024-point values and resolves the narrow-width discrepancy under
refinement. [Proof and numerical review](Integration/RC6_1_RubanReview.md)

The initial RC6.1 ZIP contains zero of the four historical Claude fixtures
required by the RC4 regressions. The remediated exporter requires exactly
those files from `.archive`, checks their frozen RC6 digests, and binds
the ZIP manifest, Lean certificate and isolated Python regression log in
its acceptance record. `RELEASE_QUALIFIED` remains `false`. The frozen RC6
distribution passed its verifier. Smooth quotient charts, full transverse
tube injectivity, the candidate reach bound and discrete correspondence
remain open.

A second full WSL2 certification ran from a fresh extraction of the final
review ZIP with only the pinned dependency cache reused. It independently
passed 60 kernel modules, 675 declarations and 126 Python regressions.
Its source hashes, toolchain pins, kernel inventory, theorem and axiom
rows, and gates match the embedded certificate. The replay report is
`.lake/certification/rc6-1-archive-replay.json`.

## T036 · Width invariance of Ruban Gauss self-linking

On 2026-12-14 the scheduled run verified
`SST.FiniteCore.rubanReferenceRibbon_selfLinking_eq_of_widths`.
For `R0 > 0`, `0 < b < 1` and any two widths in `(0, R0(1-b))`, the
A008 reference ribbon has the same Gauss self-linking integral.
The smooth T036 ribbon and its positive separation at every width
discharge the hypotheses of `ThinTube.Ribbon.selfLinking_eq_of_widths`
from T014, which applies the T013 Gauss homotopy invariance theorem.
The value of the integral, integrated twist, and tubular reach remain open.
[Lean proof](SST/FiniteCore/RubanAnalytic.lean)

The focused Lean check with `warningAsError` and the full online WSL2
`python -B Verification/certify.py --report …/t036-ruban-width-invariance.json`
run passed with 53 registered families, 669 declarations, 59 kernel modules
and 123 Python regressions. The certificate source digests match the local
checkout. The new theorem uses only `Classical.choice`, `Quot.sound` and
`propext`. The frozen RC6 export passed its verifier. G7–G9 were `NOT_RUN`.

## T036 · Separation of the outward Ruban push-off

On 2026-12-14 the scheduled run verified
`SST.FiniteCore.rubanReferenceRibbon_pushOff_separated`. For `R0 > 0`,
`0 < b < 1` and `0 < ε < R0(1-b)`, the distance between any centerline
point and any point on the outward A008 push-off is at least `ε`.
The proof uses the T036 reference ribbon and its exact angular fields.
The planar chord estimate reduces to the meridional chord, where the
minor radii are `R0 b` and `R0 b + ε`. This proves the `Separated`
condition used by the T011 Gauss kernel and the T014 ribbon results.
Integrated twist, transverse tube injectivity and reach remain open.
[Lean proof](SST/FiniteCore/RubanAnalytic.lean)

The focused Lean check with `warningAsError` and the full online WSL2
`python -B Verification/certify.py --report …/t036-ruban-pushoff-separation.json`
run passed with 53 registered families, 668 declarations, 59 kernel modules
and 123 Python regressions. The certificate source digests match the local
checkout. The new theorem uses only `Classical.choice`, `Quot.sound` and
`propext`. The frozen RC6 export passed its verifier. G7–G9 were `NOT_RUN`.

## T036 · A008 reference ribbon on the unit interval

On 2026-12-13 the scheduled run verified
`SST.FiniteCore.rubanReferenceRibbon_geometry`. For `R0 > 0`, `b ≠ 0`
and `|b| < 1`, the concrete `ThinTube.Ribbon` evaluates the analytic
Ruban centerline and the A008 reference normal at `2π` times the label.
Its tangents are derivatives of those rescaled fields. The construction
uses the T036 speed, half-open-period injectivity, and unit-normal
results to prove the T014 regularity, seam and orthogonality fields.
The theorem gives smooth unit-periodic lifts and their exact formulas.
This gives a concrete ribbon for the geometric inputs of T015–T016
and T049. The separation from its positive-width push-off, integrated
twist, and tubular chart with a reach bound remain open.
[Lean proof](SST/FiniteCore/RubanAnalytic.lean)

The focused Lean check with `warningAsError` and the full online WSL2
`python -B Verification/certify.py --report …/t036-ruban-reference-ribbon.json`
run passed with 53 registered families, 667 declarations, 59 kernel modules
and 123 Python regressions. The certificate source digests match the local
checkout. The new theorem uses only `Classical.choice`, `Quot.sound` and
`propext`. The frozen RC6 export passed its verifier. G7–G9 were `NOT_RUN`.

## T036 · Smooth periodic Ruban reference normal

On 2026-12-13 the scheduled run verified
`SST.FiniteCore.rubanTorusNormal_geometry`. The A008 field `U` from the
pinned generator has period `2π`, is smooth, has norm one and is
orthogonal to the actual angular derivative of `rubanCenterline` for
all real `R0`, `b` and `t`. The identities use the analytic derivative
already proved in T036. Together with the previous closed embedding
and nonzero-speed results, they supply the reference normal data
for a T014 ribbon and the framing inputs for T015–T016 and T049.
Constructing the ribbon on the unit label interval, evaluating its
integrated twist and constructing a smooth tube with a reach bound
remain open. [Lean proof](SST/FiniteCore/RubanAnalytic.lean)

The focused Lean check with `warningAsError` and the full online WSL2
`python -B Verification/certify.py --report …/t036-ruban-torus-normal.json`
run passed with 53 registered families, 666 declarations, 59 kernel modules
and 123 Python regressions. The certificate source digests match the local
checkout. The new theorem uses only `Classical.choice`, `Quot.sound` and
`propext`. G7–G9 were `NOT_RUN`.

## T036 · Closed embedding of the periodic Ruban curve

On 2026-12-13 the scheduled run verified
`SST.FiniteCore.rubanCenterlineCircle_isClosedEmbedding` in the standard
SST library. For `R0 > 0`, `b ≠ 0` and `|b| < 1`, the analytic centerline
on `AddCircle (2π)` is homeomorphic to its closed image in Euclidean
three-space. The proof descends continuity from the actual centerline
derivative, reuses half-open-period injectivity on representatives and
applies compactness of the angular circle. This supplies topological core
geometry for T014–T016 and T049. The smooth quotient charts, the discrete
correspondence, the tubular chart and the reach estimate remain open.
[Lean proof](SST/FiniteCore/RubanAnalytic.lean)

The focused Lean check with `warningAsError` and the full online Windows
`python -B Verification/certify.py --report .lake/certification/t036-ruban-circle-embedding.json`
run passed with 53 registered families, 665 declarations, 59 kernel modules
and 123 Python regressions. The frozen RC6 export passed its verifier.
G7–G9 were `NOT_RUN`.

## v0.3.1-RC6 · Formal integrity and Euler reuse

On 2026-12-13, fresh online certifications of the exact archived RC5
source passed in WSL2 and Windows with 53 registered families, 662
declarations, 59 kernel modules and 116 Python regressions. The final
RC6 runs passed in both environments with 53 families, 664 declarations,
59 kernel modules and 123 Python regressions. There were zero unsafe
SST declarations or missing registrations. The RC6 source and certificate
digests are bound to the archive manifests. The WSL2 run used Lean
`4.34.0-rc2` and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`,
rechecked 2,989 cached artifacts and reached 5,985,580 KiB maximum RSS.
The certification evidence archive includes the native Linux timing
log, OS, toolchain, certificate and pinned source inventory.

The optional EulerBridge Windows build, replay and axiom probe passed
separately. Comparator was `NOT_RUN`. T012's exact Hopf endpoints remain
unconditional. The new consistency corollary assumes supplied degree data
and fixes their degree at −1. The construction of canonical nonzero
degree data remains open. The 447 prior unclassified declarations now
have explicit kinds and 73 unresolved obligation entries remain.
[T012 ledger](Integration/T012_SubObligations_v0.3.1-rc6.md) ·
[Classification review](Integration/FormalIntegrityClassification_v0.3.1-rc6.md) ·
[Euler reuse audit](Research/EulerReuse/EULER_REUSE_AUDIT.md)

Independent review (G7), Workbench-wide numerical parity (G8) and
empirical validation (G9) remain `NOT_RUN`. `RELEASE_QUALIFIED` is
`false` and the scientific status is `EXPLORATORY / NOT CERTIFIED`.
The preserved RC2 ZIP omits the workflow file whose digest is listed in
its report. The corresponding historical Git commit supplies the exact
file. The RC3–RC5 three-archive exports pass their own verifiers.

## T036 · Injectivity of the analytic Ruban centerline

On 2026-12-13 the latest verified refinement was
`SST.FiniteCore.rubanCenterline_injOn_period` under `SST_T036`.
For `R0 > 0` and `0 < |b| < 1`, the analytical centerline is
injective on the half-open angular period `[0,2π)`. The proof uses
the earlier T036 coordinate and positive radius lemmas to recover both
angular phases from a point on the centerline. The frequencies 2 and 3
determine its label modulo one period. Alongside the existing positive
speed, this supplies initial curve geometry for the framing hypotheses
in T014–T016 and for a future material embedding application of T049.
The periodic embedding, smooth tube, discrete correspondence and reach
bound remain open. [Lean proof](SST/FiniteCore/RubanAnalytic.lean)

The focused Lean check and axiom inspection passed with only `propext`,
`Classical.choice` and `Quot.sound`. The online
`python -B Verification/certify.py --report .lake/certification/t036-ruban-injectivity.json`
passed on Windows with 59 kernel modules, 663 registered declarations
and 116 Python regressions. G7–G9 were `NOT_RUN`.

## Optional EulerBridge · T036/T049 Cauchy transport

On 2026-12-13, `lake -d EulerBridge build` passed. The optional
`leanchecker SSTEulerBridge --verbose` replayed both bridge modules.
The four new theorems use only `propext`, `Classical.choice` and
`Quot.sound`. The bridge result covers the included endpoints of
the finite horizon with the stated continuity hypotheses. The SST
Cartesian curl corollary additionally requires ambient differentiability
at the two evaluation points.

The standard `python -B Verification/certify.py --report .lake/certification/euler-bridge-standard-regression.json`
passed with 59 kernel modules, 662 registered declarations and all
116 Python regressions on Windows. The standard report is byte-identical
to the RC5 report. Comparator and G7–G9 were `NOT_RUN`.
[Optional build and theorem scope](EulerBridge/README.md)

## v0.3.1-RC5 T012 concrete Hopf integral

On 2026-12-13 the fresh RC4 baseline run passed with 58 kernel modules,
633 registered declarations and 110 Python regressions. Its normalized
source digests match the preserved RC4 certificate.

The final online RC5 run using
`python -B Verification/certify.py --report .lake/certification/rc5-t012-hopf-integral-final.json`
passed with 59 kernel modules, 53 theorem families and 662 registered
declarations. The reverse audit covered 1057 public theorems with zero
unknown or unsafe entries. An initial reverse-audit run reported a duplicate
generated superclass congruence theorem. The final reversal proof reduces
the constructor projections definitionally and the repeat inventory has
no duplicate. All 116 Python regressions passed on Windows and Ubuntu 24.04.
The three exact linking values depend on `propext`, `Classical.choice`
and `Quot.sound`. Linux Lean, hosted CI and G7–G9 were `NOT_RUN`.

The verified RC5 export carries complete source, certification and numerical
manifests. The concrete Hopf integral and orientation reversal are proved.
The general degree and nontrivial `GaussDegreeData` obligations remain
open. The scientific status is `EXPLORATORY_NOT_CERTIFIED` and
`RELEASE_QUALIFIED` remains `false`.
[RC5 review](Integration/T012_HopfIntegralReview_v0.3.1-rc5.md) ·
[RC5 policy](Integration/ReleaseAcceptance_v0.3.1-RC5.json)

## v0.3.1-RC4 T012 Hopf non-vacuity

Scientific status remains EXPLORATORY / NOT CERTIFIED. `RELEASE_QUALIFIED`
remains `false`. No G7–G9 promotion. No Workbench edits. No push.

| RC4 field | Status | Observation |
|---|---|---|
| Pre-edit baseline certification | FAIL (kernel OOM) then recoverable | First pre-edit attempt OOMed on leanchecker; build/G0/pins passed. [RC4 baseline](Integration/RC4BaselinePreEdit.md) |
| `HopfCore.lean`, `GaussDegreeWitness.lean` | KERNEL_CHECKED (with SST) | Compiled, imported via `SST.lean`, included in 58-module kernel replay |
| Registry / exclusions | UPDATED | SST_T012 has 61 declarations (32 substantive, 22 identity, 7 conditional reductions) and retained/extended unresolved global degree obligations. Helpers excluded as `support` |
| Hopf numerical regressions | PASS | 9 tests OK (`.lake/certification/rc4-hopf-python.log`). Resolution-limited evidence only; not a global degree proof |
| Full Python suite | PASS | Windows and Linux (WSL): 110 tests OK each |
| Final certify (online) | PASS | `.lake/certification/rc4-t012-hopf-final.json`: G0–G6 automated PASS; kernel 58 modules; 633 registered / 1028 public / 395 exclusions / 0 unregistered / 0 unsafe; G7–G9 NOT_RUN |
| Workbench before snapshot | PASS | `.lake/certification/rc4-workbench-before.json` |
| G7 independent review | NOT_RUN | [RC4 Hopf review packet](Integration/T012_HopfReview_v0.3.1-rc4.md) |
| G8 / G9 | NOT_RUN | |

The local review statuses are as follows. Proved: the degree-zero inhabitant
(abstract Dirac area, not spherical area), the Hopf cores, positive separation,
the exact Jacobian, the critical-set characterization, the ±e₀ regular fibers,
the signed and unsigned counts, noninjectivity, and conditional degree −1
given `GaussDegreeData`. Not proved: the fold singularity type. Unresolved:
full nontrivial Hopf `GaussDegreeData` and the unconditional global
integral-degree identity.
[Non-vacuity summary](Integration/T011_T016_NonVacuityReview.md) ·
[Remediation ledger](Integration/FormalIntegrityRemediationLedger.md)

## v0.3.1-RC3 qualification policy and export verification

The version 2 policy fixes all 53 requirement IDs and the evidence source for
each. Its 51 mandatory requirements need `PASS`. The unresolved historical
RC2 cause and G9 are recorded outside the formal qualification decision. G8 is
tracked separately. The candidate has 14 mandatory blockers, including the
pending G7 review, and its verified release flag is `false`.
[Qualification policy](Integration/ReleaseAcceptance_v0.3.1.json) ·
[G7 evidence format](Verification/IndependentReview.md)

On 2026-12-12, `python -B Verification/certify.py --report .lake/certification/rc3-final.json`
passed on an isolated copy of the archived RC3 source with the qualification
changes applied. Windows Lean replayed 56 modules and audited 586 registered
declarations. The 75 Python regressions passed on Windows and Ubuntu 24.04,
including 11 RC3 export regressions. The new exporter produced and verified all
three archives with the ledger digest in the index. The verifier also accepted
the intact frozen version 1 export and rejected temporary copies with either
the index flag or the loose ledger flag changed. Automated G7–G9 were
`NOT_RUN`. Full Linux Lean and hosted CI were `NOT_RUN`.

## v0.3.1-RC3 bounded mathematical and certification remediation

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/rc3-final.json` passed on Windows using the unchanged Lean and Mathlib pins. The kernel replayed **56 modules**. The report binds **137 normalized source files**, including the CI workflow, and has SHA-256 `7b6140bf7cc5a2314536c68fa41a8efe1569384ac6b3e25c98d64b5310822333`. The environment contained **923 public theorems**, with **586 registered declarations** across 53 families and 337 named, justified exclusions. The guard found zero unknown public theorems, stale exclusions, module mismatches or unsafe declarations. The Lean boundary checks and all **64 distinct Python tests** passed on Windows. The same 64 Python tests passed on Ubuntu 24.04 under WSL. Full Linux Lean/hosted CI was not executed in this tranche.

T040 proves common-leading cancellation from the two separately summable remainders and checks a nonsummable harmonic leading witness. T044 preserves its four coordinate derivatives and encloses all simultaneous uncertainties with signed coefficient and correction intervals. T045 now computes `C·L/2 + ΔF/(2·N_RT)` from separate B001, geometric and B004 inputs. The finite decomposition derives its sum from disjoint index sets. The four provenance branches execute separately and all remain `UNRESOLVED`.

The T023 circle proof includes the exact hard-cutoff integral, its local logarithmic slope and the explicit quartic error. Six Cartesian quadrature cases agreed with the closed form, with maximum absolute error approximately `4.26e-12`. T036 ties the analytic speed formula to the derivative and proves a conditional sampled-edge bound. The diagnostic matches 2048 pinned Ruban vertices to analytic parameters with maximum coordinate-vector error approximately `6.42e-15` in binary64. Certified geometric correspondence, embedding and reach remain open. T047 derives the connection law from differentiable orthonormal fields. T049 proves restricted Cartesian divergence and closed-box flux for curl fields. T053 proves the strict lattice criterion in both directions, the exact midpoint tie, general interval selection and translation covariance. The T011–T016 local review enumerates all 77 registered declarations. [RC3 review](Integration/T011_T016_ProofReview_v0.3.1-rc3.md) · [Scope and obligations](Integration/RouteBProofObligations.md)

The original Ruban fixture matched its pinned SHA-256. All 310 Workbench-pinned files and the complete read-only inventory, including 28 preexisting Python cache files, matched before and after the tranche. The exact cause of the pre-edit RC2 kernel replay failure remains undetermined because its stderr was not persisted. [RC2 evidence comparison](Integration/RC3BaselineInvestigation.md)

The RC3 acceptance ledger keeps `RELEASE_QUALIFIED=false`. Of the 586 registered declarations, 447 remain explicitly `UNCLASSIFIED`. G7–G9 were `NOT_RUN` in the automated certificate. The SOURCE, CERTIFICATION_EVIDENCE and NUMERICAL_EVIDENCE archives carry individual manifests and are bound by the shared export index. [Acceptance policy](Integration/ReleaseAcceptance_v0.3.1.json)

## T023 exact unit-circle Biot–Savart energy

On 2026-12-12, `python -B Verification/certify.py --report .lake/certification/t023-unit-circle-exact-online.json` passed on Windows with `LEAN_NUM_THREADS=4`. Lean replayed 56 modules and audited 570 declarations in 53 families. The boundary examples, including exact normalized energy at chord cutoff 1, and all 56 certification regressions passed. The new T023 theorem `unitCircle_normalizedEnergy_eq_exact` proves that the strict cutoff (0<a<2) reduces each oriented unit-circle row to the integral starting at `2 arcsin(a/2)` and obtains the closed form by exact antidifferentiation. The explicit O(a⁴) bound for the quadratic truncation and the general T035 derivative bound remain open. G7–G9 were `NOT_RUN`. [Unit-circle proof](SST/FiniteCore/RouteB/UnitCircleFilament.lean) · [Registered scope](THEOREM_REGISTRY.json)

## Route B v0.3.1 formal-integrity follow-up (post Stage 5 audit)

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/formal-integrity-followup-v0.3.1.json` exited with status 0 on Windows for library version `0.3.1`. Necessary follow-ups from the Stage 4 integrity gap audit: T033 positive-`c` theorems + registry assumption; T025 `HollowCoreNoGoAssumptions`; `declaration_kinds` on T023/T025/T033/T036/T043; [T011_T016_NonVacuityReview.md](Integration/T011_T016_NonVacuityReview.md); foreign-cwd certify tests; ledger F4/F5/F7/F8/F11/F12 updated. Kernel replayed **53** modules; axiom audit **474** declarations in **52** families; `formal_integrity_counts` reports 465 substantive / 5 identity / 4 alias / 1 unresolved family / 62 obligation entries. G5 audits `audit_execution=PASS` with independent/candidate routes `UNRESOLVED`. All **40** G6 certification regressions passed. F2 (unit-circle BSFilament witness) and F6 (Ruban discrete→smooth) remain OPEN. G7–G9 `NOT_RUN`. No α / `N_RT` / Electron Closure promotion. **No GitHub push.** Scientific status remains EXPLORATORY / NOT CERTIFIED. Report: [.lake/certification/formal-integrity-followup-v0.3.1.json](.lake/certification/formal-integrity-followup-v0.3.1.json).

## Route B v0.3.1 Stage 5 — qualification (no push)

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/v0.3.1-qualify.json` exited with status 0 on Windows for library version `0.3.1`. The kernel replayed **53** modules. The axiom audit covered **471** registered declarations in **52** families (T001–T052). `formal_integrity_counts` and per-family `kernel_checked` are bound into the report. G5 audits report `audit_execution=PASS` with canonical routes `TARGET_DEPENDENT` and independent/candidate routes `UNRESOLVED` (audit execution recorded separately from physical target independence). All **38** certification regressions passed. G7–G9 were `NOT_RUN`. Historical FAIL/BLOCKED/INCOMPLETE evidence preserved. Unresolved registry families/obligations are **not** counted as proved. No α / `N_RT` / Electron Closure physical promotion. **No GitHub push.** Scientific status remains EXPLORATORY / NOT CERTIFIED. Report: [.lake/certification/v0.3.1-qualify.json](.lake/certification/v0.3.1-qualify.json).

## Route B v0.3.1 Stage 4 — formal integrity

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/formal-integrity-v0.3.1.json` exited with status 0 on Windows for library version `0.3.0`. The kernel replayed **53** modules with **471** audited declarations in **52** families. Amendment F: `kernel_checked=KERNEL_CHECKED` per verified family (distinct from empirical/Canon/kind); `formal_integrity_counts` in the report; unit-circle `E_norm` benchmark under T023 with explicit `UNRESOLVED_UNIT_CIRCLE_BSFILAMENT_WITNESS_O_A4`; Linux `scripts/certify.sh` alongside `scripts/certify.cmd`; CI matrix already includes Ubuntu+Windows. Ledger: [FormalIntegrityRemediationLedger.md](Integration/FormalIntegrityRemediationLedger.md). Subsequent follow-up addressed F4/F5/F7/F8/F11/F12; open ledger items remaining after follow-up are F2/F6/F9 (witness, Ruban gap, bidirectional scan). G7–G9 were `NOT_RUN`. No α / `N_RT` / Electron Closure promotion. Report: [.lake/certification/formal-integrity-v0.3.1.json](.lake/certification/formal-integrity-v0.3.1.json).

## Route B v0.3.1 Stage 3 — T043–T045

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t038-t045-stage3.json` exited with status 0 on Windows for library version `0.3.0`. The kernel replayed **52** modules. The axiom audit covered **466** registered declarations in **52** families (T001–T052 complete). Amendment C: T043 separates affine harmonic dimension from admissible pressure modes. Amendment D: T044 budget with M-sensitivity and signed intervals; `Verification/test_routeb_error_budget.py` (7 analytical tests) loaded into G6. Amendment E: T045 four separate unpromoted contracts; twist `q` vs GP `k` unresolved distinct types. All **38** certification regressions passed. G5 audits report `audit_execution=PASS` with independent/candidate routes `UNRESOLVED`. G7–G9 were `NOT_RUN`. No α / `N_RT` / Electron Closure promotion. Report: [.lake/certification/t038-t045-stage3.json](.lake/certification/t038-t045-stage3.json).

## Route B v0.3.1 Stage 2 — T040–T042

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t038-t045-stage2.json` exited with status 0 on Windows for library version `0.3.0`. The kernel replayed **49** modules. The axiom audit covered **437** registered declarations in **49** families (T001–T042 + T046–T052; T043–T045 still absent). Amendment A: T041 planar single-boundary `q₋₂` remainder and T040 pair subtraction (order−2 need not survive). Amendment B: exact `F_M = ½ log(M+1)` abstract counterexample with historical diagnostic labels kept distinct. All **31** certification regressions passed. G5 audits report `audit_execution=PASS` with independent/candidate routes `UNRESOLVED`. G7–G9 were `NOT_RUN`. No α / `N_RT` / Electron Closure promotion. Report: [.lake/certification/t038-t045-stage2.json](.lake/certification/t038-t045-stage2.json).

## Route B v0.3.1 Stage 1 — T038–T039

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t038-t045-stage1.json` exited with status 0 on Windows for library version `0.3.0`. The kernel replayed **46** modules. The axiom audit covered **417** registered declarations in **46** families (T001–T039 + T046–T052; T040–T045 still absent). Boundary smoke covers T038 operator-kind separation / spherical DtN asymmetry and T039 log-det / truncated spectral sums. All **31** certification regressions passed. G5 mass / alpha / routeB / twist each report `audit_execution=PASS` with canonical `TARGET_DEPENDENT` and independent/candidate `UNRESOLVED`. G7–G9 were `NOT_RUN`. No α / `N_RT` / Electron Closure promotion. Report: [.lake/certification/t038-t045-stage1.json](.lake/certification/t038-t045-stage1.json) · Lean: [BoundaryOperators.lean](SST/FiniteCore/RouteB/BoundaryOperators.lean), [RelativeRTOperator.lean](SST/FiniteCore/RouteB/RelativeRTOperator.lean).

## Route B v0.3.1 Stage 0 — baseline pre-T038

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/v0.3.0-baseline-pre-t038.json` exited with status 0 on Windows for library version `0.3.0`. The kernel replayed **44** modules. The axiom audit covered **388** registered declarations in **44** families (T001–T037 + T046–T052; T038–T045 still absent). All **31** certification regressions passed. G5 mass / alpha / routeB / twist each report `audit_execution=PASS` with canonical `TARGET_DEPENDENT` and independent/candidate `UNRESOLVED` (audit execution recorded separately from physical target independence). G7–G9 were `NOT_RUN`. Stage 0 also seeded [FormalIntegrityRemediationLedger.md](Integration/FormalIntegrityRemediationLedger.md), [PhaseB_T038_T045_ProofSpec.md](PhaseB_T038_T045_ProofSpec.md) (historical redirect: [PhaseB_T038_T039_ProofSpec.md](Integration/PhaseB_T038_T039_ProofSpec.md)), [RouteB_v031_SourceLedger.json](Integration/RouteB_v031_SourceLedger.json), and compact evidence under [RouteB_v0.3.1_sources/](Integration/RouteB_v0.3.1_sources/). T046–T052 registry entries were confirmed unchanged. No α / `N_RT` / Electron Closure promotion. Report: [.lake/certification/v0.3.0-baseline-pre-t038.json](.lake/certification/v0.3.0-baseline-pre-t038.json).

## T014 absolute integrability of writhe across the periodic diagonal

On 2026-12-12, `python -B Verification/certify.py --report .lake/certification/t014-writhe-integrability-online.json` passed on Windows with `LEAN_NUM_THREADS=4`. Lean replayed 44 modules and audited 388 registered declarations, including all 17 T014 declarations. The Lean boundary checks and all 31 certification regressions passed. The new proof uses a regular simple periodic centerline lift, differentiable everywhere with Lipschitz tangent. A periodic C² lift and its tangent supply that Lipschitz bound by compactness. Near coincident labels the cancellation in the T011 Gauss numerator gives a cubic bound, and the chord denominator has a positive cubic lower bound. Periodicity and Gauss-kernel symmetry cover the seam corners. The result supplies absolute writhe integrability to the T013-based two-scale reduction. Its positive-width kernel comparison and disjoint-width geometry remain explicit obligations for the general identity. G7–G9 were `NOT_RUN`. [Writhe proof and reduction](SST/Vorticity/Ribbon.lean) · [Roadmap](ROADMAP.md)

## T014 signed near-diagonal Taylor profile

On 2026-12-12, `python -B Verification/certify.py --report .lake/certification/t014-signed-profile-online.json` passed on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 44 modules. The axiom and placeholder audit covered 384 declarations in 44 families, including all 14 T014 declarations. The Lean boundary checks and all 31 certification regressions passed. The new boundary case checks exact cancellation with width 3, speed 2, cutoff 2, twist coefficient 0 and signed curvature coefficient 7. The local polynomial numerator and its model-denominator integral are proved. The pointwise limit equals the twist density. Transferring the local model to the actual ribbon kernel across the seam and proving self-kernel integrability remain open. G7–G9 were `NOT_RUN`. [Signed local profile](SST/Vorticity/Ribbon.lean) · [Remaining geometric estimates](ROADMAP.md)

## T024 direct link to the T023 Biot–Savart limit

On 2026-12-12, `python -B Verification/certify.py --report .lake/certification/t024-option-b-online.json` passed on Windows with `LEAN_NUM_THREADS=1` after earlier attempts encountered reads of Lean and Mathlib cache files that failed. The kernel replayed 44 modules. The axiom and placeholder audit covered 381 declarations in 44 families, including all 18 T024 declarations. Lean boundary checks and all 31 certification regressions passed. The pinned Option B file matched its recorded LF-normalized SHA-256. G7–G9 were `NOT_RUN`. The new corollary identifies the log-only model coefficient with the T023 limit. Stationarity for the full continuum energy still requires a bound on the derivative of the finite-radius remainder. [Lean corollary](SST/FiniteCore/TargetFreeRadius.lean) · [Option B source and assumptions](Integration/LegacyTrefoilRecovery.md#t024-target-free-dimensionless-radius)

## Twist closure integration v0.3.0 (T046–T052)

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/twist-closure-integration.json` exited with status 0 on Windows for library version `0.3.0`. The kernel replayed **44** modules. The axiom audit covered **380** registered declarations in **44** families (T001–T037 plus T046–T052; T038–T045 remain reserved with no Lean). T046–T048 are proved (affine twist energy, circular frame invariance, Schur complement algebra). T049–T052 register proved local lemmas plus honest unresolved obligations (global closed two-form, pressure-phase Hessian, B001 mode-counting / `N_RT`, `w_⊥=1` / `k=q` exclusions). Boundary smoke covers T046–T048 and T052. All **31** certification regressions passed (mass, FineStructure, Route-B, TwistedCore negatives, Ruban SHA-fail). G5 mass / alpha / routeB / twist each report canonical `TARGET_DEPENDENT` and independent/candidate `UNRESOLVED`. TwistedCore package evidence is staged under [TwistedCorePressurePhase_v0.1.1](Integration/TwistedCorePressurePhase_v0.1.1/) with classifications preserved (`DIAGNOSTIC_ONLY` / `FAIL` / `BLOCKED` / `INCOMPLETE` / `UNRESOLVED` / `BLOCKED_NO_OBSERVABLE_MAP`). No α / `N_RT` / Electron Closure promotion. Scientific status remains EXPLORATORY / NOT CERTIFIED. G7–G9 stay `NOT_RUN` for the automated certificate; package G9 narrative remains `BLOCKED_NO_OBSERVABLE_MAP`. Report: [.lake/certification/twist-closure-integration.json](.lake/certification/twist-closure-integration.json) · deps: [TwistedCorePressurePhaseDependencies.json](Integration/TwistedCorePressurePhaseDependencies.json).

## Phase A hardening v0.2.1 (T034–T037)

On 2026-12-12, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t034-t037-v0.2.1.json` exited with status 0 on Windows for library version `0.2.1`. The kernel replayed 37 modules. The axiom and placeholder audit covered **345** registered declarations in 37 families. Boundary smoke covers T034 `a↔y` and T036 scale/Gilbert identities. All **25** certification regressions passed (mass, FineStructure, Route-B, Ruban SHA-fail). G5 mass, G5-alpha, and G5-routeB each report canonical `TARGET_DEPENDENT` and independent/candidate `UNRESOLVED`. G7–G9 were `NOT_RUN`. Ruban absolute envelope `δ≈2.30539` is insufficient for precision radius; P1 BEM v18 remains `FAIL_NOT_ENOUGH_KNOTS`. Scientific status remains EXPLORATORY / NOT CERTIFIED. Evidence: [PhaseA_v0.2.1_EvidenceManifest.json](Integration/PhaseA_v0.2.1_EvidenceManifest.json) · [Geometry prep](Integration/GeometryComparisonCampaign_v0.2.1-plan.json) · [Route-B deps](Integration/RouteBAlphaDependencies.json) · [T035 research spec](Integration/T035_RemainderBoundResearchSpec.md) · [T038/T039 specs](Integration/PhaseB_T038_T039_ProofSpec.md)

## Phase A T034–T037 (finite-core + target independence) — v0.2.0 baseline

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t034-t037-phase-a.json` exited with status 0 on Windows for library version `0.2.0`. The kernel replayed 37 modules. The axiom and placeholder audit covered 333 registered declarations in 37 families (T001–T037; T037 has no Lean declarations and is formal-status `UNRESOLVED`). Boundary smoke includes the T034 zero-remainder global-minimizer case. All 20 certification regressions passed, including FineStructure dependency tests. G5 mass and G5-alpha both report canonical `TARGET_DEPENDENT` and independent `UNRESOLVED`. G7–G9 were `NOT_RUN`. Scientific status remains EXPLORATORY / NOT CERTIFIED; Phase B (T038–T045) is out of scope pending review. [Ruban cert](Integration/RubanT023GeometryCertificate.json) · [FineStructure deps](Integration/FineStructureDependencies.json)

## P1 discrete trefoil / BEM CPU reference campaign

On 2026-12-11, `python -B Verification/p1_discrete_trefoil_campaign.py --workbench ../SST-Workbench --n-a 16` wrote [P1_DiscreteTrefoilCampaign_v0.1.0-outputs](Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/) and the sibling zip (sha256 `7f1d4890…`; re-check `summary.json` after reruns). Fixture SHAs match the Lean pins for Gilbert `ideal.txt`, Ruban A075 and Boocher `4_1`; the unit-circle control was generated and frozen. Discrete NumPy A-fits vs `A_req = 1/(4π)`:

| Fixture | `A_K` | `A_K / A_req` | remainder proxy |
|---|---:|---:|---:|
| unit circle N=1024 | 0.07362 | 0.925 | 0.0131 |
| Ruban 2048 | 0.07727 | 0.971 | 0.0153 |
| Boocher `4_1` N=2400 | 0.07893 | 0.992 | 0.0097 |

BEM smoke (v8→v13 on Gilbert `3:1:1`, soft mesh `6/2/8`) reported `L_cert = 16.371637`, `M_max = 19.0` and diagnostic `M_max L_cert² ≈ 5092.58` with `N_RT_promoted = false`. Status is `REFERENCE_NOT_PROMOTED`. Independent `Γ`/`v`/`E` for T033 remain unresolved; next Lean step is P2 (`|R'|`). Runner: [p1_discrete_trefoil_campaign.py](Verification/p1_discrete_trefoil_campaign.py) · summary: [summary.json](Integration/P1_DiscreteTrefoilCampaign_v0.1.0-outputs/summary.json).

## P0 independent mass provenance inventory

On 2026-12-11 the P0 inventory [IndependentMassProvenance.json](Integration/IndependentMassProvenance.json) was filled with concrete paths and LF digests. `light_speed_c` is `independent` (`SST/Constants/CanonV0836.lean`, sha256 `4b0ccd53…`). Correction envelopes are explicitly `0 J`. Canonical `v_*` (P03) and `Γ₀` (P06) from Workbench `PROVENANCE.md` (commit `883f4d5…`, sha256 `1bf44acb…`) are recorded as `excluded`. Independent `Γ`, `v` and `E` remain `missing`; `independent_route_ready` stays `false`. P1 supplies geometry/BEM diagnostics only; it does not close G9.

## T027–T033 epic (BEM scale through independent mass)

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t027-t033-online.json` exited with status 0 on Windows. The kernel replayed 35 modules. The axiom and placeholder audit covered 322 registered declarations in 33 families, including T027–T033. Boundary smoke covers Route-B normalizer scaling, DtN energy recovery, Madelung phase patches, healing length, matched energy and independent mass intervals. All 16 certification regressions passed. G7–G9 were `NOT_RUN`. Sub-plans live under [`.cursor/plans/`](.cursor/plans/).

## T026 exterior harmonic circulation and energy

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t026-online.json` exited with status 0 on Windows. The kernel replayed 29 modules. The axiom and placeholder audit covered 268 registered declarations in 26 families, including all 18 T026 theorems (`HarmonicVelocityOn`, local and box Green identities, Neumann compatibility, cut-domain energy `(1/2) ρ Γ Φ_cut`, far-field decay, scalar gauge invariance, prescribed cohomology periods and obstruction to global potentials). The Lean boundary checks and all 16 certification regressions passed. G7–G9 were `NOT_RUN`. [Exterior harmonic proofs](SST/FiniteCore/ExteriorHarmonic.lean) · [Scope and open obligation](Integration/LegacyTrefoilRecovery.md#t026-exterior-harmonic-circulation-and-energy)

## T024 stationary-shift sensitivity (partial closure of the remainder obligation)

On 2026-12-11, `LEAN_NUM_THREADS=4 python -B Verification/certify.py --report .lake/certification/t024b-online.json` exited with status 0 on Windows. The kernel replayed 28 modules. The audit covered 250 registered declarations, including the four new T024 declarations `normalizedEnergy_hasDerivAt`, `stationary_shift_of_remainder`, `targetFree_continuum_shift` and `stationary_shift_zero_remainder`. The boundary check verifies that the zero-remainder bound collapses to the target-free root. All 16 certification regressions passed. G7–G9 were `NOT_RUN`. The T023 remainder derivative bound remains open. [Sensitivity lemma](SST/FiniteCore/TargetFreeRadius.lean) · [Scope and open point](Integration/LegacyTrefoilRecovery.md#t024-target-free-dimensionless-radius)

## T025 hollow-horn cavitation no-go and T001/T006–T008 links

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t025-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 28 modules. The axiom and placeholder audit covered 246 registered declarations in 25 families, including all 8 T025 theorems linking the positive-cavitation exclusion of `2π` to T001 SI energy dimensions, T006 `E/c²` conversion, T007 `massFromHorn`/`hornDensity` closure and T008 `(v, r, ρ)` rescaling invariance. The Lean boundary checks and all 16 certification regressions passed. G7–G9 were `NOT_RUN`. [Hollow-horn proofs](SST/ElectronClosure/HollowCoreNoGo.lean) · [Recovery audit](Integration/LegacyTrefoilRecovery.md)

## T024 target-free dimensionless radius

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t024-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 28 modules. The axiom and placeholder audit covered 241 registered declarations in 25 families, including all 11 T024 theorems. The Lean boundary checks (including `Γ = -2, v = 1` yielding `a_* = 1/π` and `y_* = 1/(2π)`) and all 16 certification regressions passed. G7–G9 were `NOT_RUN`. [Target-free radius proofs](SST/FiniteCore/TargetFreeRadius.lean) · [Assumptions, root shifts and open obligations](Integration/LegacyTrefoilRecovery.md#t024-target-free-dimensionless-radius)

## T023 continuum Biot–Savart energy

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t023-online.json` passed on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 27 modules. The axiom and placeholder audit covered 230 registered declarations in 24 families, including all five T023 declarations. The Lean boundary checks (including exclusion at exact chord-cutoff equality) and all 16 certification regressions passed. The archived v9.3 source also matched its recorded LF-normalized SHA-256 at the pinned Workbench commit. [Proof and explicit error bound](SST/FiniteCore/BiotSavartAsymptotics.lean) · [Continuum model, source and limitations](Integration/LegacyTrefoilRecovery.md#t023-continuum-biot–savart-log-coefficient)

G7–G9 were `NOT_RUN` in the T023 certification. The earlier G8 parity report covers T002, T006 and T007. Numerical convergence of the finite trefoil scan remains open for T023.

## T022 shift-free contact barrier and external gates

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t022-online.json` passed on Windows with `LEAN_NUM_THREADS=4`. Lean replayed 26 modules. The audit covered 225 declarations in 23 families, including all eight T022 declarations. The boundary examples and certification regressions passed. The v9.3 result covers the zero value and derivative at the admissible anchor, nonnegativity on the open interval and uniqueness of the zero. The dimensional energy corollary assumes the T020 minimum is admissible and the contact weight is nonnegative. [T022 proofs](SST/FiniteCore/ContactBarrier.lean) · [Source and assumptions](Integration/LegacyTrefoilRecovery.md#t022-anchored-contact-energy)

### G7 independent review — NOT_RUN

The local certification report is ready for review (SHA-256 `ed8a9567fdde585a2db7aebb73010eecaa5e653d299e340bdf35913847770fe4`). The review packet covers T001–T011. No completed record with an independent reviewer, revision and verdict for each family was found in the repository or its pull requests. [Review packet](Verification/IndependentReview.md)

### G8 Workbench parity — PASS for suite v0.1.0

After building SST, `python -B Verification/run_workbench_parity.py ../SST-Workbench --report .lake/certification/t022-g8.json` compared the three frozen cases against P06, P08 and P09 of Workbench commit `883f4d5aa1535795547f8626d44386b6c84b2607`. All three binary64 results met their original tolerances. Lean also checked all three absolute-error inequalities on the exact decimal inputs with warnings treated as errors. The suite covers the T002 circular circulation, the T006 historical density fixture and the T007 electron-calibrated horn density. The general certification runner records external checks as `NOT_RUN`; the separate G8 run supplies the verdict below. [Frozen cases](Integration/WorkbenchParityCases.json) · [Executed report with inputs, units, tolerances and residuals](Verification/WorkbenchParityResult-v0.1.0.json)

| Workbench reference | Absolute error | Allowed error |
| --- | ---: | ---: |
| P06 circulation (m²/s) | 2.349 × 10⁻¹⁷ | 9.684 × 10⁻¹⁵ |
| P08 mass-equivalent density (kg/m³) | 3.505 × 10⁻¹⁸ | 2.330 × 10⁻¹⁷ |
| P09 calibrated horn density (kg/m³) | 3.770 × 10¹² | 1.947 × 10¹³ |

### G9 empirical validation — NOT_RUN

The A027 v0.2.1 dataset provenance in SST-Workbench describes a scalar VortexLab diagnostic excerpt and excludes scalar-only logs from its primary speed estimator. No independent physical clock-response observations suitable for G9 were identified. For the mass test, `python -B Verification/DependencyAudit/audit.py` found three declared paths to measured electron mass in the canonical reconstruction. The independent candidate still needs a horn-equivalent density, swirl speed and core radius with independent provenance. The pinned Workbench D0.1/D1.1 source also marks D1 readiness blocked. [Declared dependencies](Integration/ElectronMassDependencies.json) · [Workbench source pin](Integration/WorkbenchMapping.json)

## T021 v9.3 contact barrier

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new cases check curvature `16` at `D=2, p=1, y=1/2` and the tangent-subtracted barrier value `10/9` at `β=4, p=2, x=1/2` with anchor 1. The archived v9.3 file matched its LF-normalized source digest. Lean verifies strict convexity in both branches, strict convexity of the physical legacy total, and the normalized stationary-radius comparison to T020. [Contact proofs](SST/FiniteCore/ContactBarrier.lean) · [Boundary checks](Verification/BoundarySmoke.lean) · [v9.3 source pin](Integration/LegacyTrefoilSources.json)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t021-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 26 modules, the audit covered 222 declarations in 23 families including all 16 T021 declarations, and all 16 Python regressions passed. G7–G9 are `NOT_RUN`.

## T020 unique contact-free stationary radius

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new cases use stationary radius 2 with negative circulation. A closed cutoff at 1 attains its minimum at 1, and an open cutoff at 2 has no minimizer. Lean checks the unconstrained stationary point, its unique global minimum, a quadratic energy gap, the reference-radius calibration equivalence and the minimum of the T019 shell functional. The pinned Option B file matched its LF-normalized source digest. [Radius proofs](SST/FiniteCore/EnergyFunctional.lean) · [Shell minimizer](SST/FiniteCore/RadiusReduction.lean) · [Boundary checks](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t020-online.json` exited with status 0 on Windows with `LEAN_NUM_THREADS=4`. The kernel replayed 26 modules, the audit covered 213 declarations in 23 families including all 16 T020 declarations, and all 16 Python regressions passed. G7–G9 are `NOT_RUN`.

## T019 Trefoil Stability radius functional

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The two new boundary cases verify a squared negative circulation in the annular term and infinite energy at the archived contact threshold `2a = d`. The Trefoil Stability source was read from the pinned Workbench Git commit and its LF-normalized SHA-256 matched the source manifest. [Lean reduction](SST/FiniteCore/RadiusReduction.lean) · [Boundary checks](Verification/BoundarySmoke.lean) · [Source pin](Integration/LegacyTrefoilSources.json)

On 2026-12-11, the first certification attempt stopped during kernel replay when `leanchecker` could not read the cached Mathlib module `Mathlib.Algebra.Module.Congruence.Defs`. The file was subsequently readable. A full rerun with `LEAN_NUM_THREADS=4` and `python -B Verification/certify.py --report .lake/certification/t019-retry-online.json` exited with status 0. The kernel replayed 26 modules, the audit covered 204 declarations in 23 families including all 15 T019 declarations, and all 16 Python regressions passed. G7–G9 are `NOT_RUN`.

## T018 helicity-constrained kinetic energy

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The signed boundary check evaluates the kinetic energy `1/2` and helicity `−2` of a helical mode and verifies equality in the magnitude-based bound for curl scale 2. The registered periodic Euler construction proves that every positive kinetic energy occurs at fixed unit helicity on the same unit cell. The T016 application uses a uniform upper curl scale and convergent kinetic energy in addition to the stated profile, framing and degree assumptions. [Helicity bounds](SST/Vorticity/HelicityEnergyBounds.lean) · [Signed boundary case](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t018-online.json` exited with status 0 on Windows. The kernel replayed 25 project modules. The axiom and placeholder audit covered 194 declarations in 23 theorem families, including all 19 registered T018 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T017 Euler kinetic energy

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary check supplies the smooth unforced Euler field `u(t,x) = (t,0,0)` and the pressure per unit mass `p(t,x) = −x₁`. At time 2 on the unit box, Lean verifies the outward energy flux `−2` from the exact energy derivative `2`. This checks the sign and the pressure contribution for a region with a nonzero boundary flux. The conservation proof also verifies cancellation on impermeable walls and periodic faces. [Energy proofs](SST/Vorticity/EulerEnergy.lean) · [Pressure-work check](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t017-online.json` exited with status 0 on Windows. The kernel replayed 24 project modules. The axiom and placeholder audit covered 175 declarations in 22 theorem families, including all 15 registered T017 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T016 finite vortex-link helicity

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary case enumerates the three distinct pairs of a three-index family and checks the signed mutual sum `−62` for supplied circulations `(2, 3, 5)` and linking values `(−1, 2, −3)`. The finite-family proof expands Eulerian helicity, combines the T011 and T015 limits, and uses T012 and T014 for the degree and writhe–twist form. The material theorem assembles T009 and T013 conservation for the same terms. [Finite-link proofs](SST/Vorticity/VortexLinkHelicity.lean) · [Three-component boundary case](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t016-online.json` exited with status 0 on Windows. The kernel replayed 23 project modules. The axiom and placeholder audit covered 160 declarations in 21 families, including all seven registered T016 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T015 single-tube self-helicity

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new signed check sets the circulation to 3 and the reference link to −2 under the realization and framing hypotheses, and obtains the single self contribution −18. Lean proves an inverse-square bound and absolute integrability for bounded spatial density on bounded support. Fubini, atomlessness and T013 then give the finite-width identity and the T015 limit. The classical writhe–twist form uses the identity in the applicable T014 case. [Single-tube proofs](SST/Vorticity/SelfHelicity.lean) · [Signed boundary case](Verification/BoundarySmoke.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t015-online.json` exited with status 0 on Windows. The kernel replayed 22 project modules. The axiom and placeholder audit covered 153 declarations in 20 families, including all 17 registered T015 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T014 framed ribbons

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary check evaluates the local twist profile integral at width 3 and cutoff 4, giving `8/5`. T014 also checks the signed equal-label kernel, preservation of self-linking across disjoint widths, the fixed-cutoff off-diagonal limit and the planar identity. The general Călugăreanu–White–Fuller identity uses explicit integrability and local error hypotheses. The roadmap records the remaining Taylor estimate and treatment of the periodic seam. [Ribbon proofs](SST/Vorticity/Ribbon.lean) · [Boundary check](Verification/BoundarySmoke.lean) · [Proof obligations](ROADMAP.md)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t014-online.json` exited with status 0 on Windows. The kernel replayed 21 modules. The axiom and placeholder audit covered 136 declarations in 19 families, including all 11 registered T014 declarations. All 16 Python certification regressions passed. G7–G9 are `NOT_RUN`.

## T013 linking invariance

The Windows `lake build SST` and the Lean boundary runner with warnings treated as errors passed. The new boundary case uses two disjoint unit circles at heights 0 and 1, each transported by the same nonzero constant velocity. Lean checks the material-loop hypotheses and applies T013 between times 0 and 1. The proof registers Gauss integral invariance, the transport of the T012 integer and the T009 and T011 mutual-helicity corollaries. [Moving-circle case](Verification/BoundarySmoke.lean) · [T013 proof](SST/Vorticity/LinkingInvariance.lean)

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t013-online.json` exited with status 0 on Windows. The kernel replayed 20 project modules. The axiom and placeholder audit covered 125 declarations in 18 theorem families, including all six T013 theorems. All 16 Python certification regressions passed. G7 independent review, G8 numerical parity and G9 empirical validation are `NOT_RUN`.

## v0.1.1 hardening and current proofs

On 2026-12-11, `python -B Verification/certify.py --report .lake/certification/t012-online.json` exited with status 0 on Windows. The build used the pinned Lean and Mathlib versions and completed 3002 jobs. Lean's kernel replayed 19 project modules. The axiom and placeholder audit covered 119 declarations across 17 theorem families. It found only allowlisted dependencies and zero proof placeholders. Source verification checked three pinned files, 20 Canon locators, 48 constant locators and seven Workbench locators. All 16 Python certification regressions passed. The JSON report passed validation and reproduced byte for byte when serialized again.

G5 dependency audit execution is `PASS`. The declared canonical route is `TARGET_DEPENDENT`, the independent route is `UNRESOLVED`, and physical closure is `UNRESOLVED`. G7 independent review, G8 numerical parity and G9 empirical validation are `NOT_RUN`.

The Windows bootstrap passed for the T001–T011 baseline, with kernel replay of 15 project modules, an axiom audit of 78 registered declarations and 15 certification regressions. The Linux and Windows CI workflow passed a static `actionlint` 1.7.12 check. Hosted execution on both platforms is `NOT_RUN`.

The current Lean boundary runner passed with warnings treated as errors. It covers the zero Gauss integral for coplanar axes and the finite-core cases for T019–T022 and T025. The T012 area identity applies to the signed Gauss kernel of T011. Its integer conclusion requires oriented sheet data, local change of variables, and almost-everywhere constancy of the signed regular-fiber count. Deriving these conditions or a general area-degree formula for arbitrary disjoint embedded curves remains open in Lean. [Boundary cases](Verification/BoundarySmoke.lean) · [T012 proof](SST/Vorticity/GaussDegree.lean)

## v0.1.0 certification run

On 2026-12-10, `scripts\bootstrap.cmd` and `scripts\certify.cmd` each exited with status 0 on Windows. The bootstrap used the existing pinned Mathlib cache. `scripts\certify.cmd --offline` also passed with remote source verification marked `NOT_RUN`. The Ubuntu workflow passed `actionlint` 1.7.12. Its GitHub-hosted run is `NOT_RUN`.

`lake env leanchecker SST --verbose` returned status 0 after replaying the 11 project modules with Lean's kernel. Isolated failure cases confirmed that the certification checks reject a duplicate theorem ID, an unknown Canon locator, an incorrect source digest, a missing registered theorem, an unimported Lean module, a project axiom and a proof that depends on `sorryAx`.

## Gate results

- **G0 · PASS FOR THE IMPLEMENTED FORMULAS.** `python -B Verification/certify.py` checked the three pinned sources, 20 Canon locators, 48 constant locators and five Workbench locators. The T008 source locators also matched the pinned local Canon with line endings normalized to LF. [Canon mapping](CANON_MAPPING.json) · [Workbench mapping](Integration/WorkbenchMapping.json)
- **G1 · PASS FOR T001 AND ITS T002–T011 LINKS.** The 48-entry inventory assigns seven SI exponents per entry and checks every recorded formula and reduction against them. The circulation product in T002 has SI dimensions `m² s⁻¹`. The quotient in T003 has dimension `s⁻¹`, as declared for the Compton angular frequency. Both powers `(v/c)²` and `(v/c)⁴` have the dimensionless unit of the Swirl Clock rate. T006 checks the conversion between `kg m⁻¹ s⁻²` and `kg m⁻³` in both directions. T007 checks `kg m⁻³` for the horn-density formula and `kg` for the mass-closure formula. T008 checks that the dimensionless scale factors preserve the units of the speed, radius and compensated density. T009 checks `m² s⁻¹` for circulation and `m² s⁻²` for its time derivative, pressure per unit mass and squared speed. T010 checks the helicity balance and flux dimensions. T011 uses the T010 check that total helicity has the SI dimension of circulation squared. Lean proves the dimensional mismatch between the VAM-7 generating expression and the reference density. [Canon constants](SST/Constants/CanonV0836.lean)
- **G2 · PASS.** `lake build` succeeded with `warningAsError = true` on Lean `v4.34.0-rc2` and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- **G3 · PASS.** The SST-Lean sources contain zero proof placeholders.
- **G4 · PASS.** The certification runner audited 15 SST modules and 78 registered declarations. The T009–T011 circulation, helicity and linking declarations use only `propext`, `Classical.choice` and `Quot.sound`. The T008–T010 dimension theorems are axiom-free. [Axiom audit](Verification/AxiomAudit.lean)
- **G5 · TARGET_DEPENDENT / UNRESOLVED.** The canonical reconstruction reaches the measured electron mass through three declared paths. The candidate reconstruction still needs a horn-equivalent density, a speed and a radius with independent provenance. The audit was also exercised with a missing node, a cycle and a graph without a declared target path. [Dependency graph](Integration/ElectronMassDependencies.json)
- **G6 · PASS FOR THE IMPLEMENTED STATEMENTS.** The automated examples cover the Swirl Clock at `v = 0` and `v = ±c`, the endpoint error in the weak-swirl approximation, horn rescaling and counterexamples at `c = 0`. The T002 circulation check used a translated circle of radius 2 and signed tangential speeds `+2` and `−2`, yielding `+8π` and `−8π`. [Automated examples](Verification/BoundarySmoke.lean) · [Circulation proof](SST/Vorticity/Circulation.lean)
- **G7 · NOT_RUN.** Independent review of the statements and proof evidence remains open.
- **G8 · NOT_RUN.** Numerical parity with Workbench evidence remains open.
- **G9 · NOT_RUN.** Physical clock response and a prediction of the electron mass remain open.

`lake env lean --run Verification/ConstantAudit.lean` exported the inventory with source locators, SI exponents, formulas, declared inputs and electron-mass status. The validation checked the two source hashes, the exported locations and the expected statuses for 18 entries spanning direct, inherited, cancelling, external, open and historical routes.

T003 was exercised at `t = 1` with angle `−t²` on a translated circle of radius 3. Lean checked `v_* = −6`, `ω_c = −2`, and the T002 corollary `Γ₀ = −36π` for a field with that constant signed speed around the loop. A nonzero rational instance of the Compton calibration identity also compiled. [Core-frequency proof](SST/Vorticity/CoreFrequency.lean)

T005 was exercised at `c = 5` and `v = −3`, where the clock equals `4/5` and the signed remainder is `−1/50`. At `v = −c`, the approximation error attains `1/2`. Lean also checked the Big-O statement at fixed `c = 5` and both circular substitutions on a radius-two circle with normalized speed `−3/5`. [Weak-swirl proof](SST/SwirlClock/WeakSwirl.lean) · [Circular substitutions](SST/SwirlClock/CircularKinematics.lean)

T006 was exercised in both directions with nonzero `c`, including a negative algebraic input, and with an explicit counterexample to the unrestricted equivalence at `c = 0`. Under the local model at `c = 5`, `v = −3` and `ρ_eff = 10`, Lean obtained `ρ_m = 9/5` and an exact signed error of `−1/5` relative to `ρ_eff (1 − S)`. The absolute error bound was also checked at `ρ_eff = −10`. [Conversion proof](SST/ElectronClosure/HornMass.lean) · [Clock identities](SST/ElectronClosure/SwirlEnergyDensity.lean)

T007 was exercised in both directions at `ρ_horn = 1/2`, `m_e = π`, `v_* = 2`, `r_c = 1` and `c = 2`. Lean also checked the T006 normalization, exact recovery for a nonzero calibrated example, and separate counterexamples for `v_* = 0`, `r_c = 0` and `c = 0`. The provenance audit reproduced the three declared paths to the measured electron mass. [Horn-mass proof](SST/ElectronClosure/HornMass.lean) · [Dependency graph](Integration/ElectronMassDependencies.json)

T008 was exercised with `(ρ_horn, v_*, r_c) = (6, 2, 1)` and `(3, 1, 2)` at `c = 3`. Lean verified the rescaling, equal products and masses, the compensating density and the T007 closure after rescaling. A `c = 0` example yielded equal masses for different products, checking the need for the nonzero condition in the identifiability statement. An initial Lean toolchain file read failed on Windows. The retry and the complete certification run succeeded. [Horn-mass proofs](SST/ElectronClosure/HornMass.lean)

The T009 certification run exited with status 0. Lean checked the zero time derivative, equality of circulation at two times and conservation of the T002 initial value on the material loop. A separate Lean smoke example instantiated the main theorem in Euclidean three-space at times 0 and 1 for a stationary trigonometric loop in a flow at rest. [Kelvin proof](SST/Vorticity/Kelvin.lean)

The T010 certification run exited with status 0. Lean checked the local helicity balance, its integral on a compact region and the flux identity and conservation theorem for a Cartesian box. The audit includes cancellation on a periodic cell and zero outward flux under wall tangency of velocity and vorticity. `lake env leanchecker SST --verbose` replayed all 13 SST modules with exit status 0. A separate Lean smoke example proved the Euler hypotheses for the stationary shear `u = (0, x₁, 1)` at zero pressure, checked helicity density 1 and the three flux components, and applied conservation between times 0 and 1 on a box. [Helicity proof](SST/Vorticity/Helicity.lean)

The T011 certification run exited with status 0. Lean checked positive separation of disjoint compact axes, the signed Gauss kernel, convergence of the off-diagonal interaction, the two ordered Eulerian pairings and the thin-tube limits for mutual and total helicity. It also checked the T002 circle specialization, T009 preservation of the strengths and the passage of T010 conservation to existing limits. The integer linking formula and the self-helicity limits have the hypotheses recorded in the theorem registry. `lake env leanchecker SST --verbose` replayed all 15 SST modules with exit status 0. A separate Lean smoke check evaluated the Gauss kernel at a right-handed coordinate triple as `1/(4π)` and recovered its negative after reversing one tangent. It also checked the factor and sign at `Γ₁ = 2`, `Γ₂ = 3`, `L = −1`, and exercised the convergent zero-interaction case for two separated constant curves. [Gauss limit](SST/Vorticity/FilamentLinking.lean) · [Helicity limit and Euler corollaries](SST/Vorticity/ThinTubeHelicity.lean)

## SST_T081 Minkowski / SR Story S0 (2026-12-18)

Hand-rolled Minkowski product on `Fin 4 → ℝ` under `SST/Relativity/Minkowski.lean` (signature `(−,+,+,+)`). `lake build SST.Relativity.Minkowski` completed successfully on Lean `v4.34.0-rc2`. `python -B -m unittest Verification.test_minkowski_sr_s0 -v` ran 5 scalar checks (γ-identity, compose bound, form preservation, boost composition, null preservation) with exit 0. Registry family `SST_T081` does not allocate Electron Closure contract IDs T060–T080. Full G0–G6 recertify of the library was `NOT_RUN` for this story; RC10 remains `BROKEN_CERTIFICATION_INCOMPLETE`.

## Penrose–Moussouris–Alves E7

EG7 and EG8 passed for P07-S02–S10. The reference checks cover the
Euler potential and helicity boundaries, the Bateman field, the
normalized unit Hopf certificate, the finite-energy incompressible
initial velocity, null stress, light-cone reduction and local
invariant electrodynamics. All 14 new exact test groups and 55 E1–E6
regression groups passed, and both frozen P07 output replays matched.
Four research modules compiled with warnings treated as errors and
passed kernel replay. The transitive audit covered 29 declarations
and found only the existing allowed axioms.

The final Windows production certification passed G0–G6 with 94
theorem families, 2,556 audited declarations, 159 kernel-replayed
modules and 237 passing regressions. The G5 audit passed and physical
closure remains `UNRESOLVED`. Production G7–G9 were `NOT_RUN`.
General topology formalization, formal Leray projection and physical
validation remain outside the checked E7 scope.

[EG7 and EG8 evidence](.cursor/plans/SST-Lean_Penrose-Moussouris-Alves_EPIC_v0.1.0/evidence/EG7_EG8_VALIDATION.md) ·
[Production certificate](.lake/certification/penrose-eg7/CERTIFICATE.json)

## Penrose–Moussouris–Alves E8

EG9 was assessed for P01-S08, P02-S10, P03-S10, P04-S12, P05-S10,
P06-S13 and P07-S11. The physical bridge is `BLOCKED`. Independent
normalization, a common material carrier and its evolution, preparation and
readout, causal metrology and a blind joint prediction remain unresolved.
The five calibrated routes remain target-dependent, and all five candidate
independent routes have open inputs. Joint empirical validation is `NOT_RUN`.

The two E8 research modules compiled with warnings treated as errors and
passed kernel replay. The transitive audit covered 14 public declarations.
The five exact boundary controls, the five route audits and all 69 E1–E7
regression groups passed their execution checks.

Windows production certification passed G0–G6 with 94 theorem families,
2,556 audited declarations, 159 kernel-replayed modules and 237 passing
regressions. The G5 audit passed and physical closure remains
`UNRESOLVED`. Production G7–G9 were `NOT_RUN`.

[EG9 assessment](.cursor/plans/SST-Lean_Penrose-Moussouris-Alves_EPIC_v0.1.0/evidence/EG9_ASSESSMENT.md) ·
[Production certificate](.lake/certification/penrose-eg8/CERTIFICATE.json)

## Penrose–Moussouris–Alves P01-S09

The P01 verification and registry handoff passed for the scoped mathematical
results. The pinned Windows build and kernel replay covered 17 research and
verification modules and the isolated P01 aggregate. The inventory includes
929 declarations and 35,728 reachable declarations. The direct axioms check
covered 524 public definitions and theorems with only the existing allowed
foundational axioms. The handoff records actual registered dependencies and
the broader T001–T097 references separately.

All 69 E1–E7 regression groups and the five E8 exact controls passed.
The E8 route audit again reported the physical gate EG9 as `BLOCKED`.
Production certification passed G0–G6 with 159 replayed modules, 2,556 audited
declarations and 237 passing regressions. All 445 production input fingerprints
match E8. Independent review, Workbench parity and empirical validation are
`NOT_RUN`. P01-S09 contributes its evidence to EG10.

[P01-S09 audit and register handoff](.cursor/plans/SST-Lean_Penrose-Moussouris-Alves_EPIC_v0.1.0/evidence/P01_S09_VALIDATION.md) ·
[Production certificate](.lake/certification/penrose-p01-s09/CERTIFICATE.json)

## Penrose–Moussouris–Alves P02-S11

The P02 verification and register handoff passed for the scoped mathematical
results. The pinned Windows build and kernel replay covered 15 research
modules and the isolated P02 aggregate. The inventory includes 840 direct
declarations and 32,640 reachable declarations. The direct axiom checks covered
493 public definitions and theorems with only the allowed foundational axioms.
The dependency audit records the actual T082 symplectic and T084 radar inputs
and the registered dependencies of the shared carrier boundary. The dossier
also records T085 as the separately checked production PPN comparison.

All 69 E1–E7 regression groups and the five E8 exact controls passed.
The E8 route audit again reported the physical gate EG9 as `BLOCKED`.
Production certification passed G0–G6 with 159 replayed modules, 2,556 audited
declarations and 237 passing regressions. All 445 production input fingerprints
match P01-S09. Independent review, Workbench parity and empirical validation
are `NOT_RUN`. P02-S11 contributes its evidence to EG10.

[P02-S11 audit and register handoff](.cursor/plans/SST-Lean_Penrose-Moussouris-Alves_EPIC_v0.1.0/evidence/P02_S11_VALIDATION.md) ·
[Production certificate](.lake/certification/penrose-p02-s11/CERTIFICATE.json)


### E9 Penrose–Moussouris–Alves verification and handoff

The scoped verification sequence P03-S11 → P04-S13 → P05-S11 → P06-S14 → P07-S12 is complete. **EG10 PASS** covers 40 research modules, 5 Lean fixtures, the aggregate kernel replay, 938 public axiom checks and 69 E1–E7 reference groups. Both frozen P07 SymPy transcripts matched. Production G0–G6 execution passed with 445 matching P02-S11 input fingerprints. Production G7–G9 were `NOT_RUN`.

**EG9 BLOCKED** after replay of five controls and five independent route audits. Six requirement groups remain unresolved. **EG11 NOT_RUN** for independent review and Workbench parity. Joint empirical validation was `NOT_RUN`. **EG12** recorded the `VERIFY_ONLY / NO_ALLOCATION` decision. The dossier relates the results and open obligations to existing T-families.

[E9 handoff](.cursor/plans/SST-Lean_Penrose-Moussouris-Alves_EPIC_v0.1.0/evidence/E9_HANDOFF.md) · [Production certificate](.lake/certification/penrose-e9/CERTIFICATE.json)
