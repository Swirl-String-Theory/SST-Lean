---
name: S01 T064 non-zero witnesses and Fraenkel-Norbury ring benchmark
overview: Freeze the constructive Euler equilibrium residual/verdict contract, prove non-zero smooth T064 Euler equilibrium witnesses in Lean (ABC Beltrami, compact-radial expNegInvGlue swirl column, axisymmetric Grad-Shafranov reduction), and qualify the free-boundary/residual pipeline on the classical Fraenkel-Norbury vortex ring before touching knotted carriers.
todos:
  - id: freeze-contract
    content: Write Verification/ConstructiveEulerEquilibriumContract.md with frozen residual norms, 3-grid gates, and four mutually exclusive verdicts
    status: pending
  - id: lean-witnesses
    content: Implement and verify Verification/ConstructiveEulerWitness.lean (ABC Beltrami, expNegInvGlue swirl column, Grad-Shafranov Lamb reduction, epistemic boundary)
    status: pending
  - id: ring-benchmark
    content: Implement Verification/grad_shafranov_ring_benchmark.py and Verification/test_constructive_euler_witness.py; generate Integration/FraenkelNorburyRingBenchmark_Evidence.json
    status: pending
  - id: verify-certify-commit
    content: Run Lean build, leanchecker, axiom audit, unittest, full G0-G6 certify.py, update VALIDATION.md, check off/rename plan, and commit Story 01
    status: pending
isProject: true
---

# Story 01 · Niet-triviale `T064` Lean-getuigen & Fraenkel–Norbury vortexring-kalibratie

[Epic](epic.plan.md)

## Scope en epistemische grens

- Levert de eerste niet-nul, kernel-geverifieerde gladde `T064` relatieve Euler-evenwichtsgetuigen onder `Verification/` (`SST/` en `THEOREM_REGISTRY.json` onaangeroerd).
- Bevriest alle residudefinities ($R_\Sigma$, $R_\Sigma^{\max}$, $R_{\mathrm{Lamb}}$, $R_{\mathrm{Helm}}$, $R_{\mathrm{Press}}$), 3-grid-convergentiedrempels en vier uitsluitende eindoordelen vóór enige numerieke evaluatie.
- Kwalificeert de vrije-rand- en residu-methodologie op een klassiek analytisch/numerieke referentie (axissymmetrische Fraenkel–Norbury vortexring met $a/R_0 \in \{0.10, 0.20, 0.35\}$, constante $\omega_\phi/r$ én glad `expNegInvGlue`-profiel) zodat de P2-geobstrueerde cirkelkern-ring aantoonbaar relaxeert naar een zelfconsistent vrij-rand-evenwicht (`RING_BENCHMARK_GATE = PASS`) voordat we geknoopte dragers toetsen.
- **Epistemische grens:** De ABC-Beltrami-getuige is periodiek op $\mathbb{R}^3$ (niet compact gedragen); de `expNegInvGlue`-wervelkolom is radiaal compact maar cilindrisch in $z$; de Fraenkel–Norbury-ring is deterministische FP64-kwadratuur op een 3-grid-ladder (geen Lean-existentiebewijs van een gelokaliseerde 3D-knoop).

## Werk en acceptatie

- [ ] Schrijf `Verification/ConstructiveEulerEquilibriumContract.md` met exacte formules voor $R_\Sigma$, $R_\Sigma^{\max}$, $R_{\mathrm{Lamb}}$, $R_{\mathrm{Helm}}$, $R_{\mathrm{Press}}$, de pre-knoop `RING_BENCHMARK_GATE` en de vier eindoordelen (`CONVERGED_EQUILIBRIUM_CANDIDATE`, `RPO_OR_BREATHING_CANDIDATE`, `OBSTRUCTED_OR_SHEET_FORMATION`, `UNDECIDED_UNDER_RESOLVED`).
- [ ] Formaliseer en verifieer `Verification/ConstructiveEulerWitness.lean`:
  - Getuige A: `abcBeltramiVelocity` — exacte `ContDiff ℝ ∞`, `div = 0`, `curl v = v`, `v ≠ 0`, `IncompressibleEulerOn` op `univ × univ`.
  - Getuige B: `swirlColumnVelocity` met `expNegInvGlue` — exacte `ContDiff ℝ ∞`, `div = 0`, `v ≠ 0`, en exacte globale `T064`-druk voor elke `zAxisRigidMotion 0 Ω`.
  - Getuige C: `axisymmetric_gradShafranov_lamb_is_gradient` — exacte Lamb-reductie voor axissymmetrische stromingen met $\omega_\phi / r = F(\psi - \frac{1}{2} U r^2)$.
  - Epistemische grensstelling: `numericalResidualSmall_not_existence_proof`.
- [ ] Bouw `Verification/grad_shafranov_ring_benchmark.py` (3-grid-ladder, constante $\omega_\phi/r$ én glad `expNegInvGlue`, directe vergelijking met P2-geobstrueerde cirkelkern-ring en Fraenkel–Norbury-referentiewaarden) en schrijf `Integration/FraenkelNorburyRingBenchmark_Evidence.json` (`ring_benchmark_gate = PASS`).
- [ ] Bouw snelle G6-regressietests in `Verification/test_constructive_euler_witness.py`.
- [ ] Verifieer: `lake env lean -DwarningAsError=true Verification/ConstructiveEulerWitness.lean`, `leanchecker`, `#print axioms` (uitsluitend `{propext, Classical.choice, Quot.sound}`), `unittest`, volledige `Verification/certify.py` (`G0–G6 PASS`), nul diff in `SST/`/`SST.lean`/`THEOREM_REGISTRY.json`/`Releases/`, werk `VALIDATION.md` bij, vink dit plan en `epic.plan.md` af, hernoem naar `✅story01_witness_and_ring_benchmark.plan.md` en maak lokale commit.

## Trace

- Nog niet gestart.
