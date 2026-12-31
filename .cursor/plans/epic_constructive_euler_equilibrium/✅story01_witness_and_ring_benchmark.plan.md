---
name: S01 T064 non-zero witnesses and Fraenkel-Norbury ring benchmark
overview: Freeze the constructive Euler equilibrium residual/verdict contract, prove non-zero smooth T064 Euler equilibrium witnesses in Lean (ABC Beltrami, compact-radial expNegInvGlue swirl column, axisymmetric Grad-Shafranov reduction), and qualify the free-boundary/residual pipeline on the classical Fraenkel-Norbury vortex ring before touching knotted carriers.
todos:
  - id: freeze-contract
    content: Write Verification/ConstructiveEulerEquilibriumContract.md with frozen residual norms, 3-grid gates, and four mutually exclusive verdicts
    status: completed
  - id: lean-witnesses
    content: Implement and verify Verification/ConstructiveEulerWitness.lean (ABC Beltrami, expNegInvGlue swirl column, Grad-Shafranov Lamb reduction, epistemic boundary)
    status: completed
  - id: ring-benchmark
    content: Run the Fraenkel-Norbury benchmark, independent volume controls and the accepted thin-ring reference cross-check
    status: completed
  - id: verify-certify-commit
    content: Run Lean build, leanchecker, axiom audit, unittest, full G0-G6 certify.py, update VALIDATION.md, check off/rename plan, and commit Story 01
    status: completed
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

- [x] Schrijf `Verification/ConstructiveEulerEquilibriumContract.md` met exacte formules voor $R_\Sigma$, $R_\Sigma^{\max}$, $R_{\mathrm{Lamb}}$, $R_{\mathrm{Helm}}$, $R_{\mathrm{Press}}$, de pre-knoop `RING_BENCHMARK_GATE` en de vier eindoordelen (`CONVERGED_EQUILIBRIUM_CANDIDATE`, `RPO_OR_BREATHING_CANDIDATE`, `OBSTRUCTED_OR_SHEET_FORMATION`, `UNDECIDED_UNDER_RESOLVED`).
- [x] Formaliseer en verifieer `Verification/ConstructiveEulerWitness.lean`:
  - Getuige A: `abcBeltramiVelocity` — exacte `ContDiff ℝ ∞`, `div = 0`, `curl v = v`, `v ≠ 0`, `IncompressibleEulerOn` op `univ × univ`.
  - Getuige B: `swirlColumnVelocity` met `expNegInvGlue` — exacte `ContDiff ℝ ∞`, `div = 0`, `v ≠ 0`, en exacte globale `T064`-druk voor elke `zAxisRigidMotion 0 Ω`.
  - Getuige C: `axisymmetric_gradShafranov_lamb_is_gradient` — exacte Lamb-reductie voor axissymmetrische stromingen met $\omega_\phi / r = F(\psi - \frac{1}{2} U r^2)$.
  - Epistemische grensstelling: `numericalResidualSmall_not_existence_proof`.
- [x] Voer de [ringbenchmark](../../../Integration/FraenkelNorburyRingBenchmark_Evidence.json), de [onafhankelijke volumecontroles](../../../Integration/FraenkelNorburyRingVolume_Evidence.json) en de [geaccepteerde vervolgtoets](../../../Integration/FraenkelNorburyRingReferenceCrossCheck_Evidence.json) uit. Het numerieke acceptatiecriterium voor Story 01 is `PASS` via de vervolgtoets. De oorspronkelijke poortuitslag blijft als historische `INCONCLUSIVE` vastgelegd.
- [x] Bouw snelle G6-regressietests in `Verification/test_constructive_euler_witness.py`.
- [x] ✅ Verifieer: `lake env lean -DwarningAsError=true Verification/ConstructiveEulerWitness.lean`, `leanchecker`, `#print axioms` (uitsluitend `{propext, Classical.choice, Quot.sound}`), `unittest`, volledige `Verification/certify.py` (`G0–G6 PASS`), nul diff in `SST/`/`SST.lean`/`THEOREM_REGISTRY.json`/`Releases/`, werk `VALIDATION.md` bij, vink dit plan en `epic.plan.md` af, hernoem naar `✅story01_witness_and_ring_benchmark.plan.md` en maak lokale commit.

## Trace

- Prekwalificatie op drie roosters en zes gevallen uitgevoerd. Vijf gevallen halen de bevroren grens. De dunste constante ring wijkt af van Norbury's tabel en komt overeen met de onafhankelijke contourberekening van Protas. De laatste vergelijking blijft afzonderlijk geregistreerd. [Contract](../../../Verification/ConstructiveEulerEquilibriumContract.md) · [Resultaten en broncontrole](../../../Integration/FRAENKEL_NORBURY_RING_PREQUALIFICATION.md)
- Drie gerichte regressietests voor de ringberekening geslaagd. Onafhankelijke volumechecks, acceptatiedrempels daarvoor en de geplande Lean-getuigen staan open. `RING_BENCHMARK_GATE = NOT_RUN`.
- Windows-certificering van de prekwalificatie geslaagd, inclusief 159 kernelmodules, 230 regressies en 425 geverifieerde bronhashes. [Certificaat](../../../.lake/certification/euler-ring-prequalification/CERTIFICATE.json).
- Onafhankelijke volumeaudit bij alle zes gevallen uitgevoerd. Positieve en negatieve controles slagen. De dunste constante ring overschrijdt de grens voor normale snelheid op de vaste roosterladder. De historische referentievergelijking staat eveneens open. `RING_BENCHMARK_GATE = INCONCLUSIVE`. [Resultaten](../../../Integration/FRAENKEL_NORBURY_RING_VOLUME_AUDIT.md) · [Ruwe gegevens](../../../Integration/FraenkelNorburyRingVolume_Evidence.json)
- Windows-certificering van de oorspronkelijke volumeaudit geslaagd, inclusief 159 kernelmodules, 234 regressies en 428 geverifieerde bronhashes. [Certificaat](../../../.lake/certification/euler-ring-volume-retry/CERTIFICATE.json)
- Afzonderlijke vervolgtoets `PASS` met dezelfde residugrenzen, een verfijnde roosterladder voor de dunste constante ring en de onafhankelijke Protas-referentie. De eerdere poort blijft historisch `INCONCLUSIVE`. De Lean-getuigen en toepassing van T064 op een Ruban-kandidaat blijven open. [Vervolgcriteria](../../../Integration/FRAENKEL_NORBURY_RING_REFERENCE_CROSSCHECK.md) · [Vervolgbewijs](../../../Integration/FraenkelNorburyRingReferenceCrossCheck_Evidence.json)
- Windows-certificering van de vervolgtoets geslaagd. Alle 430 bronhashes, 159 kernelmodules en 234 regressies geverifieerd. [Certificaat](../../../.lake/certification/euler-ring-reference-crosscheck/CERTIFICATE.json)
- De Lean-getuigen voor ABC, de gladde wervelkolom, de axissymmetrische Lamb-reductie en het tegenvoorbeeld met klein residu zijn uitgewerkt. Gerichte compilatie en afzonderlijke kernelreplay slagen. Alle 13 geëxporteerde getuigen gebruiken alleen de bestaande axiomallowlist. [Bewijsledger](../../../Integration/T064_CONSTRUCTIVE_EULER_WITNESSES.md) · [Axiomaudit](../../../.lake/certification/t064-witness-targeted/constructive-euler-witness-axioms.json)
- De eigenaar accepteerde de geslaagde vervolgtoets met het fijnere rooster en Protas’ onafhankelijke referentie voor afsluiting van Story 01. De historische toetsuitslag blijft behouden. Deze keuze geeft de Ruban-kandidaatfase nog geen startsein.
- Finale Windows-certificering `G0–G6 PASS`: 159 kernelmodules, 2.556 declaraties, 237 regressies, 13 axiom-gecontroleerde ConstructiveEuler-eindpunten. [Certificaat](../../../.lake/certification/euler-story01-final/CERTIFICATE.json) · Commit `3318e562`.
