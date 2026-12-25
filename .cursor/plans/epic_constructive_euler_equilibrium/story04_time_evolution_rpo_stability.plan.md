---
name: S04 3D Euler time evolution, RPO detection, Yang strain gate, and stability handoff
overview: Formalize EulerRelativePeriodicOrbit, inhomogeneous residual-to-horizon T065 strain Gronwall bounds, and EquilibriumToObservablesHandoff in Lean; run controlled 3D Euler RK4 time evolution on the relaxed ring, P1 baseline, T(2,3) (m=0,3,6), T(2,5), and T(3,4) candidates with SE(3) drift, RPO recurrence detection, Yang strain gate, and conditional Krein-Floquet coupling.
todos:
  - id: lean-rpo-bridge
    content: Implement and verify Verification/RelativePeriodicOrbitBridge.lean (EulerRelativePeriodicOrbit, inhomogeneous T065 strain Gronwall bound, finite-time non-sufficiency, EquilibriumToObservablesHandoff)
    status: pending
  - id: time-evolution-audit
    content: Implement Verification/euler_equilibrium_residual_audit.py and Verification/test_euler_equilibrium_residual_audit.py; generate Integration/ConstructiveEulerEquilibrium_Audit.json and Integration/CONSTRUCTIVE_EULER_EQUILIBRIUM_REPORT.md
    status: pending
  - id: verify-certify-commit
    content: Run Lean build, leanchecker, axiom audit, unittest, full G0-G6 certify.py, update VALIDATION.md, check off/rename plan, and commit Story 04
    status: pending
isProject: true
---

# Story 04 · 3D Euler Tijdsevolutie-audit, RPO-detectie & Stabiliteits-/Overdrachtsbrug

[Epic](epic.plan.md) · Vereist Story 03

## Scope en epistemische grens

- Toetst de ontspannen dragers uit Story 02/03 onder **echte tijdafhankelijke 3D incompressibele Euler-evolutie** (`RFFTPeriodicEuler3D` RK4 in het meebewegende frame $(U_z^*, \Omega_z^*)$) tegenover de positieve 3D-ringcontrole en de negatieve P1-cirkelkerncontrole.
- Onderscheidt op een 3-grid-ladder objectief tussen:
  1. Star relatief evenwicht ($\delta_{SE(3)}(t)$ klein en dalend met $N$),
  2. Relatieve periodieke / ademende baan (RPO: reproduceerbare recurrence-minima van $\delta_{SE(3)}(t)$ bij $t = T > 0$),
  3. Instabiliteit / vorticiteitslaagvorming of onder-resolutie (Yang volumetrische rekpoort).
- Koppelt conditioneel aan de al gecertificeerde **Krein–Floquet-stabiliteitstracker** (`Verification/krein_floquet_tracker.py`): alleen uitgevoerd op daadwerkelijk geconvergeerde evenwichts- of RPO-banen; anders eerlijk `BLOCKED_NO_CONVERGED_ORBIT`.
- Formaliseert de overdrachtspoort naar Prioriteiten 02–05 zodat `D1–D9` en `G7–G9` strikt `BLOCKED` blijven zonder geconvergeerde drager.

## Werk en acceptatie

- [ ] Formaliseer en verifieer `Verification/RelativePeriodicOrbitBridge.lean`:
  - `EulerRelativePeriodicOrbit` en `relativeEquilibrium_is_RPO`.
  - Inhomogene `T065` symmetrische-rek Grönwall-schatting voor een bijna-evenwicht met residu $\varepsilon(t)$ (`almostEquilibrium_relativeEnergy_bound_of_strain`), gekoppeld aan `Verification/StrainResolutionGate.lean`.
  - Expliciete grensstelling `finiteTimeStrainBound_does_not_imply_orbitalStability`.
  - `EquilibriumToObservablesHandoff` (machine-controleerbaar overdrachtscontract naar Prioriteit 02–05).
- [ ] Bouw `Verification/euler_equilibrium_residual_audit.py` voor tijdsevolutie van:
  - Positieve controle: 3D Fraenkel–Norbury vortexring,
  - Negatieve controle: P1-cirkelkern `T(2,3)`,
  - Beste Story-02/03 kandidaten voor `T(2,3)` (`m = 0, 3, 6`), `T(2,5)` (`m = 0`) en `T(3,4)` (`m = 0`),
  met rapportage van $\delta_{SE(3)}(t)$, RPO-recurrence, behoud van $E(t)$ en $H(t)$, Yang-rekpoort (`evaluate_spatial_strain_gate`) en conditionele Krein–Floquet-status.
- [ ] Schrijf `Integration/ConstructiveEulerEquilibrium_Audit.json` en het wetenschappelijke hoofdrapport `Integration/CONSTRUCTIVE_EULER_EQUILIBRIUM_REPORT.md`.
- [ ] Bouw snelle G6-regressietests in `Verification/test_euler_equilibrium_residual_audit.py`.
- [ ] Verifieer: `lake env lean -DwarningAsError=true Verification/RelativePeriodicOrbitBridge.lean`, `leanchecker`, `#print axioms`, `unittest`, volledige `Verification/certify.py` (`G0–G6 PASS`), nul diff in `SST/`/`SST.lean`/`THEOREM_REGISTRY.json`/`Releases/`, werk `VALIDATION.md` bij, vink dit plan en `epic.plan.md` af, hernoem naar `✅story04_time_evolution_rpo_stability.plan.md` en maak lokale commit.

## Trace

- Nog niet gestart.
