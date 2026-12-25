---
name: S03 3D isovortical Lamb-gradient relaxation and full Euler residual audit
overview: Formalize isovortical Lamb-gradient relaxation (monotone energy-impulse dissipation, stationary-iff-T064 pressure, impulse-preserving Gram projection) in Lean and execute 3D dealiased rFFT isovortical relaxation with full Euler residual diagnostics (R_Lamb, R_Helm, R_Press, Yang strain gate) across ABC Beltrami, 3D vortex ring, T(2,3) (m=0,3,6), T(2,5), and T(3,4).
todos:
  - id: lean-relaxation
    content: Implement and verify Verification/IsovorticalRelaxation.lean (monotone F dissipation, stationary iff Euler pressure, Gram multiplier projection, FullEulerResidualBudget)
    status: pending
  - id: 3d-relaxation-engine
    content: Implement Verification/isovortical_euler_relaxation.py and Verification/test_isovortical_euler_relaxation.py with ABC/ring controls and 3-grid ladders for T(2,3) (m=0,3,6), T(2,5), and T(3,4)
    status: pending
  - id: evidence-generation
    content: Run calibrated 3D relaxation and full Euler residual audit to produce Integration/IsovorticalEulerRelaxation_Evidence.json
    status: pending
  - id: verify-certify-commit
    content: Run Lean build, leanchecker, axiom audit, unittest, full G0-G6 certify.py, update VALIDATION.md, check off/rename plan, and commit Story 03
    status: pending
isProject: true
---

# Story 03 · 3D Isovorticale Lamb-gradiëntrelaxatie & Volledige Euler-residutoets

[Epic](epic.plan.md) · Vereist Story 01 en Story 02

## Scope en epistemische grens

- Laat het volledige 3D-vorticiteitsveld $\omega(x)$ (inclusief het kern-interieur én symmetriebrekende modi) zelfconsistent relaxeren via isovorticale Vallis–Carnevale–Young / Moffatt Lamb-gradiëntstroom $\partial_\tau \omega = \nabla \times (\eta_{\mathrm{relax}} \times \omega)$ met live $(U_z, \Omega_z)$-projectie, zodat topologie, circulatie en heliciteit in het continuüm exact behouden blijven.
- Voert verplichte 3D-kalibraties uit (ABC-Beltrami en 3D-ingebedde verstoorde vortexring $\to$ Fraenkel–Norbury) vóór de geknoopte dragers:
  - `T(2,3)` P1-baseline (`m = 0`), Story-02 vrij-vervormde `T(2,3)` (`m = 0`, `m = 3`, `m = 6`),
  - Story-02 vrij-vervormde `T(2,5)` (`m = 0`) en `T(3,4)` (`m = 0`).
- **Eerlijke resolutie- en singulariteitsbewaking:** Elke run draait op een 3-grid-ladder ($N \in \{32, 48, 64\}$ binnen CPU-budget + boxgrootte-check $L$) en passeert de **Yang volumetrische rekresolutiepoort** (`Verification/volumetric_strain_gate.py`). Groeit $\max \|S\|_{\infty,\mathrm{op}}$ met $N$ terwijl $F$ daalt, dan rapporteert het oordeel eerlijk `OBSTRUCTED_OR_SHEET_FORMATION` of `UNDECIDED_UNDER_RESOLVED` — nooit een geforceerde `PASS`.

## Werk en acceptatie

- [ ] Formaliseer en verifieer `Verification/IsovorticalRelaxation.lean` (aansluitend op `Verification/MaterialEnergyPressure.lean` en `Verification/EulerImpulseReduction.lean`):
  - `isovorticalRelaxation_energyImpulse_nonincreasing`: exacte monotone afname van $F(\omega_s; d, \Omega)$ langs elke `MaterialPushForward` met $\int \langle \omega_0 \times u_{\mathrm{rel}}, \eta \rangle \ge 0$.
  - `isovorticalRelaxation_stationary_iff_eulerPressure`: nul-afname over toelaatbare $\eta$ $\iff$ globale gladde `T064` Euler-druk $p$ op $\mathbb{R}^3$.
  - `projectedMultipliers_preserve_impulses`: Gram-multiplicatorprojectie houdt $\delta P_{\mathrm{hd}} = 0$ en $\delta J_{\mathrm{hd}} = 0$ exact aan.
  - `FullEulerResidualBudget` en formele vier-uitkomstenclassificatie inclusief epistemische grens (`small_numerical_residual_not_existence_proof`).
- [ ] Bouw `Verification/isovortical_euler_relaxation.py` (op basis van `RFFTPeriodicEuler3D` met 2/3-dealiasing en $(I - \ell^2 \Delta)^{-s}$-smoothing) en toets:
  - Controles: ABC-Beltrami ($R_{\mathrm{Lamb}}, R_{\mathrm{Press}} < 10^{-13}$) en 3D-vortexring-relaxatie.
  - Geknoopte kandidaten: `T(2,3)` (`P1 m=0`, `FB m=0`, `FB m=3`, `FB m=6`), `T(2,5)` (`FB m=0`), `T(3,4)` (`FB m=0`) met tracking van $E, H, P_z, J_z, (U_z, \Omega_z), R_{\mathrm{Lamb}}, R_{\mathrm{Helm}}, R_{\mathrm{Press}}$, relatieve heliciteitsdrift en $\|S\|_{\infty,\mathrm{op}}$.
  - Genereer `Integration/IsovorticalEulerRelaxation_Evidence.json` (plus ingevroren hoge-resolutie CPU/GPU-configuratieparameters bij `UNDECIDED_UNDER_RESOLVED`).
- [ ] Bouw snelle G6-regressietests in `Verification/test_isovortical_euler_relaxation.py`.
- [ ] Verifieer: `lake env lean -DwarningAsError=true Verification/IsovorticalRelaxation.lean`, `leanchecker`, `#print axioms`, `unittest`, volledige `Verification/certify.py` (`G0–G6 PASS`), nul diff in `SST/`/`SST.lean`/`THEOREM_REGISTRY.json`/`Releases/`, werk `VALIDATION.md` bij, vink dit plan en `epic.plan.md` af, hernoem naar `✅story03_isovortical_lamb_relaxation.plan.md` en maak lokale commit.

## Trace

- Nog niet gestart.
