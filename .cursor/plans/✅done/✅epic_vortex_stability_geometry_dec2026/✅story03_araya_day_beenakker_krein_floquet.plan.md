---
name: S03 Araya Day & Beenakker Hamiltonian Krein-Floquet gate
overview: Formalize conditional Hamiltonian/symplectic Krein-signature theory and Floquet linear-stability refutation in Lean and implement a gated Krein-Floquet parameter-sweep tracker in Python.
todos:
  - id: contract-and-lean
    content: Write KreinFloquetStabilityContract.md and prove pseudo-Hermitian/symplectic Krein orthogonality, 2x2 collision, and off-unit-circle stability refutation in HamiltonianKreinStability.lean
    status: completed
  - id: python-tracker
    content: Implement krein_floquet_tracker.py gated on Story 1's Lee benchmark and Hamiltonian symplecticity defect, plus G6 unit tests
    status: completed
  - id: verify-and-certify
    content: Run Lean build, axiom audit, tracker evidence run, Python tests, VALIDATION.md update, and G0-G6 certification
    status: completed
isProject: true
---

# Story 03 · Araya Day & Beenakker — Hamiltoniaanse Krein-signatuur & Floquet-tracker

[Epic](✅epic.plan.md) · [Isidora Araya Day & C. W. J. Beenakker, arXiv:2612.36945v1](https://arxiv.org/abs/2612.36945)

PDF SHA-256: `48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5`.

## Scope en epistemische grens

- Koppelt aan KKS-symplectische reductie (`Verification/EulerImpulseReduction.lean`) en Canon's Floquet/Krein-gate (`SST_CANON-v0.8.36-research-track.tex`, `subsec:rt_kam_floquet_normal_form`).
- Volgt Krein-signaturen en Floquet-multipliers uitsluitend wanneer de gereduceerde dynamica aantoonbaar Hamiltoniaans/symplectisch is (en Story 1's Lee Kelvin-gate op `PASS` staat).
- Een reproduceerbaar paar buiten de eenheidscirkel ($|\mu| > 1$) weerlegt lineaire stabiliteit van die specifieke baan.
- **Niet-overdrachtsregel:** het BEC-fononkanaal, GOE/GUE-statistiek en $P_{\mathrm{unstable}} = \operatorname{erf}(\xi)$ zijn niet overdraagbaar naar incompressibele Euler-dynamica.

## Werk en acceptatie

- [x] Schrijf [Verification/KreinFloquetStabilityContract.md](../../../../Verification/KreinFloquetStabilityContract.md).
- [x] Formaliseer en verifieer [Verification/HamiltonianKreinStability.lean](../../../../Verification/HamiltonianKreinStability.lean) (pseudo-Hermitische en symplectische Krein-orthogonaliteit, nul-Krein-norm buiten de reële as / eenheidscirkel, $2\times 2$ Krein-botsing verg. 5.1–5.2, formele instabiliteitsweerlegging voor $|\mu| > 1$, KKS-brug en BEC-niet-overdrachtsclausule).
- [x] Bouw [Verification/krein_floquet_tracker.py](../../../../Verification/krein_floquet_tracker.py) (symplectische voorpoort, Krein-signatuur- en botsingstracker, reproduceerbaarheidscontrole, Story 1 gate-koppeling) en schrijf `Integration/KreinFloquetTracker_Evidence.json`.
- [x] Bouw G6-regressietests [Verification/test_krein_floquet_tracker.py](../../../../Verification/test_krein_floquet_tracker.py).
- [x] Draai `lake env lean -DwarningAsError=true Verification/HamiltonianKreinStability.lean`, `#print axioms`, `unittest`, tracker-run en volledige `Verification/certify.py` G0–G6, en werk `VALIDATION.md` bij.

## Trace

- Lean build (`-DwarningAsError=true`): PASS, 0 warnings, 0 `sorry`; `#print axioms` schoon (`becPhonon_does_not_transfer_to_euler` uses `∅`, overige 12 hoofdtheorema's `{propext, Classical.choice, Quot.sound}`).
- Contract LF SHA-256: `a1c2f904130f17436e39e808a989c93f0d64969c5280975598ff869add4ae532`.
- Lean module LF SHA-256: `466ba273715d01f18fb3968327c9f895267f59f202b64218d01be6d9ee883ca1`.
- Tracker LF SHA-256: `95bdbd5827a74c31b76ad574d124f2d9bc91bf12534b7ceffb24ec695a242a65`.
- Tests LF SHA-256: `b9e4bd5e3b641f83b083a65f471142e2e94ce897b450b1909dfbdb3a3c1341b1` (5/5 PASS).
- Evidence JSON: [Integration/KreinFloquetTracker_Evidence.json](../../../../Integration/KreinFloquetTracker_Evidence.json) (LF SHA-256 `25d486b1992e127272d769a9264aa96c49397bf84657f44c38e37c9851b44728`, `tracker_qualification_gate=PASS`, 5/5 checks PASS).
- Certificering G0–G6: PASS (`191/191` Python tests in `19.638s`, `135` kernel modules, `2226` declarations) → `.lake/certification/dec2026-story03-krein-windows/CERTIFICATE.json`. G7–G9 `NOT_RUN`.
- `VALIDATION.md` bijgewerkt.
