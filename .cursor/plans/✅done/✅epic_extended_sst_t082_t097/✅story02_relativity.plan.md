---
name: Story 02 Relativity and PPN (SST_T084-T085)
overview: Formalize full 3+1 Lorentz group O(1,3)/SO+(1,3), Thomas-Wigner non-commutativity, operational vortex-atom radar/monometricity, worldline proper time & twin inequality (SST_T084), plus Einstein-Aether c_13=0, Bernoulli-Swirl-Clock locking, weak-field PPN optical metric, light deflection, Shapiro delay, and Cassini falsifier (SST_T085).
todos:
  - id: s02-lean
    content: Implement SST/Relativity/LorentzGroup.lean, WorldlineProperTime.lean, and OpticalMetricPPN.lean
    status: completed
  - id: s02-registry
    content: Wire SST.lean, register SST_T084 and SST_T085 in THEOREM_REGISTRY.json, write ledgers and Verification/test_extended_relativity.py
    status: completed
  - id: s02-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/VALIDATION, check off, ✅-rename, and commit
    status: completed
isProject: true
---

# Story 02 · Relativiteit & PPN (`SST_T084`, `SST_T085`)

## Deliverables

- `SST/Relativity/LorentzGroup.lean` (`SST_T084`): $O(1,3)$ / $SO^+(1,3)$, algemene 3D boost `boost3D`, Thomas–Wigner niet-commutativiteit, 4-snelheid $u^\mu u_\mu = -c^2$, operationele vortex-atoom-radarcoördinaten, `A009` preferred-frame-falsifier en monometriciteits-conforme invariantie.
- `SST/Relativity/WorldlineProperTime.lean` (`SST_T084`): eigentijdintegraal langs $C^1$-wereldlijnen, strikte tweelingongelijkheid, `SO⁺(1,3)`-invariantie en de Broglie wereldlijnfase-controle.
- `SST/Relativity/OpticalMetricPPN.lean` (`SST_T085`): `c_T² = c²/(1-c_13)` (`GW170817` `c_13 = 0`), Bernoulli–Swirl-Clock locking $\delta n_\gamma = -\delta p / (\rho_F c^2) + O(v^4/c^4)$, zwak-veld isotrope optische metriek met $\gamma_{\mathrm{PPN}}$, exacte lichtafbuiging $(1+\gamma_{\mathrm{PPN}})\frac{2GM}{c^2 b}$, exacte Shapiro-vertraging en Cassini PPN-falsifier ($\gamma_{\mathrm{PPN}}=0$ verworpen).
- `Integration/T084_LORENTZ_PROPER_TIME.md`, `Integration/T085_OPTICAL_METRIC_DEFLECTION_SHAPIRO.md`, `Verification/test_extended_relativity.py`.

## Checklist

- [x] Lean-modules `SST/Relativity/{LorentzGroup,WorldlineProperTime,OpticalMetricPPN}.lean` groen
- [x] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T084`, `SST_T085`), ledgers en `Verification/test_extended_relativity.py` bijgewerkt
- [x] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`VALIDATION.md` bijgewerkt, Story 02 afgevinkt, `✅`-hernoemd en gecommit

## Trace

- Certificaat: `.lake/certification/extended-story02-windows/CERTIFICATE.json` (`82` IDs, `2323` decls, `141` modules, `204/204` tests, `G0–G6 PASS`)
- Commit: *(volgende commit in git-log van Story 02)*
