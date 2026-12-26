---
name: Story 05 Geometric Phase and Toroidal Eigenmodes (SST_T090-T091)
overview: Formalize U(1) Berry connection/curvature/holonomy, Canon material swirl-tonic holonomy & no-gauge-redundancy guard, Maurer-Cartan & 6!=12 gauge-dimension guard, exact spin-1/2 Bloch-sphere solid-angle Berry phase (SST_T090), plus Bishop-frame holonomy invariance, toroidal T^2/T(p,q) eigenmodes, geometric-phase spectrum shift, and Canon cubic zeta(3) spectral sum (SST_T091).
todos:
  - id: s05-lean
    content: Implement SST/GeometricPhase/BerryHolonomy.lean, SpinHalfBerryPhase.lean, and ToroidalEigenmodes.lean
    status: completed
  - id: s05-registry
    content: Wire SST.lean, register SST_T090 and SST_T091 in THEOREM_REGISTRY.json, write ledgers and Verification/test_extended_geometric_phase.py
    status: completed
  - id: s05-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/VALIDATION, check off, ✅-rename, and commit
    status: completed
isProject: true
---

# Story 05 · Geometrische fase & Toroïdale eigenmodi (`SST_T090`, `SST_T091`)

## Deliverables

- `SST/GeometricPhase/BerryHolonomy.lean` (`SST_T090`): Abelse $U(1)$ Berry-connectie, ijkinvariantie mod $2\pi$ van gesloten-lus holonomie, Berry-kromming & rechthoekige Stokes (`T012`), Canon `eq:material_swirl_tonic_holonomy` + No-Gauge-Redundancy Guard (`eq:material_swirl_tonic_nogauge`), en Canon Maurer–Cartan + `6 ≠ 12` gauge-dimensieguard (`eq:canon_gauge_dimension_guard`).
- `SST/GeometricPhase/SpinHalfBerryPhase.lean` (`SST_T090`): Bloch-bol eigenstate-secties van `T076` `pauliVec`, exacte ruimtehoekstelling $\gamma_\pm(\theta_0) = \mp\tfrac{1}{2}\Omega_{\mathrm{solid}}(\theta_0)$, en evenaar-specialisatie $e^{i\gamma_\pm} = -1$ (`T075`).
- `SST/GeometricPhase/ToroidalEigenmodes.lean` (`SST_T091`): Bishop-frame holonomie-ijkinvariantie (`A030` G2 + `T036`/`T047`/`T054`), toroïdale $T^2$ Fourier-eigenbasis & Laplace–Beltrami-spectrum, $C_q$-splitsing (`T057`), Berry-fase-eigenwaardieverschuiving, Canon kubische $\zeta(3)$-spectraalsom (`eq:dispersion`, `eq:zeta3_result`) en `E012` deelruimte-overlap.
- `Integration/T090_BERRY_HOLONOMY.md`, `Integration/T091_TOROIDAL_EIGENMODES.md`, `Verification/test_extended_geometric_phase.py`.

## Checklist

- [x] Lean-modules `SST/GeometricPhase/*.lean` groen
- [x] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T090`, `SST_T091`), ledgers en `Verification/test_extended_geometric_phase.py` bijgewerkt
- [x] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`VALIDATION.md` bijgewerkt, Story 05 afgevinkt, `✅`-hernoemd en gecommit

## Trace

- Certificaat: `.lake/certification/extended-story05-windows/CERTIFICATE.json` (G0–G6 PASS, 88 families, 2442 declaraties, 150 modules, 215/215 Python-tests)
- Commit: `git log -1 --format=%h -- Integration/T090_BERRY_HOLONOMY.md`
