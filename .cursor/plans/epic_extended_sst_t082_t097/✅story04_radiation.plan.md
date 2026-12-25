---
name: Story 04 Radiation and Stress-Energy-Momentum (SST_T088-T089)
overview: Formalize Canon transverse radiation Lagrangian L_rad, normalization no-go theorem, 3D wave/Klein-Gordon excitations, dispersion regimes (luminal, A044 GRB IR, Kelvin bending obstruction), finite-speed energy cone (SST_T088), plus symmetric wave T^{mu nu}, full Maxwell stress tensor, local EM momentum balance, and radiation pressure (SST_T089).
todos:
  - id: s04-lean
    content: Implement SST/Radiation/WavePropagation.lean, DispersionCausalCone.lean, and StressEnergyMomentum.lean
    status: completed
  - id: s04-registry
    content: Wire SST.lean, register SST_T088 and SST_T089 in THEOREM_REGISTRY.json, write ledgers and Verification/test_extended_radiation.py
    status: completed
  - id: s04-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/VALIDATION, check off, ✅-rename, and commit
    status: completed
isProject: true
---

# Story 04 · Straling & Energie-Impulstransport (`SST_T088`, `SST_T089`)

## Deliverables

- `SST/Radiation/WavePropagation.lean` (`SST_T088`): `L_rad` (`eq:rad_lagrangian`), `c_γ² = K_γ/ρ_eff`, 3D golf- en Klein–Gordon-PDE, exacte vlakke en sferische golven, **Canon Normalization No-Go Theorem** (`eq:rad_normalization_invariance_v0832`) en Material–Link Sector Separation (`eq:material_swirl_tonic_link_guard`).
- `SST/Radiation/DispersionCausalCone.lean` (`SST_T088`): algemene dispersie $\omega(k)$, fase-/groepssnelheid, GRB `A044` $\delta(E)=1-v_g/c$-falsifier vs. Kelvin-buigingsgolf-obstructie, en **energie-kegel eindige voortplantingssnelheid**.
- `SST/Radiation/StressEnergyMomentum.lean` (`SST_T089`): symmetrische golf-$T^{\mu\nu}$ ($\partial_\mu T^{\mu\nu} = 0$, dominante energievoorwaarde), Maxwell-spanningstensor $\sigma_{ij}$, lokale 3D EM-impulsbalans direct uit `T073` `MaxwellFieldsOn`, doos-impulsbehoud en stralingsdruk ($u_{\mathrm{EM}}$, $u_{\mathrm{EM}}/3$).
- `Integration/T088_RADIATION_WAVE_DISPERSION.md`, `Integration/T089_STRESS_ENERGY_MOMENTUM.md`, `Verification/test_extended_radiation.py`.

## Checklist

- [x] Lean-modules `SST/Radiation/*.lean` groen
- [x] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T088`, `SST_T089`), ledgers en `Verification/test_extended_radiation.py` bijgewerkt
- [x] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`VALIDATION.md` bijgewerkt, Story 04 afgevinkt, `✅`-hernoemd en gecommit

## Trace

- Certificaat: `.lake/certification/extended-story04-windows/CERTIFICATE.json` (`86` IDs, `2388` decls, `147` modules, `212/212` tests, `G0–G6 PASS`, `G7–G9 NOT_RUN`)
- Commit: *(volgt direct na ✅-hernoeming)*
