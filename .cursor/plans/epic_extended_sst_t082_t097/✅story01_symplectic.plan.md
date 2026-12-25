---
name: Story 01 Symplectic Structure (SST_T082-T083)
overview: Formalize canonical symplectic/Poisson algebra, Noether theorem, Canon action-phase mass-shell Hamiltonian, Kirchhoff point-vortex Hamiltonian (SST_T082), and production 3D continuum KKS Lie-Poisson vortex reduction with helicity Casimir invariance (SST_T083).
todos:
  - id: s01-lean
    content: Implement SST/Symplectic/CanonicalPoisson.lean, PointVortexHamiltonian.lean, and VortexLiePoisson.lean
    status: completed
  - id: s01-registry
    content: Wire SST.lean, register SST_T082 and SST_T083 in THEOREM_REGISTRY.json, write Integration ledgers and Verification/test_extended_symplectic.py
    status: completed
  - id: s01-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/VALIDATION, check off, ✅-rename, and commit
    status: completed
isProject: true
---

# Story 01 · Symplectische structuur (`SST_T082`, `SST_T083`)

## Deliverables

- `SST/Symplectic/CanonicalPoisson.lean` (`SST_T082`): $J_{2n}$, $Sp(2n,\mathbb{R})$, canonieke Poisson-haak (antisymmetrie, Leibniz, Jacobi), Hamiltoniaanse stroming, Noether-stelling, Canon action–phase mass-shell $H(P,I,q) = \sqrt{P^2c^2 + E_0^2(I,q)}$ (fixed-$P$ guard + Hessian-signatuurbehoud `eq:action_phase_mass_shell_hamiltonian`, `eq:action_phase_shape_extremum_equivalence`).
- `SST/Symplectic/PointVortexHamiltonian.lean` (`SST_T082`): Kirchhoff–Routh 2D puntvortex-Hamiltoniaan, gewogen Poisson-haak $\{f,g\}_\Gamma$, behoud van $H, Q, P, L$, centrale extensie $\{Q,P\}_\Gamma = \sum\Gamma_i$, `D4`-obstructie ($\hbar$ ongeselecteerd) en 7-component `SIDimension`.
- `SST/Symplectic/VortexLiePoisson.lean` (`SST_T083`): productie-promotie van 3D continuüm KKS-symplectische reductie (Lie-haak + Jacobi, KKS 2-vorm, `tangentKernel`, niet-gedegenereerde quotiëntvorm, Cartan `dΩ=0`, impulsbehoud `P_hd`/`J_hd`, relatieve evenwichten ↔ KKS-stationariteit), **Helicity Casimir Theorem** (`T010`), en `eq:chronos_kelvin_basic`/`clock` + `A004_EulerGen` evidence-plafond.
- `Integration/T082_SYMPLECTIC_POISSON.md`, `Integration/T083_VORTEX_LIE_POISSON_KKS.md`, `Verification/test_extended_symplectic.py`.

## Checklist

- [x] Lean-modules `SST/Symplectic/*.lean` bouwen zonder waarschuwingen en zonder `sorry`
- [x] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T082`, `SST_T083`), ledgers en `Verification/test_extended_symplectic.py` bijgewerkt
- [x] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`VALIDATION.md` bijgewerkt, Story 01 afgevinkt, `✅`-hernoemd en gecommit

## Trace

- Certificaat: `.lake/certification/extended-story01-windows/CERTIFICATE.json` (`G0–G6 PASS`, `80` IDs, `2280` decls, `138` modules, `200/200` Python-tests)
- Commit: *(volgt direct in Story 01 commit; bijgehouden in `epic.plan.md`)*
