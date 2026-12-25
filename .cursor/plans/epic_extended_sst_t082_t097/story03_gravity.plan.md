---
name: Story 03 Gravity and WEP (SST_T086-T087)
overview: Formalize swirl-density/clock-gradient Poisson gravity, Newton shell theorem, SST-73 no-monopole/no-dipole & pressure-equivalence theorem, triadic gravity-response separation, weak-field Newtonian action limit (SST_T086), plus UFF/WEP, T069 K-ratio Eotvos MICROSCOPE falsifier, and G_swirl / tan^2 phi_G = 1 anti-circularity audit (SST_T087).
todos:
  - id: s03-lean
    content: Implement SST/Gravity/SwirlGradientPotential.lean, NewtonianLimit.lean, and EquivalencePrinciple.lean
    status: pending
  - id: s03-registry
    content: Wire SST.lean, register SST_T086 and SST_T087 in THEOREM_REGISTRY.json, write ledgers and Verification/test_extended_gravity.py
    status: pending
  - id: s03-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/VALIDATION, check off, ✅-rename, and commit
    status: pending
isProject: true
---

# Story 03 · Zwaartekracht & UFF/WEP (`SST_T086`, `SST_T087`)

## Deliverables

- `SST/Gravity/SwirlGradientPotential.lean` (`SST_T086`): klok-/swirldichtheidsgradiënt naar Poisson-vergelijking (`eq:poisson_clock`, `eq:canonical_weak_gravity_closure`), Newtons schillenstelling (`T015`/`T072`), **SST-73 Pressure-Equivalence Lemma & No-Monopole/No-Dipole Theorem** (`Q_0 = 0`, `Q_k = 0`, `Φ_tr = -λ(p - p_∞) = O(r⁻³)`), Triadic Gravity-Response Separation (`R_plume ≠ R_γ ≠ R_Π`) + `δp ≠ δρ_E` guard.
- `SST/Gravity/NewtonianLimit.lean` (`SST_T086`): lage-snelheid / zwak-veld-ontwikkeling van $L_{\mathrm{opt}}$ (`T085`) met gecertificeerde PN-resttermgrens en Newtoniaanse bewegingsvergelijking $\ddot{x} = -\nabla\Phi$ + energiebehoud.
- `SST/Gravity/EquivalencePrinciple.lean` (`SST_T087`): UFF/WEP ($M_G = M_I$), Eötvös-parameter $\eta(A,B)$ uit `T069` $K_A, K_B$ + MICROSCOPE-falsifier, Canon `G_swirl` & $\tan^2\phi_G = 1$ anti-circulariteit (`eq:canonical_gswirl_compton_reduction`), en Archimedes/Euler-druk-obstructie.
- `Integration/T086_SWIRL_GRAVITY_NEWTONIAN.md`, `Integration/T087_EQUIVALENCE_PRINCIPLE_GRAVITY_AUDIT.md`, `Verification/test_extended_gravity.py`.

## Checklist

- [ ] Lean-modules `SST/Gravity/*.lean` groen
- [ ] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T086`, `SST_T087`), ledgers en `Verification/test_extended_gravity.py` bijgewerkt
- [ ] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`VALIDATION.md` bijgewerkt, Story 03 afgevinkt, `✅`-hernoemd en gecommit

## Trace

- Certificaat: *(in te vullen na G0–G6)*
- Commit: *(in te vullen na commit)*
