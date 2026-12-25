---
name: Story 08 Particle Families (SST_T096-T097)
overview: Formalize torus-knot classification, exact Alexander polynomials Delta_{p,q}(t), Seifert genus, crossing number, Canon spinorial Z2 lepton self-linking ladder 2q+-1 (SST_T096), plus Canon M_0(T)=(m_e/4) L_tot transparency guard, explicit invariant kernel & SST-90 master-equation factorization, scale-free mass ratios & Koide/lepton-hierarchy falsifiers, and topological boundary-winding charge assignment with non-uniqueness guard (SST_T097).
todos:
  - id: s08-lean
    content: Implement SST/Particles/TorusKnotClassification.lean, MassSpectrumRatios.lean, and TopologicalChargeAssignment.lean
    status: pending
  - id: s08-registry
    content: Wire SST.lean, register SST_T096 and SST_T097 in THEOREM_REGISTRY.json, write ledgers and Verification/test_extended_particles.py
    status: pending
  - id: s08-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/ARCHITECTURE/VALIDATION, check off, ✅-rename Story 08 + archive completed Epic under ✅done/, and commit
    status: pending
isProject: true
---

# Story 08 · Deeltjesfamilies (`SST_T096`, `SST_T097`)

## Deliverables

- `SST/Particles/TorusKnotClassification.lean` (`SST_T096`): `TorusKnotType`, kruisingsgetal, vlechtindex, Seifert-genus, **exacte Alexander-polynomen $\Delta_{p,q}(t) \in \mathbb{Z}[t]$** met bewezen $(t^p-1)(t^q-1)\Delta_{p,q}(t) = (t^{pq}-1)(t-1)$ en determinanten (onderscheid `T(2,3)`, `T(2,5)`, `T(2,7)`, `T(3,4)`), plus **Canon Spinoriële $\mathbb{Z}_2$ Lepton-Ladder** (`eq:SL_torus_pq`, `eq:E_chi`, `eq:SL_phys_pq1`: $\chi\in\mathbb{Z} \Rightarrow 0$ vs $\chi\in 2\mathbb{Z}+1 \Rightarrow \pm 1$, $SL_{\mathrm{phys}}(T(2,q)) = 2q\pm 1$).
- `SST/Particles/MassSpectrumRatios.lean` (`SST_T097`): **Canon Transparency Guard** (`eq:M0_me_quarter_reduction`: $M_0(T) = \frac{m_e}{4}\mathcal{L}_{\mathrm{tot}}(T)$), expliciete kernel `eq:explicit_kernel` & `SST-90`-factorisatie, Euler-schaalvrije massaverhoudingen, Koide-algebra $Q \in [1/3, 1)$, en lepton-hiërarchie-falsifiers (`3:5:7` / `9:25:49` verworpen tegen $m_\mu/m_e$, $m_\tau/m_e$).
- `SST/Particles/TopologicalChargeAssignment.lean` (`SST_T097`): randwindings-ladingshomomorfismen $q_\partial$ (`tab:particle_candidate_mapping`), $C$-pariteit $q_\partial(\overline{K}) = -q_\partial(K)$, additiviteit, lepton- (`0, ±1`) en $\tfrac{1}{3}\mathbb{Z}$-sectoren, Canon-guard (lading $\neq$ ruwe Hopf-heliciteit) en niet-uniciteitsbewijs.
- `Integration/T096_TORUS_KNOT_CLASSIFICATION.md`, `Integration/T097_PARTICLE_MASS_CHARGE_SPECTRUM.md`, `Verification/test_extended_particles.py`.

## Checklist

- [ ] Lean-modules `SST/Particles/*.lean` groen
- [ ] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T096`, `SST_T097`), ledgers en `Verification/test_extended_particles.py` bijgewerkt
- [ ] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`ARCHITECTURE.md`/`VALIDATION.md` bijgewerkt, Story 08 afgevinkt, `✅`-hernoemd, hele Epic gearchiveerd onder `.cursor/plans/✅done/` en gecommit

## Trace

- Certificaat: *(in te vullen na G0–G6)*
- Commit: *(in te vullen na commit)*
