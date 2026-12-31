---
name: Milestone 01 Constructive Self-Consistent 3D Euler Equilibrium
overview: Constructive Euler equilibrium verification epic under Verification/ (no new SST_T IDs) covering T064 non-zero witnesses, Fraenkel-Norbury ring calibration, C_q multi-harmonic free-boundary tubes for T(2,3) (m=0,3,6), T(2,5), and T(3,4), 3D isovortical Lamb-gradient relaxation, time-evolution/RPO/Yang-strain audits, and full G0-G6 certification.
todos:
  - id: story01-witness-ring
    content: Execute Story 01 — T064 non-zero Lean witnesses, equilibrium contract, and Fraenkel-Norbury vortex-ring calibration gate
    status: completed
  - id: story02-free-boundary
    content: Execute Story 02 — C_q t-dependent multi-harmonic free-boundary tubes and solver for T(2,3) (m=0,3,6), T(2,5), and T(3,4)
    status: pending
  - id: story03-isovortical-relaxation
    content: Execute Story 03 — 3D isovortical Lamb-gradient relaxation and full Euler residual audit across ring and knots
    status: pending
  - id: story04-time-evolution-rpo
    content: Execute Story 04 — 3D Euler time evolution, RPO recurrence detection, Yang strain gate, and stability/observables handoff
    status: pending
  - id: story05-certify-handoff
    content: Execute Story 05 — Final G0-G6 certification, VALIDATION/ROADMAP/queue updates, and Go/No-Go report for Priorities 02-05
    status: pending
isProject: true
---

# Epic · Mijlpaal 01: Constructief, Zelfconsistent 3D Euler-Evenwicht

## Doel en epistemische grenzen

Dit epic richt zich op de eerste wetenschappelijke topprioriteit na de v0.3.4-reviews en de P1–P4-resultaten: het **constructief toetsen en nastreven van een zelfconsistent driedimensionaal incompressibel Euler-evenwicht** via vrije-randcorrectie, zelfconsistente vorticiteitsrelaxatie en een volledige 3D Euler-residutoets — **zonder** uitbreiding van het aantal theorem-families in `THEOREM_REGISTRY.json`.

### Bevestigde randvoorwaarden (eigenaarsbeslissingen 2026-12-25)

1. **Plaatsing:** Alle nieuwe Lean-modules, contracten, solvers en regressietests komen uitsluitend onder `Verification/`; bewijs-JSON's en rapporten onder `Integration/`. `SST/`, `SST.lean`, `THEOREM_REGISTRY.json`, `Releases/` en `.cursor/plans/epic_extended_sst_t082_t097/` blijven strikt onaangeroerd.
2. **Geen target-lekkage:** Alle berekeningen zijn zuiver dimensieloos ($\Gamma = 1$, $R_0 = 1$, $\rho = 1$). Er is geen gebruik van $m_e$, $\alpha$, $e$, $\hbar$ of $\rho_{\mathrm{core}}$.
3. **Uitgebreide kandidaatmatrix:**
   - **Kalibratiecontroles:** Periodieke 3D ABC-Beltrami-stroom en axissymmetrische Fraenkel–Norbury vortexring ($a/R_0 \in \{0.10, 0.20, 0.35\}$, constante $\omega_\phi/r$ én glad `expNegInvGlue`-profiel).
   - **Ruban `T(2,3)` ($C_3$-symmetrisch, `b = 77/500`, `aStar = 28077/800000`):** drie windingssectoren `m = 0` (`SL = -6`), `m = 3` (`SL = -3`, P3 energieverlagend) en `m = 6` (`SL = 0`, nul-linking/nul-heliciteitscontrole).
   - **Ruban `T(2,5)` ($C_5$-symmetrisch, `b = 77/500`, `aStar = 1/40`, Federer-reach $\ge 1/20$):** native sector `m = 0` (`SL = -10`).
   - **Torusknoop `T(3,4)` ($C_4$-symmetrisch, even $q = 4$, `b = 77/500`, `aStar = 1/50`):** native sector `m = 0` (`SL = -12`), voorzien van eigen normaalbuis-injectiviteits- en reach-certificaat vóór optimalisatie.
4. **Symmetrie- en profielscheiding:** Story 02 werkt binnen de cyclische $C_q$-symmetriesector met het gladde `expNegInvGlue`-profiel; Story 03/04 laat volledige 3D-interieurrelaxatie en symmetriebrekende modi vrij, bewaakt door de Yang volumetrische rekresolutiepoort (`Verification/volumetric_strain_gate.py`).
5. **Uitvoerings- en commitbeleid:**
   - **Pauze na setup** voor eigenaarsreview van dit epic en de 5 story-plannen.
   - Na startsein: Stories 01–05 **aaneengesloten** uitvoeren zonder tussenpauze.
   - **Na elke story:** gerichte Lean-build (`-DwarningAsError=true`), `leanchecker`-replay, `#print axioms` (uitsluitend `{propext, Classical.choice, Quot.sound}`), Python `unittest`, volledige `Verification/certify.py` `G0–G6 PASS`, plan-checkoffs, `✅`-hernoeming van het story-plan en een **lokale git-commit** (zonder `git push`).
   - **Pauzeer alleen bij echte blockers:** falende `G0–G6`-gate, onverwachte wijziging in `SST/`/`THEOREM_REGISTRY.json`, of falende `RING_BENCHMARK_GATE` in Story 01.

## Gecontroleerde baseline

- `HEAD`: `48aaebbc8f9c79f75faf3496c3d8f522cda46838`
- `THEOREM_REGISTRY.json`: `78` families, `2.226` declaraties (raw SHA-256 `0fb3460c982e0a68c0d7b9976c3a03d95ee6e155212132b182a3f73f27fbf937`, LF SHA-256 `637f758032cb880d23f6db9340daca4afa8c32df0c74678310aec288348a9c65`)
- Toolchain: `leanprover/lean4:v4.34.0-rc2`, Python `3.13.9`, NumPy `2.5.3`, SciPy `1.17.1`
- Basislijn-regressietests: `196/196 PASS`

## Terugkoppeling op `SST_T001–T081`

| Familie(s) | Aansluiting & epistemische grens |
|---|---|
| `T010`, `T015`, `T017–T018`, `T049`, `T056–T057`, `T061–T065` | Directe ankerreeks: `T064` relatieve drukexactheid, `T065` symmetrische-rek verscherping, `T049` Piola-divergentievrijheid, `T056`/`T057` algemene `(p, q)` linking & $C_q$-symmetrie. |
| `T036`, `T047`, `T053` | Hergebruik van tubulaire reach-certificaten en sector-symmetrie; `SST/` blijft ongewijzigd. |
| `T080` | Vooraf bevroren vier-uitkomstenbeslispoort (`CONVERGED_EQUILIBRIUM_CANDIDATE`, `RPO_OR_BREATHING_CANDIDATE`, `OBSTRUCTED_OR_SHEET_FORMATION`, `UNDECIDED_UNDER_RESOLVED`). |
| `T001–T008`, `T019–T035`, `T037–T045`, `T058–T060`, `T066–T079`, `T081` | Onaangeroerd; fysische observables (`D1–D9`, `G7–G9`) blijven strikt `BLOCKED`/`NOT_RUN`. |

## Stories en voortgang

| Story | Bestand | Status | Commit / Certificaat |
|---|---|---|---|
| Story 01 · `T064`-getuigen & Fraenkel–Norbury ring | [✅story01_witness_and_ring_benchmark.plan.md](✅story01_witness_and_ring_benchmark.plan.md) | `COMPLETED` | [Finale certificering](../../../.lake/certification/euler-story01-final/CERTIFICATE.json) · [Volumeaudit](../../../Integration/FRAENKEL_NORBURY_RING_VOLUME_AUDIT.md) |
| Story 02 · $C_q$ vrije-rand-buizen (`T(2,3)` `m=0,3,6`, `T(2,5)`, `T(3,4)`) | [story02_free_boundary_tube_solver.plan.md](story02_free_boundary_tube_solver.plan.md) | `PENDING` | — |
| Story 03 · 3D isovorticale Lamb-relaxatie & volledige Euler-residutoets | [story03_isovortical_lamb_relaxation.plan.md](story03_isovortical_lamb_relaxation.plan.md) | `PENDING` | — |
| Story 04 · 3D Euler tijdsevolutie, RPO-detectie & stabiliteitsbrug | [story04_time_evolution_rpo_stability.plan.md](story04_time_evolution_rpo_stability.plan.md) | `PENDING` | — |
| Story 05 · `G0–G6` eindcertificering, ledgers & Go/No-Go Prioriteit 02–05 | [story05_certify_docs_and_handoff.plan.md](story05_certify_docs_and_handoff.plan.md) | `PENDING` | — |

- [x] ✅ Story 01 · Niet-triviale `T064` Lean-getuigen & Fraenkel–Norbury vortexring-kalibratie
- [ ] Story 02 · $C_q$-symmetrische $t$-afhankelijke vrije-rand-buizen voor `T(2,3)` (`m = 0, 3, 6`), `T(2,5)` en `T(3,4)`
- [ ] Story 03 · 3D isovorticale Lamb-gradiëntrelaxatie & volledige Euler-residutoets
- [ ] Story 04 · 3D Euler tijdsevolutie-audit, RPO-detectie, Yang-rekpoort & stabiliteits-/overdrachtsbrug
- [ ] Story 05 · Eindcertificering `G0–G6`, bijwerken van `VALIDATION.md`/`ROADMAP.md`/queue & Go/No-Go Prioriteiten 02–05

## Trace

- Setup afgerond op baseline `48aaebbc8f9c79f75faf3496c3d8f522cda46838`; gepauzeerd voor eigenaarsreview vóór start van Story 01.
- Story 01 afgerond: contract, Lean-getuigen, ringbenchmark/volume/Protas-vervolgtoets, finale `G0–G6` certificaat `.lake/certification/euler-story01-final/CERTIFICATE.json`. Plan hernoemd naar `✅story01_witness_and_ring_benchmark.plan.md`. Commit `3318e562`.
