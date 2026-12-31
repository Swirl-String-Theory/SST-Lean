# Implementatieplan · Mijlpaal 01: Constructief, Zelfconsistent 3D Euler-Evenwicht (Goedgekeurd & Bijgewerkt)

## Bevestigde eigenaarsbeslissingen

1. **Plaatsing & registry:** Alle nieuwe Lean-modules komen onder `Verification/`. `SST/`, `SST.lean`, `THEOREM_REGISTRY.json` (`78` families, `2.226` declaraties, raw SHA-256 `0fb3460c982e0a68c0d7b9976c3a03d95ee6e155212132b182a3f73f27fbf937`) en `Releases/` blijven ongewijzigd.
2. **Uitgebreide kandidaat-scope:**
   - **Kalibratiecontrole:** Axissymmetrische Fraenkel–Norbury vortexring ($a/R_0 \in \{0.10, 0.20, 0.35\}$, zowel constante $\omega_\phi/r$ als glad `expNegInvGlue`-profiel) + periodieke 3D ABC-Beltrami-controle.
   - **Ruban `T(2,3)` ($p=2, q=3$, $C_3$-symmetrisch):** drie windingssectoren `m = 0` (`SL = -6`), `m = 3` (`SL = -3`, P3 energieverlagend) en `m = 6` (`SL = 0`, nul-linking/nul-heliciteitscontrole).
   - **Vergelijkende hogere torusknopen:** **`T(2,5)`** (cinquefoil, $C_5$-symmetrisch, `SL_native = -10`, `aStar = 1/40`, gecertificeerde Federer-reach $\ge 1/20$) en **`T(3,4)`** ($C_4$-symmetrisch, even $q = 4$, `SL_native = -12`, `aStar = 1/50`, met afzonderlijke normaalbuis-injectiviteits- en reach-certificering vóór optimalisatie).
3. **Symmetrie- en profielscheiding:** Story 02 werkt binnen de cyclische symmetrie-sector $C_q$ met het gladde `expNegInvGlue`-profiel; Story 03 en 04 laten volledige 3D-interieurrelaxatie en symmetriebrekende modi vrij, bewaakt door de Yang volumetrische rekresolutiepoort (`UNDECIDED_UNDER_RESOLVED` bij CPU-resolutiegrenzen).
4. **Uitvoerings- en git-modus:** **Pauze na setup** (na aanmaak van het persistente epic + 5 story-plannen onder `.cursor/plans/epic_constructive_euler_equilibrium/`). Na jouw startsein worden Stories 01–05 **aaneengesloten** uitgevoerd met volledige `G0–G6`-certificering, plan-checkoffs, `✅`-hernoeming en een **lokale git-commit na elke story** (zonder `git push`).

## Persistente planstructuur (setup)

- [epic.plan.md](file:///c:/workspace/projects/SST-Lean/.cursor/plans/epic_constructive_euler_equilibrium/epic.plan.md)
- [✅story01_witness_and_ring_benchmark.plan.md](✅story01_witness_and_ring_benchmark.plan.md)
- [story02_free_boundary_tube_solver.plan.md](file:///c:/workspace/projects/SST-Lean/.cursor/plans/epic_constructive_euler_equilibrium/story02_free_boundary_tube_solver.plan.md)
- [story03_isovortical_lamb_relaxation.plan.md](file:///c:/workspace/projects/SST-Lean/.cursor/plans/epic_constructive_euler_equilibrium/story03_isovortical_lamb_relaxation.plan.md)
- [story04_time_evolution_rpo_stability.plan.md](file:///c:/workspace/projects/SST-Lean/.cursor/plans/epic_constructive_euler_equilibrium/story04_time_evolution_rpo_stability.plan.md)
- [story05_certify_docs_and_handoff.plan.md](file:///c:/workspace/projects/SST-Lean/.cursor/plans/epic_constructive_euler_equilibrium/story05_certify_docs_and_handoff.plan.md)

```mermaid
flowchart TD
  S0["Setup: Epic + 5 Story-plannen & baseline-test (PAUZE)"] --> S1["Story 01: T064 Lean-getuigen & Fraenkel-Norbury ring-benchmark + commit"]
  S1 --> G1{"RING_BENCHMARK_GATE PASS?"}
  G1 -->|Ja| S2["Story 02: C_q vrije-rand-buizen voor T(2,3) m=0,3,6 + T(2,5) + T(3,4) + commit"]
  S2 --> S3["Story 03: 3D isovorticale Lamb-relaxatie & volledige Euler-residutoets + commit"]
  S3 --> S4["Story 04: 3D Euler tijdsevolutie, RPO-detectie, Yang-rekpoort & Krein-koppeling + commit"]
  S4 --> S5["Story 05: G0-G6 eindcertificering, VALIDATION/ROADMAP & Go/No-Go Prioriteit 02-05 + commit"]
```

## Baseline

- `HEAD`: `48aaebbc8f9c79f75faf3496c3d8f522cda46838`
- `THEOREM_REGISTRY.json`: `78` families, `2.226` declaraties (`0fb3460c982e0a68c0d7b9976c3a03d95ee6e155212132b182a3f73f27fbf937`)
- Toolchain: `leanprover/lean4:v4.34.0-rc2`, Python `3.13.9`, NumPy `2.5.3`, SciPy `1.17.1`
- Onaangeroerde parallelle epics: `.cursor/plans/epic_extended_sst_t082_t097/` blijft volledig met rust gelaten.
