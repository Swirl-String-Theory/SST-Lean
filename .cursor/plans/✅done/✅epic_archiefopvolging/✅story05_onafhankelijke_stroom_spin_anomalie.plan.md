---
name: Onafhankelijke stroom spin anomalie
overview: Toets de resterende fysische voorwaarden uit RC10 S6-S8 en P6 op één onafhankelijk genormaliseerde toestand.
todos:
  - id: same-state-current
    content: Leid de stroom en de koppeling tussen mechanisch en hydrodynamisch impulsmoment onafhankelijk af
    status: completed
  - id: spin-action
    content: Leg de fysieke rotatieactie en haar onafhankelijke kwantisatie vast
    status: completed
  - id: anomalous-coefficient
    content: Leid de T059-geometrie-expansie onafhankelijk af en toets haar aan het geregistreerde venster
    status: completed
isProject: true
---

# Story 05 · Onafhankelijke stroom, spin en anomalie

[Epic](✅epic.plan.md) · [Afgeronde P6-audit](../✅story06_independent_em_anomaly.plan.md) · [RC10 S6](../✅epic_rc10_electron_closure_proof/✅story06_current_moment_g_factor.plan.md) · [RC10 S8](../✅epic_rc10_electron_closure_proof/✅story08_geometric_alpha_anomaly.plan.md)

- [x] Begin de fysieke vergelijking zodra er een drukadmissibele toestand en onafhankelijke massa-, ladings- en momentnormalisaties zijn. Leid de constitutieve stroom, testgenerator en amplitude af. Controleer de volledige T058-vectorvoorwaarde en de driftprojectie uit de Biot–Savart-paring.
- [x] Gebruik de reductie uit Story 04 om een fysieke rotatieactie en onafhankelijk genormaliseerde kwantisatie te specificeren. Leg een afzonderlijke bewijsverplichting vast voor een spinoriale transformatiewet en voor uitwisselingsstatistiek.
- [x] Leid de relevante geometriecoëfficiënten af met vooraf vastgelegde invoer. Toets de scalaire T059-route aan het reeds vastgelegde QED-venster. Voer de gezamenlijke fysieke vergelijking pas uit met onzekerheidsbudgetten voor dezelfde toestand.

De exacte T058- en T059-toetsen uit P6 zijn het uitgangspunt. De gezamenlijke fysieke uitkomst blijft voorlopig afhankelijk van Stories 02 en 04 en de onafhankelijke inputroutes. [P6-protocol](../../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#6-story-p6--same-state-current-test-and-independent-anomaly-protocol)

## Trace

- **Lean-module:** [Verification/SameStateEmSpinAnomaly.lean](../../../../Verification/SameStateEmSpinAnomaly.lean) (1,531 regels; LF/raw SHA-256 `d343d7cda5470b80a1c2cad063c4167491b30fce41a6b9bcac52793fcbdb385d`): `lean -DwarningAsError=true` `PASS`, `leanchecker Verification.SameStateEmSpinAnomaly --verbose` `PASS`, 47/47 publieke declaraties uitsluitend `[propext, Classical.choice, Quot.sound]`.
- **Bewijsrapport:** [Integration/STORY05_SAME_STATE_EM_SPIN_ANOMALY.md](../../../../Integration/STORY05_SAME_STATE_EM_SPIN_ANOMALY.md)
- **Certificatie (`G0–G6`):** `PASS` ([CERTIFICATE.json](../../../../.lake/certification/story05-same-state-em-spin-anomaly/CERTIFICATE.json), 64 ID's, 1,900 declaraties, 121 kernelmodules, 170/170 tests; `Releases/` ongewijzigd; `G7–G9`, Linux, fysieke `a_e`/gezamenlijke sluiting en EulerBridge `NOT_RUN`).
- **Open fysische poorten:** bestaan van een drukadmissibel relatieve-evenwicht (`OPEN`), onafhankelijke `ρ`/`m_e`/`Q`/`α`/`ħ` en constitutieve keuze van `(η, κ)` (`UNRESOLVED`), fysieke `SpinorialLiftObligation` & `ExchangeStatisticsObligation` (`UNRESOLVED`), en gezamenlijke Fan et al. (2023)-vergelijking (`NOT_RUN`).
