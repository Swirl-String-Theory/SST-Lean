---
name: Vortex stability and geometry preprints Dec 2026
overview: Four independent December-2026 preprint analyses with bounded Lean proofs, dual-layer numerical benchmarks, and falsification gates inside SST-Lean (starting with Lee's viscous q-vortex Kelvin-mode gate before any Ruban-Floquet sweep).
todos:
  - id: story01-lee
    content: Execute Story 01 — Lee viscous q-vortex benchmark (radial + 3D FFT) and pre-Floquet Kelvin gate
    status: completed
  - id: story02-uyar
    content: Execute Story 02 — Uyar separate normal-tube injectivity certificates for Ruban T(2,3) and T(2,5)
    status: completed
  - id: story03-krein
    content: Execute Story 03 — Araya Day & Beenakker Hamiltonian Krein-signature and Floquet stability gate
    status: completed
  - id: story04-yang
    content: Execute Story 04 — Yang volumetric maximum-strain resolution gate and T065 strain sharpening
    status: completed
isProject: true
---

# Epic · Vier december-2026 vortex-preprints in SST-Lean

## Doel en reikwijdte

Dit epic werkt vier december-2026 preprints (Lee, Uyar, Araya Day & Beenakker, Yang) uit tot kernel-geverifieerde Lean-modules, zelfstandige FP64 Python-benchmarks/verifiers en regressietests **volledig binnen `SST-Lean`** (`Verification/`, `Integration/`), met `SST-Workbench` (`A047 v0.5.4`, `A075 v0.2.11–v0.2.15.2`, `A085 v0.2.1`, `A031 v0.2.0`, `A003 v0.1.1`) en `SST_CANON-v0.8.36` strikt read-only als bron. Geen nieuwe `SST_T…`-ID's worden gealloceerd in `THEOREM_REGISTRY.json`.

**Verplichte eerste stap:** Story 01 (Lee) kwalificeert de Kelvin-mode-identificatie op het rechte, viskeuze $q$-vortex-referentiegeval vóór een nieuwe Ruban-Floquet-sweep.

## Gecontroleerde baseline

- `HEAD`: `1c8d65bfb70db833f683f70892603c6b6aae727e` (schone werkboom met `T078–T080` gecommit).
- `THEOREM_REGISTRY.json` SHA-256: `0fb3460c982e0a68c0d7b9976c3a03d95ee6e155212132b182a3f73f27fbf937`.
- Toolchain: `leanprover/lean4:v4.34.0-rc2`, Python `3.13.9`, NumPy `2.5.3`, SciPy `1.17.1`.

## Gepinde bronnen

| Story | Preprint | PDF SHA-256 |
|---|---|---|
| Story 01 | Lee, arXiv:2612.33115v1 (20 dec 2026) | `8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88` |
| Story 02 | Uyar, aliuyar.dev/math/diao-linear-ropelength (20 dec 2026) | `2606dccc60214cff7fa8c6260e88abc906ac6a986291a84625c537870c201951` |
| Story 03 | Araya Day & Beenakker, arXiv:2612.36945v1 (22 dec 2026) | `48dc5ec579c8f4ea53cdcdb53604bd14bef5ad4cd3d81b9d87b07b13924c3fe5` |
| Story 04 | Yang, arXiv:2612.32830v1 (20 dec 2026) | `07915cdead9308af9254098e2cad234d35c405bd0650007f8a6d4ec83cc5d038` |

## Terugkoppeling op `SST_T001–T081`

| Familie(s) | Relevantie en grens |
|---|---|
| `T009`, `T015`, `T017–T018` | Hergebruikte Euler-energie, heliciteit en circulatie als referentie. |
| `T036`, `T047`, `T049`, `T056` | Story 02 voegt globale Federer-reach voor `T(2,5)` en afzonderlijke seed-certificaten met overlap-verwerping toe zonder wijziging in `SST/`. |
| `T061–T065` | Primaire ankerreeks: Story 03 koppelt aan KKS-reductie (`EulerImpulseReduction.lean`); Story 04 verscherpt `T065` (`VortexStability.lean`) naar symmetrische rek. |
| `T080` | Alle vier verwerpings- en onbeslistgates versterken het falsificatiepatroon van `T080`. |
| `T001–T008`, `T019–T035`, `T037–T045`, `T058–T060`, `T066–T079`, `T081` | Onaangeraakt; geen onafhankelijke elektronschalen, lading, spin-½, magnetisch moment of relativistische sluiting. |

## Stories en voortgang

| Story | Bestand | Status | Certificaat |
|---|---|---|---|
| Story 01 · Lee (EERSTE STAP) | [✅story01_lee_viscous_q_vortex.plan.md](✅story01_lee_viscous_q_vortex.plan.md) | `COMPLETE` | `.lake/certification/dec2026-story01-lee-windows/CERTIFICATE.json` |
| Story 02 · Uyar | [✅story02_uyar_normal_tube_certificates.plan.md](✅story02_uyar_normal_tube_certificates.plan.md) | `COMPLETE` | `.lake/certification/dec2026-story02-uyar-windows/CERTIFICATE.json` |
| Story 03 · Araya Day & Beenakker | [✅story03_araya_day_beenakker_krein_floquet.plan.md](✅story03_araya_day_beenakker_krein_floquet.plan.md) | `COMPLETE` | `.lake/certification/dec2026-story03-krein-windows/CERTIFICATE.json` |
| Story 04 · Yang | [✅story04_yang_volumetric_strain_gate.plan.md](✅story04_yang_volumetric_strain_gate.plan.md) | `COMPLETE` | `.lake/certification/dec2026-story04-yang-windows/CERTIFICATE.json` |

- [x] Story 01 · Lee viskeuze $q$-vortex benchmark & pre-Floquet Kelvin-gate
- [x] Story 02 · Uyar afzonderlijke normaalbuis-certificaten voor `T(2,3)` en `T(2,5)`
- [x] Story 03 · Araya Day & Beenakker Hamiltoniaanse Krein-signatuur & Floquet-tracker
- [x] Story 04 · Yang volumetrische maximale-rek resolutiegate & `T065` verscherping

## Verificatie en trace

- **Story 01 (Lee):** `Verification/LeeSwirlingVortexBenchmark.lean` (`-DwarningAsError=true` PASS, clean axioms); `Integration/LeeQ_Vortex_Benchmark_Evidence.json` (`pre_floquet_kelvin_gate=PASS`, 14/14 checks PASS); `certify.py` G0–G6 PASS (`182/182` Python tests, `.lake/certification/dec2026-story01-lee-windows/CERTIFICATE.json`); `VALIDATION.md` bijgewerkt.
- **Story 02 (Uyar):** `Verification/RubanCinquefoilTubularCertificate.lean` (`-DwarningAsError=true` PASS, clean axioms, `T25_reach_ge_certifiedRadius` op `1/20` + exact `reach ≤ 77/500` & `σ=0.42` overlap-verwerping op `T(2,3)` en `T(2,5)`); `Integration/RubanTrefoilTubeCertificate.json` en `Integration/RubanCinquefoilTubeCertificate.json` gegenereerd; `certify.py` G0–G6 PASS (`186/186` Python tests, `.lake/certification/dec2026-story02-uyar-windows/CERTIFICATE.json`); `VALIDATION.md` bijgewerkt. `UYAR_REBUILD = NOT_RUN`.
- **Story 03 (Araya Day & Beenakker):** `Verification/HamiltonianKreinStability.lean` (`-DwarningAsError=true` PASS, clean axioms); `Integration/KreinFloquetTracker_Evidence.json` (`tracker_qualification_gate=PASS`, 5/5 checks PASS, gekoppeld aan Story 01 Lee PASS); `certify.py` G0–G6 PASS (`191/191` Python tests, `.lake/certification/dec2026-story03-krein-windows/CERTIFICATE.json`); `VALIDATION.md` bijgewerkt.
- **Story 04 (Yang):** `Verification/StrainResolutionGate.lean` (`-DwarningAsError=true` PASS, clean axioms; `T065` symmetric-strain sharpening + Yang origin counterexample + Riccati + formal undecided gate); `Integration/VolumetricRubanStrainGate_Evidence.json` (`strain_resolution_gate_qualification=PASS`, 6/6 checks PASS); `certify.py` G0–G6 PASS (`196/196` Python tests, `.lake/certification/dec2026-story04-yang-windows/CERTIFICATE.json`); `VALIDATION.md` bijgewerkt.

## Epic status

**COMPLETE.** Alle vier stories gecertificeerd (G0–G6 PASS). G7–G9 blijven `NOT_RUN`.
