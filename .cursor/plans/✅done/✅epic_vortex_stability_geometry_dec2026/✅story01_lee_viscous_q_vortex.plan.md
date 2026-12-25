---
name: S01 Lee viscous q-vortex Kelvin benchmark
overview: Benchmark Kelvin-mode identification on Lee's straight viscous swirling q-vortex (radial spectral collocation + 3D periodic A047-compatible linearized NS) with Lean contract and pre-Floquet gate before any new Ruban-Floquet sweep.
todos:
  - id: contract-and-lean
    content: Write LeeSwirlingVortexContract.md and prove analytical/table/gate theorems in LeeSwirlingVortexBenchmark.lean
    status: completed
  - id: dual-layer-solver
    content: Implement two-layer FP64 benchmark (radial q-vortex spectral collocation + 3D periodic A047-FFT linearized NS) and unit tests
    status: completed
  - id: verify-and-certify
    content: Run Lean build, axiom audit, benchmark evidence generation, Python tests, VALIDATION.md update, and G0-G6 certification
    status: completed
isProject: true
---

# Story 01 · Lee — Viskeuze $q$-vortex benchmark & pre-Floquet Kelvin-mode-gate

[Epic](✅epic.plan.md) · [Sangjoon Lee, arXiv:2612.33115v1](https://arxiv.org/abs/2612.33115)

PDF SHA-256: `8cd13e850c35349b3007a1052dc3b6ff74f54788fc0df008446d0049543bbc88`.

## Scope en epistemische grens

- Toetst de Kelvin-mode-identificatie op Lee's rechte, viskeuze $q$-vortex (Lamb–Oseen $(1, 1.0, \infty)$ en Batchelor $(2, 3.0, 4.0)$) vóór een nieuwe Ruban-Floquet-sweep.
- Onderscheidt drie spectrale verschijnselen: discrete Kelvin-golven ($\sigma^\nu_d$, $O(\mathrm{Re}^{-1})$ demping met $O(\mathrm{Re}^{-2})$ restterm, rooster- en $L$/domein-invariant), twee kritische-laagtakken ($\sigma^\nu_{c,\pm}$, $O(|\Phi'_c|^{2/3}\mathrm{Re}^{-1/3})$ splitsing via geregulariseerde $2\times 2$ seculaire bifurcatie), en voorbijgaande pseudomodes ($\sigma^\nu_p$, $O(\mathrm{Re}^{-1/4})$ golfpakketten met $\sigma_{\min} \ll 1$ maar geen 2D-gebied van exacte eigenwaarden).
- **Niet-overdrachtsregel:** viskeuze schaalwetten ($\mathrm{Re}^{-1}$, $\mathrm{Re}^{-1/3}$, $\mathrm{Re}^{-1/4}$) worden niet overgenomen als voorspelling voor inviscide Ruban-knopen.

## Werk en acceptatie

- [x] Schrijf [Verification/LeeSwirlingVortexContract.md](../../../../Verification/LeeSwirlingVortexContract.md) met gepinde vergelijkingen, Tabellen 1–5 en de pre-Floquet toelatingsgate.
- [x] Formaliseer en verifieer [Verification/LeeSwirlingVortexBenchmark.lean](../../../../Verification/LeeSwirlingVortexBenchmark.lean) ($q$-vortex identiteiten, Reynolds–Orr halfvlak-uitsluiting, $2\times 2$ seculaire bifurcatie, schaalwetscheiding, Tabel 1–5 controles, formele mode-identificatiegate en niet-overdrachtsclausule).
- [x] Bouw [Verification/lee_q_vortex_benchmark.py](../../../../Verification/lee_q_vortex_benchmark.py) in twee lagen (Laag 1: radiale onbegrensde spectrale collocatie + $R_{\max}$-controle met $M$-verfijning, $L$-scan, $\mathrm{Re} = 10^3\text{–}10^6$ en $\sigma_{\min}$; Laag 2: 3D-periodieke A047-compatibele FFT viskeuze linearisatie met rooster- en boxgrootte-scan) en schrijf `Integration/LeeQ_Vortex_Benchmark_Evidence.json`.
- [x] Bouw snelle G6-regressietests [Verification/test_lee_q_vortex_benchmark.py](../../../../Verification/test_lee_q_vortex_benchmark.py).
- [x] Draai `lake env lean -DwarningAsError=true Verification/LeeSwirlingVortexBenchmark.lean`, `#print axioms`, `unittest`, benchmark-runner en volledige `Verification/certify.py` G0–G6, en werk `VALIDATION.md` bij.

## Trace

- Lean build (`-DwarningAsError=true`): PASS, 0 warnings, 0 `sorry`; `#print axioms` schoon (`{propext, Classical.choice, Quot.sound}`).
- Contract LF SHA-256: `938591be01788360ee69ae0c85d0ce8ebcb2c48b91703716a0ba549264a86985`.
- Lean module LF SHA-256: `9aacfc7c62a2acc3599af3d5797b406104d9daf3f74d5f2ce5cd3bc025e0eab5`.
- Runner LF SHA-256: `bb40b22ea256ec8102975ed3add96f32e9f5a94b3029cdbc09cb4127cf928a88`.
- Tests LF SHA-256: `3220ad54765756949b479d20ea0b212d2f8c6a437c258b806c7402fc0714380c` (7/7 PASS).
- Evidence JSON: [Integration/LeeQ_Vortex_Benchmark_Evidence.json](../../../../Integration/LeeQ_Vortex_Benchmark_Evidence.json) (LF SHA-256 `2e2aa9a377eba27920e4f225215d0fe91fbfd694ec0aab0a9564c8dcc44e1167`, `pre_floquet_kelvin_gate=PASS`, 14/14 checks PASS).
- Certificering G0–G6: PASS (`182/182` Python tests, `135` kernel modules, `2226` declarations) → `.lake/certification/dec2026-story01-lee-windows/CERTIFICATE.json`. G7–G9 `NOT_RUN`.
- `VALIDATION.md` bijgewerkt.
