# Fraenkel–Norbury ring volume audit

**RING_BENCHMARK_GATE = INCONCLUSIVE.** All positive and negative controls pass. Five of six frozen ring cases pass the independent evaluation. The remaining case, the constant profile at α = 0.10, misses the interface-normal-speed limit on the fixed finest grid. It also retains the earlier mismatch with the frozen Norbury 1973 tabular reference. The Ruban-candidate phase remains behind the gate.

## Independent reconstruction and numerical results

The verifier takes the fitted support, vorticity profile, speed and boundary level as inputs. It reconstructs the stream function by an independent finite-difference Dirichlet solve. Direct azimuth integration provides the outer boundary data. Velocity, curl, divergence and the gradients used to measure Lamb and pressure residuals come from fourth-order centered differences. The [contract](../Verification/ConstructiveEulerEquilibriumContract.md) fixes the volume window, cylindrical quadrature, collar, thresholds and truncation check.

| α | Profile | Helmholtz | Lamb | Pressure | Max normal speed | Volume and interface verdict |
|---:|---|---:|---:|---:|---:|---|
| 0.10 | Constant | 3.73e−4 | 0 | 4.83e−4 | 5.871e−3 | INCONCLUSIVE |
| 0.10 | Smooth | 8.95e−3 | 1.106e−2 | 4.82e−3 | 1.077e−3 | PASS |
| 0.20 | Constant | 9.31e−5 | 0 | 1.21e−4 | 1.943e−3 | PASS |
| 0.20 | Smooth | 2.36e−3 | 4.51e−3 | 3.45e−3 | 1.219e−4 | PASS |
| 0.35 | Constant | 2.98e−5 | 0 | 3.98e−5 | 6.774e−4 | PASS |
| 0.35 | Smooth | 8.09e−4 | 5.44e−3 | 5.30e−3 | 2.179e−4 | PASS |

Values are from the finest scheduled base box at spacing 0.005. For every case the three normalized volume norms meet their 0.05 bounds, as do the refinement, expanded-box and pressure-trace checks. For the thin patch, the expanded-box maximum normal speed is 5.873e−3 and its normalized pressure trace jump is 1.705e−2, against limits 0.005 and 0.02. The separate finer base-box solve at spacing 0.0025 reduces the maximum normal speed to 3.048e−3 and the normalized pressure jump to 5.481e−3. This sensitivity check leaves the fixed three-grid verdict intact.

A separate expanded-box solve at spacing 0.0025 gives normal speed 3.048e−3 and normalized pressure jump 5.567e−3. The near-identical normal speed across boxes at each resolution points to interface resolution rather than box truncation in this test. [Expanded-box sensitivity output](../.lake/FraenkelNorburyThinPatch_expanded025.json), SHA-256 `b3a256e25bc13540540aac625fbd7226e7671875efd56894e2258976293cc526`.

The thin constant ring's previously computed speed agrees with the independent Protas data. Its original 1973 reference comparison remains open under the frozen tolerance. [Prequalification and reference comparison](FRAENKEL_NORBURY_RING_PREQUALIFICATION.md)

## Controls

- **ABC Beltrami.** PASS at the finest Cartesian grid. Helmholtz is 6.10e−6, Lamb is zero and pressure is 8.46e−16. The deliberately incorrect zero-pressure input raises the pressure residual to 0.35355 and is rejected.
- **Smooth swirl column.** PASS including the pressure calculation with rigid angular generator Ω = 0.4. The finest Helmholtz, Lamb and pressure values are 4.16e−3, 1.90e−3 and 4.88e−3. The supplementary 90-point grid gives 6.54e−4, 2.40e−4 and 7.60e−4.
- **Hill's translating sphere.** PASS through the independent Dirichlet solve with a discontinuous source and exact outer boundary data. Its maximum sampled normal speed is 1.488e−3. The control uses the analytic stream function under translating-frame conventions. [Hill control formula, equation 3.5](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/approximate-streamsurfaces-for-flow-visualization/C8980883F15010CB42E060F521162A0D)
- **Circular constant-profile negative control.** The independent solve measures maximum normal speed 2.081e−2 on both finest boxes, above the 0.005 threshold. The original P2 positive strain interval is retained with its own profile, pose and bounds. [P2 evidence](RC10_P2_TOPOLOGY_WITNESS.json)

These are numerical executions using analytic inputs. The separate Lean witness tasks in the Euler epic remain open.

The two unresolved checks have separate follow-up criteria. A finer prospectively specified interface ladder is supported by the sensitivity observation. A revised documented reference would have to resolve how the historical Norbury table and higher-precision Protas contour data are used. Neither sensitivity result changes this gate's frozen evaluation.

## Reproduction and retained attempts

```powershell
$env:OPENBLAS_NUM_THREADS = '1'
python -B Verification/ring_volume_verification.py --output Integration/FraenkelNorburyRingVolume_Evidence.json
python -B -m unittest discover -s Verification -p test_ring_volume_verification.py -v
```

The [machine-readable evidence](FraenkelNorburyRingVolume_Evidence.json) records per-region weighted norms, both boxes, each grid, control results, the Python stack and exact input and verifier hashes. Evidence SHA-256 is `02f082264fc3dc4b9e17eadd4cb58572b4ddfa551602523154e786502918702d`. The initial broader-raster run was preserved locally at `.lake/FraenkelNorburyRingVolume_initial.json` with SHA-256 `149613966adf47ee81f037a88d25e5cf764b758b38a3033253c149c4e1fcc21c`. The revised cut-cell integrator and floating-point handling are documented in the contract. The residual thresholds, primary grid ladder, fit source and historical-reference verdict were preserved.

A separate CPU FP64 replay reproduced every recorded JSON value except elapsed time.

## Follow-up of the two open checks

The separately recorded [thin-ring cross-check](FRAENKEL_NORBURY_RING_REFERENCE_CROSSCHECK.md) gives `PASS` under its stated finer ladder and independent reference. The original `RING_BENCHMARK_GATE` above remains `INCONCLUSIVE`.

| Follow-up check | Result |
|---|---:|
| Thin-ring maximum normal speed, base box at spacing 0.0025 | 0.003048497 |
| Thin-ring maximum normal speed, expanded box at spacing 0.0025 | 0.003048179 |
| Thin-ring normalized pressure trace jump, base / expanded | 0.005481 / 0.005567 |
| Absolute speed difference from Protas at α = 0.10 | 5.167e−5 |
| Absolute speed difference from Protas at α = 0.20 | 4.180e−5 |

The [cross-check evidence](FraenkelNorburyRingReferenceCrossCheck_Evidence.json) also records all normalized volume residuals, the pass/fail fields, source hashes and the historical comparison. The exact evidence SHA-256 is `bc3b99c185ead79b0cf278fe470a4cc486d138abb0aa763b99e0096d5091586c`.

The owner accepted the successful follow-up as the numerical closure criterion for constructive Euler Story 01. The historical comparison and its original gate verdict remain part of the evidence.

```powershell
Invoke-WebRequest https://arxiv.org/src/1810.06068v2/anc/W.dat -OutFile .lake/FraenkelNorbury_Protas_W.dat
$env:OPENBLAS_NUM_THREADS = '1'
python -B Verification/ring_reference_crosscheck.py --reference .lake/FraenkelNorbury_Protas_W.dat --output .lake/FraenkelNorburyRingReferenceCrossCheck_replay.json
```
