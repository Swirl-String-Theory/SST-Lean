# Fraenkel–Norbury ring prequalification

The CPU FP64 run covered two profiles at three core sizes and three quadrature resolutions. Each recorded check uses held-out boundary points and doubled source quadrature. The [contract](../Verification/ConstructiveEulerEquilibriumContract.md) fixes the screening tolerances. The [JSON evidence](FraenkelNorburyRingBenchmark_Evidence.json) records every grid, optimizer verdict, residual and program hash.

| α | Constant ωφ/r | Smooth profile | Finest maximum boundary-normal speed, constant / smooth |
|---:|---|---|---:|
| 0.10 | INCONCLUSIVE against Norbury Table 1 | PASS | 1.24e−5 / 3.05e−6 |
| 0.20 | PASS | PASS | 4.38e−5 / 2.81e−5 |
| 0.35 | PASS against the adjacent-value bracket | PASS | 5.29e−4 / 2.18e−4 |

The circular constant-profile control at α = 0.10 gives a maximum boundary-normal speed of 0.01921 even after optimizing its translation speed and boundary level. This is a separate numerical control. The prior P2 obstruction concerns its own frozen profile, pose and enclosure.

## Independent check of the thin-ring discrepancy

The normalized speed at α = 0.10 is 1.030009781 at (32,192), and 1.030033573 at (48,288). The absolute difference from Norbury's historical 1.0195 exceeds the frozen 0.005 tolerance. The post-run comparison with Protas' contour calculation gives 1.030061451383. The relative-stream-function fit and the independent contour method therefore agree at this scale within 5.17e−5 in normalized speed on the finest scheduled grid. [Norbury (1973), Table 1](https://doi.org/10.1017/S0022112073001266) · [Protas (2019), §2](https://arxiv.org/abs/1810.06068) · [Protas speed data](https://arxiv.org/src/1810.06068v2/anc/W.dat)

For the shape comparison, compute each Protas point's polar angle about the fixed meridional midpoint (r,z) = (1,0) and evaluate the fitted contour at that angle. The maximum nodewise Euclidean discrepancy is 3.32e−7 at α = 0.10 and 2.86e−6 at α = 0.20. The normalized speed discrepancy is 4.18e−5 at α = 0.20. This comparison took place after the prequalification run. It does not retroactively change the historical-reference verdict.

| Protas ancillary file | Exact-byte SHA-256 |
|---|---|
| [W.dat](https://arxiv.org/src/1810.06068v2/anc/W.dat) | `bb0e2cadaf1057805e04f8a8465ca26e57907afc92fb3c5d5161018c5c403403` |
| [a0.1_M64.dat](https://arxiv.org/src/1810.06068v2/anc/a0.1_M64.dat) | `47f06ee0d0cd8ff284326cde306ebf2b5a4838ccaf93cc45b41d1e845b6f1bc6` |
| [a0.2_M128.dat](https://arxiv.org/src/1810.06068v2/anc/a0.2_M128.dat) | `de6234ce71f83dd3273cd13570fd70a4e5d075f6dde14456195b45611ec37bd2` |

## Reproduce the local run

```text
python -B Verification/grad_shafranov_ring_benchmark.py --output Integration/FraenkelNorburyRingBenchmark_Evidence.json
python -B -m unittest discover -s Verification -p test_grad_shafranov_ring_benchmark.py
```

The final run used Python 3.13, NumPy 2.5.3, SciPy 1.17.1 and `OPENBLAS_NUM_THREADS=1`. Its evidence SHA-256 is `a2111a8fc0743f82c3e691f11caf784c1b88c30aad45af761794719ba94d71c4`. A separate execution reproduced all JSON fields exactly except elapsed time.

The complete `RING_BENCHMARK_GATE` is `NOT_RUN`. It still requires independent volumetric Helmholtz, Lamb and pressure residual checks, their acceptance bounds, and the planned positive controls. T064 still requires pressure compatibility for a concrete carrier. The prequalification is for axisymmetric rings.

The `NOT_RUN` verdict above belongs to this prequalification snapshot. See the [subsequent independent volume audit](FRAENKEL_NORBURY_RING_VOLUME_AUDIT.md) for the current gate verdict.
