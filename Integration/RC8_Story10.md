# RC8 Story 10 · Independent numerical diagnostics

**COMPLETE for the reference CPU binary64 lane.** Proof parent 0d3347382bb001668b2753c32318eee10db85367.

The original fixed-regularization run was reproduced. Its finest spatial
estimate at Γ=1 and m=0 was −17.13389 against the exact −6. The decreasing
adjacent differences alone were insufficient. The replacement runner uses
the original Biot–Savart kernel, Duffy substitution in boxes around each
target, and geometrically spaced longitudinal panels. Its independent pair
route evaluates the Gauss kernel between distinct strands and averages it
over two transverse-profile quadratures. Angular grids are offset to keep
sampled pairs distinct. Both routes used three refinements.

| b | R0 | aStar | Phase | m | Γ | Bump power | Expected H | Spatial H | Profile-pair H |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.150 | 1 | 0.08 | angular | -12 | 1 | 1 | -18 | -17.974533 | -17.999935 |
| 0.152 | 0.5 | 0.04 | arclength | 12 | 1 | 2 | 6 | 6.0021561 | 6.0000493 |
| 0.154 | 1 | 0.08 | native | 0 | 1 | 1 | -6 | -5.9827911 | -6.0000295 |
| 0.156 | 2 | 0.18 | arclength | -6 | 1 | 2 | -12 | -11.998311 | -12.000005 |
| 0.154 | 1 | 0.08 | angular | 6 | 1 | 1 | 0 | 0.013336477 | 3.5814787e-05 |
| 0.150 | 1 | 0.08 | angular | -12 | -1 | 1 | -18 | -17.974533 | -17.999935 |
| 0.150 | 1 | 0.08 | angular | -12 | 0 | 1 | -0 | 0 | -0 |
| 0.152 | 0.5 | 0.04 | arclength | 12 | 2 | 2 | 24 | 24.008624 | 24.000197 |

The RC7 profile is bump power 1. Power 2 is a separate numerical profile
variation. The 204-case pair sweep covers the native phase and both winding
phases for all m from −12 to +12 and all four b values. Its largest finest
Gauss-link error was 1.494e-09. Across the eight helicity cases the
largest scaled spatial error was 0.01334, the largest absolute
profile-pair error was 0.0001973, and the largest absolute
difference between the two computed routes was 0.0254.
Zero circulation gave exactly zero and reversing circulation retained helicity.

| CPU diagnostic | Observed |
| --- | --- |
| Cartesian curl recovery, largest scaled error | 0.0001093 |
| Cartesian velocity divergence, largest scaled error | 5.973e-05 |
| Cross-section Stokes circulation, largest absolute error | 6.088e-05 |
| Volume vs strand-current pairing, largest scaled error | 3.19e-16 |
| Far-field RMS decay, smallest exponent | 3.00001 |
| Dyadic kinetic-energy tail, largest shell ratio | 0.12498 |

The unchanged RC7 runner passed 1,620 field and 204 phase cases. The live
exporter reverified the accepted RC6.5.2 snapshot and historical RC7
distribution. The Windows source certification passed G0–G6 with
107 replayed Lean modules, 1,630
registered declarations and 161 Python regressions. G7–G9, Linux
certification for this story, cache bootstrap and Intel Arc SYCL DD32,
CUDA and C++ numerical lanes are NOT_RUN. Scientific status remains
EXPLORATORY_NOT_CERTIFIED.

[CPU runner](../Verification/rc8_story10_numerical.py) · [CPU report](../.lake/release-runs/rc8-story10-20261216/RC8_STORY10_CPU_ACCEPTED.json) ·
[Windows certificate](../.lake/release-runs/rc8-story10-20261216/windows-final/CERTIFICATE.json) ·
[Original under-resolved CPU run](../.lake/release-runs/rc8-story10-20261216/original-cpu.json)

CPU report SHA-256 5282f9b25d7b2504fd21b1fd90765ed54f09c2632e4036ce34235fe32ccd3f29

Windows certificate SHA-256 45ffb16012ce064a4e702d56531fcadc332c65b2e34d2272b1d7d26b18f0ca74
