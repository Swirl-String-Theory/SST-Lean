# RC6.3 / RC6.3.1 — Twisted ribbon closure (Story 1)

Campaign Part E §34. Releases: `v0.3.1-RC6.3` (angular) and math revision
`v0.3.1-RC6.3.1` (equal-arclength completion). Parent of RC6.3: `v0.3.1-RC6.2`.

Scientific status: `EXPLORATORY_NOT_CERTIFIED`. `RELEASE_QUALIFIED: false`.

## Mathematical content

### Actual twisted-ribbon definition

- Angular ribbon: `rubanTwistedRibbon` / frame `N_m`, `B_m` from
  `RubanTwistedRibbon.lean` + `RubanFraming.lean` / `RubanFrameOrthonormal.lean`.
- Equal-arclength ribbon (RC6.3.1): `rubanTwistedRibbonArclength_*` realizing
  native twist density plus label-phase rate.

### Exact winding increment

- Native twist plus integer winding `m`:
  `rubanTwistedRibbon_twist_eq_native_add_winding` and the equal-arclength
  counterpart `rubanTwistedRibbonArclength_twist_eq_native_add_winding`.
- Meridian linking identity: `rubanMeridian_linking_eq_one`.

### Exact self-linking result

Kernel-checked Story 1 endpoints (ledger
[`Integration/RC6.3.1_Story1.json`](RC6.3.1_Story1.json)):

- `rubanTwistedRibbon_selfLinking_eq_winding_sub_six`
- `rubanTwistedRibbonArclength_selfLinking_eq_winding_sub_six`
- Angular / equal-arclength Gauss identities linking Tw and Wr to `SL = m − 6`

No PARTIAL blocker on the SL(m)=m−6 endpoint.

### Admissible radius conditions

Gauss linking / push-off statements require `0 < ε < rubanSafeRadius R0 b`
(and `R0 > 0`, `0 < b < 1`, `m ∈ ℤ`). Safe-radius nearest-point support used
downstream by RC6.4.

### Numerical winding regression

- `Verification/rc63_twist_meridian_sl_numerical.py` (Story 1 suite)
- Packaged numerical evidence in RC6.3 / RC6.3.1 `*_NUMERICAL_EVIDENCE.zip`
- Isolated SOURCE/REVIEW Python regressions: 135/135 PASS

## Certification and archives

| Gate | RC6.3 | RC6.3.1 |
|---|---|---|
| LEAN_BUILD | PASS | PASS |
| KERNEL_REPLAY | PASS | PASS |
| AXIOM_AUDIT | PASS | PASS |
| REGISTRY_AUDIT | PASS | PASS |
| ISOLATED_PYTHON | PASS (135) | PASS (135) |
| PLATFORM | Windows PASS; Linux NOT_RUN | Windows PASS; Linux PASS |
| EULERBRIDGE | NOT_RUN | NOT_RUN |
| WORKING_BASELINE_ACCEPTED | true | true |
| RELEASE_QUALIFIED | false | false |

### Archive SHA-256 (zip members)

**RC6.3**

| Artifact | SHA-256 | Bytes |
|---|---|---|
| SOURCE | `2fcda319c367247a49c9b3d2399647951e00b0fa5773c48a3c8bad85fea75e11` | 1414784 |
| COMPLETE | `5f0112331b6d76e96dde5562a20e14066fd5d7796a81f27e25b60a2997235c1a` | 1808500 |
| CERTIFICATION_EVIDENCE | `a342fa78d3559e64416e1d985f726254cc83e0813570bd6fbb386e2dde67d60c` | 263743 |
| NUMERICAL_EVIDENCE | `bec83e6e5d5f26359949e38c96f7cddf9b0675e7505caeca7505d14497b3d8b2` | 157140 |
| REVIEW | `feca67cf50e759361c749face73c832d0cdf525c0425274e9b4796b2e4fc281d` | 1532385 |

Mathematical fingerprint: `e22889e4e1ad7b71bc7a170894b058414b12e8a02bc17a43084c71a70ee8fa69`.

**RC6.3.1**

| Artifact | SHA-256 | Bytes |
|---|---|---|
| SOURCE | `32c490021fddd3396abf8c962214a6ad1048389553b5207b2166f7cd04bd9899` | (see SIZE_REPORT) |
| COMPLETE | `bce1b47e719dc9a54732172c17058e71f7f3d47d110b6f6757e4e0943150c735` | (see SIZE_REPORT) |

Mathematical fingerprint: `2895e7db47817101e6bb5213ecf35ad6ebe8d5efbf7846504f1dc0e93710ee8e`.
Parent: `v0.3.1-RC6.3` (overlay revision).

Sidecars present for both: `RELEASE_METADATA.json`, `EXPORT_INDEX.json`,
`ACCEPTANCE.json`, `SHA256SUMS.txt`, `CHANGELOG.md`, `REPRODUCE.md`,
`REVIEW.md`, `SIZE_REPORT.json`, `ISOLATION_FINAL.*`.

## Status

**ACCEPTED** for Story 1 mathematical objectives (angular + equal-arclength
SL(m)=m−6). Does not discharge quantitative reach or tubular chart.
