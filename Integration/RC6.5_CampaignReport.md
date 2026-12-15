# RC6.5 — Embedded tubular geometry (Story 3) — PARTIAL

Campaign Part E §34. Release: `v0.3.1-RC6.5`. Parent: `v0.3.1-RC6.4`.

Scientific status: `EXPLORATORY_NOT_CERTIFIED`. `RELEASE_QUALIFIED: false`.

**Amendment G status:** manifold-level claim is **coordinate-level only**.
Full smooth diffeomorphism `S¹ × openDisk(a) → tube` remains **UNRESOLVED**.
Campaign stop reason: first unresolved mandatory manifold-level gate after
accepted RC6.3–RC6.4 sequence (Amendment I PARTIAL stop).

Ledger: [`Integration/RC6.5_Story3_PARTIAL.json`](RC6.5_Story3_PARTIAL.json).

## Mathematical content

### Actual embedded tubular map

```text
Φ(t,u,v) = X_b(t) + u N(t) + v B(t),   u²+v² < a²
```

with `0 < a < rubanReachCandidate R0` on `3/20 ≤ b ≤ 39/250`.

Modules: `RubanTubularMap.lean`, curvature bridge
`RubanCurvatureComponents.lean` (`κ₁`, `κ₂`, window bound ≤ 2.2251/R0).

Discharged: ContDiff of `Φ`, `2π`-periodicity, open-disk domain, metric-tube
membership, quotient-circle lift `rubanTubularMapCircle`.

### Global injectivity theorem

- Unique nearest centerline point on the tube via RC6.4
  `rubanNormal_all_nearest_point_certified` /
  `rubanTubularMap_unique_nearest`.
- Injectivity on `Ico(0,2π) × openDisk(a)`:
  `rubanTubularMap_injOn_period_disk`.
- Positive Jacobian alone is **not** used as a substitute for global
  injectivity (reach uniqueness is).

### Positive Jacobian theorem

- Factor `h = 1 − κ₁ u − κ₂ v` with Amendment F bound `h > 0.6875`
  (`rubanTubularJacobianFactor_gt_amendmentF`).
- Angular Jacobian `σ · h` positivity:
  `rubanTubularJacobianAngular_pos`.

### Inverse-coordinate realization

- `rubanTubularInverseCoords` with right-inverse on the generating chart:
  `rubanTubularInverseCoords_right_inv`.
- Smooth inverse as a full manifold chart atlas on `S¹ × disk` is **not**
  claimed (PARTIAL).

### Concrete tubular geometry certificate

- `RubanEmbeddedTubularCertificate` with witnesses for smoothness,
  injectivity, Jacobian, inverse, admissible radius.
- Historical adapter `toEmbeddedTubularChart` discharging
  `EmbeddedTubularChart.chartCertified := True`
  (`toEmbeddedTubularChart_chartCertified`).
- Registered under T036 / T049.

### Frame covariance

T047-aligned passive rotation: spatial point invariance
(`rubanTubularMap_frame_rotated`) and Jacobian invariance
(`rubanTubularJacobianFactor_frame_invariant`).

### EulerBridge preparation notes

Documented in `EulerBridge/README.md` (RC6.5 section): initial Euclidean
normal tube vs material transport vs deformed tube vs rebuilt nearest-point
chart. Cauchy transport identity preserved as optional bridge obligation.
Upstream Euler **not** imported into the default SST-Lean build.
`EULERBRIDGE_VERIFICATION: NOT_RUN`.

## Numerical tubular regression

`Verification/rc65_ruban_tubular_numerical.py` — `a/R0 ∈ {0.01,0.05,0.10,0.14}`
plus out-of-domain controls `{0.15,0.20}` (reported as outside the proved
domain). In-domain gates: forward/inverse, Amendment F Jacobian floor, frame
covariance, periodic seam, core-axis regularity — all PASS.

## Certification and archives

| Gate | Status |
|---|---|
| LEAN_BUILD | PASS |
| KERNEL_REPLAY | PASS (76 modules) |
| AXIOM_AUDIT | PASS (1134 decls, 0 UNCLASSIFIED) |
| REGISTRY_AUDIT | PASS |
| ISOLATED_PYTHON | PASS (135) |
| PLATFORM | Windows PASS; Linux/Darwin NOT_RUN |
| EULERBRIDGE | NOT_RUN |
| WORKING_BASELINE_ACCEPTED | true (packaging pointer) |
| RELEASE_QUALIFIED | false |

Formal integrity (Story 3 certify): **1134** registered declarations,
**641** substantive proofs, **0** UNCLASSIFIED, **52** kernel-checked
families, proof-substance statistics complete.

### Archive SHA-256

| Artifact | SHA-256 | Bytes |
|---|---|---|
| SOURCE zip | `74fe0276f9255cc99f47130971c93bc986224d53dcce0987505e766a1f29890a` | 1452417 |
| COMPLETE | `289bb6adc0f164949fa85468ee062071ff148326ee2f1442103362f92af91559` | 1866702 |
| CERTIFICATION_EVIDENCE | `96b650162eb0032541b227eff80267b28bc135d2768f5ab393418c18b55a874a` | 271918 |
| NUMERICAL_EVIDENCE | `8d96021591c9c30cc0d6981f75cbacd9a398d1216f9b47e2331b1c0d99377829` | 169158 |
| REVIEW | `f9b5e944f65bc128ea553e5ac1cd42ba9301a56ad1b6c8bbd9c0e67ea928bf4e` | 1590464 |

Mathematical fingerprint: `fd6a0d957f0a23189c851f969c908549b4271f9331d7b1e4b9218932d45831bf`.
CURRENT source fingerprint: `f7e765e8aa72d35960424230b69e2bc1fbc7c44eec61d2e4bf38194074e20370`.

Full sidecars under `Releases/v0.3.1/RC6.5/`.

## Status

**PARTIAL** for the Story 3 / Amendment G manifold-level objective.

Coordinate-level embedding + injectivity + Jacobian + concrete certificate
are discharged. Full `S¹ × openDisk(a)` tubular diffeomorphism remains the
blocking obligation. Independent review stop (no RC7 implementation, no
GitHub push).
