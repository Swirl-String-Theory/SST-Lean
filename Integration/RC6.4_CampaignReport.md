# RC6.4 — Quantitative Ruban metric reach (Story 2)

Campaign Part E §34. Release: `v0.3.1-RC6.4`. Parent: `v0.3.1-RC6.3.1`.

Scientific status: `EXPLORATORY_NOT_CERTIFIED`. `RELEASE_QUALIFIED: false`.

## Mathematical content

### Exact chord identity

Compact chord / period-reduced identities in `RubanNormalSeparation.lean` /
`RubanChordBounds.lean` (`ruban_periodic_reduction`, `ruban_chord_reduced`),
feeding all-normal nearest-point arguments.

### Derivative and curvature bounds

- Amendment D acceleration window and curvature-ratio bound
  `κ ≤ (198125/89042)/R0 ≈ 2.2251/R0` on `3/20 ≤ b ≤ 39/250`
  (`RubanCurvature.lean`: `rubanCurvatureBound_le_window_certificate`).
- Fallback bound `κ ≤ 2.7/R0` retained as secondary certificate.

### Complete parameter-region argument

Near / intermediate / antipodal region thresholds vs
`rubanReachCandidate R0 = 0.140385 · R0`, combined with periodic reduction and
compactness of the centerline image.

### Proven metric reach lower bound

Federer-style unique-nearest-point reach:

- `HasReachAtLeast (rubanCenterlineImage R0 b) (rubanReachCandidate R0)`
- Endpoint: `rubanReach_ge_certifiedRadius`
- Scaling: `rubanReach_ge_certifiedRadius_scale`

This is a **certified lower bound**, not the exact reach value (exact reach
remains open in T036 obligations).

### Numerical reach diagnostics

- `Verification/rc64_ruban_reach_numerical.py`
- Formal double-MVT near thresholds distinguished from sharper Taylor candidates
- Gates: chord identity, Amendment D bounds, region thresholds, periodic seam,
  sampled nearest-point projection for `b ∈ {0.150,0.152,0.154,0.156}`

## Certification and archives

| Gate | Status |
|---|---|
| LEAN_BUILD | PASS |
| KERNEL_REPLAY | PASS |
| AXIOM_AUDIT | PASS |
| REGISTRY_AUDIT | PASS |
| ISOLATED_PYTHON | PASS (135) |
| PLATFORM | Windows PASS; Linux/Darwin NOT_RUN |
| EULERBRIDGE | NOT_RUN |
| WORKING_BASELINE_ACCEPTED | true |
| RELEASE_QUALIFIED | false |

Formal integrity at RC6.4 packaging (certificate): **1099** registered
declarations, **0** UNCLASSIFIED, **52** families, **607** substantive proofs
(classification complete).

### Archive SHA-256

| Artifact | SHA-256 | Bytes |
|---|---|---|
| SOURCE | `fcc0d1880f1e750abf398e7c498566d819504e8d10fcc7927cb8ba3d6a8ebf21` |  (SIZE_REPORT) |
| COMPLETE | `301aa484b31f305cd6098605775650c3ee87d0cb713cc129cb8704c2d6636151` | |
| CERTIFICATION_EVIDENCE | `2b595cff188765da6df42721105a4ad8b12dae22bb4317107ce59c591af4dfa8` | 271918-class |
| NUMERICAL_EVIDENCE | `a3c8c3f9d8dd9a619b8976449d3491ac92db4e73a3d77a4ba5acac5a9c68a87b` | |
| REVIEW | `a4ed14db056ce76a088d6715392e94a429b38f75ce67e343630f941ec69a6da9` | |

Mathematical fingerprint: `5e941c2d99ce4c52…` →
`5e941c2d99ce4dfe9306989a5ccdf5d0fd7ec6a5d0e8860537beca9d201dbdd9`.
Published CURRENT fingerprint at RC6.4 acceptance: SOURCE
`cb02e354f6f6bc3214c577582003d972a68e8fd6f0bd254548192b84d22db679`.

Full sidecars present under `Releases/v0.3.1/RC6.4/`.

## Route B provenance note (Amendment B / Story 3 preflight)

RC6.4 SOURCE also carries Route B extras relative to the published RC6.3.1
SOURCE zip. They remain in the accepted RC6.4 parent and were inherited by
RC6.5 packaging; an explicit keep/strip decision is recorded as an open
integration item in the campaign summary.

## Status

**ACCEPTED** for Story 2 reach lower-bound objective. Does not discharge
tubular diffeomorphism or exact reach value.
