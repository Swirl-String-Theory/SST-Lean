---
name: Story 1 RC6.3 Twisted Ribbon
overview: Exact twisted Ruban ribbon, shared separation prerequisites, Tw(m)-Tw(0)=m, and SL(m)=m-6 via writhe+twist (hLocal) and/or direct Lk increment; certify/export RC6.3 or PARTIAL.
parent: epic_rc6_3_to_rc6_5_ruban_geometry/epic.plan.md
todos:
  - id: framing-module
    content: Implement RubanFraming.lean (T,N,B, phase f, angular vs arclength)
    status: pending
  - id: twisted-ribbon
    content: Implement RubanTwistedRibbon.lean (N_m, Y_m, Ribbon instance)
    status: pending
  - id: separation-shared
    content: "Amendment E: shared local chord/derivative/normal-separation lemmas"
    status: pending
  - id: twist-increment
    content: Prove Tw(m)-Tw(0)=m / rubanTwistedRibbon_twist_eq_native_add_winding
    status: pending
  - id: hlocal-sl
    content: Retain writhe+twist route; discharge hLocal if used for endpoint
    status: pending
  - id: alt-linking
    content: "Amendment C: investigate Lk(C,Y_m)=Lk(C,Y_0)+m*Lk(C,M) with Lk(C,M)=1"
    status: pending
  - id: select-sl-route
    content: Select simpler justified kernel-checked SL endpoint route
    status: pending
  - id: native-benchmark
    content: Native Tw(0) integral diagnostic vs B0=0.154 reference
    status: pending
  - id: numerics-registry
    content: Extend ruban numerical controls; register T014-T016/T036/T047
    status: pending
  - id: certify-export
    content: Full certify + export RC6.3 or PARTIAL experimental stop
    status: pending
isProject: true
---

# Story 1 — v0.3.1-RC6.3 Exact Twisted Ribbon Closure

Parent epic: [epic.plan.md](epic.plan.md). Campaign Part B §§4–11. Amendments **C**, **E**.

## Objective

Extend exact native Ruban `SL(0)=-6` to actual twisted ribbons:

`SL(m) = m - 6` for every integer `m`,

as a theorem about the **actual Gauss self-linking integral**. Proving only `slNative(m) := m - 6` does **not** satisfy the objective.

## Modules and registry

| Item | Choice |
|---|---|
| Modules | `SST/FiniteCore/RubanFraming.lean`, `SST/FiniteCore/RubanTwistedRibbon.lean` |
| Entry | import both via `SST.lean` |
| Families | existing **T014–T016, T036, T047** only (no new families) |
| Suggested endpoints | `rubanTwistedRibbon_twist_eq_native_add_winding`, `rubanTwistedRibbon_selfLinking_eq_winding_sub_six` |

## Preserve / reuse

- `HopfIntegral.lean`, `GaussDegree.lean`, `LinkingInvariance.lean`, `Ribbon.lean`
- `RubanAnalytic.lean` (`rubanCenterline`, `rubanTorusNormal`, `rubanReferenceRibbon`, native outward separation)
- `RubanLinking.lean` (`rubanReferenceRibbon_selfLinking_eq_neg_six`)
- `RubanGeometry.lean`, `CircularTubeFrame.lean`, `ClosedTwoForm.lean`, EulerBridge
- A008 v0.3.0 and Coupled Twist Closure v0.1.2 read-only

Reuse verified results; do not duplicate. Record before/after source manifests.

## §5 Construct the actual twisted ribbon

Centerline (existing):

```text
X_b(t) = R0 * ((1+b*cos(3t))*cos(2t),
               (1+b*cos(3t))*sin(2t),
               b*sin(3t))
```

Assume `R0 > 0`, `0 < b < 1`.

Reuse certified native outward torus normal:

```text
N(t) = (cos(3t)*cos(2t), cos(3t)*sin(2t), sin(3t))
```

Construct:

- Unit tangent `T(t) = X_b'(t) / ‖X_b'(t)‖`
- Oriented second normal `B(t) = T(t) × N(t)`

Prove: positive speed; smoothness; periodicity; unit norms; pairwise orthogonality; right-handed orientation; compatibility with existing `Ribbon` structure.

Normalized phase `f` with `f(t+2π) = f(t) + 1`.

For integer winding `m`:

```text
χ_m(t) = 2π m f(t)
N_m(t) = cos(χ_m(t))*N(t) + sin(χ_m(t))*B(t)
Y_m(t,ε) = X_b(t) + ε * N_m(t)
```

Provide **both**:

1. Uniform angular-parameter winding
2. Equal-arclength winding matching native A008 convention

Prove correspondence between phase conventions **without** claiming local twist densities are identical. Do not replace arclength winding by angular winding silently.

## §6 Sufficient push-off separation

Native outward separation (`ε < R0(1−b)`) does **not** automatically cover rotated normals.

Prove a sufficiently small positive admissible radius for the twisted family.

Preferred route:

- Reuse closed centerline embedding
- Local chord + tangent estimate
- Compactness or explicit global chord bounds
- Separation between centerline and every nonzero normal displacement within the admissible radius

Separation argument **uniform in m** when displacement magnitude is fixed.

Introduce a conservative normal-separation bound as RC6.3 prerequisite; reuse in RC6.4. Do not assume the full quantitative reach result. Do not apply native outward width interval to arbitrary normal directions.

## §7 Exact twist increment

Prove differential identity:

```text
T · (N_m × N_m') = T · (N × N') + χ_m'
```

Connect to `Ribbon.twistDensity` with correct parameter normalization. Integrate to:

```text
Tw(m) - Tw(0) = m
```

Check: orientation; parameter units; periodic seam closure; integer winding; positive and negative `m`; phase reparametrization.

Suggested theorem: `rubanTwistedRibbon_twist_eq_native_add_winding`.

Do **not** infer self-linking from this identity alone.

## Amendment E — Shared prerequisite geometry (with §6)

RC6.3 needs positive normal push-off separation before RC6.4 formally establishes quantitative reach.

**Permit** local chord, derivative, and normal-separation lemmas during Story 1 as **shared mathematical prerequisites**; reuse them in Story 2.

Distinguish:

- Qualitative admissible normal radius for general `0 < b < 1`
- Quantitative uniform radius for `0.150 ≤ b ≤ 0.156`
- Actual metric reach
- Full tubular chart

Do **not** silently restrict the general RC6.3 winding theorem to the narrower RC6.4 parameter range. Do **not** publish RC6.4 as accepted before RC6.3 acceptance.

## §8 Close the self-linking increment (two routes)

### Route W — writhe + twist (retained)

Inspect `Ribbon.selfLinking_eq_writhe_add_twist_of_periodic_contDiff` and its `hLocal` obligation.

1. Prove/discharge `hLocal` for concrete smooth Ruban ribbons (native and twisted), using local Taylor / `ribbonSignedLocalProfile` in `Ribbon.lean`
2. Apply writhe+twist to native and twisted ribbons
3. Identical centerline ⇒ same writhe
4. Apply exact twist increment
5. Reuse `rubanReferenceRibbon_selfLinking_eq_neg_six`

### Route L — Amendment C alternative direct linking increment

Investigate for actual native and twisted Ruban ribbons:

```text
Lk(C, Y_m) = Lk(C, Y_0) + m * Lk(C, M)
```

where `M` is a positively oriented meridional circle. Prove additivity and meridional linking independently. Target:

```text
Lk(C, M) = 1
```

Combined with `SL(0) = -6`, this establishes `SL(m) = m - 6`.

Possible methods: Gauss-integral homotopy invariance; additivity under concatenation; periodic normal-bundle coordinates; closed circulation form on the normal torus; explicit local meridional linking; reuse of exact Hopf integral.

Do **not** assume the desired linking increment. Do **not** introduce a Călugăreanu axiom. Do **not** require the general `hLocal` theorem if an alternative complete kernel-checked proof establishes the actual endpoint.

**Select the mathematically simpler justified route** that yields a kernel-checked endpoint.

### Common bans

- No undisclosed `hLocal` on a completed endpoint
- No continuous interpolation of integer winding sectors while preserving closed ribbons (unless proved)

Final theorem: `rubanTwistedRibbon_selfLinking_eq_winding_sub_six` for all integer `m` and sufficiently small admissible positive ribbon widths under explicit geometric hypotheses.

## §9 Native framing benchmark

Investigate:

```text
B(t) · N'(t) = -6 / v_b(t)
v_b(t) = sqrt(4*(1+b*cos(3t))² + 9*b²)
```

Consequently:

```text
Tw(0) = -6/(2π) * ∫_0^{2π} (1/v_b(t)) dt
```

For `B0 = 0.154` historical numerical reference:

- Tw(0) ≈ −2.9538574119
- Wr ≈ −3.0461425881
- SL(0) = −6

Independently reproduce the twist integral. Identify writhe as formally established **only** after writhe+twist hypotheses are discharged.

## §10 Numerical controls

Winding labels:

```text
m = -12,-9,-6,-3,0,3,6,9,12
expected SL = -18,-15,-12,-9,-6,-3,0,3,6
```

Also include **all non-multiples of three** in `[-12,+12]`. C3 symmetry alone does not force `m ∈ 3ℤ`.

Parameters:

- `B0 ∈ {0.150, 0.154, 0.156}`
- Multiple admissible ribbon widths
- Multiple spatial resolutions
- Angular vs equal-arclength phase
- Orientation reversal
- Ambient reflection
- Uniform geometric rescaling
- Winding increment
- Native `m=0` regression

Distinguish reversing **one** oriented edge from reversing **both**. Do not report underresolved Gauss quadrature as a topological discrepancy. Preserve exact Lean results independently of numerical resolution.

Extend `Verification/ruban_self_linking_numerical.py` (+ tests) accordingly.

## §11 Acceptance gate

RC6.3 accepted only when **all** hold:

- [ ] Actual twisted `Ribbon` constructed
- [ ] Smoothness and framing proved
- [ ] Positive admissible push-off separation proved
- [ ] `Tw(m)−Tw(0)=m` kernel-checked
- [ ] `SL(m)=m−6` kernel-checked **without** unresolved linking hypotheses
- [ ] Native RC6.2 results preserved
- [ ] All certification and packaging gates PASS (see epic shared gate)

If only twist increment is proved: report **PARTIAL**, do not claim exact self-linking closure, preserve experimental candidate, record exact blocker, **stop** (do not proceed to RC6.4 as accepted chain).

## Release packaging for RC6.3

1. Write `Integration/ReleaseCandidates/RC6.3.json` with `parent: v0.3.1-RC6.2` and concrete scope
2. Online certify Windows (+ WSL if available)
3. `scripts\export_release.cmd --version v0.3.1-RC6.3 --prepare …`
4. `--certify-candidate` / `--candidate` publish under series lock
5. Produce SOURCE / CERT / NUM / REVIEW / COMPLETE + sidecars
6. Isolated SOURCE + REVIEW regressions
7. Update `CURRENT_RELEASE` / history; update VALIDATION.md with actual commands/exit codes

**No GitHub push.**

## Scientific limitations (unchanged)

Independent mass / fine-structure / physical twist / stability / finite-core realization remain UNRESOLVED. `RELEASE_QUALIFIED: false`. `EXPLORATORY_NOT_CERTIFIED`. No physical closure promotion.

## Trace

| Field | Value |
|---|---|
| Commit | |
| Release dir | `Releases/v0.3.1/RC6.3/` |
| SOURCE SHA-256 | |
| Status | pending / ACCEPTED / PARTIAL |
| Blocker | |
