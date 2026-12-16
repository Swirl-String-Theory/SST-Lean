---
name: Story 9 RC8 B1–B5 Exact Helicity
overview: Construct actual T015 witnesses and exact finite-core helicity.
todos:
- id: b1
  content: Concrete Tube/Profile and atomlessness
  status: completed
- id: b2
  content: Strand-current representation
  status: completed
- id: b3
  content: Pairwise linking and coherence
  status: completed
- id: b4
  content: Absolute integrability and SelfRealization
  status: completed
- id: b5
  content: Exact helicity
  status: completed
isProject: true
---

Parent: [✅epic.plan.md](✅epic.plan.md).

## Story B — Exact finite-core helicity via T015

### B1 — Concrete coherent strand family

- Use RC7 phase paths; define `PhiHat(t,z) = Phi(t, Rot_ψ(t) z)`
- Longitudinal `s ∈ [0,1]` with `t = 2π s`; account for the `2π` tangent factor in `Tube.tangent`
- Embed the 2D unit-disk label into a fixed plane of ambient `EulerSpace3` (required by `Profile.measure : Measure Space`)
- Build actual `ThinTube.Tube` from Ruban geometry + phase
- Construct nonnegative normalized radial probability measure from RC7 bump; **prove** probability normalization and atomlessness (no assumptions)

**Complexity:** High (measure construction + Tube differential hypotheses).

### B2 — Strand-current representation

For suitable measurable test fields F, prove

```text
∫ ⟪F(x), ω(x)⟫ dx
  = Γ ∫∫ ⟪F(PhiHat(t,z)), ∂_t PhiHat(t,z)⟫ dt dμ(z)
```

then package as actual `RepresentsCurrent` for Story A velocity (with `vorticity u = ω` from A4), accounting for signed/zero Γ, tubular determinant, normalized transverse measure, angular↔unit-parameter conversion, compact support, and integrability. **No assumed current.**

**Complexity:** High. Depends on P0 volume adapters + A4.

### B3 — Pairwise strand linking

Extend RC7 centerline linking to a.e. distinct transverse labels via the prescribed homotopy

```text
z1_λ = (1−λ) z1
z2_λ = (1−λ) z2 + λ δ (z2−z1)
```

with difference `(1−λ+λδ)(z2−z1)`. Prove disk admissibility, label distinctness, spatial disjointness (all longitudinal representatives), smooth open-time homotopy, λ=1 reduction to centerline + positive-radius strand, and linking `= m−6` in increasing orientation. Build actual `RibbonPairDeformation` / `CoherentRibbon`. Treat the diagonal via atomless profile measure. Reuse T013 + RC7 radial/phase homotopies + quotient-circle injectivity.

**Complexity:** High (geometry + measure AE quantifiers).

### B4 — Absolute integrability and induced velocity

- Dominate spatial pushforward of sample measure by a bounded density on compact support using positive Jacobian lower bound + bounded radial profile
- Apply `integrable_selfBiotSavart_of_spatial_density` and `SelfRealization.of_spatial_density`
- Prove equality of whole-space Biot–Savart velocity with strand `inducedVelocity` on samples
- Construct `SelfRealization` without assuming its physical representation properties

**Complexity:** Medium–high once B2 and A hold.

### B5 — Exact finite-core helicity

Apply `total_eq_ribbonSelfHelicity` and T036 `SL = m−6` to obtain

```text
H = Γ² (m − 6)
```

for the **actual** RC7 ω and Story A velocity, under coherent integer-winding conditions. Handle Γ>0, Γ<0, and Γ=0. **Do not** claim arbitrary differential winding profiles; **do not** substitute a thin-tube limit or an assumed helicity identity.

**Complexity:** Medium given B3+B4; documentation must keep `EXPLORATORY_NOT_CERTIFIED`.

## Dependency refinement

B1 and the geometric part of B3 depend on P0 and RC7 geometry, not on A4. They may be worked on sequentially if A4 is blocked, with explicit partial evidence; this is not acceptance of A or B5. B2 separates the raw current identity (CoV) from the actual velocity/curl adapter (A4). B4/B5 require the actual velocity and T015 hypotheses. Use dimensionally correct label scaling (unit disk label times aStar; density normalization changes accordingly). A.E. pairwise linking uses atomlessness for diagonal measure zero, and actual disjoint homotopies on open-time domains. Both strands oriented increasing t, signed Γ enters twice; Γ=0 is a trivial field case.

## Execution result

B1–B5 complete. See the [Story 9 evidence](../../../Integration/RC8_Story9.md) and its final Windows certificate.
