---
name: Story 4 V3-V5 Piola extension flux
overview: Concrete Euclidean Piola, spatial divergence identity, global zero extension with aStar less than a, exact cross-sectional circulation integral.
todos:
  - id: local-piola-lemma
    content: Independently compileable local Piola lemma with actual derivatives
    status: completed
  - id: v3-pushforward
    content: "V3: omega(Phi)=A W/J; well-defined lifts; (div_x omega)∘Phi = div_p W / J"
    status: completed
  - id: v4-extension
    content: "V4: extend by 0; vanish near tube boundary; global C-inf; compact support; global div=0"
    status: completed
  - id: v5-circulation
    content: "V5: inner(omega,T)=G; disk integral = Gamma; section independence; signed/zero/pos"
    status: completed
isProject: true
---

# Story 4 — V3–V5 Piola, global extension, exact flux

**Status: ACCEPTED.** The final V3–V5 ledger records the spatial Piola cancellation,
the smooth compactly supported divergence-free extension, and the exact signed
cross-sectional circulation. [Proof ledger](../../../../Integration/RC7_Story4.json) · [Validation](../../../../VALIDATION.md)

Parent: [epic.plan.md](✅epic.plan.md). After Story 3 (V0–V2 green).

## V3 — Concrete Euclidean Piola (decomposed)

Independently compileable local Piola lemma — **no assumed identity**.
Inspect pinned Mathlib API and reuse existing results where applicable.

### Proof decomposition

1. Actual derivative of `A = DΦ`
2. Symmetry of mixed second derivatives
3. Actual derivative of `J = det A`
4. Jacobi determinant identity
5. Trace and product-rule identities
6. Cancellation of the Jacobian-gradient terms
7. Application to the concrete Ruban coordinate flux

Use actual coordinate representations of the derivative and volume determinant.

**Order:** prove the local Piola identity for **arbitrary smooth** `W` first; only
then specialize using `div_p W = 0`.

Reuse RC6.5.2: `DΦ` / CLE / positive `J` / smooth local+global inverse.

```text
A(p) = DΦ(p)
J(p) = det A(p) > 0
ω(Φ(p)) = A(p) · W(p) / J(p)
```

Also: well-definedness under angular lifts; local chart smoothness;
`(div_x ω)∘Φ = (div_p W)/J`. No global closedness from off-axis polar alone.

Mandatory endpoint: actual divergence-free physical field on the concrete tube
(before/after extension per V3/V4).
## V4 — Global smooth extension

```text
ω_global(x) = ω(x)  if x ∈ certified metric tube
            = 0     otherwise
```

Use **strict** `aStar < a` to prove vanishing on a neighborhood of the tube boundary
(support of W strictly inside the certified chart disk).

Establish:

- Global smoothness on `EulerSpace3`
- Compact support
- Smoothness through the core axis
- Global divergence-free property
- No distributional boundary source

Pointwise zero extension **without** boundary smoothness proof is insufficient.

## V5 — Exact cross-sectional circulation

Prove:

```text
⟨ω(Φ(t,u,v)), T(t)⟩ = G(ξ)
```

using `⟨T, ∂_t Φ⟩ = J`, `⟨T,N⟩=0`, `⟨T,B⟩=0`.

Then:

```text
∫_disk ⟨ω, T⟩ dA = Γ
```

with **explicit** disk measure / normalization. Do **not** replace by
`localFluxNormalized(Γ,Γ)`.

Also: independence of longitudinal section; signed / zero / positive Γ controls.

## Proposed Lean modules

| Module (proposed) | Role |
|---|---|
| `SST/FiniteCore/RubanFiniteCorePiola.lean` | local Piola + V3 |
| `SST/FiniteCore/RubanFiniteCoreExtension.lean` | V4 |
| `SST/FiniteCore/RubanFiniteCoreCirculation.lean` | V5 |

Reuse: T049, tubular differential/determinant/inverse/smooth, Story 3 W/G.

## PARTIAL stop

If Piola identity or global extension smoothness fails: export PARTIAL; do not claim
global div-free field.
