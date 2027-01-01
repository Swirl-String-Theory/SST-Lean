# Integrated dependency DAG

The arrows mean "mathematical or source prerequisite", not causal physics. Physical-carrier edges mean only sharing a type and proof obligation. No node is automatically implemented.

```mermaid
flowchart TD
  G0["EG0: frozen sources + live baseline"] --> A["P01 labels & reference norms"]
  G0 --> B0["P03 diagram primitives"]
  A --> B["P03 sign/norm adapter"]
  B0 --> B
  B --> C["P01 probability + P03 Reidemeister/TL"]
  C --> D["P04 normalized CG trees / directions"]
  D --> E["P05 transfer instruments / POVM / Gram"]
  D --> F["P06 CG overlap / pentagon / geometry"]
  E --> F
  G0 --> M["P02 radar / metric / symplectic"]
  A --> M2["P02 directional cross-check"]
  M --> M2
  M --> L["P06 Lorentz & massive relative helicity"]
  F --> L
  G0 --> H["P07 Euler potential / helicity / Maxwell"]
  H --> I["P07 Bateman / explicit finite initial data"]
  H --> J["P07 null stress"]
  I --> J
  J --> K["P07 dust / 2D reduction / NLED (scoped)"]
  C --> X["Physical SST carrier obligations"]
  E --> X
  F --> X
  M2 --> X
  L --> X
  I --> X
  K --> X
  X --> Q["Verification decision — stop before allocation"]
```

| shared dependency | owner | consumers | reason |
|---|---|---|---|
| Frozen intake | all S01 | all | source hashes + live baseline first |
| Doubled labels | P01-S02 | P03-S03, P04-S04–S06, P05-S02–S03, P06-S02/S05 | one admissibility/dimension type |
| Minimal signed norm | P01-S03 + P03-S02–S04/S09 | P01-S04–S05; P04-S02–S04; P05-S02 | explicit conversions, no cycles |
| Local diagram calculus | P03-S04a–d | P04-S02/S03, P06-S04/S07 | generic vs specialized bracket distinction |
| Positive tree semantics | P04-S04/S06/S07 | P05-S03–S06; P06-S05 | fixed wiring and recoupling |
| Direction criterion and probe | P04-S08/S10/S11, P01-S06/S07 | P05-S04–S09 | finite mean/variance, PSD rank and reflection |
| Actual sequential instrument | P05-S04/S05 | P04-S09, P06-S03 | no replacement by IID assumption |
| Joint direction limit | P05-S07–S09 | P06-S03 | common state, orientation, conservative bound |
| Compact recoupling | P06-S05–S08 | P06-S09/S12 | exact finite vs asymptotic/distributional |
| Radar/metric types | P02-S02–S08 | P06-S10/S11, P07 only units/physical guard | no dynamical substrate inference |
| Lorentz / relative helicity | P06-S10/S11, existing T081/T084 | P06-S12, compare P07 null stress | massive and null disjoint |
| Effective EM potential | P07-S02/S03 | P07-S06/S07/S11, physical bridge only | homogeneous identities and helicity |
| Bateman construction | P07-S04 | P07-S05/S06/S07/S10 | field and exact identities |
| Finite initial field | P07-S06 | P07-S11 | independent projected vorticity carrier route |
| Null dust and reduction | P07-S07/S08 | P07-S09/S11 | branch and incompressibility guard |
| NLED | P07-S10 | P07-S11 | local algebraic invariants, not quantum closure |
| Shared physical boundary | P01-S08, P02-S10, P03-S10, P04-S12, P05-S10, P06-S13, P07-S11 | final review | one obligation ledger, no assumed bridge |

P07 and the independent P02 core are not blocked by spin-network algebra; prioritize either if user directs. Mathematical proof scope can close while continuum or physical branches remain DEFERRED/BLOCKED. No sub-agent or parallel execution implied by graph.
