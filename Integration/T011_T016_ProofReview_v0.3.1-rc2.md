# T011–T016 statement/proof review (RC2)

Review date: 2026-12-12. Modules under `SST/ThinTube/` and related helicity structures.

## Method

Statement-by-statement check of conclusions, explicit hypotheses, structure-inherited assumptions, proof dependencies, witness status, and Canon fidelity. The unit-circle `BSFilament` (T023 / Route B) is **not** treated as non-vacuity for unrelated ThinTube structures.

## Family summary

| ID | Focus | Review verdict | Witness / gap |
|---|---|---|---|
| T011 | Thin-tube energy identities | PASS (conditional) | Algebraic; no new RC2 gap |
| T012 | Circulation / linking scaffolding | PASS (conditional) | Relies on declared linking hypotheses |
| T013 | Writhe / geometric helicity links | PASS (conditional) | Continuous geometric definitions |
| T014 | Ribbon / framed helicity | PARTIAL | Needs concrete framed ribbon witness beyond Ruban metadata |
| T015 | Self-realization / self-linking | PARTIAL | Analytic Ruban `SL_native` labels exist (T036); full geometric self-realization still open |
| T016 | Multi-tube / EmbeddedTubularChart | PARTIAL | Chart hypothesis external; unit-circle does not discharge multi-tube |

## Structures of emphasis

### `GaussDegreeData`
- Conclusion: degree/linking data packaging for Gauss-map style arguments.
- Hypotheses: declared degree/linking inputs; no silent promotion from discrete seeds.
- Witness: abstract; no concrete Gauss-map witness for Ruban in Lean.
- Status: retain conditional VERIFIED; obligation — concrete degree witness for A008 analytic curve.

### `PairRealization`
- Conclusion: pair (tube, companion) realization for mutual linking.
- Hypotheses: geometric pair data supplied.
- Witness: not the unit-circle filament.
- Status: UNRESOLVED existence for Ruban-framed companion ribbon.

### `SelfRealization`
- Conclusion: self-linking / self-ribbon realization.
- Hypotheses: framed ribbon on a closed curve.
- Link to A008: `SL_native(m)=m-6` is a topological label (T036), not a Lean self-ribbon construction.
- Status: PARTIAL — labels formalized; geometric self-ribbon open.

### `EmbeddedTubularChart`
- Conclusion: local tubular chart with positive radius.
- Hypotheses: external chart certificate (`T049` / ThinTube).
- Status: correctly conditional; B007 reach not transferred; A008 reach candidate remains UNRESOLVED.

## Non-vacuity discipline

- Do not cite unit-circle `BSFilament` as non-vacuity for T014–T016.
- Do not cite Ruban SHA or metadata certificate as a smooth framed ribbon.
- Distinguish analytic curve / sampled polygon / framed ribbon / finite-core tube (`RubanGeometryObjectKind`).

## Registry actions

- No declaration inflation.
- Open obligations remain recorded under T014–T016 / T036 / T049.
- Scientific status: EXPLORATORY / NOT CERTIFIED.
