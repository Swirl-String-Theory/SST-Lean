# Axioms and hypotheses

The SST library accepts the following Lean foundations in the transitive dependency sets of its declarations.

- `propext` gives equality of logically equivalent propositions.
- `Classical.choice` supplies classical choice from nonempty types.
- `Quot.sound` gives equality of quotient representatives related by the underlying relation.

`Verification/AxiomAudit.lean` reports the actual set for every registered theorem. Some theorems have an empty set. The audit fails on project axiom declarations or any dependency outside the three-name allowlist, including `sorryAx` and native evaluation trust axioms. The build treats Lean's proof-placeholder warnings as errors.

Model declarations and hypotheses have a separate role. For example, the Swirl Clock bounds follow from the defined square-root function and the specified speed domain. The local density link assumes the kinetic energy-density formula. The horn reconstruction substitutes electron-calibrated data. Express these inputs as definitions or hypotheses so they remain visible in the statement and registry. The physical clock interpretation and the values of open response parameters require external evidence. [Lean proof validation reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
