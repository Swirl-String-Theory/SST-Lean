# T012 sub-obligations

| ID | Mathematical scope | Status and evidence |
| --- | --- | --- |
| T012-A | Gauss integral and integer degree for arbitrary separated cores supplied with `GaussDegreeData` | Conditional. `SST.ThinTube.gaussLinking_eq_degree` uses the sheet, area and signed-count hypotheses in the supplied data. `SST.ThinTube.Hopf.hopfShift_degree_eq_neg_one` shows any such data for the shifted Hopf cores has degree −1. It uses their exact integral directly and requires no separate choice between the two computed regular values. |
| T012-B | Degree-zero abstract witness for separated coplanar circles | Constructed by `SST.ThinTube.Witness.coplanarData`. Its abstract normalization and zero-data construction do not furnish canonical area and nontrivial sheets for a general Gauss map. |
| T012-C | Concrete Hopf separation, Jacobian and regular fibers | Constructed. `hopfShift_fiber_yMinus`, `hopfShift_fiber_yPlus`, the corresponding regularity lemmas and signed counts are in `SST.ThinTube.Hopf`. The fibers have different unsigned counts and equal signed counts at the two computed values. |
| T012-D | Exact integrals for specified oriented Hopf cores | Unconditional. `hopfShift_linking_eq_neg_one` and `hopf_linking_eq_neg_one` give −1, and `hopfReversed_linking_eq_one` gives +1. The proof uses Green's theorem, an excised square at the pole, and the vanishing error limit. General degree data are absent from these endpoints' hypotheses. |
| T012-E | Realization of general or canonical nonzero `GaussDegreeData` | Open. Construct the normalized sphere measure, measurable sheets and signed fibers. Prove the absolute-Jacobian change of area and global almost-everywhere signed-count constancy. The same outstanding obligations include a canonical nonzero inhabitant for the concrete Hopf pair. |

The register assigns each T012 declaration to one sub-obligation. Its mathematical scope and witness status are explicit. `PROOF_DECLARED` records the source inventory. The certification report derives `KERNEL_CHECKED` independently from the observed G2–G4 checks. These are mathematical constructions and identities with physical applicability and provenance independence marked `NOT_APPLICABLE`. Empirical validation remains `NOT_RUN`.

The conditional bridges to T009–T011 still require their own Euler, circulation and thin-tube hypotheses. T013 gives a separate degree-free homotopy proof. See [the Gauss homotopy proof plan](../Research/EulerReuse/GAUSS_HOMOTOPY_PROOF_PLAN.md).
