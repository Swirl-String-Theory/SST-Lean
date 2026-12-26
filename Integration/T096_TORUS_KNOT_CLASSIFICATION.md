# SST_T096 · Torus-knot classification and spinorial ladder

The input records positive coprime winding labels and mirror orientation.
Crossing number, braid index and Seifert genus use the standard torus-knot
formulas. The integral Alexander polynomial is defined by a product of
cyclotomic factors. Coprimality makes the intersection of the two winding
divisor sets the singleton {1}; product rearrangement proves the
Alexander identity, degree formula and invariance under swapping windings.

| Windings | Alexander polynomial | Degree | Determinant |
| --- | --- | ---: | ---: |
| 2,3 | X² − X + 1 | 2 | 3 |
| 2,5 | X⁴ − X³ + X² − X + 1 | 4 | 5 |
| 2,7 | X⁶ − X⁵ + X⁴ − X³ + X² − X + 1 | 6 | 7 |
| 3,4 | X⁶ − X⁵ + X³ − X + 1 | 6 | 3 |

The supporting draft lists determinant 1 for T(3,4). The integral
polynomial evaluates to 3 at −1. Its degree distinguishes it from the
trefoil, and its determinant distinguishes it from T(2,7).

The winding energy is quadratic with a positive stiffness. Its unique
unrestricted integer minimum is 0; its odd-integer minima are ±1.
Adding the winding to pq gives the conditional Canon ladder 2q ± 1.
The choice of the odd sector is a superselection input.

[Lean module](../SST/Particles/TorusKnotClassification.lean)
