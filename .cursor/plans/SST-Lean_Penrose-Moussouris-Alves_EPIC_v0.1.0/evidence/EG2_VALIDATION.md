# E2 planar matchings, Reidemeister moves and state sums

Mode `VERIFY_ONLY / NO_ALLOCATION`. Baseline `ff8035b5f92c278f7d53431d542390f35c8171e0`, Lean `4.34.0-rc2` and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`. Sources, scans and conventions are bound in [EG0_RECONCILIATION.md](EG0_RECONCILIATION.md), [P03_S01_SOURCE_WIRING.md](P03_S01_SOURCE_WIRING.md) and [EG1_VALIDATION.md](EG1_VALIDATION.md). The P03 v0.2.0 plan and its audit-only predecessor remain byte-exact. The research builds use their own object directory and the E1 modules. They have no production imports into `SST.lean`.

| Story | Implemented and checked scope |
|---|---|
| P03-S04a | `temperley_lieb.py` restricts the E1 typed pairing representation by a nonalternating-endpoint check. It composes by connected paths and circles. `TemperleyLieb.lean` establishes the two neighboring cup-cap relations in the separate binor representation at −2. The abstract coefficient algebra uses the loop parameter over a commutative ring. The reference checks widths 0–4, both snakes, the circle and distant commutation. |
| P03-S04b | `Reidemeister.lean` proves generic inverse and braid identities, both curl factors, the six typed three-strand certificates and preservation in word contexts. `kauffman_bracket.py` checks the same local moves in the planar basis, then closes and rotates the results and tests left/right bends. The signed crossing of a vertical braid and the writhe at a bend have distinct meanings. |
| P03-S04c | `KauffmanBracket.lean` uses `LaurentPolynomial ℤ`, its ring homomorphism at $A=-1$, loop counting and writhe corrections. The executable state sum directly enumerates all smoothings with a separate component algorithm. Exact coefficients agree with successive Temperley–Lieb multiplication for all seven two-braid fixtures. No inversion of the loop polynomial occurs. |
| P03-S04d | `KnotInformationLoss.lean` checks coincidences at $A=-1$, generic inequalities and a factorization obstruction. A crossing switch preserves the specialized local operator and therefore any common evaluation context. The certified fixtures concern unframed link diagrams. Physical twist, framing, carrier geometry and exchange remain separate. |
| P03-S05 | `SpinOneBinor.lean` uses three symmetric coordinates and the $MJ$ traceless-matrix map, proves the determinant-one intertwiner and the T076 Pauli trace identities. E1 supplies the T077 rank-one and rank-three projectors. The six-port conversion is checked on all 64 inputs. Exact Gaussian-integer fixtures check its phase against the $i\epsilon$ vertex on all 27 triples of vector coordinates. This is the two-strand representation scope. |
| P03-S06 | `cubic_states.py` independently searches proper colorings and contracts signed epsilon components. `Verification/PenroseCubic.lean` certifies the finite coloring and epsilon witness totals. The reference detects spherical components from face orbits, with explicit theta, tetrahedron, prism, cube and bridge controls. $K_{3,3}$ has 12 proper colorings, divided into six positive and six negative contributions. Petersen has none. |
| P03-S07 | The edge sum is an integer polynomial of the loop value, calculated by all doubled-track states. The independent graph contractions agree with evaluation at 3 and with the normalized evaluation at −2 on the checked spherical fixtures. A cancellation ratio is undefined at zero. |
| P03-S08 | `DirectedStates.lean` proves the sign–cycle parity relation, invariance under two transpositions, the Euler parity step and equality of the two loop-sign normalizations under that parity. The separate directed enumerator agrees with the expected graph values on the same fixtures, including disconnected and vertex-free controls. |

## Matching and link scope

Every internal identified endpoint in a stack has degree two and every outer endpoint has degree one. Path contraction preserves the full stack connectivity, so the pairs on the outer boundary and the closed-circle count are independent of where the stack is grouped. Juxtaposition uses disjoint path and circle sets. Since nonalternating pairs have disjoint arcs in a disk, stacking such representatives gives another planar matching on the remaining endpoints. This proves the matching basis laws without assuming the signed representation is faithful. The concrete signed model applies the two snake equations to remove a neighboring double turn. Loop closure gives −2 and disjoint operators commute. The scalar identities checked by Lean use the adjacent algebra interface and the independent three-strand binor realization.

For Reidemeister II the two crossing factors multiply to the identity at $\delta=-A^2-A^{-2}$. For III the cubic expansion has difference $A+A^{-1}\delta+A^{-3}$ times the difference of the two neighboring turnbacks. It vanishes. The inverse and four mixed variants use inverse multiplication, with their sign words recorded separately. A common cup, cap, composition, tensor or closure context applies the same linear map to both sides. Rotating a cut changes the ordered endpoints by a disk rotation and may exchange the roles of the two smoothings. In particular a curl with opposite cap and cup sides uses the opposite oriented writhe from the sign of its vertical crossing. The fixture checks both signs, both sides and both cap choices, and records the oriented sign used for normalization.

The multiplicative bracket uses one loop factor per circle and assigns 1 to an empty diagram. For a nonempty diagram the usual smoothing bracket uses one fewer loop factor and the writhe factor is $(-A^3)^{-w}$. These choices make both oriented curls cancel. Under mirroring the state exponents and writhe change sign, with the same circles. The use of local normalization is the standard Kauffman bracket argument. The geometric identification of the named witnesses uses the standard closures of two-strand torus braids, with the local sign convention fixed above. The passage from arbitrary embedded carriers to a planar diagram remains open in Lean. [Kauffman, *Knots*](https://homepages.math.uic.edu/~kauffman/Tots/Knots) · [Torus braid presentations, Fig. 8](https://d-nb.info/1163527467/34#page=18)

| Power | Closure | Multiplicative value at −1 | Normalized Laurent polynomial |
|---:|---|---:|---|
| 0 | two-component unlink | 4 | $-A^2-A^{-2}$ |
| ±1 | unknot | −2 | 1 |
| 2 | Hopf link | 4 | $-A^{-2}-A^{-10}$ |
| −2 | mirrored Hopf | 4 | $-A^{2}-A^{10}$ |
| 3 | trefoil | −2 | $A^{-4}+A^{-12}-A^{-16}$ |
| −3 | mirror trefoil | −2 | $A^{4}+A^{12}-A^{16}$ |

For each witness pair the normalized Laurent values differ. Since this polynomial is invariant under the normalized diagram moves, it distinguishes the indicated unframed link types. The specialized crossing operator identifies over and under, so equality of the specialized values loses that information. The non-factorization theorem prohibits any deterministic decoder of a label that separates such a pair from just the specialized scalar. Jones completeness and a general Lean theorem for the $(-2)^c$ collapse of arbitrary links are outside this scope.

## Color and state-sum scope

Use the clockwise port order of P03 pp. 234–240 and the two-strand form $J$. The raw paired Pauli basis is $D_a=i\sigma_aJ$, so $D_aJ=-i\sigma_a$. The contraction of two alternating edges on symmetric pairs is the bilinear pairing $-\operatorname{tr}(MJNJ)$. Thus on $D_a/\sqrt{2}$ it is the ordinary delta pairing by the Pauli pair trace. An exact Gaussian-integer check gives $2\delta_{ab}$ on the raw basis for all nine pairs. The exact six-port test gives the contraction of $u-v$ against the three raw $D_a$ as $4\epsilon_{abc}$. The factor $i/\sqrt{2}$ after the raw three-bar reduction, and the factors $1/\sqrt{2}$ on the three legs, give $i\epsilon_{abc}$. Reversing the cyclic order changes its sign. The bilinear pairing and the Hermitian inner product have distinct definitions.

For a proper coloring of a spherical rotation component, the edges colored 0 and 1 form disjoint alternating even cycles. For each oriented cycle of $2m$ vertices, the local epsilon factors give $(-1)^m$ when the third edge is on the same side at every vertex, with one extra minus for each third edge on the opposite side. The parity of the number of third-edge endpoints on the inside is even. Each other two-color circuit inside contributes an even number of vertices. Third edges wholly inside use two of those vertices, and an edge that cuts from the inside to the cycle uses one. A chord within the cycle contributes two endpoints to the side count. Summing over the cycles gives $(-1)^{V/2}$, canceled by the $i^V$ of the contraction. To certify the listed rotations, thicken the vertices to oriented disks and attach bands along paired darts. The face orbits are the boundary cycles of this surface. Cap each boundary by a disk. Each listed spherical component is connected and has Euler characteristic 2, which identifies the closed orientable surface as a sphere. The separate Lean certificate proves the finite counts. The general spherical sign argument here uses Jordan separation as a mathematical argument and has no corresponding general Lean graph theorem.

For the state sums at loop value 3, expand an epsilon vertex to a triangle and contract two adjacent epsilon tensors to the difference of the straight and crossed double-edge wirings. Each selected switch then contributes its minus and each circuit contributes 3. The binor model gives the same double-edge polynomial at −2 with the factor $(-1/4)^{V/2}$ on vertex-bearing components. The factor follows from $i/(4\sqrt{2})$ at each raw vertex, with $2^E$ from squaring the raw width-two bars at the edge seams and $3V=2E$. Alternatively replacing each raw three-bar vertex by $4(u-v)$ yields the two directed routings, with one minus per switched vertex and the factor $(-1/2)^{V/2}$. On the spherical components the parity is $V/2\bmod 2$. The all-positive cycles are the rotation faces and changing a cubic turn composes with two transpositions. This gives the positive-loop directed expression and is checked separately in Lean. The local reduction argument and the exact multi-solver fixtures establish the scoped comparisons. A general Lean translation of an arbitrary cubic graph into the full contraction algebra is deferred.

| Fixture | (V,E,F) per vertex-bearing component | Proper colors | Signed epsilon | Both normalized edge sums and both directed sums |
|---|---|---:|---:|---:|
| theta | 2,3,3 | 6 | 6 | 6 |
| tetrahedron | 4,6,4 | 6 | 6 | 6 |
| triangular prism | 6,9,5 | 6 | 6 | 6 |
| cube | 8,12,6 | 24 | 24 | 24 |
| bridge | 2,3,3 | 0 | 0 | 0 |
| $K_{3,3}$ | 6,9,3 | 12 | 0 | outside spherical scope |
| Petersen | 10,15,3 | 0 | 0 | outside spherical scope |

The theta edge polynomial is $ν^3-3ν^2+2ν$. Its directed list is $(+,3),(-,1),(-,1),(+,3)$. The exact cancellation ratios at 3 and −2 are respectively 11 and 7/6 for theta, 101 and 5/2 for the tetrahedron, 971 and 11/2 for the prism, and 2139 and 23/8 for the cube. Both ratios are undefined for the zero bridge evaluation. Disconnected theta components give 36. A vertex-free circle is handled as its own color factor 3 and its own formal polynomial $ν$. Empty sums use the one empty state.

## Verification commands

- `py -3.14 -B -m Verification.penrose_eg2 -v` runs the exact E2 reference fixtures.
- Compile the research files with `lake env lean -DwarningAsError=true -o <object-root>/Research/Penrose/<module>.olean Research/Penrose/<module>.lean`, setting `LEAN_PATH` to an object root also containing the E1 products. E2 build order is `TemperleyLieb`, `Reidemeister`, `KauffmanBracket`, `KnotInformationLoss`, `SpinOneBinor`, `DirectedStates`.
- `lake env lean -DwarningAsError=true Verification/PenroseCubic.lean` checks the finite Lean witnesses separately.
- The standalone evidence preserves the existing edits to root `VALIDATION.md`. Independent proof review, Workbench parity and empirical validation are `NOT_RUN`.

## Gate outcome

**EG2 `PASS` for the scoped P03-S04a–d and P03-S05–S08 results above.** All six E2 research modules and the finite cubic certificate compiled with warnings treated as errors and passed kernel replay. The transitive axiom audit checked 52 public theorem declarations and found only `propext`, `Classical.choice` and `Quot.sound`. All six exact E2 tests and all six E1 regressions passed.

The separate certification on the audited snapshot passed G0–G6 with 159 replayed modules, 2,556 audited declarations and 227 passing regressions. All 421 audited input fingerprints matched the prior EG1 certificate, and all 19 frozen bundle fingerprints matched the manifest. Logs and reports are in `.lake/certification/penrose-eg2/`. The standalone Lean and Python checks cover the new research files.

The repeat of `py -3.14 -B Verification/certify.py` on checkout `b0398dcd` also passed G0–G6. It replayed 159 production modules, audited 2,556 registered declarations, separately checked the two constructive Euler verification modules and their 13 public endpoints, and passed all 237 regressions. The repeat report and logs are in `.lake/certification/penrose-eg2/live/`.

The checkout advanced from `ff8035b5` to `b0398dcd` during execution. Eighteen of the 23 initial tracked working-copy paths matched their initial byte hashes. The constructive Euler epic, its Story 01 file and `VALIDATION.md` changed in intervening commits. The working copies of `README.md` and `THEOREM_REGISTRY.json` also differed at the final comparison. All E2 deliverables were added as new untracked files.

General embedded diagram soundness and the full cubic graph state-sum equivalence remain open as Lean obligations. The next epic tranche is E3.
