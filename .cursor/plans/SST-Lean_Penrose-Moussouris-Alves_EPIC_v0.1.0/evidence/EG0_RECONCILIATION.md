# E0 baseline reconciliation and P01-S01 intake

Mode `VERIFY_ONLY / NO_ALLOCATION`. This report records the P01-S01 handoff required by the Paper 01 checklist and preliminary source checks for the other intake stories. The release pointer, registry statuses and frozen plan files were preserved. `SHA256SUMS.txt` covers 19 frozen bundle files. All 19 matched, including archived P03 v0.1.0 and active P03 v0.2.0. The extra P07 plan at the bundle root is byte-identical to the active copy under `plans/`.

## Repository baseline

- `HEAD`, `origin/main`, and live `refs/heads/main` on `origin` resolve to `ff8035b5f92c278f7d53431d542390f35c8171e0`. The index was empty. Lean was `4.34.0-rc2` (`6a10ac8c22beadecabdbb0919c2b50214762f91d`) and Mathlib was `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- All 421 LF-normalized input fingerprints in the previous Windows `extended-story08-windows` certificate matched Git objects at the audited commit. The same 421 matched the isolated `.lake/s8` source snapshot. Registry schema 3 contains 94 families. Two input fingerprints differed in the live working tree at entry. The final live comparison identified the following three differences.

| Path | Audited LF SHA-256 | Live LF SHA-256 | Difference |
|---|---|---|---|
| `THEOREM_REGISTRY.json` | `c80895dbe43ba479f2b69ead7a44bed624f505a2261811f02106289905c4df06` | `93d92e0904733cee188ea85336767f3b811d32cc40494e05cb9b4bfa0557997c` | T036 unresolved-obligation text updates the scope of the existing short-window tube atlas. IDs, declarations and status fields agree with Git. |
| `Verification/certify.py` | `1bc31767b6de63389e6fc1e5f8e44665b28eae8320302a1195399ab914cb91b0` | `0bcea616ff5e82e937e6545b1aa54ee07f6e14a7a950c141a3064740788580c7` | Work in progress adds Constructive Euler witness checks and a G6 entry point. |
| `.github/workflows/certification.yml` | `0ca77c4e33db6b8ce071c1714f1462a81d4da08f2f25b457ff3322ab91d7b43a` | `c1c8a33b60e9c86c5ca7c5e2d1b7cfa38fa770c4cfcab1b5017d59d0f4250993` | A concurrent working-tree edit adds SciPy and a Windows Lake discovery probe. It appeared after the initial comparison. |

The certified inputs for this intake come exclusively from the audited snapshot. A replay there measures that revision. The live working-tree versions still differ and are excluded from this evidence. Existing Constructive Euler plan edits, README and validation edits, and other untracked work remain in the main checkout.

At the pinned `SwirlStringTheory` commit `38fc8c3e39b2135d388b324b71fc56be491b9818`, the Canon v0.8.36 formal track and research track LF SHA-256 values match `CANON_MAPPING.json` (`b3736bbf0f32d496a3fad282628b8fdd0102e2f115c8bd22f91b424ab7023419` and `f863dcd51ac75a3f8b56fa210eb022dfd1fd2a114061813d1855bbbb4d58afde`). Rosetta `papers/SST-01_Rosetta/SST-01_Rosetta-v0.8.tex` has LF SHA-256 `9344cb93b224f050f26a158e85b9ccf1cfd659bb5289c1dc2aab64631e78d00b` at that commit and at local upstream-project HEAD `f54f749413793b5a72ded45843a1611fb69a65d0`.

`python -B Verification/export_release.py --verify-only Releases/v0.3.1/RC6.5.2` passed against the accepted working release. The pointer records `WORKING_BASELINE_ACCEPTED=true` and `RELEASE_QUALIFIED=false`. Its source fingerprint is `1d61f4777fb56b56b6599a3159d7f968980f9c98874f96a7fef252503fb260b6` and the archived evidence covers 1,205 declarations. The epic references the audited Git commit above.

## Lean replay evidence

The prior exact-input Windows certificate recorded G0–G4 and G6 `PASS`, including 159 kernel-replayed modules and 2,556 audited declarations. The G5 dependency audits passed with unresolved independent physical obligations. G7–G9 were `NOT_RUN`.

The fresh invocation used `python -B Verification/certify.py --report <report> --evidence-dir <evidence>` in `.lake/s8`. The first run built successfully and failed at G2 when `leanchecker` could not read `Mathlib/Analysis/Calculus/ContDiff/FaaDiBruno.olean.private`. The attempt is retained at `.lake/certification/penrose-eg0/CERTIFICATE.json`. The file was subsequently present and readable. The retry used the same inputs and `LEAN_NUM_THREADS=2`, with a separate report under `.lake/certification/penrose-eg0/retry/`.

| Check | Fresh result |
|---|---|
| G0–G4 | `PASS` in the retry. All 421 input fingerprints match the prior exact-input certificate. The online pin check covered 3 source files, 66 Canon locators, 48 constant locators and 7 Workbench locators. The kernel replayed 159 modules and the axiom audit covered 2,556 declarations. |
| G5 | All dependency audits `PASS`. Independent physical obligations remain `UNRESOLVED`. |
| G6 | Lean boundary examples `PASS` in the retry. That process selected Python 3.13 without NumPy and its Python regression step failed. Running the same `-B -m unittest discover -s Verification -p test_*.py` command on the same snapshot with the installed Python 3.14.3 and NumPy 2.4.4 passed all 227 tests. The standalone run is at `.lake/certification/penrose-eg0/g6/python-unittest.log`. The retry certificate retains its original `FAIL` status. |
| G7–G9 | `NOT_RUN` for independent review, Workbench numerical parity and empirical validation. |

## P01-S01 source and exact witness

The supplied electronic edition matches SHA-256 `bdf1625d531c2175912384a00f956d8786b6c140681b1ebaf24ad2e12b7c9ecd`. The text-layer survey covered all 32 pages. The printed page numbers displayed on the PDF equal the PDF page indexes for the formulas below. Bounding boxes are approximate, in pixels from the top left of 978 × 1265 page renders at 115 DPI.

| Source locator | Reading |
|---|---|
| PDF p. 21, paragraph preceding probability discussion | The open-network norm is the magnitude of the signed evaluation after joining two copies along corresponding free ends. |
| PDF p. 23, Fig. 23, box (207, 220)–(770, 360) | Leg labels `u+v`, `v+w`, `w+u` pair with theta norm `T=(u+v+w+1)!/(u! v! w!)`. The figure includes the absolute value. |
| PDF p. 23, Fig. 24, box (204, 512)–(773, 699) | The isolated `n`-unit has norm `n+1`. |
| PDF p. 24, ratio and expansion, box (210, 282)–(775, 465) | The ratio puts `norm γ = T` in the denominator. The displayed expansion immediately below puts the same `T` in the numerator. The distinction is verified in this electronic edition. The original printed edition was outside this check. |

Exact substitution using Python `Fraction` for the supplied disjoint two-spin-half fixture (`a=b=1`, `norm α=4`, `norm β_x=norm γ_x`) gave the following. The norm inputs and algebraic substitution here precede the independent finite-network enumeration in P01-S03/S04.

| Output label `x` | `norm γ_x` | Norm ratio | Displayed expansion |
|---:|---:|---:|---:|
| 0 | 2 | 1/4 | 1 |
| 2 | 6 | 3/4 | 27 |
| Sum | | 1 | 28 |

## Existing owners checked for P01

| Family | Actual declaration or source anchor |
|---|---|
| T075 | `SST.spinorToSO3_double_cover_kernel`, `SST.spinorRotAxis_holonomy_twoPi_vs_fourPi` in `SST/ElectronClosure/SpinorConfigurationSpace.lean`. |
| T076 | `SST.spinCasimir_eq_three_quarters_hbar_sq`, `SST.spinProj_spectrum_and_su2_covariance` in `SST/ElectronClosure/SpinHalf.lean`. |
| T077 | `SST.twoSpin_dirac_exchange_identity_and_casimir`, `SST.twoSpin_singlet_triplet_decomposition_and_SU2_invariance` in `SST/ElectronClosure/FermionicExchange.lean`. |
| T082 / T083 | `SST.Symplectic.symplecticJ`, `SST.Symplectic.spatialCurl3`. |
| T084 / T090 / T091 | `SST.Relativity.etaMatrix`, `SST.GeometricPhase.phaseFactor`, `SST.GeometricPhase.bishopAngle`. |
| T092 | `SST.Quantum.projectiveBorn_normalized` in `SST/Quantum/HilbertStatesBornRule.lean`. |
| T094 / T095 | `SST.Entanglement.partialTraceB` belongs to T094. `SST.Entanglement.singletCorrelation_eq` and `SST.Entanglement.classicalCHSH_integral` both belong to T095, in `SST/Entanglement/BellCHSH.lean`. |
| T056 / T096 | `SST.FiniteCore.torusNative_pushOff_position`, `SST.Particles.torusCrossingNumber`. |

The named anchors are in the audited declaration inventory. The spin, Born and CHSH endpoints listed in Paper 01 were also located by name in their Lean source files. The relevant metadata is `PROOF_DECLARED` and empirical `NOT_RUN`. The listed families have `CONDITIONAL` physical applicability except T056, which has `NOT_APPLICABLE`. A source search found no `SST.Penrose` namespace, `DoubledSpin` or `thetaNorm` owner. The Lake library can compile unregistered research declarations. Story validation and the production import policy still apply. The planned `SST/Research/Penrose/SpinLabels.lean` and `NetworkNorm.lean` paths remain candidates.

## Other source intake checks

The seven local PDFs match both the file digests and page counts in [`SOURCE_MANIFEST.json`](../SOURCE_MANIFEST.json). Their page counts are 32, 29, 24, 53, 7, 112 and 5, respectively. The following entries are intake evidence within E0.

| Story | Observation | Remaining intake before acceptance |
|---|---|---|
| P02-S01 | On PDF p. 6, Eq. (1) repeats the P01 reciprocal discrepancy. On p. 22, Eq. (18) has a hat on the same spinor on both sides. On p. 23, Eq. (22) prints a nonzero inner product where the prose gives orthogonality. The text-layer survey located the canonical forms on pp. 10–11, the Hamiltonian and quotient on pp. 12–13, the shear form on p. 15, conformal null geodesics on p. 18 and the twistor forms and reduction on pp. 24–26. | Verify formula glyphs before reusing them. Independent sign/index support is needed for any replacement of Eq. (18). |
| P03-S01 | Active plan v0.2.0 and the 24-page source are pinned. Printed page equals PDF page plus 220. | Proof-diagram port and wiring tables, signs and normalization choices. Obtain the second reading for ambiguous diagrams required by the story. |
| P04-S01 | The handwritten scan ends at PDF p. 53, §4, with Eq. (4.35) and the concluding substitution. §§5–6 are absent from this copy. | Keep the duplicate (3.22), suspected exponent in (2.11) and convention in (4.16) identified in the plan as transcription checks. |
| P05-S01 | PDF pp. 3 and 5 are printed pp. 303 and 305. Page 303 divides the determinant by `n!`. Page 305 gives signed isolated norm `(-1)^p (p+1)` and signed theta `(-1)^((m+n+p)/2) u!v!w! (u+v+w+1)!/(m!n!p!)`, with `u=(m+n-p)/2`, `v=(n+p-m)/2`, `w=(p+m-n)/2`. See figure readings below. | Tie the drawn cyclic order to the signed convention with the P03/P04 adapter. |
| P06-S01 | The errata sheet (PDF p. 3) corrects printed p. 23 Eq. (2.2.9) to `t₂=j₃+j₁−j₂` and says p. 68 was omitted in the numbering. For printed p. 75 Fig. 4.11b it gives both corrections. The dotted lines connect `d` and `d′` to the endpoints of edge `x`. The edge between `d₁` and `d₂` is `j₅`. This latter label is legible in the supplied scan, extending the truncated reading in the frozen plan. | Check the corrected drawing against the original figure and verify source signs and phase conventions through the relevant chapter scans. |
| P07-S01 | PDF pp. 4–5 (printed pp. 415–416) show the extra `2` in Eq. (36), the `x²+y²−1−τ²` log argument in Eq. (38), and `1−v_S²` in the denominator in Eq. (43). Both bundled Python reference scripts reran and matched their frozen stdout under SymPy 1.14.0. | The script replays check exact symbolic examples. Formalization and source-correction acceptance remain subject to the story gates. |

P05 drawing readings use the page layout for cyclic order. In Fig. F, the two upper legs of `X` are `M,N`. Fig. G puts one vertex on each leg and joins them by a label-1 edge, with outgoing labels `M−1,N±1`. Fig. H places a second pair above these, joins it by another label-1 edge and ends at `M−2,N±2` or `M−2,N`. The intermediate labels are `M−1,N±1`. Fig. I uses one pair with label-2 exchange and outgoing labels `M,N`. Reading clockwise from the upper leg at each drawn trivalent vertex gives `(upper, exchange, lower)` on the left and `(upper, lower, exchange)` on the right. This records the drawing order independently of the sign proof.

## First handoff status

| Plan item | Status |
|---|---|
| P01-S01 | Source and registry intake completed against the audited Git snapshot. The live working-tree differences are documented above. |
| E0 / EG0 | Open. The exact-input baseline has historical full certification and fresh gate evidence as described above. Story-specific intake remains open, including the P03 wiring tables and independent check of ambiguous diagrams. |
| E1 onward | `NOT_RUN`. The P01 handoff checkpoint and EG0 precede implementation of P01-S02 and other dependent stories. |

## E0 closeout

The audit was repeated at the start of the next tranche. `HEAD` and the live remote ref still match the audited SHA. The same Lean and Mathlib pins, Canon/Rosetta hashes, 19 bundle checksums, seven PDF hashes and seven page counts were verified again. The release exporter again passed in verify-only mode for RC6.5.2. The pinned checkout's Lean import graph for `SST`, `SST/**` and `Verification/**` has 185 modules and 517 local import edges, with no cycle. The certificate and regression logs above still bind the same 421 inputs.

The live certificate-input differences are documented and excluded by retaining the exact audited Git snapshot as the baseline. In addition to the prior registry and certification-runner changes, the concurrent CI workflow now has LF SHA-256 `74a51ef638edbf7d4891d8df3ec5862650349b2ea1a4d5afc6cae0fbeec7a6f4`. The live `Verification/release_pipeline.py` is `dad8be66032d1684f473898f2387b9fd2edcb04c90bf2b36d46be32ed7fd9a1b` (audited `c3bc41e8ff895377c15d985b4f7fd8147432f1efe066eb5d72fcee156fe77006`). The live `requirements-release.txt` is `6baa878c318cf828773442e90a0ed991ff2d0ca00aeaabc7f6edb09dc1f29d45` (audited `5c12d85e7c08038d1dd9ffbf8119d12ce808885230a47e2bf65dcd9f114659d5`). Those are unrelated local versions. They are outside the scope of the baseline finding and remain part of the user's working tree.

| Intake | Closeout evidence |
|---|---|
| P01-S01 | First handoff above. The source and registry reconciliation is complete for the audited snapshot. |
| P02-S01 | Surveyed PDF pp. 6, 10–18 and 22–26, checking the formula images against the text layer and recording the three discrepancies above. Eqs. (3)–(5) give `dp_a ∧ dx^a`, `p_a dx^a` and the `∂p ⊗ ∂x − ∂x ⊗ ∂p` bracket order. Eqs. (6)–(8) give the quadratic Hamiltonian, the convention `χ(f)={H,f}` and the half-antisymmetrized variation. Eq. (9) is the shear form relative to the symplectic structure. Eqs. (11)–(21) cover momentum, spinor transformation and null-line incidence; (22)–(27) cover the orthogonality discrepancy, twistor line constructions, the twistor forms and reduction. The conformal rescaling in Eq. (17) is `ĝ=Ω²g`. Preserve Eq. (18) as a source issue and use an independently justified convention before implementing the transform. Metric calibration and the SST interpretation remain later obligations. |
| P03-S01 | [Source wiring and declaration audit](P03_S01_SOURCE_WIRING.md). The working proof inputs have explicit port, orientation and coefficient records. Enlarged source reads and independent finite calculations resolved the listed wiring choices. Independent second-reader review was `NOT_RUN`. A later ambiguous source reading still requires a second reader before use. |
| P04-S01 | PDF p. 18, Eq. (2.11) prints the first exponent with `−bc`, while the preceding interchange text gives `ab` for `ABC→BAC`. Preserve both readings and derive the correct orientation rule from the permutation in P04-S02. PDF p. 31 uses `(3.22)` both for the vanishing criterion and for the two-index-pair determinant definition. PDF p. 44 has the convention-dependent `κ=−1/4` next to (4.16). PDF p. 53 is the last supplied page and ends within §4. §§5–6 and their claimed original proofs are absent. The positive-norm, projector and directional candidates remain separate from the manuscript claims. |
| P05-S01 | Formulas and F–I adjacency recorded above, with the left/right cyclic orders explicit. Later normalization and backaction checks must respect the source's fixed wiring. |
| P06-S01 | Checked the errata against the originals at printed pp. 23 and 75 (PDF 27 and 78). Printed p. 30 (PDF 34), Eq. (2.3.1), repeats carrier `(2)` on the two third components. Printed pp. 35 and 38 (PDF 39 and 42) contain the product-norm assertion, contradicted by the singlet eigenvalue `−3/4` for two spin halves versus `j₁j₂=1/4`. Printed p. 35, Eq. (2.3.14), has the plus sign in front of the triple product. With `[A,B]=AB−BA` and the chosen right-handed epsilon, contraction over the shared middle spin gives the negative sign. Printed p. 102 (PDF 105) typesets (5.3.29) with a handwritten correction of the section number to `2`. Recoupling phases and rigorous continuum claims remain later obligations. |
| P07-S01 | Visually checked the three formulas on printed pp. 415–416 (PDF 4–5). Eq. (36) adds a factor 2 to the dimensionless ratio that follows from the energy and flux normalization in Eq. (33). Eq. (38) yields `β_y=4/3` at `x=1/2,y=τ=0` instead of `−1/2` from the exact smooth branch. Eq. (43) has `1−v_S²`, whereas the branch with `v_z=0` and `|v_S|=1` requires denominator `1−v_z=1`. Keep normalized fields separate from SI potential mappings. The existing declaration owners include `SST.MaxwellFieldsOn` (T073), `SST.Radiation.waveEnergyDensity` (T089), `SST.Helicity.local_balance` (T010), `SST.ThinTube.RibbonPairDeformation.linking_eq` (T015) and `SST.Symplectic.spatialCurl3` (T083). |

**EG0 `PASS` for intake on the audited snapshot.** The source errata, absent scan sections, and deferred proof dependencies are recorded above. The independent proof review of EG11 and the empirical gates remain `NOT_RUN`. P01-S02 may begin as a bounded research story with the certified baseline and unrelated local work separated. EG1 requires later norm and wiring stories as well.
