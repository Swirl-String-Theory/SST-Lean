# RC10 P3 / P5 / P6 · Formal Lean Bridges & `T001–T081` Back-Mapping

## 1. Story P3 · Whole-Space Affine Twist Energy (`Verification/WindingEnergyBridge.lean`)

`lake env lean -DwarningAsError=true` **PASS** (SHA-256 `4E4AF2AE2960FA6DF9DF29AC4539DAA1536B776D47A13191FE59254753FAD5EC`; all 6 audited endpoints use `[propext, Classical.choice, Quot.sound]`):
- `integrable_biotSavartCrossEnergy`, `biotSavart_affine_kineticEnergy`, `biotSavart_affine_energy_increment`: lifts `T046` from finite-dimensional spaces to whole-space Biot–Savart kinetic energy `E(ω₀ + m ω₁) = E(ω₀) + m c₁ + m² E(ω₁)` via `T015` `L²` bounds.
- `biotSavart_affine_unique_int_minimizer`: connects directly to `T053` integer twist-sector selection (`|m* - m₀| < 1/2` ⇒ unique integer minimizer `m₀ ∈ ℤ`).
- `energy_minimizer_eq_pq_iff` & `zero_circulation_energy_control`: explicitly separates topological zero-linking (`m = pq`, `T056`) from the energy minimizer `m*` and verifies `Γ = 0 ⇒ E = 0`.

## 2. Story P5 · Classical Impulses, KKS Presymplectic 2-Form & Spin-½ Boundary (`Verification/ImpulseActionSpin.lean`)

`lake env lean -DwarningAsError=true` **PASS** (SHA-256 `A682272F8CB1EB1135A0E2A7FB46B2B3AA406F611F51B3DA3506B6E4FA71DF2E`; all 6 audited endpoints use `[propext, Classical.choice, Quot.sound]` or no axioms):
- `hydroLinearImpulse_origin_shift` & `hydroLinearImpulse_origin_invariant_of_zero_mean`: exact origin-shift law for `P_hd = ½ ∫ x × ω`, proving strict origin-invariance whenever `∫ ω = 0` (`PO-S4-MOM-01`, `T049`).
- `hydroAngularImpulse_origin_shift`: exact origin-shift law for `J_hd = -(1/2) ∫ ‖x‖² ω`.
- `kksForm_skew` & `kksForm_degenerate_along_omega`: proves skew-symmetry and the exact vortex-line reparametrization kernel (`η = f • ω`, `T047`) of the Marsden–Weinstein / KKS presymplectic 2-form `Ω_ω(η₁, η₂) = ∫ ⟨ω, η₁ × η₂⟩`.
- `classicalImpulse_does_not_claim_spinHalf`: explicitly separates classical `J_hd` (`SO(3)`) and `T081` rapidity/clock identities from quantum spin-½ (`SU(2)` + `ħ`, `PO-S7-SP-01`).

## 3. Story P6 · EM Coupling Independence Audit & `T059` Falsification (`Verification/EmIndependenceAudit.lean`)

`lake env lean -DwarningAsError=true` **PASS** (SHA-256 `08551ED6EAB93A2FD8D5AB9E9B1C94C0FF85CF909432E261C7D7435ED599FCE6`; all 4 audited endpoints use `[propext, Classical.choice, Quot.sound]`):
- **Dependency-chain provenance (`T037`, `T007` vs. `T033`):** `InputProvenance` and `ClosureStatus` explicitly classify the `T059` identification `b² = (9/5)(α/π)` as `targetCalibrated` / `targetDependent`.
- **`T058` proportional-current no-go & `g = 2` criterion:** `no_anomalous_g_of_proportional_current` proves `j = (Q/M) p` forbids `g ≠ 1`; `g_eq_two_iff_correction_moment_eq_orbital` and `correction_moment_ne_zero_of_g_ne_one` prove that `g = 2` requires a non-proportional correction current whose cross-moment equals `(Q/M) L`.
- **`T059` second-order falsification bound:** `t059_second_order_falsification_gap` proves `|(-141/200) - (-328478965579/10^12)| > 0.376` (`> 114%` discrepancy vs. QED `C₂`), falsifying the standalone scalar `T059` ansatz at `O((α/π)²)`.

## 4. Complete Epic Back-Mapping to `T001–T081`

| Story | Lean Verification Module(s) | Connected `T0xx` Families | Status / Remaining Open Gap |
|---|---|---|---|
| **P1 / P1A** | `RubanPressureResidual.lean`, `AntipodalObstruction.lean` | `T036`, `T047`, `T049`, `T061/T062`, `T064`, `T065` | Native circular-core `T(2,3)` `OBSTRUCTED` over `SE(3)` (P1 complete; P1A kernel-verified). |
| **P2** | `TorusTubularCertificates.lean` | `T002–T003`, `T009`, `T011–T016`, `T036`, `T047`, `T049`, `T054–T057`, `T059` | Local `J > 0` (`T(3,2)`, `T(2,5)`) + `T056`/`T015` linkage verified; global metric reach open. |
| **P3** | `WindingEnergyBridge.lean` | `T015`, `T017–T018`, `T046`, `T053`, `T056`, `T062` | Exact whole-space quadratic law + `T053` integer minimizer verified; direct `ΔE(m)` interval estimator open. |
| **P4A / P4B** | `FreeBoundaryCorrection.lean`, `VariationalEulerBridge.lean` | `T017–T018`, `T036`, `T049`, `T063–T065` | `n = 2` area-preserving map, tubular injectivity, polar area lemma, and Lamb–T064 equivalence verified; global critical-point existence & breathing-tube route open. |
| **P5** | `ImpulseActionSpin.lean` | `T009`, `T010`, `T047`, `T049`, `T058`, `T081`, `PO-S4-MOM-01`, `PO-S7-SP-01` | Origin-shift laws + KKS skew/degeneracy verified; quotient non-degeneracy & quantum spin-½ open. |
| **P6** | `EmIndependenceAudit.lean` | `T001`, `T007`, `T033`, `T037`, `T055`, `T058`, `T059` | Provenance audit, `g = 1` no-go, `g = 2` correction criterion, and `T059` `O((α/π)²)` falsification gap verified; independent physical derivation of `b`, `Q`, `m_e` open. |

## 5. Story P5 · Isovortical impulse and the Story P4 derivative

The [verification module](../Verification/IsovorticalImpulse.lean) uses the precise compactly supported test class of [Story P4](RC10_P4_FREE_BOUNDARY_VARIATIONAL.md#3-p4--first-variation-and-weak-euler-pressure-test). Both the carrier vorticity ω and the test generator η are smooth, compactly supported and divergence-free on ℝ³. The same assumptions apply to the smooth compact solenoidal Ruban carrier used for the pinned P1 comparison (native phase χ ≡ 0, R₀ = Γ = 1, b = 77/500, aStar = 28077/800000). The following formulas work without choosing an equilibrium or fitting a parameter.

### Classical moments

P4 uses the unit-density hydrodynamic impulses P = ½∫x × ω and J = −½∫‖x‖²ω about the stated origin. Multiplication by a constant fluid mass density gives the SI dimensions ML/T and ML²/T, respectively. Their integrands are absolutely integrable for this carrier by compact support. The absolute velocity moments ∫v and ∫x × v are separate integrals. The repository gives sufficient global bounds of order (1 + ‖x‖)⁻⁴ and (1 + ‖x‖)⁻⁵, respectively. The available Biot–Savart inverse-cube bound for this class does not settle those integrals. [Moment estimates](../SST/FiniteCore/BiotSavartMoments.lean) · [Velocity decay](../SST/FiniteCore/BiotSavartVelocity.lean)

The zero-mean theorem for compact solenoidal vorticity and the existing shift laws give origin independence of P. Under x ↦ x − a, J changes by ∫⟨x,a⟩ω(x) after the zero-mean term drops out. Conservation in time would require a compatible Euler evolution, justification of the time derivatives of the moment integrals, and cancellation of the resulting integrals of v × ω and x × (v × ω) with the appropriate boundary terms. T049 gives the material transport identity under its finite-horizon hypotheses. Kelvin and T010 concern circulation and helicity under their own assumptions.

Lean proves δ = curl q for q = η × ω and the P4 tangent δ = Dη·ω − Dω·η. Whole-space integration by parts proves P(δ) = ∫q and J(δ) = ∫x × q. Compact support removes the boundary terms in these two variations. These identities close the curl and both moment obligations listed in the [P4 report](RC10_P4_FREE_BOUNDARY_VARIATIONAL.md).

### Candidate on the isovortical tangent class

The proposed phase space is the orbit of a smooth compact solenoidal ω under compactly supported smooth volume-preserving diffeomorphisms connected to the identity. Lean works here with the generator class at the fixed state and its map η ↦ δ to infinitesimal vorticity. Use the existing KKS candidate Ωω(ξ,η) = ∫ω · (ξ × η) with this sign and ordering. The ambient Euclidean action has generator ξ(x) = d + Ω × x for translation d and angular vector Ω. The generator grows at most linearly, and its contraction against the compact test class on the whole space is integrable. Membership of the full rigid-motion orbit in the proposed phase space is a separate issue.

- The impulse pairing ⟨d,P(δ)⟩ + ⟨Ω,J(δ)⟩ equals Ωω(ξ,η). Substitution into the P4 affine derivative leaves the Biot–Savart cross-energy minus this one contraction.
- An admissible generator parallel to ω, of the form η = fω, has zero infinitesimal vorticity and pairs to zero with every test. This gives a class of vortex-line relabelings. A quotient by the full kernel of η ↦ δ, descent of the pairing to that quotient, closedness on a material orbit, nondegeneracy after reduction and a Hamiltonian evolution on a specified function space remain open.
- Under the P4 pressure and curl hypotheses, Ωω(v − d − Bx,η) vanishes. At the P5 checkpoint the Biot–Savart cross-energy identification was still open. Section 7 records its closure. Differentiation along an actual material path, a converse that reconstructs pressure from vanishing test pairings, and existence of a nonzero Ruban equilibrium remain open. The P1 obstruction for the pinned circular-core carrier is still the concrete comparison.

### Rotation, quantization and handoff

The results give real classical impulses and a generator pairing. The integer winding/linking labels from T056 and T063 concern the geometry and material sector. A spin-½ claim needs a physical rotation action on states of a specified quantization, a lift with a demonstrated spinorial transformation law under a full rotation, and an action normalization tied independently to ħ. Exchange statistics additionally require a multi-object configuration and exchange law. The older Lean status marker `ClassicalImpulseImpliesQuantumSpinHalf` is defined as `False` and is a scope marker. The T081 clock and rapidity results supply no such representation or exchange law. A P6 use of the classical impulses requires an explicit same-state assignment to the mechanical and current moments in T058, including the origin and density convention. This tranche makes no numerical comparison with ħ or an electron target.

### Source and certification

`Verification/IsovorticalImpulse.lean` has exact-byte SHA-256 `cc10f9f92190363291c7bbda8c0884247b238246f301b4b7cc481d49a3ac8a15`. The P3/P4/P5 imports were rebuilt from their recorded source bytes via `lake env lean -DwarningAsError=true -o …` in dependency order in a separate Lean search path. The source inventory records the parent HEAD, same-byte P4 inputs and local dependency locks. All seven public endpoints report only `propext`, `Classical.choice` and `Quot.sound`. [Source inventory](../.lake/rc10-checkpoints/p5-isovortical-impulse/focused-source.json) · [Axiom log](../.lake/rc10-checkpoints/p5-isovortical-impulse/axioms.log)

`lake env leanchecker Verification.IsovorticalImpulse --verbose` replayed the focused module with exit 0. The independent standard verification run passed G0–G6 on the working tree. G7–G9 were `NOT_RUN`. Proof obligations for the full P4 and P5 claims retain `PARTIAL` status. [Focused kernel log](../.lake/rc10-checkpoints/p5-isovortical-impulse/replay.log) · [Validation](../VALIDATION.md#rc10-p5--isovortical-impulse-and-rigid-generators) · [Obligation ledger](RC10_PROOF_OBLIGATION_QUEUE.json)

## 6. Story P6 · Same-state current test and independent anomaly protocol

### Frozen inputs and dependency audit

The mechanical reference is the same P1/P4/P5 native-phase Ruban carrier T(2,3) with χ ≡ 0, R₀ = Γ = 1, b = 77/500 and aStar = 28077/800000 in the pinned dimensionless units. The phase, scale and core geometry are prescribed research inputs. There is no physical density, mass, charge or current amplitude assigned to this carrier. The separate T059 scalar diagnostic is T(3,2) and its b is a separate input. No same-state identification between the two geometries is made. [Carrier specification](RC10_RUBAN_P1_PRESSURE_RESIDUAL.md#fixed-carrier) · [T059 source](../SST/FiniteCore/TorusAnomalyCoefficients.lean)

| Route | Input and provenance | Status |
|---|---|---|
| Classical carrier and kinematic scale | Prescribed geometry, normalized circulation and support radius. Smooth compact solenoidal vorticity from the T061 certificate. P4 first variation uses T062 energy and the P3 cross term. | Algebra verified. Physical length, circulation and energy scales unresolved. |
| Mass and inertia | T007 takes the measured electron mass through calibrated density. The T033 route needs independently sourced Γ, v and energy or energy bounds. The carrier supplies unit-density moments. An inertial mass also needs an independent dynamical determination. | T007 `TARGET_DEPENDENT`. T033 and physical inertia `UNRESOLVED`. |
| Charge and current | Total charge would come from a separate charge density and its normalization. T058 takes Q and M as parameters. Proportional current is a constitutive assumption. For the new current test freeze the ansatz jcorr = κ δω with free κ and a P4 solenoidal generator η chosen independently of any target. | Current shape is a mathematical candidate. Absolute Q, κ and physical generator selection `UNRESOLVED`. |
| Mechanical and magnetic moments | T058 needs an integrable momentum-density cross moment L about the same origin as the current. P5 proves the finiteness of the hydrodynamic impulses. Identifying L with ρ J(ω) needs an independently justified momentum-density realization and physical density ρ. | Moment criterion conditional. The same-state physical mapping and time conservation `UNRESOLVED`. |
| Spin and statistics | P5 gives the classical rigid generator pairing and relabeling kernel. The spinorial representation, physical rotation lift, ħ normalization and exchange law are separate inputs. | `UNRESOLVED`. |
| α and scalar anomalous coefficient | T059 inputs b² = (9/5)(α/π) for the leading match. A b value or correction coefficient fixed using α, aₑ, or the QED comparison fails the independence test. α inferred from aₑ also fails as an independent input to an aₑ comparison. | Existing T059 leading match `TARGET_DEPENDENT`. Independent b and anomaly route `UNRESOLVED`. |

Audit source geometry, density and energy normalization, metrological data, generator selection and correction amplitudes jointly. A declared dependency graph can only check the recorded edges. Independent derivation requires checking upstream files and methods for dependencies through fitting, calibrations or reused observables. [T033 mass inventory](IndependentMassProvenance.json) · [T045 independence contract](IndependentFineStructureRouteContract.json) · [T037 roadmap](RC9_INDEPENDENT_DERIVATION_ROADMAP.md)

### Comparison registered before execution

1. **Formal coefficient test.** Use x = α/π and the mass-independent QED coefficient of x² in aₑ = (g−2)/2. Freeze the outward-rounded window [−0.328479, −0.328478] from Aoyama, Kinoshita and Nio, Eq. (7). The rounding interval is the only uncertainty in this coefficient test. The negative control is the unmodified calibrated T059 substitution, which gives −141/200. A coefficient outside the window fails this coefficient-level comparison. A hypothetical quadratic term s x² in b² is tested symbolically with no value of s supplied to the model. The sixth-order bound in b from T059 is retained for finite-x use. [QED coefficient](https://arxiv.org/pdf/1712.06060#page=3)
2. **Exact current controls.** Use κ = 0 or a tangent with zero linear hydrodynamic impulse variation. With L ≠ 0, M > 0 and Q ≠ 0, a signed collinear moment relation must then give g = 1. Check the full vector equality for the correction. A transverse component cannot be discarded by projecting onto L.
3. **Prospective physical aₑ test, `NOT_RUN`.** Freeze the Fan et al. 2023 observation g/2 = 1.00115965218059(13), with reported standard uncertainty 1.3 × 10⁻¹³ on g/2 and hence also on aₑ. For an independently normalized state, predeclare a conservative model interval at fixed inputs and an experimental acceptance interval aₑ ± 3 × 1.3 × 10⁻¹³. Budget model uncertainties from state construction, numerical and truncation bounds, normalizations, calibration provenance and any additional contributions before comparison. Disjoint intervals reject the proposed model at this test. Require containment of the model interval within the acceptance interval for a positive agreement outcome. Partial overlap is inconclusive. The same test applies only after the model identifies its output with the full observed aₑ. [Fan et al. measurement](https://physics.aps.org/featured-article-pdf/10.1103/PhysRevLett.130.071801#page=1)
4. **Prospective joint closure, `NOT_RUN`.** Require the same state and origin convention for mass or inertia, charge, spin representation, full vector magnetic moment, independent α and aₑ. One observable may never set an input of its own validation. Before any joint comparison, record the frozen metrology references with uncertainty and covariance, input provenance, and per-observable comparison bounds. Require nonzero charge and mechanical moment, complete independent normalizations, and individual positive agreements on that same state. At least one disjoint interval, wrong spin representation, or failed vector constraint rejects the corresponding joint claim. Missing mappings or uncertainty budgets yield `UNRESOLVED`.

### Results on the compact solenoidal class

The [Lean verification](../Verification/IsovorticalCurrent.lean) adds the ansatz jcorr = κ δω with δω = curl(η × ω) from P5. The correction is smooth, compactly supported, and divergence-free by T010's div–curl identity, and its cross moment is absolutely integrable. The total j = (Q/M)p + jcorr is divergence-free if p is differentiable and divergence-free. This is the stationary continuity equation for any time-independent charge density. An admissible physical density still needs an independent normalization ∫ρq = Q. In SI, j has units A/m², p has units kg/(m² s), and if η is a spatial displacement per dimensionless variation parameter, κ has units C/m².

The magnetic moment of jcorr is κP(δω), with P the unit-density linear hydrodynamic impulse from P4/P5. T058 gives the exact vector test

\[
2\kappa\int_{\mathbb R^3}(\eta\times\omega)\,dx
=\frac QM(g-1)L,\qquad L=\int_{\mathbb R^3}x\times p\,dx.
\]

It assumes M > 0 and an absolutely integrable momentum cross-moment. If κP(δω) vanishes, Q and L must be nonzero to conclude g = 1 from the signed relation. The P5 vortex-line relabeling kernel yields jcorr = 0 for every κ. The P5 angular impulse is available as a candidate mechanical input through the additional mapping L = ρJ(ω), with the same origin and independent physical density. This identification is not a consequence of the current construction.

P4 proves the affine energy–impulse derivative and the necessary weak T064 pressure test. P5 computes the impulse contributions and expresses them by a KKS pairing. These results leave η and κ unspecified in the constitutive law. Section 7 adds the whole-space cross-energy identification. Differentiation on an actual material path and a reference Euler equilibrium are still needed for a dynamical derivation. The native P1 carrier has the recorded pressure obstruction. On an eventual pressure-admissible state, conservation, reduced symplectic dynamics, and orbital stability would still require their separate P4/P5 hypotheses and proofs.

For T059 alone, inserting b² = (9/5)x + s x² gives the coefficient 5s/18 − 141/200 at order x². The Lean result also keeps the explicit cubic and quartic contributions from the substitution and the original T055/T059 error bound in |b|⁶. The unmodified coefficient lies outside the registered window. The window constraint is equivalent to s ∈ [1.3554756, 1.3554792]. This is a necessary diagnostic for the particular scalar polynomial ansatz. An independent geometry route must derive its expansion before comparing with the window. Selecting s from the window would be target calibration. The coefficient test concerns the mass-independent QED term, while the prospective physical test concerns the full observed anomaly.

### Source verification

`Verification/IsovorticalCurrent.lean` has exact-byte SHA-256 `2fafd0422212e7b8ff1e952f0ccc7c4d2401a2dfce65a774574e3b496eb3f3d5`. The P3–P6 research imports were rebuilt from their recorded source bytes with `lake env lean -DwarningAsError=true` into a separate Lean search path. All nine public theorems use only `[propext, Classical.choice, Quot.sound]`. [Source inventory](../.lake/rc10-checkpoints/p6-em-anomaly/focused-source.json) · [Axiom log](../.lake/rc10-checkpoints/p6-em-anomaly/axioms.log)

`lake env leanchecker Verification.IsovorticalCurrent --verbose` replayed the focused module with exit 0. Standard verification passed G0–G6 on the live source. G7–G9 were `NOT_RUN`. The complete physical P6 obligation remains `PARTIAL` in the proof ledger. [Focused kernel log](../.lake/rc10-checkpoints/p6-em-anomaly/replay.log) · [Validation](../VALIDATION.md#rc10-p6--isovortical-correction-current-and-t059-coefficient-test) · [Obligation ledger](RC10_PROOF_OBLIGATION_QUEUE.json)

## 7. P6 consequence of the Biot–Savart energy pairing

The P4 follow-up identifies the cross-energy with ∫u·(η × ω), where u is the Biot–Savart velocity of the same carrier. P5 supplies the two impulse pairings in the derivative. If the prescribed rigid motion admits a smooth T064 body pressure, the derivative vanishes. For the P6 ansatz jcorr = κ δω with μcorr = κP(δω), Lean then gives the scalar identity

\[
d\cdot\mu_{\rm corr}
   =\kappa\bigl(E_\times(\omega,\delta\omega)-\Omega\cdot J(\delta\omega)\bigr).
\]

Under pure translation the rotation term vanishes. With d = 0 the identity controls no component of μcorr. The full T058 criterion remains a vector equation requiring the mechanical moment L and the moment of the proposed current about the same origin. The scalar balance supplies one test under the pressure hypothesis. The existence of such a Ruban equilibrium, selection of η and κ by a constitutive law, independent Q and M, and a physical realization of L remain open. The scalar T059 comparison retains its separate topology and provenance conditions. [P4 follow-up and hypotheses](RC10_P4_FREE_BOUNDARY_VARIATIONAL.md#4-whole-space-biot-savart-pairing-for-the-p4-variation) · [Lean consequence](../Verification/IsovorticalEnergyPairing.lean)
