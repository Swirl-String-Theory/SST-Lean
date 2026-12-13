# RC3 T011–T016 declaration-by-declaration review

This is a local statement and proof review. G7 requires a separate independent reviewer. The entries below use the registered names relative to `SST.ThinTube`. The current certificate supplies kernel and axiom evidence for the same declarations. An existing interface provides a hypothesis only where a construction is explicitly cited.

## T011 — filament interactions and mutual helicity

| Declaration | Statement, proof route and boundary of the result |
|---|---|
| `separated_of_disjoint` | Disjoint compact core traces give positive separation by the compact/closed distance theorem. This uses core continuity on the compact parameter interval. |
| `gaussKernel_eq_triple` | Cyclic permutation of the cross-product pairing gives the signed numerator with displacement x−y. Reversing the cross order compensates reversing the displacement. |
| `gaussKernel_swap` | Swapping both points and tangents changes two signs and preserves the cube of distance. This is a kernel identity. |
| `measurable_coreKernel` | The continuous tuple of positions and tangents feeds the measurable Biot–Savart kernel and inner product. Measurability holds even where the totalized quotient is zero. |
| `inducedVelocity_pairing` | Fubini swaps the profile integrations and moves the tangent into the inner product. Separation and the thickness bound justify integrability at this step. |
| `tendsto_interaction` | A compact product of sample sets and a thickness interval gives a uniform integrable bound away from chord zero. The thin-tube limit uses probability normalization of profiles. |
| `total_add` | Expand the bilinear field–vorticity pairing on the compact region. Smoothness is used to distribute curl and integrate the resulting terms. |
| `mutualHelicity_eq` | Use both realisations of the vorticity current and the induced fields. Interaction symmetry converts two ordered pairings into one term with coefficient two. |
| `total_eq_self_add_mutual` | Substitute the mutual formula into the addition identity. Both self contributions remain present. |
| `tendsto_mutualHelicity` | Apply the interaction limit on positive widths and the realisation eventually. The limit uses the real Gauss integral. |
| `tendsto_mutualHelicity_of_linkingNumber` | Substitute the assumed equality between the Gauss integral and the supplied linking number. It does not construct degree data. |
| `tendsto_totalHelicity` | Add the two supplied self limits and the proved mutual limit. The regularity of realised fields justifies the eventual pointwise addition. |
| `tendsto_totalHelicity_of_zero_self` | Specialize the preceding limit to supplied zero self limits and the linking equality. Neither zero self limit is inferred from slenderness. |
| `linkageTerm_of_circles` | Insert both T002 circulations with constant signed tangential speed on each circle before multiplying by the linking factor. |
| `linkageTerm_of_material_loops` | Apply Kelvin's result to the two circulations and substitute the supplied invariant link. It uses T013 only if the linking hypothesis is discharged separately. |
| `totalHelicity_limits_eq_of_euler` | Equality of finite-width helicities follows eventually from T010 and its integrated boundary condition. Uniqueness of the two supplied limits gives equality. |

## T012 — Gauss map and degree data

| Declaration | Statement, proof route and boundary of the result |
|---|---|
| `gaussMap_mem_unitSphere` | A separated displacement has nonzero norm. Multiplication by its reciprocal gives unit norm. |
| `gaussMap_hasDerivAt_fst` | Radial normalization differentiates the displacement with derivative minus the first core tangent at an admissible label. |
| `gaussMap_hasDerivAt_snd` | The same chain rule uses the positive second core tangent. |
| `gaussJacobian_eq_derivatives` | Substitute the two radial derivative calculations into the oriented area density. |
| `gaussJacobian_eq_kernel` | The radial triple product reduces to the cubic displacement denominator with the T011 orientation and factor 4π. |
| `gaussLinking_eq_integral_jacobian` | Integrate the pointwise identity and remove the constant 4π prefactor. |
| `gaussMap_identifies_edges` | Both periodic parameter-edge equalities follow from closure of the respective cores. This is a statement on representatives. |
| `gaussLinking_eq_zero_of_coplanar` | Parallel planar position and tangent data make the signed triple product vanish on the integration square. |
| `GaussDegreeData.regular_fiber_unique_on_sheet` | The supplied bijection on a sheet gives existence and uniqueness over a regular value in its image. |
| `GaussDegreeData.finite_regular_fiber` | A fibre equivalence with finite sheet indices yields finiteness. Sheet data must be supplied. |
| `gaussLinking_eq_degree` | Integrate the signed sheet count using the supplied change-of-variables data and almost-everywhere constancy. This does not derive general degree data for embedded curves. |
| `tendsto_mutualHelicity_of_degree` | Use the degree formula as the linking identification in the separated T011 limit. |
| `material_linkageTerm_of_same_degree` | Equal degrees at the endpoints identify their linking factors, with Kelvin conserving both circulation factors. |
| `degree_eq_of_euler_limits` | Cancel the common factor 2Γ₁Γ₂ in equal Euler limits using the two nonzero strength hypotheses and the model limit representations. |

## T013 — material and smooth deformation

| Declaration | Statement, proof route and boundary of the result |
|---|---|
| `gaussLinking_eq_of_smooth_deformation` | A connected time set contains the interval between endpoints. The ordered-interval proof uses smooth disjoint cores and cancellation at the closed label boundaries. |
| `gaussLinking_eq_of_material_loops` | Specialize the deformation theorem to the smooth material-loop data and require disjoint traces. The linking result itself is geometric. |
| `gaussLinking_eq_initial_degree_of_material_loops` | Obtain separation at the initial time and use T012 degree data there. Later degree data are unnecessary for this equality. |
| `degree_eq_of_material_loops` | Apply the degree identification at the second endpoint and compare to the invariant initial value. |
| `linkageTerm_eq_of_material_deformation` | Combine geometric linking invariance with Kelvin for the two strengths, retaining the two factor. |
| `tendsto_mutualHelicity_of_material_deformation` | The final tube cores must coincide with the final material loops. Separation gives the final T011 limit and deformation invariance rewrites it to the initial value. |

## T014 — ribbon self-linking

| Declaration | Statement, proof route and boundary of the result |
|---|---|
| `Ribbon.pushOff_zero` | Unfolding position and tangent of the push-off at zero width gives the original core. |
| `Ribbon.kernel_at_equal_labels` | At one label the displacement is minus width times unit normal. The scalar triple product gives the sign and factor speed/(2·width) multiplying twist density. |
| `Ribbon.selfLinking_eq_of_widths` | The smooth push-off supplies a deformation to T013. Disjointness throughout the connected width interval is explicit. |
| `Ribbon.selfLinking_eq_degree` | Separation and a supplied T012 degree witness for the two edges identify ribbon self-linking. |
| `Ribbon.tendsto_offDiagonal` | Compactness of the cut square yields a uniform positive chord distance and dominated convergence at fixed positive cutoff. Both seam corners are removed. |
| `tendsto_truncated_writhe` | Integrability dominates the indicator truncation. The diagonal and seam endpoints have measure zero, giving the pointwise almost-everywhere limit. |
| `Ribbon.tendsto_nearDiagonal` | Subtract the off-diagonal limit from the fixed self-linking integral; integrability of each positive-width kernel follows from separation. |
| `Ribbon.selfLinking_eq_writhe_add_twist_of_nearDiagonal` | Combine the off-diagonal/writhe limits with the explicit two-scale bound in successive cutoffs. The positive-width bound is a hypothesis. |
| `integral_ribbonLocalProfile` | Differentiate x/√(x²+ε²) and evaluate on the two ends of the interval. Width positivity makes the denominator nonzero. |
| `tendsto_integral_ribbonLocalProfile` | Use the exact integral and continuity of its expression at zero width for positive band half-width. The limit is two. |
| `ribbonTaylor_numerator` | Exact algebra on the quadratic displacement and affine tangent polynomials. It supplies both signed second-order terms and leaves a cubic part. |
| `integral_ribbonSignedLocalProfile` | Reflection cancels the odd curvature term and rescaling the even profile by positive speed supplies the stated factor. This is the model denominator. |
| `Ribbon.tendsto_integral_signedLocalProfile` | Positive speed at a regular label and the profile integral give the twist-density limit at fixed positive cutoff. |
| `Ribbon.integrable_writheKernel_of_periodic_lipschitz` | Lipschitz tangent gives a quadratic chord residual and linear tangent residual. Their product in the alternating numerator is cubic. Periodicity and swap symmetry bring the seam corners under the same bound. |
| `Ribbon.integrable_writheKernel_of_periodic_contDiff` | A periodic C² lift and its actual tangent give bounded tangent derivative by compactness, hence the Lipschitz bound used above. |
| `Ribbon.selfLinking_eq_writhe_add_twist_of_periodic_contDiff` | Discharge the writhe-integrability hypothesis in the two-scale reduction. Disjoint widths and the positive-width geometric remainder remain explicit. |
| `Ribbon.selfLinking_eq_writhe_add_twist_of_coplanar` | The coordinate hypotheses make the Gauss determinants and framed twist density zero. This supplies a planar specialization of the identity. |

## T015 — self-helicity

| Declaration | Statement, proof route and boundary of the result |
|---|---|
| `RibbonPairDeformation.linking_eq` | Unpack the supplied smooth disjoint deformation and apply T013 between its prescribed endpoint pairs. |
| `integrable_selfInteraction` | A bounded tangent over the compact samples multiplies the supplied integrable same-tube vector kernel. It does not assume disjoint axes for a self-term. |
| `total_eq_selfInteraction` | Use the realised current and velocity, then Fubini with self-kernel integrability. The two strength factors give Γ². |
| `selfInteraction_eq_ribbonLink` | Reorder pair samples by profile and labels. Atomlessness removes equal transverse labels; the supplied smooth disjoint pair deformations give the reference linking value. |
| `total_eq_ribbonSelfHelicity` | Substitute the reference link into the same-tube helicity formula under both realisation hypotheses. |
| `tendsto_ribbonSelfHelicity` | The finite-width formula holds eventually and equals a constant. This proves the claimed limit for the realised family. |
| `tendsto_ribbonSelfHelicity_of_degree` | Replace the reference edge link by the degree when separation and T012 data are supplied for that width. |
| `tendsto_ribbonSelfHelicity_of_writhe_add_twist` | Replace the self-link by a supplied Călugăreanu–White–Fuller equality. The geometric identity remains T014's responsibility. |
| `ribbonSelfHelicity_dimension` | Compute SI dimensions from squared circulation and dimensionless linking. This does not supply a calibration. |
| `ribbonWeight_of_circular_strength` | T002 and T003 give the two circular representations of the specified strength in the squared weight. |
| `swirlClock_bounds_of_ribbon_strength` | Substitute the circular swirl ratio into T004–T005 under positive light speed and the stated speed bound. |
| `horn_rescale_and_ribbonWeight` | Apply T008's horn rescaling and the algebraic change of the circulation weight. It supplies no fluid transport realisation. |
| `ribbonWeight_eq_of_material_loops` | Kelvin fixes the core circulation and T013 fixes the core–edge linking along disjoint motion. |
| `ribbonWeights_eq_of_euler_limits` | Use T010 to equate two self-helicity limits once their eventual Euler and coherent realisations are supplied. |
| `integrable_selfBiotSavart_of_spatial_density` | An inverse-square bound and product pushforward dominated by bounded spatial volume give integrability in three dimensions. The density bound and bounded support are premises. |
| `SelfRealization.of_spatial_density` | Supplies the integrability field from the density criterion. Current and velocity realisation are still explicit inputs. |
| `tendsto_totalHelicity_of_coherentRibbons` | Adds two coherent self limits to the separated mutual limit under the respective eventual realisations. |

## T016 — finite superpositions

| Declaration | Statement, proof route and boundary of the result |
|---|---|
| `mem_tubePairs` | Membership gives two indices in the finite family and the strict index order, selecting one representative per unordered pair. |
| `sum_square_eq_diag_add_pairs` | Decompose the ordered double sum into diagonal and the two strictly ordered regions, then interchange labels in one. No symmetry of the supplied function is required. |
| `total_sum_eq_self_add_mutual` | Smooth finite superposition expands into a double field–vorticity pairing on the compact region. The ordered-sum lemma groups the two mutual contributions. |
| `tendsto_totalHelicity_finset_of_selfLimits` | Each separated pair supplies a T011 limit and each self term has a supplied limit. Finiteness lets the eventual hypotheses be applied together. |
| `tendsto_totalHelicity_finset_of_ribbons` | Supply the self-limit inputs from the atomless coherent-ribbon realisations of T015. Smoothness and pairwise disjointness remain explicit. |
| `tendsto_totalHelicity_finset_of_writhe_twist_degree` | Replace each diagonal link by T014 under its applicable identity and each pair integral by T012 degree data. General representation is conditional on those inputs. |
| `finiteRibbonWeight_eq_of_material_loops` | Conserve every self and mutual summand by Kelvin and T013 and sum over the unchanged finite index set. |

The nonzero translated circular-loop smoke example supplies evidence for the material-deformation hypotheses in T013. The separate three-component sum example checks the sign and multiplicity of the algebraic weights. Neither builds an Eulerian `PairRealization` or `SelfRealization`. A concrete Ruban realisation of `GaussDegreeData`, `CoherentRibbon` and the associated Eulerian fields remains open. The A008 integer label and the T023 unit-circle filament do not instantiate those structures.
