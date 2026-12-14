# RC6.3 S1.2–S1.4 proof blocks (2026-12-14T18:35:39.7827716+01:00)

## B — second-deriv identification
- Declaration: rubanCenterline_second_deriv
- Assumptions: none (closed form for all R0,b,t)
- Kernel: lake build SST.FiniteCore.RubanAcceleration OK
- Axioms: propext, Classical.choice, Quot.sound
- Also: hasDerivAt_rubanVelocity, rubanCenterline_second_deriv_norm_le_nineteen
- Source SHA256 RubanAcceleration.lean: 53b6175e02950b0c019574f56353956da7dbbf0fbbfabf15c65ea26ce4f0f065
- Remaining: region gates (D/E)

## C — scalar MVT
- Declaration: abs_rubanNormalProj_le
- Assumptions: R0>0, 0<b<1, ⟪n,X'(s)⟫=0
- Kernel: lake build SST.FiniteCore.RubanNormalSeparation OK
- Also: rubanNormalProj_zero, hasDerivAt_rubanNormalProj, rubanNormalProj_second_deriv, abs_rubanNormalProj_second_deriv_le
- Source SHA256 RubanNormalSeparation.lean: 9e6b932fe20f65679bb40b6dca3158b1c6b91f47319e10893578737115142345
- Remaining: near/intermediate/antipodal region gates (D/E)
## D — near-region (compiled)
- Declarations: ruban_sin_ge_ninety_nine_hundredths, rubanCenterline_near_chord_le, rubanNormal_near_region_strict
- Assumptions: R0>0, 0<b<1, ⟪n,X'(s)⟫=0, ‖n‖<safeRadius, 0<d≤1/5
- Kernel: lake build SST.FiniteCore.RubanNormalSeparation OK
- Source SHA256: 105402023779b5064b23d7d04d2dabf9f188e565112034b31f0681af7a8f52a6
- Remaining: intermediate/antipodal (E), then full separation

## F — moving-frame algebraic (compiled)
- Declarations: rotated_moving_frame_connection, orthonormal_frame_deriv_relations, rubanConnectionIntegralIncrement
- Assumptions: unit orthogonal N,B; inner(N,N')=0; inner(B,B')=0; inner(N,B')=-inner(B,N')
- Kernel: lake build SST.FiniteCore.RubanTwistIncrement OK
- Status: algebraic CLOSED; Ribbon.twistDensity adapter OPEN
- Source SHA256 RubanTwistIncrement.lean: cf4237f6c36ea02e59af889a5f0c461ffaa6aa498b58882f8f4cf9a6c2066b91

## E — intermediate/antipodal + all-normal nearest-point (compiled)
- Declarations: rubanCenterline_intermediate_half_chord_le, rubanCenterline_antipodal_half_chord_le, rubanNormal_all_nearest_point, ruban_pushOff_injOn_half_period, ruban_uniform_admissible_width
- Assumptions: R0>0, 0<b<1; near needs orth; d=|s-t|<=pi
- Kernel: lake build SST.FiniteCore.RubanNormalSeparation OK
- Axioms: propext, Classical.choice, Quot.sound
- Source SHA256 RubanNormalSeparation.lean: C442E162F591A2B02C9B50FECEDB0A992C6A018D4FD9E06227BB3AA073312A16
- Remaining: G ContDiff T/B; H arclength; I Ribbon+twist adapter; S1.5–S1.6

## E — all-normal nearest-point (compiled)
- Declarations: rubanNormal_all_nearest_point, rubanCenterline_intermediate_half_chord_le, rubanCenterline_antipodal_half_chord_le, ruban_pushOff_injOn_half_period
- Assumptions: R0>0, 0<b<1; near needs orth; 0<|s-t|<=pi
- Kernel: lake build SST.FiniteCore.RubanNormalSeparation OK
- Axioms: propext, Classical.choice, Quot.sound
- Source SHA256 RubanNormalSeparation.lean: C442E162F591A2B02C9B50FECEDB0A992C6A018D4FD9E06227BB3AA073312A16

## G — ContDiff T/B via v_b (compiled)
- Declarations: rubanSpeedFactor, rubanSpeedFactor_ge_two_one_sub, rubanUnitTangent_contDiff, rubanBinormal_contDiff, euclidCross_contDiff
- Assumptions: R0>0, 0<=b<1
- Kernel: lake build SST.FiniteCore.RubanFraming OK

## H — equal-arclength phase (compiled)
- Declarations: rubanArclengthPhase, rubanArclengthPhase_contDiff, rubanArclengthPhase_zero, rubanArclengthPhase_two_pi, rubanArclengthPhase_periodic_increment, rubanArclengthWindingPhase_sin/cos_periodic
- Assumptions: 0<=b<1
- Kernel: lake build SST.FiniteCore.RubanFraming OK

## I — twisted Ribbon instance (compiled; twist adapter OPEN)
- Declarations: rubanTwistedRibbon, rubanTwistedRibbon_geometry, rubanTwistedNormal_angular_contDiff/periodic
- Assumptions: R0>0, 0<b<1, m:Z
- Kernel: lake build SST.FiniteCore.RubanTwistedRibbon OK
- Remaining blocker: Ribbon.twistDensity adapter for rubanTwistedRibbon_twist_eq_native_add_winding; then S1.5–S1.6 Gauss SL
- Status: PARTIAL_RIBBON_INSTANCE_TWIST_ADAPTER_AND_SL_OPEN

## Snapshot before final tranche (2026-12-14T19:09)
- Branch: campaign/rc6-ruban-from-rc62 @ 829773d2
- Path: .archive/rc6-story1-proof-blocks/wip-snapshot-20261214-190931/
- Ledger: S1.1-S1.3 PASS; S1.4 adapter OPEN; S1.5-S1.6 pending
- Status: PARTIAL_RIBBON_INSTANCE_TWIST_ADAPTER_AND_SL_OPEN (not ACCEPTED)

## S1.4 — CLOSED_ANGULAR (2026-12-14, appended; earlier lines above are historical)
- Theorem: `rubanTwistedRibbon_twist_eq_native_add_winding` (Tw(m) = Tw(0) + m) for the angular `rubanTwistedRibbon`.
- Pointwise adapter: `rubanTwistedRibbon_twistDensity_eq_native_add_phase_rate` (R_m.twistDensity s = R_0.twistDensity s + deriv(rubanAngularPhaseHat m) s / (2π)).
- Supporting: `rubanTwisted_triple_at`, `rubanTwistedRibbon_twistDensity_eq`, `rubanTwistedRibbon_twistDensity_integrable`, `rubanTwistedRibbon_twist_sub_native`.
- Status: PARTIAL_TWIST_ADAPTER_CLOSED_ANGULAR_SL_OPEN. S1.5/S1.6 (Gauss SL = m-6) remain OPEN; not ACCEPTED.
- Source: SST/FiniteCore/RubanTwistedRibbon.lean SHA-256 (as built, CRLF as on disk) = A2AAB60051E87BFCAD2AE8C693A0EA1CFF0CD4BF0E924A51FDA237A19B586BA9
- Gate: lake build SST.FiniteCore.RubanTwistedRibbon exit 0; no sorry/admit.

## S1.5 — CLOSED (2026-12-14, appended; planar Hopf route, no fallback used)
- Endpoint: `rubanMeridian_linking_eq_one` — `gaussLinking (rubanAngularCore R0 b) (rubanMeridianCore R0 b ε) = 1` for `0<R0`, `0<b<1`, `0<ε<rubanSafeRadius R0 b`.
- Chain (no value assumed): `rubanMeridian_width_invariant` (M1, T013 in ε) → `rubanFlatten_linking_eq` (M3, T013 in μ; sign argument near t=0 + compact gap) → `rubanTilt_linking_eq` (M2, after flattening) → `flat0_linking_split` (additivity at the planar crossing) → `flatLoopB_linking_eq_zero` (contraction to a point, T013) + `homA_family_linking` (outer loop → circle, T013) → `circCore_meridian_linking_width` → `circCore_meridian_linking_eq_one` (reduces to `Hopf.hopf_linking_eq_neg_one` via `hopf_double_integral`; orientation derived from the Gauss kernel: `merid_eq`/`meridVel_eq` give hopfD(-σ), tangent sign -1 ⇒ +1).
- Deviation from brief order: tilt performed AFTER flatten (tilted meridian meets the planar curve only on the y=z=0 axis); per-loop homotopies replace the C² quintic seam (T013 only needs closedness, positions/tangents on [0,1]).
- Kernel: lake build (3081 jobs) exit 0; leanchecker per module (Tools/Flatten/Linking) exit 0; leanchecker whole `SST` fails with toolchain file-read error on `Lean/*.olean.private` (environment, not a proof failure).
- Axioms (`#print axioms rubanMeridian_linking_eq_one` and all helpers): propext, Classical.choice, Quot.sound.
- Sources SHA-256 (as on disk): RubanMeridionalTools.lean = B55C09D7384978B18F5B62E1DA1328E0D2C075DC4A52F1159C778A156A9CAED1; RubanMeridionalFlatten.lean = 8FCF453F8402967DF9A3FA3F4FD2533BCA191701333C4012A45702B67AFD2D65; RubanMeridionalLinking.lean = 1DC867C1BEC7030FFF35B0F18E726B7C31739377B5696D4BA98718AFD58E8E02.
- Status: S1.5 CLOSED; S1.6 (SL(m)=m-6 Gauss assembly) NOT started. Not ACCEPTED, no commit.

## S1.6 — CLOSED (2026-12-14, appended; earlier lines above are historical)
- Endpoint: `rubanTwistedRibbon_selfLinking_eq_winding_sub_six` — `(rubanTwistedRibbon m hR0 hb0 hb1).selfLinking ε = (m : ℝ) - 6` for every `m : ℤ`, `0<R0`, `0<b<1`, `0<ε<rubanSafeRadius R0 b`. Corollaries: `rubanTwistedRibbon_selfLinking_eq_slNative`, `_zero`, `_succ`, `_injective`.
- Route (no value assumed, no label substitute): normal-circle map `F(t,φ)=C(t)+ε(cos φ·N(t)+sin φ·B(t))` (`rubanNormalCircle`); twisted push-off = `t ↦ F(t, m t)` (`rubanNormalCircle_line`, `rubanTwistedRibbon_selfLinking_eq_rubanLk`). Separation `rubanCenterline_ne_normalCircle` from `rubanNormal_all_nearest_point`. T013 along the straight homotopy in the covering plane with fixed endpoints `(0,0)`,`(2π,2πm)` (`rubanLk_family_eq`, `rubanLk_path_homotopy`) to the smooth flattened L-path `(rubanR1, rubanR2 m)` (`Real.smoothTransition`; flat seam, `C^∞`). Reparametrization (`rubanKern_integral_reparam`, `integral_comp_mul_deriv`) + adjacent-interval additivity + `m`-fold periodic integral (`integral_periodic_int_mul`) give `rubanLk_L_path`. Combined: `rubanLk_twisted_eq_native_add_winding_mul_meridian` : `Lk(C,Y_m)=Lk(C,Y_0)+m·Lk(C,M_ε)`.
- Inputs: native `Lk(C,Y_0)=-6` = `rubanReferenceRibbon_selfLinking_eq_neg_six` (A008 push-off; `rubanLk_native_eq_neg_six`); `Lk(C,M_ε)=1` = `rubanMeridian_linking_eq_one` (`rubanLk_meridian_eq_one`; `F(0,·)` identified with `rubanMeridianCore` via `rubanTorusNormal_zero`/`rubanBinormal_zero`, orientation `N→B` preserved).
- Sources SHA-256 (as on disk): RubanSelfLinkingIncrement.lean = 04C1F515D587C79B507C183BD9F03411D841BA1A016BA70F5AA0B0D93CDCB78C; RubanTwistedRibbon.lean (status strings updated) = B41A7443196B0875AB783470EBC2439EEC70B0A00DF18691AD0105BEF5EE517D.
- Gate: `lake build` (3085 jobs) exit 0; no sorry/admit/axiom in new module. Axioms (`#print axioms` on endpoint, increment, L-path, homotopy, native, meridian, corollaries): propext, Classical.choice, Quot.sound.
- Not run: `Verification/certify.py` (NOT_RUN); numerics regression; THEOREM_REGISTRY entry; no commit. Status: S1.6 CLOSED; RC6.3 not ACCEPTED.
