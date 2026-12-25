import SST.ElectronClosure.ElectromagneticFieldBridge
import SST.FiniteCore.RouteB.IndependentFineStructureClosure
import SST.FiniteCore.TorusAnomalyCoefficients

/-!
# SST_T074: Independent fine-structure constant (`D7` / `D9` / `RC10 S8`), anti-circularity (`L03`), inverse error (`L09`), Route-B budget (`T043–T045`) & `T001–T073` back-mapping

Formalizes the mathematical obligations of the RC9 Story 14 (`T074` / `D7` / `D9`:
`IndependentFineStructure`, forbidding calibrated `α` injection as prediction), Story 18
(`L03`, `L05`, `L09`), and RC10 Story 08 (`S8` geometric `α`-anomaly audit vs. `T059`) contracts
while linking directly back to nineteen registered earlier `SST_T0xx` theorem families (`T001`,
`T003–T004`, `T007`, `T024`, `T027`, `T033`, `T037`, `T043–T045`, `T055`, `T059`, `T066–T068`,
`T071–T073`). No independent physical derivation of `α` or physical EM closure is claimed:

1. **Anti-circularity of calibrated `α` proxies (`L03` / `T003` / `T007` / `T037` / `T066–T068`).**
   Proves that all four Canon calibrated routes (`v_* = α c / 2`, `r_c = α ħ / (2 m_e c)`,
   `Γ₀ = 2π r_c v_* = π α² ħ / (2 m_e)`, and `geometricGate = λ_c / (π r_c) = 4 / α`) recover
   `α` (or `4 / α`) tautologically for every nonzero input and therefore carry zero independent
   predictive power.
2. **Exact inverse error propagation (`L09`) and rigorous positive interval inversion.**
   Proves `1 + δ_inv = (1 + δ_α)⁻¹`, `δ_inv = -δ_α / (1 + δ_α)`, exact Lipschitz transfer
   `|α - α_ref| = |α⁻¹ - α_ref⁻¹| / (α⁻¹ · α_ref⁻¹)`, relative-error bound
   `|δ_α| ≤ |δ_inv| / (1 - |δ_inv|)` for `|δ_inv| < 1`, and two-sided interval inversion
   `[inv_lo, inv_hi] ↦ [inv_hi⁻¹, inv_lo⁻¹]`.
3. **Geometric leading ropelength (`L05`), Route-B budget (`T027` / `T043–T045`) & anti-promotion.**
   Defines `geometricLeadingAlphaInv L = (8π / 3) L`, proves scale invariance in `L = Length / a`,
   matches `T045`'s `conditionalObservable` at `T043`'s `fourSectorPressureWork = 16π / 3` and
   `ΔF = 0`, transfers `T044`'s `rigorousBudgetInterval` to a two-sided `α` enclosure across all
   simultaneous four-variable uncertainties, and enforces `T045`'s `no_automatic_merge` and
   `longRangeAlphaIdentificationObligation`.
4. **RC10 Story 08 geometric `α`-anomaly audit (`T055` / `T059`).**
   Proves that `T059`'s leading-order relation `b² = (9 / 5) x` is not hydrodynamically forced
   (any target `x ∈ (0, 5/9)` admits a tuned aspect ratio `b = √(9x/5)` reproducing `x / 2` at
   leading order) while preserving `T059`'s exact fourth-order remainder and QED order-`x²`
   discrepancy `-141 / 200 < -328478965579 / 10¹²`.
5. **Unified `T071–T073` dynamical EM coupling routes, unit-rescaling invariance, `D7`/`D9` gate
   contract, CODATA falsifier, live `CanonV0836` audit & 7-component `SIDimension` (`T001` / `T033`).**
-/

namespace SST

open SST.FiniteCore
open SST.FiniteCore.RouteB

noncomputable section

/-! ### 1. Anti-circularity of calibrated `α` proxies (`L03` / `T037` / `T066–T068`) -/

/-- **L03 (`alpha_proxy_circular`) & Canon `T037` calibrated-route audit:**
Across all four Canon calibrated routes (`v_* = α c / 2`, `r_c = α ħ / (2 m_e c)`,
`Γ₀ = 2π r_c v_*`, and `λ_c / (π r_c)` with `λ_c = 2π ħ / (m_e c)`), inverting the proxy returns
`α` (or `α²` / `4 / α`) tautologically for **every** nonzero `(α, m_e, ħ, c)`. -/
theorem calibrated_alpha_proxies_tautological {α m_e hbar c : ℝ}
    (hα : α ≠ 0) (hm : m_e ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) :
    let v_star := α * c / 2
    let r_c := α * hbar / (2 * m_e * c)
    let Γ₀ := 2 * Real.pi * r_c * v_star
    let lam_c := 2 * Real.pi * hbar / (m_e * c)
    2 * v_star / c = α ∧
    2 * m_e * c * r_c / hbar = α ∧
    2 * m_e * Γ₀ / (Real.pi * hbar) = α ^ 2 ∧
    lam_c / (Real.pi * r_c) = 4 / α := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hc]
  · field_simp [hm, hhbar, hc]
  · field_simp [Real.pi_ne_zero, hm, hhbar, hc]
  · field_simp [Real.pi_ne_zero, hα, hm, hhbar, hc]
    ring

/-- **Calibrated `T004` Swirl Clock and `T024` radius cannot break `α`-circularity (`T004`/`T024`/`T067`/`T068`):**
At Canon's calibrated `(v_* = α c / 2, Γ₀ = 2π r_c v_*)` with `0 < α < 2`, `1 - S_c² = (α / 2)²`
and `T024`'s Option-B stationary radius `a_* = r_c` inherits `α` directly from `r_c`. -/
theorem calibrated_clock_and_optionB_inherit_alpha {α m_e hbar c : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hm : 0 < m_e) (hhbar : 0 < hbar) (hc : 0 < c) :
    let v_star := α * c / 2
    let r_c := α * hbar / (2 * m_e * c)
    1 - swirlClock v_star c ^ 2 = (α / 2) ^ 2 ∧
    FiniteCore.stationaryRadius (2 * Real.pi * r_c * v_star)
        FiniteCore.optionB_logCoefficient v_star = r_c := by
  dsimp only
  have hv_pos : 0 < α * c / 2 := by positivity
  have hr_pos : 0 < α * hbar / (2 * m_e * c) := by positivity
  refine ⟨?_, calibratedT024_recovers_input_radius hr_pos hv_pos⟩
  have hRatio : (α * c / 2) / c = α / 2 := by field_simp [hc.ne']
  have hNonneg : 0 ≤ 1 - (α / 2) ^ 2 := by
    have : α / 2 ≤ 1 := by linarith
    nlinarith [div_pos hα0 two_pos]
  unfold swirlClock
  rw [hRatio, Real.sq_sqrt hNonneg]
  ring

/-! ### 2. Exact inverse error relation (`L09`) and rigorous positive interval inversion -/

/-- Relative error `(x - x_ref) / x_ref` against a nonzero reference value `x_ref`. -/
def relativeError (x x_ref : ℝ) : ℝ :=
  (x - x_ref) / x_ref

/-- **L09 (`inverse_error_relation`) — exact algebraic duality between `δ_α` and `δ_{α⁻¹}`:**
For positive `α` and `α_ref`, setting `δ_α = relativeError α α_ref` and
`δ_inv = relativeError α⁻¹ α_ref⁻¹`:
1. `(1 + δ_α) * (1 + δ_inv) = 1`;
2. `δ_inv = -δ_α / (1 + δ_α)` and `δ_α = -δ_inv / (1 + δ_inv)`;
3. `|α - α_ref| = |α⁻¹ - α_ref⁻¹| / (α⁻¹ * α_ref⁻¹)`. -/
theorem inverse_error_relation_exact {α α_ref : ℝ} (hα : 0 < α) (href : 0 < α_ref) :
    let δ_α := relativeError α α_ref
    let δ_inv := relativeError α⁻¹ α_ref⁻¹
    (1 + δ_α) * (1 + δ_inv) = 1 ∧
    δ_inv = -δ_α / (1 + δ_α) ∧
    δ_α = -δ_inv / (1 + δ_inv) ∧
    |α - α_ref| = |α⁻¹ - α_ref⁻¹| / (α⁻¹ * α_ref⁻¹) := by
  dsimp only
  have h1α : 1 + relativeError α α_ref = α / α_ref := by
    unfold relativeError
    field_simp [href.ne']
    ring
  have h1inv : 1 + relativeError α⁻¹ α_ref⁻¹ = α_ref / α := by
    unfold relativeError
    field_simp [hα.ne', href.ne']
    ring
  have hProd : (1 + relativeError α α_ref) * (1 + relativeError α⁻¹ α_ref⁻¹) = 1 := by
    rw [h1α, h1inv]
    field_simp [hα.ne', href.ne']
  have h1α_ne : 1 + relativeError α α_ref ≠ 0 := by
    rw [h1α]; exact div_ne_zero hα.ne' href.ne'
  have h1inv_ne : 1 + relativeError α⁻¹ α_ref⁻¹ ≠ 0 := by
    rw [h1inv]; exact div_ne_zero href.ne' hα.ne'
  refine ⟨hProd, ?_, ?_, ?_⟩
  · rw [eq_div_iff h1α_ne]
    nlinarith [hProd]
  · rw [eq_div_iff h1inv_ne]
    nlinarith [hProd]
  · have hId : α - α_ref = -(α⁻¹ - α_ref⁻¹) / (α⁻¹ * α_ref⁻¹) := by
      field_simp [hα.ne', href.ne']
      ring
    have hDenPos : 0 < α⁻¹ * α_ref⁻¹ := by positivity
    rw [hId, abs_div, abs_neg, abs_of_pos hDenPos]

/-- **L09 relative-error bound:** Whenever `|δ_inv| < 1` for positive `α, α_ref`,
`|δ_α| ≤ |δ_inv| / (1 - |δ_inv|)`. -/
theorem inverse_relative_error_bound {α α_ref : ℝ} (hα : 0 < α) (href : 0 < α_ref)
    (hSmall : |relativeError α⁻¹ α_ref⁻¹| < 1) :
    |relativeError α α_ref| ≤
      |relativeError α⁻¹ α_ref⁻¹| / (1 - |relativeError α⁻¹ α_ref⁻¹|) := by
  set δ := relativeError α⁻¹ α_ref⁻¹
  have hEq := (inverse_error_relation_exact hα href).2.2.1
  have hOneSub : 0 < 1 - |δ| := by linarith
  have hAbsLower : 1 - |δ| ≤ |1 + δ| := by
    have hTri := abs_sub_abs_le_abs_sub (1 : ℝ) (-δ)
    simp only [sub_neg_eq_add, abs_one, abs_neg] at hTri
    exact hTri
  have hDenPos : 0 < |1 + δ| := lt_of_lt_of_le hOneSub hAbsLower
  rw [hEq, abs_div, abs_neg]
  exact div_le_div_of_nonneg_left (abs_nonneg δ) hOneSub hAbsLower

/-- **Rigorous positive interval inversion (`α⁻¹ ∈ [inv_lo, inv_hi] ↔ α ∈ [inv_hi⁻¹, inv_lo⁻¹]`):**
Inverting a positive enclosure for `α⁻¹` produces an exact enclosure for `α` with width
`(inv_hi - inv_lo) / (inv_lo * inv_hi)`. -/
theorem positive_interval_inversion_bounds {inv_lo inv_hi x : ℝ}
    (hlo : 0 < inv_lo) (hlo_le : inv_lo ≤ x) (hx_le : x ≤ inv_hi) :
    inv_hi⁻¹ ≤ x⁻¹ ∧
    x⁻¹ ≤ inv_lo⁻¹ ∧
    inv_lo⁻¹ - inv_hi⁻¹ = (inv_hi - inv_lo) / (inv_lo * inv_hi) := by
  have hxPos : 0 < x := lt_of_lt_of_le hlo hlo_le
  have hhiPos : 0 < inv_hi := lt_of_lt_of_le hxPos hx_le
  refine ⟨(inv_le_inv₀ hhiPos hxPos).2 hx_le, (inv_le_inv₀ hxPos hlo).2 hlo_le, ?_⟩
  field_simp [hlo.ne', hhiPos.ne']

/-! ### 3. Geometric leading proxy (`L05`), Route-B budget (`T043–T045`) & anti-promotion -/

/-- Geometric leading-order inverse fine-structure candidate `α⁻¹_leading(L) = (8π / 3) · L`
(from `T043`'s `fourSectorPressureWork = 16π / 3` divided by `2`). -/
def geometricLeadingAlphaInv (L : ℝ) : ℝ :=
  (8 * Real.pi / 3) * L

/-- **L05 (`ropelength_scale_and_bound`) & `T043` / `T045` conditional-observable link:**
1. Dimensionless ropelength `Length / a` is strictly invariant under uniform dilation `s ≠ 0`,
   hence `geometricLeadingAlphaInv (Length / a)` is scale-invariant;
2. At `T043`'s `fourSectorPressureWork = 16π / 3` and zero spectral correction (`ΔF = 0`),
   `T045`'s `conditionalObservable` equals `geometricLeadingAlphaInv L` identically;
3. All four `T045` contracts remain unpromoted (`promoted = false`) and
   `longRangeAlphaIdentificationObligation` remains explicitly recorded. -/
theorem ropelength_leading_scale_and_routeB_link
    {Length a s L M : ℝ} (hs : s ≠ 0) (hM : 0 < M) (hL : 0 < L) :
    geometricLeadingAlphaInv ((s * Length) / (s * a)) = geometricLeadingAlphaInv (Length / a) ∧
    (let geom := unpromotedGeometric L
     let b001 := unpromotedB001 fourSectorPressureWork
     let rt := unpromotedRelativeRT 0 (routeB_normalizer M L)
     have hN : 0 < rt.normalizer.value := by
       change 0 < routeB_normalizer M L
       unfold routeB_normalizer
       positivity
     conditionalObservable geom b001 rt hN = geometricLeadingAlphaInv L) ∧
    ((unpromotedGeometric L).promoted = false ∧
      (unpromotedRelativeRT 0 1).promoted = false ∧
      (unpromotedB001 0).promoted = false ∧
      (unpromotedTwist 0).promoted = false) ∧
    longRangeAlphaIdentificationObligation =
      "UNRESOLVED_LONG_RANGE_ALPHA_IDENTIFICATION" := by
  refine ⟨?_, ?_, no_automatic_merge L, longRange_obligation_recorded⟩
  · unfold geometricLeadingAlphaInv
    congr 1
    field_simp [hs]
  · dsimp only
    rw [conditionalObservable_uses_rt_normalizer]
    unfold unpromotedGeometric unpromotedB001 unpromotedRelativeRT geometricLeadingAlphaInv
    rw [fourSectorPressureWork_eq]
    ring

/-- **Simultaneous four-variable `T044` budget propagation to a two-sided `α` enclosure:**
When `T044`'s `rigorousBudgetInterval B` has strictly positive lower bound `0 < lo`, every
`(C, L, DeltaF, M)` in the four-variable box encloses `α = (fineStructureBudget C L DeltaF M)⁻¹`
between `hi⁻¹` and `lo⁻¹` with exact width `(hi - lo) / (lo * hi)`. -/
theorem routeB_rigorousBudget_encloses_alpha (B : RigorousBudgetInputs)
    {C L DeltaF M : ℝ}
    (hC : B.C_lo ≤ C ∧ C ≤ B.C_hi)
    (hL : B.L_lo ≤ L ∧ L ≤ B.L_hi)
    (hD : B.DeltaF_lo ≤ DeltaF ∧ DeltaF ≤ B.DeltaF_hi)
    (hM : B.M_lo ≤ M ∧ M ≤ B.M_hi)
    (hLoPos : 0 < (rigorousBudgetInterval B).lo) :
    let I := rigorousBudgetInterval B
    let invAlpha := fineStructureBudget C L DeltaF M
    I.hi⁻¹ ≤ invAlpha⁻¹ ∧
    invAlpha⁻¹ ≤ I.lo⁻¹ ∧
    I.lo⁻¹ - I.hi⁻¹ = (I.hi - I.lo) / (I.lo * I.hi) := by
  have hCont := rigorousBudgetInterval_contains B hC hL hD hM
  exact positive_interval_inversion_bounds hLoPos hCont.1 hCont.2

/-- **T027 BEM scale covariance does not select `α` alone (`T027` / `T044`):**
Rescaling `L ↦ lam * L` (`lam > 0`) scales `routeB_normalizer M (lam * L) = lam² routeB_normalizer M L`
while scaling the leading term `C L / 2` by `lam` and the correction term `ΔF / (2 M L²)` by `lam⁻²`. -/
theorem routeB_normalizer_scaling_in_alpha_budget {C L DeltaF M lam : ℝ}
    (hL : L ≠ 0) (hM : M ≠ 0) (hlam : lam ≠ 0) :
    routeB_normalizer M (lam * L) = lam ^ 2 * routeB_normalizer M L ∧
    fineStructureBudget C (lam * L) DeltaF M =
      lam * ((1 / 2) * C * L) + (lam ^ 2)⁻¹ * (DeltaF / (2 * M * L ^ 2)) := by
  refine ⟨routeB_normalizer_scale M L lam, ?_⟩
  unfold fineStructureBudget
  field_simp [hL, hM, hlam]

/-! ### 4. RC10 Story 08 geometric `α`-anomaly audit (`T055` / `T059`) -/

/-- **RC10 Story 08 (`S8`) audit of `T059` (`torus32GeometricAnomaly`):**
1. For **any** positive target `x ∈ (0, 5 / 9)` (not uniquely physical `α / π`), choosing the
   tuned aspect ratio `b = √(9 x / 5)` satisfies `0 < b < 1`, `b² = (9 / 5) x`, and reproduces the
   leading-order term `x / 2` with `T059`'s exact `O(x³)` remainder;
2. Under that hypothesis the `x²` coefficient is `-141 / 200`, strictly below the QED benchmark
   `-328478965579 / 10¹²` by more than `37 / 100`. -/
theorem torus32_geometric_anomaly_not_alpha_forced {x : ℝ}
    (hx0 : 0 < x) (hxMax : x < 5 / 9) :
    let b := Real.sqrt (9 / 5 * x)
    0 < b ∧
    b < 1 ∧
    b ^ 2 = 9 / 5 * x ∧
    |torus32GeometricAnomaly b - (x / 2 - 141 / 200 * x ^ 2)| ≤
      torusTwistRemainderConstant (2 / 3) b * (9 / 5 * x) ^ 3 ∧
    (-141 / 200 : ℝ) < -328478965579 / 1000000000000 ∧
    (37 / 100 : ℝ) < (-328478965579 / 1000000000000) - (-141 / 200) := by
  dsimp only
  set b := Real.sqrt (9 / 5 * x)
  have hRadPos : 0 < 9 / 5 * x := by linarith
  have hRadLt : 9 / 5 * x < 1 := by linarith
  have hbPos : 0 < b := Real.sqrt_pos.2 hRadPos
  have hbSq : b ^ 2 = 9 / 5 * x := Real.sq_sqrt hRadPos.le
  have hbLt : b < 1 := by
    have : b ^ 2 < 1 ^ 2 := by rw [hbSq]; linarith
    nlinarith [hbPos]
  have hbAbs : |b| ≤ b := le_of_eq (abs_of_pos hbPos)
  exact ⟨hbPos, hbLt, hbSq,
    torus32GeometricAnomaly_conditional_coefficients hbLt hbAbs hbSq,
    torus32_conditional_coefficient_discrepancy, by norm_num⟩

/-! ### 5. Unified `T071–T073` EM routes to `α`, unit-rescaling invariance, `D7`/`D9` gate & SI dimensions -/

/-- **Equivalence of all three physical EM routes to `α` (`T071` / `T072` / `T073`):**
For positive `(ε₀, μ₀, ħ, c, r)` with `ε₀ μ₀ c² = 1` and `Z₀ = μ₀ c`, the charge route (`T071`),
Coulomb pair-energy route (`T072`), and vacuum-impedance route (`T073`) define the exact same
dimensionless coupling `α_EM`:
`siFineStructureFromCharge Q ε₀ ħ c = r · coulombPairEnergy Q Q ε₀ r / (ħ c) = Q² Z₀ / (4π ħ)`. -/
theorem em_routes_to_alpha_equivalent {Q eps0 mu0 hbar c r : ℝ}
    (heps : 0 < eps0) (hmu : 0 < mu0) (hhbar : 0 < hbar) (hc : 0 < c) (hr : 0 < r)
    (hRel : eps0 * mu0 * c ^ 2 = 1) :
    let α_EM := siFineStructureFromCharge Q eps0 hbar c
    let Z₀ := mu0 * c
    α_EM = r * coulombPairEnergy Q Q eps0 r / (hbar * c) ∧
    α_EM = Q ^ 2 * Z₀ / (4 * Real.pi * hbar) := by
  dsimp only
  have hPi : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [(coulombPairEnergy_eq_siFineStructure_hbar_c_div_r heps hhbar hc hr).1]
    field_simp [hhbar.ne', hc.ne', hr.ne']
  · unfold siFineStructureFromCharge
    have hZ : mu0 * c = (eps0 * c)⁻¹ :=
      (vacuum_em_speed_impedance_identities heps hmu hc hRel (E_amp := c) (B_amp := 1)
        (by ring)).2.2.1
    rw [hZ]
    field_simp [hPi.ne', heps.ne', hhbar.ne', hc.ne']

/-- **EM unit-rescaling invariance of `α` (`T071` / `T072` / `T073`):**
Simultaneously rescaling `(Q, ε₀, μ₀) ↦ (λ Q, λ² ε₀, λ⁻² μ₀)` (`λ ≠ 0`) preserves BOTH the
vacuum wave-speed law `ε₀ μ₀ c² = 1` and `α = Q² / (4π ε₀ ħ c)` while rescaling `Z₀ ↦ λ⁻² Z₀`. -/
theorem em_unit_rescaling_preserves_alpha_and_wave_speed {Q eps0 mu0 hbar c lam : ℝ}
    (hlam : lam ≠ 0) (hRel : eps0 * mu0 * c ^ 2 = 1) :
    (lam ^ 2 * eps0) * ((lam ^ 2)⁻¹ * mu0) * c ^ 2 = 1 ∧
    siFineStructureFromCharge (lam * Q) (lam ^ 2 * eps0) hbar c =
      siFineStructureFromCharge Q eps0 hbar c ∧
    ((lam ^ 2)⁻¹ * mu0) * c = (lam ^ 2)⁻¹ * (mu0 * c) := by
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  refine ⟨?_, ?_, by ring⟩
  · calc (lam ^ 2 * eps0) * ((lam ^ 2)⁻¹ * mu0) * c ^ 2
        = (lam ^ 2 * (lam ^ 2)⁻¹) * (eps0 * mu0 * c ^ 2) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ hlam2, hRel]
      _ = 1 := one_mul 1
  · unfold siFineStructureFromCharge
    rw [mul_pow]
    have hnum : lam ^ 2 * Q ^ 2 / (4 * Real.pi * (lam ^ 2 * eps0) * hbar * c) =
        (lam ^ 2 * Q ^ 2) / (lam ^ 2 * (4 * Real.pi * eps0 * hbar * c)) := by ring
    rw [hnum, mul_div_mul_left _ _ hlam2]

/-- **Long-range `D7` bridge criterion between a geometric candidate `α_geom⁻¹` and dynamical EM
coupling (`T045` / `T071` / `T072` / `T073`):**
For positive `(α_geom_inv, ε₀, ħ, c)`, a geometric inverse-coupling candidate matches
`siFineStructureFromCharge Q ε₀ ħ c` if and only if the dynamical Coulomb strength `Q² / (4π ε₀)`
equals `ħ c / α_geom_inv`. -/
theorem geometric_candidate_matches_em_alpha_iff {α_geom_inv Q eps0 hbar c : ℝ}
    (heps : 0 < eps0) (hhbar : 0 < hbar) (hc : 0 < c) :
    siFineStructureFromCharge Q eps0 hbar c = α_geom_inv⁻¹ ↔
      Q ^ 2 / (4 * Real.pi * eps0) = hbar * c / α_geom_inv := by
  have hPi : 0 < Real.pi := Real.pi_pos
  unfold siFineStructureFromCharge
  have hL : Q ^ 2 / (4 * Real.pi * eps0 * hbar * c) =
      (Q ^ 2 / (4 * Real.pi * eps0)) / (hbar * c) := by
    field_simp [hPi.ne', heps.ne', hhbar.ne', hc.ne']
  rw [hL, div_eq_iff (mul_pos hhbar hc).ne', inv_mul_eq_div]

/-- RC9 Story 14 (`D7` / `D9`) `BLOCKED → OPEN` gate contract for `SST_T074`
(`IndependentFineStructure`): requires `T071`, `T072`, `T073`, `D3` causal sector, `T045`
non-overlapping decomposition, derived long-range EM identification, zero `α`-leakage on the
prediction route, positive `(ε₀, μ₀, ħ, c)`, and `ε₀ μ₀ c² = 1`. -/
def d7d9FineStructureGateOpen
    (t071ChargeReady t072CoulombReady t073EmBridgeReady d3CausalReady
      t045NonOverlapping hasLongRangeIdentification noAlphaLeakage : Bool)
    (eps0 mu0 hbar c : ℝ) : Prop :=
  t071ChargeReady = true ∧
  t072CoulombReady = true ∧
  t073EmBridgeReady = true ∧
  d3CausalReady = true ∧
  t045NonOverlapping = true ∧
  hasLongRangeIdentification = true ∧
  noAlphaLeakage = true ∧
  0 < eps0 ∧ 0 < mu0 ∧ 0 < hbar ∧ 0 < c ∧ eps0 * mu0 * c ^ 2 = 1

/-- **RC9 Story 14 `BLOCKED` falsifier for `D7` / `D9` / `T074`:**
Missing any single prerequisite keeps `d7d9FineStructureGateOpen` closed. -/
theorem d7d9FineStructureGate_blocked_if_any_prerequisite_missing
    (t071ChargeReady t072CoulombReady t073EmBridgeReady d3CausalReady
      t045NonOverlapping hasLongRangeIdentification noAlphaLeakage : Bool)
    (eps0 mu0 hbar c : ℝ) :
    (t071ChargeReady = false ∨
      t072CoulombReady = false ∨
      t073EmBridgeReady = false ∨
      d3CausalReady = false ∨
      t045NonOverlapping = false ∨
      hasLongRangeIdentification = false ∨
      noAlphaLeakage = false ∨
      eps0 ≤ 0 ∨ mu0 ≤ 0 ∨ hbar ≤ 0 ∨ c ≤ 0 ∨ eps0 * mu0 * c ^ 2 ≠ 1) →
    ¬ d7d9FineStructureGateOpen t071ChargeReady t072CoulombReady t073EmBridgeReady
        d3CausalReady t045NonOverlapping hasLongRangeIdentification noAlphaLeakage
        eps0 mu0 hbar c := by
  rintro (h | h | h | h | h | h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2.2.2.2.1]
  · exact h hOpen.2.2.2.2.2.2.2.2.2.2.2

/-- **Comparison-only CODATA `α⁻¹` & `α` falsifier (`L09` + `T074`):**
For a positive independent enclosure `[inv_lo, inv_hi]` of `α⁻¹`, any external CODATA reference
`inv_ref` outside `[inv_lo, inv_hi]` falsifies compatibility; compatibility simultaneously bounds
`|inv_cand - inv_ref| ≤ inv_hi - inv_lo` and
`|inv_cand⁻¹ - inv_ref⁻¹| ≤ (inv_hi - inv_lo) / (inv_lo * inv_hi)` without injecting `α_CODATA`
into the prediction. -/
theorem codata_alpha_comparison_falsifier {inv_lo inv_hi inv_ref : ℝ} (hlo : 0 < inv_lo) :
    ((inv_ref < inv_lo ∨ inv_hi < inv_ref) → ¬ (inv_lo ≤ inv_ref ∧ inv_ref ≤ inv_hi)) ∧
    ((inv_lo ≤ inv_ref ∧ inv_ref ≤ inv_hi) →
      ∀ inv_cand : ℝ, inv_lo ≤ inv_cand → inv_cand ≤ inv_hi →
        |inv_cand - inv_ref| ≤ inv_hi - inv_lo ∧
        |inv_cand⁻¹ - inv_ref⁻¹| ≤ (inv_hi - inv_lo) / (inv_lo * inv_hi)) := by
  constructor
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  · rintro ⟨hRefLo, hRefHi⟩ inv_cand hCandLo hCandHi
    have ⟨hC1, hC2, hW⟩ := positive_interval_inversion_bounds hlo hCandLo hCandHi
    have ⟨hR1, hR2, _⟩ := positive_interval_inversion_bounds hlo hRefLo hRefHi
    refine ⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [← hW]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Direct audit against `T001` (`SST.CanonV0836`) fine-structure constant provenance:**
Verifies in the live Canon inventory that `fineStructure` is `.externalMeasurement`,
`geometricGate` and `swirlSpeedRatio` are `.canonCalibrated` with `m_e` canceling in
`geometricGate`'s reduced form `4 / α`, and `circulationQuantum` is `.canonCalibrated` with
inherited `m_e` dependence. -/
theorem canon_fineStructure_inventory_provenance_audit :
    (CanonV0836.entry .fineStructure).origin = .externalMeasurement ∧
    (CanonV0836.entry .fineStructure).dimension.exponents = [0, 0, 0, 0, 0, 0, 0] ∧
    (CanonV0836.entry .geometricGate).origin = .canonCalibrated ∧
    CanonV0836.electronMassUse .geometricGate = .cancelsInReducedForm ∧
    (CanonV0836.entry .geometricGate).dimension.exponents = [0, 0, 0, 0, 0, 0, 0] ∧
    (CanonV0836.entry .swirlSpeedRatio).origin = .canonCalibrated ∧
    (CanonV0836.entry .swirlSpeedRatio).dimension.exponents = [0, 0, 0, 0, 0, 0, 0] ∧
    (CanonV0836.entry .circulationQuantum).origin = .canonCalibrated ∧
    CanonV0836.electronMassUse .circulationQuantum = .inherited :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Formal provenance guard (`D0` / `D7` / `D9` / `T033` / `T037` / `T074`): unresolved,
target-dependent, and unverified-path statuses are distinct from verified independent provenance. -/
theorem independentFineStructure_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for `IndependentFineStructure` (`T001` `SIDimension`):**
Verifies that all fine-structure representations (`Q² / (ε₀ ħ c)`, `Q² Z₀ / ħ`, `U_C L / (ħ c)`,
`λ_c / r_c`, `v_* / c`) have identical dimensionless SI exponents `[0, 0, 0, 0, 0, 0, 0]`,
matching `CanonV0836.entry .fineStructure`. -/
theorem independentFineStructure_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let dim0 := (CanonV0836.entry .fineStructure).dimension
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let Q := si 0 0 1 1
    let c := L / T
    let hbar := si 1 2 (-1) 0
    let eps0 := si (-1) (-3) 4 2
    let Z0 := si 1 2 (-3) (-2)
    let uC := Q ^ (2 : ℕ) / (eps0 * L)
    Q ^ (2 : ℕ) / (eps0 * hbar * c) = dim0 ∧
    Q ^ (2 : ℕ) * Z0 / hbar = dim0 ∧
    uC * L / (hbar * c) = dim0 ∧
    L / L = dim0 ∧
    (L / T) / c = dim0 ∧
    (M * (L ^ (2 : ℕ) / T)) / hbar = dim0 := by
  decide

end

end SST
