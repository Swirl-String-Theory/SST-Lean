import SST.Gravity.NewtonianLimit
import SST.ElectronClosure.InertialMass
import SST.ElectronClosure.FalsifiablePredictions

/-!
# SST_T087: Universality of Free Fall (UFF/WEP), `T069` `K`-Ratio Eötvös MICROSCOPE Falsifier, Canon `G_swirl` / `tan² φ_G = 1` Anti-Circularity & Euler Buoyancy Obstruction

Formalizes the equivalence-principle and gravitational-coupling audits of Canon v0.8.36
(`eq:canonical_gswirl_emg_closure`, `eq:canonical_gswirl_compton_reduction`,
`sec:rt_compton_horn_balance_angle`) linked directly to `T001`, `T006`, `T033`, `T069`, `T070`,
`T080`, and `T086`:

1. **UFF / WEP & `T069` `K`-ratio Eötvös parameter:**
   proves `a_ff = (M_G / M_I) g = g / K` (for `M_G = E₀ / c²`, `K = M_I c² / E₀`), showing
   `a_ff = g ↔ M_G = M_I ↔ K = 1`, exact Eötvös parameter `η(A, B) = 2|K_B - K_A| / (K_A + K_B)`,
   and `η(A, B) = 0 ↔ K_A = K_B`.
2. **MICROSCOPE UFF falsifier (`T080`):**
   proves that the RC10 `S4` `K = 2` mismatch (`η = 2/3`) and any fractional `K`-mismatch exceeding
   `10⁻¹⁴` are strictly rejected (`predictionRejected` / `intervalDisjointRejected`) by the
   MICROSCOPE `3σ` window (`σ_η = 1.5 × 10⁻¹⁵`), while universal `K_A = K_B` is accepted.
3. **Canon `G_swirl` & `tan² φ_G = 1` anti-circularity audit + live `CanonV0836` audit:**
   proves `v_* c³ t_p² / (r_c M_e)` collapses identically to imported `G` under the calibrated
   Compton–Planck chain, proves `tan² φ_G = M_e c² / (ħ ω_c) = 1` identically, audits the live
   `CanonV0836.entry .swirlGravitation` origin and mass-free form, and proves the raw incompressible
   Euler/Archimedes hydrostatic buoyancy acceleration `a_Arch = (1 - ρ_f / ρ_b) g` violates UFF/WEP
   for any two bodies of unequal density `ρ₁ ≠ ρ₂`.
4. **Provenance guard (`T033`) and 7-component SI dimensional audit (`T001`).**
-/

namespace SST.Gravity

open SST
open scoped BigOperators

noncomputable section

/-! ### 1. UFF / WEP & `T069` `K`-ratio Eötvös parameter -/

/-- Free-fall acceleration `a_ff = (M_G / M_I) g` of a body with passive gravitational mass `M_G`
and inertial mass `M_I` in a uniform gravitational field `g`. -/
def freeFallAccel (M_G M_I g : ℝ) : ℝ :=
  (M_G / M_I) * g

/-- Dimensionless Eötvös UFF-violation parameter `η(A, B) = 2 |a_A - a_B| / (a_A + a_B)`. -/
def eotvosParameter (a_A a_B : ℝ) : ℝ :=
  2 * |a_A - a_B| / (a_A + a_B)

/-- **UFF / WEP equivalence with `T069` `K = 1` & exact `K`-ratio Eötvös formula (`SST_T087` / `T069`):**
For `M_G = massEquivalentDensity E₀ c = E₀ / c²`, `K = M_I c² / E₀` (`E₀, c, M_I, g > 0`):
1. `freeFallAccel (E₀ / c²) M_I g = g / K`;
2. `freeFallAccel (E₀ / c²) M_I g = g ↔ M_I = massEquivalentDensity E₀ c ↔ K = 1`;
3. For two bodies with `K_A, K_B > 0` in field `g > 0`:
   `eotvosParameter (g / K_A) (g / K_B) = 2 * |K_B - K_A| / (K_A + K_B)`;
4. `eotvosParameter (g / K_A) (g / K_B) = 0 ↔ K_A = K_B`. -/
theorem uff_wep_iff_K_eq_one_and_eotvos_formula
    {E₀ c M_I g K_A K_B : ℝ}
    (hE₀ : 0 < E₀) (hc : 0 < c) (hMI : 0 < M_I) (hg : 0 < g) (hKA : 0 < K_A) (hKB : 0 < K_B) :
    let K := M_I * c ^ 2 / E₀
    freeFallAccel (massEquivalentDensity E₀ c) M_I g = g / K ∧
    (freeFallAccel (massEquivalentDensity E₀ c) M_I g = g ↔
      M_I = massEquivalentDensity E₀ c) ∧
    (M_I = massEquivalentDensity E₀ c ↔ K = 1) ∧
    eotvosParameter (g / K_A) (g / K_B) = 2 * |K_B - K_A| / (K_A + K_B) ∧
    (eotvosParameter (g / K_A) (g / K_B) = 0 ↔ K_A = K_B) := by
  intro K
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hAcc : freeFallAccel (massEquivalentDensity E₀ c) M_I g = g / K := by
    unfold freeFallAccel massEquivalentDensity; dsimp only [K]
    field_simp [hc.ne', hMI.ne', hE₀.ne']
  have hK1 : M_I = massEquivalentDensity E₀ c ↔ K = 1 := by
    unfold massEquivalentDensity; dsimp only [K]
    rw [eq_div_iff (sq_pos_of_pos hc).ne', div_eq_one_iff_eq hE₀.ne']
  have hFF : freeFallAccel (massEquivalentDensity E₀ c) M_I g = g ↔ K = 1 := by
    rw [hAcc, div_eq_iff hKpos.ne']
    constructor
    · intro h; exact mul_left_cancel₀ hg.ne' (by linarith)
    · intro h; rw [h, mul_one]
  have hEta : eotvosParameter (g / K_A) (g / K_B) = 2 * |K_B - K_A| / (K_A + K_B) := by
    unfold eotvosParameter
    have hSub : g / K_A - g / K_B = g * (K_B - K_A) / (K_A * K_B) := by
      field_simp [hKA.ne', hKB.ne']
    have hAdd : g / K_A + g / K_B = g * (K_A + K_B) / (K_A * K_B) := by
      field_simp [hKA.ne', hKB.ne']; ring
    rw [hSub, hAdd, abs_div, abs_mul, abs_of_pos hg, abs_of_pos (mul_pos hKA hKB)]
    have hDen1 : K_A + K_B ≠ 0 := by linarith
    have hDen2 : K_A * K_B ≠ 0 := (mul_pos hKA hKB).ne'
    field_simp [hg.ne', hDen1, hDen2]
  have hEta0 : eotvosParameter (g / K_A) (g / K_B) = 0 ↔ K_A = K_B := by
    rw [hEta, div_eq_zero_iff]
    have hSumNe : K_A + K_B ≠ 0 := by linarith
    constructor
    · rintro (h | h)
      · have h0 : |K_B - K_A| = 0 := by linarith
        exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
      · exact absurd h hSumNe
    · intro h; left; rw [h, sub_self, abs_zero, mul_zero]
  exact ⟨hAcc, hFF.trans hK1.symm, hK1, hEta, hEta0⟩

/-! ### 2. MICROSCOPE UFF falsifier (`T080` integration) -/

/-- MICROSCOPE mission 1σ UFF sensitivity benchmark `σ_η = 1.5 × 10⁻¹⁵` (Touboul et al. 2022). -/
def microscopeEtaSigma : ℝ := 15 / 10000000000000000

/-- **MICROSCOPE UFF falsification theorem (`SST_T087` / `T080`):**
1. The RC10 `S4` `K = 2` vs. `K = 1` pair yields `η = 2 / 3`, strictly rejected by MICROSCOPE's
   `3σ` window (`predictionRejected` and `intervalDisjointRejected`);
2. Any pair with `2 |K_B - K_A| / (K_A + K_B) > 10⁻¹⁴` is strictly rejected at `3σ`;
3. Equal ratios `K_A = K_B` (`η = 0`) satisfy `predictionAccepted`. -/
theorem microscope_falsifies_K_mismatch_and_euler_K_two
    {K_A K_B g : ℝ} (hKA : 0 < K_A) (hKB : 0 < K_B) (hg : 0 < g) :
    eotvosParameter (g / 1) (g / 2) = 2 / 3 ∧
    predictionRejected (2 / 3) (1 / 10) (1 / 10) 0 3 microscopeEtaSigma ∧
    intervalDisjointRejected (1 / 2) 1 (-(3 * microscopeEtaSigma)) (3 * microscopeEtaSigma) ∧
    (1 / 100000000000000 < eotvosParameter (g / K_A) (g / K_B) →
      predictionRejected (eotvosParameter (g / K_A) (g / K_B)) 0 0 0 3 microscopeEtaSigma) ∧
    predictionAccepted (eotvosParameter (g / K_A) (g / K_A)) 0 0 0 1 microscopeEtaSigma := by
  have h12 : eotvosParameter (g / 1) (g / 2) = 2 / 3 := by
    have h := (uff_wep_iff_K_eq_one_and_eotvos_formula
      (E₀ := 1) (c := 1) (M_I := 1) (g := g) (K_A := 1) (K_B := 2)
      one_pos one_pos one_pos hg one_pos (by norm_num)).2.2.2.1
    rw [h]; norm_num
  have hZero : eotvosParameter (g / K_A) (g / K_A) = 0 := by
    unfold eotvosParameter; simp
  refine ⟨h12, ?_, ?_, ?_, ?_⟩
  · unfold predictionRejected combinedUncertaintyMargin microscopeEtaSigma; norm_num
  · unfold intervalDisjointRejected microscopeEtaSigma; right; norm_num
  · intro hGt
    unfold predictionRejected combinedUncertaintyMargin microscopeEtaSigma
    have hPos : 0 ≤ eotvosParameter (g / K_A) (g / K_B) := by
      have h := (uff_wep_iff_K_eq_one_and_eotvos_formula
        (E₀ := 1) (c := 1) (M_I := 1) (g := g) (K_A := K_A) (K_B := K_B)
        one_pos one_pos one_pos hg hKA hKB).2.2.2.1
      rw [h]; positivity
    rw [sub_zero, abs_of_nonneg hPos]
    linarith
  · rw [hZero]
    unfold predictionAccepted combinedUncertaintyMargin microscopeEtaSigma; norm_num

/-! ### 3. Canon `G_swirl` & `tan² φ_G = 1` anti-circularity + Euler buoyancy obstruction -/

/-- Canon electron-normalized gravitational coupling `G_swirl = v_* c³ t_p² / (r_c M_e)`
(`eq:canonical_gswirl_emg_closure`). -/
def swirlGravitationExpr (v_star c t_p r_c M_e : ℝ) : ℝ :=
  v_star * c ^ 3 * t_p ^ 2 / (r_c * M_e)

/-- Canon Research-Track Compton–horn balance-angle tangent squared `tan² φ_G = M_e c² / (ħ ω_c)`. -/
def comptonBalanceTanSq (M_e c hbar ω_c : ℝ) : ℝ :=
  M_e * c ^ 2 / (hbar * ω_c)

/-- Hydrostatic Archimedes buoyancy acceleration `a_Arch = (1 - ρ_f / ρ_b) g` in an incompressible
fluid of density `ρ_f` for a body of density `ρ_b`. -/
def archimedesBuoyancyAccel (ρ_f ρ_b g : ℝ) : ℝ :=
  (1 - ρ_f / ρ_b) * g

/-- **Canon `G_swirl` / `tan² φ_G = 1` anti-circularity, live `CanonV0836` audit & Euler buoyancy UFF obstruction (`SST_T087`):**
1. Under `r_c = v_* / ω_c`, `ω_c = M_e c² / ħ`, and orthodox `t_p² = ħ G / c⁵`, `swirlGravitationExpr`
   collapses identically to `G` for EVERY positive `(G, M_e, ħ, c, v_*)` (`eq:canonical_gswirl_compton_reduction`);
2. Under `ω_c = M_e c² / ħ`, `comptonBalanceTanSq` collapses identically to `1` (`φ_G = π / 4`);
3. Live `CanonV0836` inventory confirms `.swirlGravitation` has origin `.canonCalibrated`,
   `massFreeForm = some (.ref .gravitation)`, and `electronMassUse = .cancelsInReducedForm`;
4. **Euler buoyancy obstruction:** for `ρ_f ≠ 0`, `g ≠ 0`, and any two positive body densities
   `ρ₁ ≠ ρ₂`, `archimedesBuoyancyAccel ρ_f ρ₁ g ≠ archimedesBuoyancyAccel ρ_f ρ₂ g` (hydrostatic
   pressure buoyancy violates UFF/WEP). -/
theorem canon_gswirl_circularity_balanceAngle_and_buoyancy_obstruction
    {G M_e hbar c v_star ρ_f ρ₁ ρ₂ g : ℝ}
    (hMe : M_e ≠ 0) (hħ : hbar ≠ 0) (hc : c ≠ 0) (hv : v_star ≠ 0)
    (htpSq : ℝ) (hTp : htpSq = hbar * G / c ^ 5) :
    let ω_c := M_e * c ^ 2 / hbar
    let r_c := v_star / ω_c
    v_star * c ^ 3 * htpSq / (r_c * M_e) = G ∧
    comptonBalanceTanSq M_e c hbar ω_c = 1 ∧
    ((CanonV0836.entry .swirlGravitation).origin = .canonCalibrated ∧
     (CanonV0836.entry .swirlGravitation).massFreeForm = some (.ref .gravitation) ∧
     CanonV0836.electronMassUse .swirlGravitation = .cancelsInReducedForm) ∧
    (ρ_f ≠ 0 → g ≠ 0 → ρ₁ ≠ 0 → ρ₂ ≠ 0 → ρ₁ ≠ ρ₂ →
      archimedesBuoyancyAccel ρ_f ρ₁ g ≠ archimedesBuoyancyAccel ρ_f ρ₂ g) := by
  intro ω_c r_c
  have hω : ω_c ≠ 0 := by dsimp only [ω_c]; exact div_ne_zero (mul_ne_zero hMe (pow_ne_zero 2 hc)) hħ
  have hrc : r_c ≠ 0 := div_ne_zero hv hω
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · rw [hTp]; dsimp only [r_c, ω_c]; field_simp [hMe, hħ, hc, hv]
  · unfold comptonBalanceTanSq; dsimp only [ω_c]; field_simp [hMe, hħ, hc]
  · intro hρf hg hρ1 hρ2 hne hEq
    unfold archimedesBuoyancyAccel at hEq
    have h1 : 1 - ρ_f / ρ₁ = 1 - ρ_f / ρ₂ := mul_right_cancel₀ hg hEq
    have h2 : ρ_f / ρ₁ = ρ_f / ρ₂ := by linarith
    have h3 : ρ_f * ρ₂ = ρ_f * ρ₁ := by
      have := (div_eq_div_iff hρ1 hρ2).mp h2
      exact this
    exact hne (mul_left_cancel₀ hρf h3).symm

/-- Provenance guard (`T033`): `G_swirl` and UFF/WEP closure remain conditional without
independent derivation of `G` and `K = 1` from medium dynamics. -/
theorem equivalencePrinciple_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for `G_swirl`, `tan² φ_G`, Eötvös `η`,
and non-dimensionlessness of `ω_c` (guarding against non-dimensionless angle arguments). -/
theorem equivalencePrinciple_si_dimensions :
    let dUnit : SIDimension := ⟨⟨0, 0, 0⟩, 0, 0, 0, 0⟩
    CanonV0836.dimensionOf .swirlSpeed * CanonV0836.dimensionOf .lightSpeed ^ (3 : ℕ) *
      CanonV0836.dimensionOf .planckTime ^ (2 : ℕ) /
      (CanonV0836.dimensionOf .hornRadius * CanonV0836.dimensionOf .electronMass) =
      CanonV0836.dimensionOf .gravitation ∧
    CanonV0836.dimensionOf .electronMass * CanonV0836.dimensionOf .lightSpeed ^ (2 : ℕ) /
      (CanonV0836.dimensionOf .reducedPlanck * CanonV0836.dimensionOf .comptonFrequency) = dUnit ∧
    CanonV0836.dimensionOf .comptonFrequency ≠ dUnit := by
  decide

end
end SST.Gravity
