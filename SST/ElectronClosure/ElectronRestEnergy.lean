import SST.ElectronClosure.InertialMass
import SST.ElectronClosure.SwirlEnergyDensity
import SST.FiniteCore.RubanVorticityRealization
import SST.FiniteCore.TwistClosure.IntegerTwistSector
import SST.Vorticity.HelicityEnergyBounds

/-!
# SST_T070: Electron rest energy (`D5`), anti-circularity (`C1`), energy bounds, and `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 12 (`T070` / `D5`: `ElectronRestEnergy`)
contract while linking directly back to earlier `SST_T0xx` theorem families (`T001`, `T004–T008`,
`T015`, `T018–T020`, `T024–T026`, `T032–T033`, `T036`, `T046`, `T053`, `T066–T069`, `T081`).
No absolute electron-mass prediction, Workbench numerical execution (`G8`), or physical closure is
claimed:

1. **Anti-circularity `C1` and rejection of horn-closure (`T006`/`T007`/`T008`/`T025`).**
   Proves that `hornRestEnergy (hornDensity m v r c) v r = m c²` is an algebraic tautology for
   every target mass `m` (including Canon's calibrated `(v_*, r_c)`), inherits `T008` scale
   non-identifiability, and is strictly exceeded by full positive-cavitation energy (`T025`).
2. **Euler/Biot–Savart non-selection, Ruban positivity, and topological/variational bounds
   (`T015`/`T018`/`T019`/`T020`/`T024`/`T026`/`T032`/`T036`/`T046`/`T053`/`T066`/`T067`).**
   Proves that every certified Ruban `T(2,3)` field with `Γ ≠ 0` has strictly positive Biot–Savart
   energy yet realizes **every** target rest energy `E_target > 0` under similarity rescaling with
   invariant dimensionless helicity and energy shape factors (blocking D5 until independent D2
   scales exist). Also bridges rest energy to the `T018` helicity–enstrophy lower bound and
   Beltrami identity, the `T026`/`T032` matched cut-domain decomposition and surface-independence
   bound, the `T019`/`T020`/`T024` equilibrium rest energy and quadratic core-radius stability gap,
   and the `T046`/`T053` affine twist-sector excess and lattice minimality.
3. **Dynamical `D1 ↔ D3 ↔ D5` rest-energy vs. inertial-mass bridge (`T004`/`T005`/`T006`/`T068`/`T069`/`T081`).**
   Proves that `E₀` is the strict global momentum-space minimum of the constitutive D3 hyperbolic
   branch `E(p) = √(c² p² + E₀²) = E₀ γ` (`T068`/`T069`/`T081`), links local swirl energy density
   to the `T004`/`T005` Swirl Clock expansion, proves that the mass-equivalent benchmark `E₀ / c²`
   does **not** establish dynamical inertial mass `M_I` unless `K = M_I c² / E₀ = 1`, and
   decomposes `M_I / m_e - 1` into independent `(K - 1)` and `(E₀ / (m_e c²) - 1)` error terms.
4. **D5 `BLOCKED → OPEN` gate contract, combined error budget, and CODATA falsifier (`T033`/`T069`).**
   Formalizes target-free `RestEnergyBudgetInputs`, exact equivalence with `T033`'s
   `independentMassInterval`, blocking whenever any of `D1`, `D2`, `D3`, non-circular provenance,
   or `c > 0` fails, rigorous `K`-window inconsistency detection, and comparison-only CODATA
   falsification and error-budget bounds without importing `m_e` into the prediction.
5. **Provenance guard (`T033`) and SI dimensional audit (`T001`).**
-/

namespace SST

open MeasureTheory Set
open SST.FiniteCore
open SST.FiniteCore.TwistClosure

noncomputable section

/-! ### 1. Circularity C1 formalization & rejection of horn-closure (`T006`/`T007`/`T008`/`T025`) -/

/-- Canon horn-envelope rest energy `E_horn = ρ · (2π v² r³)` (`T007` `hornFactor`). -/
def hornRestEnergy (density v r : ℝ) : ℝ :=
  density * hornFactor v r

/-- **Bridge between `T006` and `T007`:** `massFromHorn` is the `E / c²` mass-equivalent of
`hornRestEnergy`, and `hornRestEnergy = massFromHorn · c²` for every nonzero `c`. -/
theorem hornRestEnergy_eq_massFromHorn_mul_c_sq {density v r c : ℝ} (hc : c ≠ 0) :
    massFromHorn density v r c = massEquivalentDensity (hornRestEnergy density v r) c ∧
    hornRestEnergy density v r = massFromHorn density v r c * c ^ 2 := by
  unfold massFromHorn massEquivalentDensity hornRestEnergy
  refine ⟨rfl, ?_⟩
  field_simp [hc]

/-- **Circularity C1 / RC9 Story 12 rejection of horn-closure as independent prediction:**
Substituting `hornDensity m v r c` into `hornRestEnergy` returns `m c²` identically for **every**
real target mass `m` and nonzero `(v, r, c)`. Consequently `E_horn = m_e c²` is an algebraic
tautology and cannot certify an independent rest-energy prediction. -/
theorem hornRestEnergy_circular_tautology {m v r c : ℝ}
    (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    hornRestEnergy (hornDensity m v r c) v r = m * c ^ 2 ∧
    massEquivalentDensity (hornRestEnergy (hornDensity m v r c) v r) c = m := by
  have hMass := massFromHorn_hornDensity (m := m) hv hr hc
  have ⟨hEq1, hEq2⟩ := hornRestEnergy_eq_massFromHorn_mul_c_sq
    (density := hornDensity m v r c) (v := v) (r := r) hc
  exact ⟨by rw [hEq2, hMass], by rw [← hEq1, hMass]⟩

/-- **Calibrated Canon specialization of Circularity C1 (`T007`):**
At Canon's calibrated `v_* = α c / 2` and `r_c = α ħ / (2 m_e c)`, `hornRestEnergy` still returns
`m_e c²` tautologically by canceling every auxiliary constant. -/
theorem calibratedHornRestEnergy_eq_electronRestEnergy_tautology {m_e α hbar c : ℝ}
    (hMass : m_e ≠ 0) (hAlpha : α ≠ 0) (hPlanck : hbar ≠ 0) (hc : c ≠ 0) :
    let v := α * c / 2
    let r := α * hbar / (2 * m_e * c)
    hornRestEnergy (hornDensity m_e v r c) v r = m_e * c ^ 2 ∧
    massEquivalentDensity (hornRestEnergy (hornDensity m_e v r c) v r) c = m_e := by
  dsimp only
  have hv : α * c / 2 ≠ 0 := div_ne_zero (mul_ne_zero hAlpha hc) two_ne_zero
  have hr : α * hbar / (2 * m_e * c) ≠ 0 :=
    div_ne_zero (mul_ne_zero hAlpha hPlanck) (mul_ne_zero (mul_ne_zero two_ne_zero hMass) hc)
  have hCal := massFromCalibratedHorn_eq_electronMass hMass hAlpha hPlanck hc
  dsimp only at hCal
  have ⟨hEq1, hEq2⟩ := hornRestEnergy_eq_massFromHorn_mul_c_sq
    (density := hornDensity m_e (α * c / 2) (α * hbar / (2 * m_e * c)) c)
    (v := α * c / 2) (r := α * hbar / (2 * m_e * c)) hc
  have _ := hornRestEnergy_circular_tautology (m := m_e) hv hr hc
  exact ⟨by rw [hEq2, hCal], by rw [← hEq1, hCal]⟩

/-- **Non-identifiability of horn rest energy (`T008` back-mapping):**
Compensating rescaling `(ρ / (s_v² s_r³), s_v v, s_r r)` leaves `hornRestEnergy` invariant, and
every positive subluminal triple `(ρ, v, r)` admits a strictly distinct positive subluminal triple
producing the exact same horn rest energy. -/
theorem hornRestEnergy_scale_non_identifiable {density v r c : ℝ}
    (hDensity : 0 < density) (hv : 0 < v) (hvc : v < c) (hr : 0 < r) :
    (∀ s_v s_r : ℝ, s_v ≠ 0 → s_r ≠ 0 →
      hornRestEnergy (density / (s_v ^ 2 * s_r ^ 3)) (s_v * v) (s_r * r) =
        hornRestEnergy density v r) ∧
    ∃ density' v' r', 0 < density' ∧ 0 < v' ∧ v' < c ∧ 0 < r' ∧
      density' ≠ density ∧ v' ≠ v ∧ r' ≠ r ∧
      hornRestEnergy density' v' r' = hornRestEnergy density v r := by
  constructor
  · intro s_v s_r hsv hsr
    unfold hornRestEnergy hornFactor
    have hsc : s_v ^ 2 * s_r ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsv) (pow_ne_zero 3 hsr)
    field_simp [hsc]
  · have hc : c ≠ 0 := (lt_trans hv hvc).ne'
    obtain ⟨d', v', r', hd', hv', hv'c, hr', hnd, hnv, hnr, hEq⟩ :=
      massFromHorn_not_identifiable hDensity hv hvc hr
    refine ⟨d', v', r', hd', hv', hv'c, hr', hnd, hnv, hnr, ?_⟩
    rw [(hornRestEnergy_eq_massFromHorn_mul_c_sq hc).2,
      (hornRestEnergy_eq_massFromHorn_mul_c_sq hc).2, hEq]

/-- **Hollow-core cavitation excess (`T025` + `T007` back-mapping):**
Under full positive-cavitation accounting (`0 ≤ χK`, `χE = χK + π²`), the total rest energy
`χE ρ v² r³` strictly exceeds `hornRestEnergy ρ v r`, and substituting `hornDensity m v r c`
yields a rest energy strictly above `m c²`. -/
theorem hollowCore_restEnergy_strictly_exceeds_horn {χK χE ρ v r m c : ℝ}
    (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2)
    (hρ : 0 < ρ) (hv : v ≠ 0) (hr : 0 < r) (hm : 0 < m) (hc : c ≠ 0) :
    hornRestEnergy ρ v r < χE * ρ * v ^ 2 * r ^ 3 ∧
    m * c ^ 2 < χE * hornDensity m v r c * v ^ 2 * r ^ 3 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have h1 := hollowCore_mass_gt_massFromHorn hK hEnergy hρ hv hr hc
  have h2 := hollowCore_mass_gt_calibrated_mass hK hEnergy hm hv hr hc
  have hM1 := mul_lt_mul_of_pos_right h1 hc2
  have hM2 := mul_lt_mul_of_pos_right h2 hc2
  unfold massEquivalentDensity at hM1 hM2
  rw [div_mul_cancel₀ _ hc2.ne'] at hM1 hM2
  rw [← (hornRestEnergy_eq_massFromHorn_mul_c_sq hc).2] at hM1
  exact ⟨hM1, hM2⟩

/-! ### 2. Euler/Biot–Savart non-selection, Ruban positivity & topological/variational bounds -/

/-- **Ruban finite-core positivity and Euler similarity non-selection of absolute rest energy
(`T015` / `T036` / `T061` / `T066` / `T067` back-mapping):**
Every certified Ruban `T(2,3)` field with `c.Γ ≠ 0` has strictly positive Biot–Savart kinetic
energy `ρ · E(c.omega) > 0`, yet for **every** target rest energy `E_target > 0`, circulation
rescaling at fixed geometry (`s = 1`) produces a smooth, compactly supported, divergence-free
Ruban field realizing exact rest energy `E_target` with identical dimensionless helicity ratio
and energy shape factor. Classical Euler + Ruban topology alone therefore cannot fix `m_e c²`. -/
theorem ruban_restEnergy_pos_and_similarity_unbounded
    (c : RubanFiniteCoreFieldCertificate) (hcΓ : c.Γ ≠ 0)
    (aOrigin : EulerSpace3) {ρ E_target : ℝ} (hρ : 0 < ρ) (hE : 0 < E_target) (t : ℝ) :
    0 < ρ * kineticEnergy c.omega ∧
    let lam := Real.sqrt (E_target / (ρ * kineticEnergy c.omega))
    let ω' := circulationScaledVorticity aOrigin 1 lam c.omega
    ContDiff ℝ 1 ω' ∧
    HasCompactSupport ω' ∧
    (∀ y, rubanFiniteCore_div_x ω' y = 0) ∧
    ρ * kineticEnergy ω' = E_target ∧
    Helicity.total (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity ω')) univ 0 /
        (lam * c.Γ) ^ 2 =
      Helicity.total (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity c.omega)) univ 0 /
        c.Γ ^ 2 ∧
    dimensionlessKineticEnergy ω' (lam * c.Γ) c.g.R0 =
      dimensionlessKineticEnergy c.omega c.Γ c.g.R0 := by
  have hKE_pos : 0 < kineticEnergy c.omega := c.kineticEnergy_pos_iff_circulation_ne_zero.mpr hcΓ
  have hE0_pos : 0 < ρ * kineticEnergy c.omega := mul_pos hρ hKE_pos
  refine ⟨hE0_pos, ?_⟩
  dsimp only
  set lam := Real.sqrt (E_target / (ρ * kineticEnergy c.omega))
  have hlam_pos : 0 < lam := Real.sqrt_pos.2 (div_pos hE hE0_pos)
  have hlam_sq : lam ^ 2 = E_target / (ρ * kineticEnergy c.omega) :=
    Real.sq_sqrt (div_nonneg hE.le hE0_pos.le)
  have hΓ' : lam * c.Γ ≠ 0 := mul_ne_zero hlam_pos.ne' hcΓ
  have hRuban := ruban_realizes_arbitrary_circulation_with_same_invariants c hcΓ aOrigin
    (s := 1) one_pos (Γ := lam * c.Γ) hΓ' c.g.hR0.ne' t
  have hdiv : lam * c.Γ / c.Γ = lam := mul_div_cancel_right₀ lam hcΓ
  dsimp only at hRuban
  rw [hdiv, one_mul] at hRuban
  have hEnergy : ρ * kineticEnergy (circulationScaledVorticity aOrigin 1 lam c.omega) = E_target := by
    rw [kineticEnergy_circulationScaledVorticity aOrigin c.omega one_pos lam, mul_one, hlam_sq]
    field_simp [hρ.ne', hKE_pos.ne']
  exact ⟨hRuban.1, hRuban.2.1, hRuban.2.2.1, hEnergy, hRuban.2.2.2.2.1, hRuban.2.2.2.2.2⟩

/-- **Arnold-type helicity lower bound & Beltrami identity for physical rest energy (`T018`):**
On any compact `C¹` flow region with positive fluid density `ρ > 0` and curl cap
`enstrophy ≤ Λ² · total` (`Λ > 0`), physical kinetic rest energy is bounded below by
`ρ |H| / (2 Λ)`, and equals `ρ H / (2 lam)` for a Beltrami field `ω = lam • u`. -/
theorem restEnergy_helicity_lower_bound {u : ThinTube.Velocity}
    {region : Set Helicity.Coordinates} {t ρ Λ : ℝ}
    (hRegion : IsCompact region)
    (hu : ∀ x ∈ region, ContDiffAt ℝ 1 u (t, Helicity.fromCoordinates x))
    (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (hCap : EulerEnergy.enstrophy u region t ≤ Λ ^ 2 * EulerEnergy.total u region t) :
    ρ * |Helicity.total u region t| / (2 * Λ) ≤ ρ * EulerEnergy.total u region t ∧
    (∀ lam : ℝ, lam ≠ 0 →
      (∀ x ∈ region,
        ThinTube.vorticity u (t, Helicity.fromCoordinates x) =
          lam • u (t, Helicity.fromCoordinates x)) →
      ρ * EulerEnergy.total u region t = ρ * Helicity.total u region t / (2 * lam)) := by
  constructor
  · have hLow := EulerEnergy.energy_lower_of_curl_cap hRegion hu hΛ hCap
    have hMul := mul_le_mul_of_nonneg_left hLow hρ.le
    simpa only [mul_div_assoc] using hMul
  · intro lam hlam hB
    have hBel := EulerEnergy.helicity_eq_two_mul_energy_of_beltrami hRegion.measurableSet hB
    rw [hBel]
    field_simp [hlam]

/-- **Matched interior + cut-domain exterior rest energy (`T006` / `T026` / `T032` back-mapping):**
Links total rest energy to `T032`'s matched interior + cut-domain exterior split
`E_in + (1/2) ρ Γ Φ + E_int`, proving zero-interface additivity, exact surface-independence
stability `|E₁ - E₂| ≤ 2 C δ`, and additive `T006` mass-equivalent decomposition. -/
theorem restEnergy_matched_cut_domain_and_interface_bound
    {E_in₁ E_in₂ ρ Γ₁ Γ₂ Φ₁ Φ₂ E_int C δ c : ℝ}
    (hIn : |E_in₁ - E_in₂| ≤ C * δ)
    (hOut : |(1 / 2) * ρ * Γ₁ * Φ₁ - (1 / 2) * ρ * Γ₂ * Φ₂| ≤ C * δ)
    (hc : c ≠ 0) :
    matchedEnergy E_in₁ ((1 / 2) * ρ * Γ₁ * Φ₁) 0 = E_in₁ + (1 / 2) * ρ * Γ₁ * Φ₁ ∧
    |matchedEnergy E_in₁ ((1 / 2) * ρ * Γ₁ * Φ₁) 0 -
        matchedEnergy E_in₂ ((1 / 2) * ρ * Γ₂ * Φ₂) 0| ≤ 2 * C * δ ∧
    massEquivalentDensity (matchedEnergy E_in₁ ((1 / 2) * ρ * Γ₁ * Φ₁) E_int) c =
      massEquivalentDensity E_in₁ c +
      massEquivalentDensity ((1 / 2) * ρ * Γ₁ * Φ₁) c +
      massEquivalentDensity E_int c := by
  refine ⟨matched_with_cut_domain E_in₁ ρ Γ₁ Φ₁,
    matched_surface_independence hIn hOut rfl, ?_⟩
  unfold matchedEnergy massEquivalentDensity
  field_simp [hc]

/-- **Equilibrium rest energy at the unique `T020`/`T024` stationary radius & quadratic stability gap:**
At `a_* = stationaryRadius Γ A v` (`A > 0`), the core kinetic shell contributes `(1/2) ρ Γ² L A`,
yielding the exact equilibrium rest energy `ρ Γ² L (A log(L / a_*) + B + A / 2)`, and every
positive core-radius perturbation `a > 0` increases rest energy by at least
`(π / 2) ρ v² L (a - a_*)²`. -/
theorem equilibrium_restEnergy_at_stationaryRadius_and_gap
    {ρ Γ L A B v a : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hΓ : Γ ≠ 0)
    (hA : 0 < A) (hv : 0 < v) (ha : 0 < a) :
    let a_star := stationaryRadius Γ A v
    radiusEnergy ρ Γ L A B v a_star =
      ρ * Γ ^ 2 * L * (A * Real.log (L / a_star) + B + A / 2) ∧
    radiusEnergy ρ Γ L A B v a_star + Real.pi / 2 * ρ * v ^ 2 * L * (a - a_star) ^ 2 ≤
      radiusEnergy ρ Γ L A B v a := by
  dsimp only
  set a_star := stationaryRadius Γ A v
  have ha_star : 0 < a_star := stationaryRadius_pos hΓ hA hv
  have hSq : a_star ^ 2 = Γ ^ 2 / v ^ 2 * (A / Real.pi) := by
    unfold a_star stationaryRadius
    rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (div_nonneg hA.le Real.pi_pos.le)]
  have hCore : Real.pi / 2 * ρ * v ^ 2 * a_star ^ 2 * L = ρ * Γ ^ 2 * L * (A / 2) := by
    rw [hSq]
    field_simp [hv.ne', Real.pi_ne_zero]
  have hEq : radiusEnergy ρ Γ L A B v a_star =
      ρ * Γ ^ 2 * L * (A * Real.log (L / a_star) + B + A / 2) := by
    rw [radiusEnergy_log_ratio ρ Γ L A B v hL ha_star, hCore]
    ring
  have hGap := stationaryRadius_quadratic_gap (ρ := ρ) (L := L) (B := B) hρ hL hΓ hA hv ha
  dsimp only at hGap
  exact ⟨hEq, by linarith⟩

/-- **Twist-sector rest-energy excess and lattice minimality (`T046` / `T053` back-mapping):**
For a strictly convex static affine twist energy `E_tw(q) = E₀ + A q + B q²` (`B > 0`), any
lattice twist sector `q_n = q₀ + n d` carries nonnegative excess rest energy `B (q_n - q_*)²`
above the continuous minimum `q_*`, and strictly minimizes rest energy on `q₀ + d ℤ` whenever
`|q_* - q_n| < d / 2`. -/
theorem twist_sector_restEnergy_minimality_and_excess
    {E0 A B q0 d : ℝ} (hB : 0 < B) (hd : 0 < d) (n : ℤ)
    (hCell : |continuousMinimizer A B - (q0 + (n : ℝ) * d)| < d / 2) :
    let q_star := continuousMinimizer A B
    let q_n := q0 + (n : ℝ) * d
    affineEnergy E0 A B q_n - affineEnergy E0 A B q_star = B * (q_n - q_star) ^ 2 ∧
    0 ≤ affineEnergy E0 A B q_n - affineEnergy E0 A B q_star ∧
    ∀ m : ℤ, m ≠ n → affineEnergy E0 A B q_n < affineEnergy E0 A B (q0 + (m : ℝ) * d) := by
  dsimp only
  have hSq := affineEnergy_completed_square E0 A B (q0 + (n : ℝ) * d) hB
  have hDiff : affineEnergy E0 A B (q0 + (n : ℝ) * d) -
      affineEnergy E0 A B (continuousMinimizer A B) =
      B * (q0 + (n : ℝ) * d - continuousMinimizer A B) ^ 2 := by
    linarith
  refine ⟨hDiff, ?_, general_lattice_unique_minimizer E0 A B q0 d hB hd n
    (continuousMinimizer A B) rfl hCell⟩
  rw [hDiff]
  positivity

/-! ### 3. Dynamical `D1 ↔ D3 ↔ D5` rest-energy vs. inertial-mass separation -/

/-- **Rest energy as strict global minimum of the constitutive D3 dispersion branch
(`T068` / `T069` / `T081` back-mapping):**
On `E(p) = √(c² p² + E₀²)` (`c > 0`, `E₀ > 0`), total moving energy equals
`E₀ · lorentzGamma (v_g / c)` (`T081`), satisfies `E₀ ≤ E(p)` with equality iff `p = 0`, and has
strictly positive translational kinetic excess `E(p) - E₀ > 0` for every nonzero momentum `p ≠ 0`. -/
theorem restEnergy_global_minimum_on_relativisticBranch
    {c E₀ : ℝ} (hc : 0 < c) (hE : 0 < E₀) (p : ℝ) :
    let v_g := causalGroupSpeed c E₀ p
    relativisticBranchEnergy c E₀ p = E₀ * Relativity.lorentzGamma (v_g / c) ∧
    E₀ ≤ relativisticBranchEnergy c E₀ p ∧
    (relativisticBranchEnergy c E₀ p = E₀ ↔ p = 0) ∧
    (p ≠ 0 → 0 < relativisticBranchEnergy c E₀ p - E₀) := by
  dsimp only
  have hBridge := causalGroupSpeed_swirlClock_and_lorentz (c_s := c) (m₀ := E₀) (k := p) hc hE.ne'
  have hGamma : Relativity.lorentzGamma (causalGroupSpeed c E₀ p / c) =
      relativisticBranchEnergy c E₀ p / E₀ := by
    simpa only [abs_of_pos hE, relativisticBranchEnergy] using hBridge.2.2.1
  have hMul : relativisticBranchEnergy c E₀ p =
      E₀ * Relativity.lorentzGamma (causalGroupSpeed c E₀ p / c) := by
    rw [hGamma, mul_div_cancel₀ _ hE.ne']
  have hLe : E₀ ≤ relativisticBranchEnergy c E₀ p := by
    unfold relativisticBranchEnergy causalDispersionOmega
    calc E₀ = Real.sqrt (E₀ ^ 2) := (Real.sqrt_sq hE.le).symm
      _ ≤ Real.sqrt (c ^ 2 * p ^ 2 + E₀ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have hIff : relativisticBranchEnergy c E₀ p = E₀ ↔ p = 0 := by
    constructor
    · intro hEq
      have hSq : c ^ 2 * p ^ 2 + E₀ ^ 2 = E₀ ^ 2 := by
        have hpos : 0 ≤ c ^ 2 * p ^ 2 + E₀ ^ 2 := by positivity
        have h1 : relativisticBranchEnergy c E₀ p ^ 2 = E₀ ^ 2 := by rw [hEq]
        unfold relativisticBranchEnergy causalDispersionOmega at h1
        rwa [Real.sq_sqrt hpos] at h1
      have hcp : c ^ 2 * p ^ 2 = 0 := by linarith
      have hp2 : p ^ 2 = 0 := (mul_eq_zero.mp hcp).resolve_left (pow_ne_zero 2 hc.ne')
      exact sq_eq_zero_iff.mp hp2
    · rintro rfl
      unfold relativisticBranchEnergy causalDispersionOmega
      simp [Real.sqrt_sq hE.le]
  refine ⟨hMul, hLe, hIff, fun hp => ?_⟩
  have hNe : E₀ ≠ relativisticBranchEnergy c E₀ p := fun h => hp (hIff.1 h.symm)
  have hLt : E₀ < relativisticBranchEnergy c E₀ p := lt_of_le_of_ne hLe hNe
  linarith

/-- **Local swirl rest-energy density to `T004`/`T005` Swirl Clock bridge (`T006`):**
Under Canon's local kinetic energy density `ε = ρ_eff v² / 2` with `|v| ≤ c`, `ε / c²` equals
`ρ_eff (1 - S²) / 2` and matches the linear clock-deficit approximation `ρ_eff (1 - S)` up to a
quartic bound `|ρ_eff| (v / c)⁴ / 2`. -/
theorem swirlEnergy_restDensity_clock_bridge {ε ρ_eff v c : ℝ}
    (hc : 0 < c) (hvc : |v| ≤ c) (hEnergy : ε = ρ_eff * v ^ 2 / 2) :
    massEquivalentDensity ε c = ρ_eff * (1 - swirlClock v c ^ 2) / 2 ∧
    |massEquivalentDensity ε c - ρ_eff * (1 - swirlClock v c)| ≤
      |ρ_eff| * (v / c) ^ 4 / 2 :=
  ⟨massEquivalentDensity_eq_of_swirlClock hc hvc hEnergy,
    massEquivalentDensity_swirlClock_error_bound hc hvc hEnergy⟩

/-- **RC9 Story 12 rule 1 (`E₀ / c²` is a benchmark, not proof of dynamical inertia `M_I`):**
For positive `E₀, c`, the gap `M_I - E₀ / c²` equals `(K - 1) (E₀ / c²)`, vanishes iff `K = 1`
(`T069`), and admits positive dynamical inertia witnesses (`M_alt = 2 E₀ / c²`, `K = 2`) with the
exact same rest-energy benchmark `E₀ / c²` yet `M_alt ≠ E₀ / c²`. -/
theorem restEnergy_benchmark_vs_inertialMass_distinction {M_I E₀ c : ℝ}
    (hE : 0 < E₀) (hc : 0 < c) :
    let K := dimensionlessInertiaRatio M_I c E₀
    M_I - massEquivalentDensity E₀ c = (K - 1) * massEquivalentDensity E₀ c ∧
    (M_I = massEquivalentDensity E₀ c ↔ K = 1) ∧
    ∃ M_alt : ℝ, 0 < M_alt ∧ dimensionlessInertiaRatio M_alt c E₀ = 2 ∧
      M_alt ≠ massEquivalentDensity E₀ c := by
  dsimp only
  refine ⟨?_, inertialMass_eq_restEnergyMass_iff_K_eq_one hE.ne' hc.ne', ?_⟩
  · unfold dimensionlessInertiaRatio massEquivalentDensity
    field_simp [hE.ne', hc.ne']
  · refine ⟨2 * massEquivalentDensity E₀ c, ?_, ?_, ?_⟩
    · unfold massEquivalentDensity; positivity
    · exact (inertialMass_one_vs_two_energy_ratios_distinct hE hc).1.1 rfl
    · intro hEq
      exact (inertialMass_one_vs_two_energy_ratios_distinct hE hc).2 ⟨hEq, rfl⟩

/-- **Joint `D1` + `D5` relative-error decomposition against external benchmark mass `m_e`:**
`M_I / m_e = K · (E₀ / (m_e c²))`, separating inertia–energy mismatch `(K - 1)` from rest-energy
mismatch `(E₀ / (m_e c²) - 1)`. Joint closure `M_I = m_e ∧ E₀ = m_e c²` holds iff both
`E₀ = m_e c²` and `K = 1`. -/
theorem restEnergy_relative_error_from_K_and_mass_ratio {M_I E₀ m_e c : ℝ}
    (hE : 0 < E₀) (hm : 0 < m_e) (hc : 0 < c) :
    let K := dimensionlessInertiaRatio M_I c E₀
    M_I / m_e = K * (E₀ / (m_e * c ^ 2)) ∧
    M_I / m_e - 1 = (K - 1) * (E₀ / (m_e * c ^ 2)) + (E₀ / (m_e * c ^ 2) - 1) ∧
    ((M_I = m_e ∧ E₀ = m_e * c ^ 2) ↔ (E₀ = m_e * c ^ 2 ∧ K = 1)) := by
  dsimp only
  have hProd : M_I / m_e = dimensionlessInertiaRatio M_I c E₀ * (E₀ / (m_e * c ^ 2)) := by
    unfold dimensionlessInertiaRatio
    field_simp [hE.ne', hm.ne', hc.ne']
  refine ⟨hProd, by rw [hProd]; ring, ?_⟩
  constructor
  · rintro ⟨hM, hEeq⟩
    refine ⟨hEeq, ?_⟩
    unfold dimensionlessInertiaRatio
    rw [hM, hEeq]
    field_simp [hm.ne', hc.ne']
  · rintro ⟨hEeq, hK1⟩
    refine ⟨?_, hEeq⟩
    have hM := (inertialMass_eq_restEnergyMass_iff_K_eq_one hE.ne' hc.ne').2 hK1
    unfold massEquivalentDensity at hM
    rw [hM, hEeq]
    field_simp [hc.ne']

/-! ### 4. D5 `BLOCKED → OPEN` gate contract, combined error budget & CODATA falsifier -/

/-- Target-free input bundle for the D5 (`T070`) rest-energy budget. Measured `m_e` is excluded
from this structure by construction and enters only as an external comparison argument. -/
structure RestEnergyBudgetInputs where
  energyLo : ℝ
  energyHi : ℝ
  correctionLo : ℝ
  correctionHi : ℝ
  inertiaLo : ℝ
  inertiaHi : ℝ
  c : ℝ
  d1InertiaReady : Bool
  d2ScalesReady : Bool
  d3CausalConsistent : Bool
  nonCircularProvenance : Bool

/-- Total independent rest-energy interval `[E_lo + Δ_lo, E_hi + Δ_hi]`. -/
def totalRestEnergyInterval (B : RestEnergyBudgetInputs) : ℝ × ℝ :=
  (B.energyLo + B.correctionLo, B.energyHi + B.correctionHi)

/-- Mass-equivalent benchmark interval `[E_tot_lo / c², E_tot_hi / c²]` via `T006`. -/
def restEnergyMassBenchmarkInterval (B : RestEnergyBudgetInputs) : ℝ × ℝ :=
  (massEquivalentDensity (totalRestEnergyInterval B).1 B.c,
    massEquivalentDensity (totalRestEnergyInterval B).2 B.c)

/-- RC9 Story 12 `BLOCKED → OPEN` transition gate for D5 (`T070`): requires D1 inertia readiness,
D2 independent scales, D3 causal consistency, non-circular provenance, positive `c`, and ordered
positive energy and inertia intervals. -/
def d5GateOpen (B : RestEnergyBudgetInputs) : Prop :=
  B.d1InertiaReady = true ∧
  B.d2ScalesReady = true ∧
  B.d3CausalConsistent = true ∧
  B.nonCircularProvenance = true ∧
  0 < B.c ∧
  0 < B.energyLo ∧
  B.energyLo ≤ B.energyHi ∧
  B.correctionLo ≤ B.correctionHi ∧
  0 < B.inertiaLo ∧
  B.inertiaLo ≤ B.inertiaHi

/-- Comparison-only compatibility of an external reference mass `m_ref` (e.g. CODATA `m_e`) with
both the independent rest-energy mass-equivalent benchmark interval and the independent D1
inertial-mass interval. -/
def benchmarkComparisonCompatible (B : RestEnergyBudgetInputs) (m_ref : ℝ) : Prop :=
  (restEnergyMassBenchmarkInterval B).1 ≤ m_ref ∧
  m_ref ≤ (restEnergyMassBenchmarkInterval B).2 ∧
  B.inertiaLo ≤ m_ref ∧
  m_ref ≤ B.inertiaHi

/-- **Direct structural bridge to `T033` (`IndependentMassInputs` / `independentMassInterval`):**
The D5 mass-equivalent benchmark interval equals `T033`'s `independentMassInterval` identically,
and both the total rest-energy interval and benchmark interval are nonempty when `d5GateOpen B`. -/
theorem restEnergyBudget_matches_t033_independentMassInterval (B : RestEnergyBudgetInputs) :
    let I : IndependentMassInputs :=
      ⟨B.energyLo, B.energyHi, B.c, B.correctionLo, B.correctionHi,
        B.d2ScalesReady, B.d1InertiaReady⟩
    restEnergyMassBenchmarkInterval B = independentMassInterval I ∧
    (d5GateOpen B →
      (totalRestEnergyInterval B).1 ≤ (totalRestEnergyInterval B).2 ∧
      (restEnergyMassBenchmarkInterval B).1 ≤ (restEnergyMassBenchmarkInterval B).2) := by
  dsimp only
  have hEq : restEnergyMassBenchmarkInterval B =
      independentMassInterval
        ⟨B.energyLo, B.energyHi, B.c, B.correctionLo, B.correctionHi,
          B.d2ScalesReady, B.d1InertiaReady⟩ := by
    unfold restEnergyMassBenchmarkInterval totalRestEnergyInterval
      independentMassInterval massInterval_of_energy massEquivalentDensity
    exact Prod.ext (add_div _ _ _) (add_div _ _ _)
  refine ⟨hEq, fun hOpen => ?_⟩
  rcases hOpen with ⟨_, _, _, _, hc, _, hE, hC, _, _⟩
  refine ⟨by unfold totalRestEnergyInterval; linarith, ?_⟩
  rw [hEq]
  exact independentRouteResolved_gives_interval_pos_c hc hC hE

/-- **RC9 Story 12 `BLOCKED` falsifier:**
If any prerequisite (`D1`, `D2`, `D3`, non-circular provenance, or `c > 0`) is missing, the D5
gate cannot open. -/
theorem d5Gate_blocked_if_any_prerequisite_missing (B : RestEnergyBudgetInputs) :
    (B.d1InertiaReady = false ∨
      B.d2ScalesReady = false ∨
      B.d3CausalConsistent = false ∨
      B.nonCircularProvenance = false ∨
      B.c ≤ 0) →
    ¬ d5GateOpen B := by
  rintro (h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · linarith [hOpen.2.2.2.2.1]

/-- **Rigorous D1 + D5 `K`-window consistency envelope:**
When `d5GateOpen B` and `0 < E_tot_lo`, every `(E, M_I)` in the combined budget satisfies
`M_lo c² / E_tot_hi ≤ K ≤ M_hi c² / E_tot_lo`. If `1` lies outside that window, no realization
in the budget satisfies `K = 1` (`M_I = E / c²`). -/
theorem d5_inertia_energy_consistency_envelope {B : RestEnergyBudgetInputs}
    (hOpen : d5GateOpen B) (hEloPos : 0 < (totalRestEnergyInterval B).1)
    {E M_I : ℝ}
    (hE : (totalRestEnergyInterval B).1 ≤ E ∧ E ≤ (totalRestEnergyInterval B).2)
    (hM : B.inertiaLo ≤ M_I ∧ M_I ≤ B.inertiaHi) :
    B.inertiaLo * B.c ^ 2 / (totalRestEnergyInterval B).2 ≤
      dimensionlessInertiaRatio M_I B.c E ∧
    dimensionlessInertiaRatio M_I B.c E ≤
      B.inertiaHi * B.c ^ 2 / (totalRestEnergyInterval B).1 ∧
    ((B.inertiaHi * B.c ^ 2 < (totalRestEnergyInterval B).1 ∨
        (totalRestEnergyInterval B).2 < B.inertiaLo * B.c ^ 2) →
      dimensionlessInertiaRatio M_I B.c E ≠ 1) := by
  rcases hOpen with ⟨_, _, _, _, hc, _, _, _, hMloPos, _⟩
  have hc2 : 0 < B.c ^ 2 := sq_pos_of_ne_zero hc.ne'
  have hEpos : 0 < E := lt_of_lt_of_le hEloPos hE.1
  have hEhiPos : 0 < (totalRestEnergyInterval B).2 := lt_of_lt_of_le hEpos hE.2
  have hMpos : 0 < M_I := lt_of_lt_of_le hMloPos hM.1
  have hLower : B.inertiaLo * B.c ^ 2 / (totalRestEnergyInterval B).2 ≤
      dimensionlessInertiaRatio M_I B.c E := by
    unfold dimensionlessInertiaRatio
    calc B.inertiaLo * B.c ^ 2 / (totalRestEnergyInterval B).2
        ≤ M_I * B.c ^ 2 / (totalRestEnergyInterval B).2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM.1 hc2.le) hEhiPos.le
      _ ≤ M_I * B.c ^ 2 / E :=
          div_le_div_of_nonneg_left (mul_pos hMpos hc2).le hEpos hE.2
  have hUpper : dimensionlessInertiaRatio M_I B.c E ≤
      B.inertiaHi * B.c ^ 2 / (totalRestEnergyInterval B).1 := by
    unfold dimensionlessInertiaRatio
    calc M_I * B.c ^ 2 / E
        ≤ M_I * B.c ^ 2 / (totalRestEnergyInterval B).1 :=
          div_le_div_of_nonneg_left (mul_pos hMpos hc2).le hEloPos hE.1
      _ ≤ B.inertiaHi * B.c ^ 2 / (totalRestEnergyInterval B).1 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM.2 hc2.le) hEloPos.le
  refine ⟨hLower, hUpper, ?_⟩
  rintro (hTooSmall | hTooBig)
  · have hLt : B.inertiaHi * B.c ^ 2 / (totalRestEnergyInterval B).1 < 1 :=
      (div_lt_one hEloPos).2 hTooSmall
    linarith
  · have hGt : 1 < B.inertiaLo * B.c ^ 2 / (totalRestEnergyInterval B).2 :=
      (one_lt_div hEhiPos).2 hTooBig
    linarith

/-- **Comparison-only CODATA falsifier and combined error budget bound:**
Any reference mass `m_ref` outside either the rest-energy benchmark interval or the D1 inertia
interval falsifies compatibility; conversely, compatibility bounds `|E - m_ref c²|` by the total
rest-energy budget width and `|M_I - m_ref|` by the D1 inertia width without calibrating to `m_ref`. -/
theorem benchmarkComparison_falsifies_disjoint_reference {B : RestEnergyBudgetInputs}
    (hOpen : d5GateOpen B) {m_ref : ℝ} :
    ((m_ref < (restEnergyMassBenchmarkInterval B).1 ∨
        (restEnergyMassBenchmarkInterval B).2 < m_ref ∨
        m_ref < B.inertiaLo ∨
        B.inertiaHi < m_ref) →
      ¬ benchmarkComparisonCompatible B m_ref) ∧
    (benchmarkComparisonCompatible B m_ref →
      ∀ E M_I : ℝ,
        (totalRestEnergyInterval B).1 ≤ E → E ≤ (totalRestEnergyInterval B).2 →
        B.inertiaLo ≤ M_I → M_I ≤ B.inertiaHi →
        |E - m_ref * B.c ^ 2| ≤ (totalRestEnergyInterval B).2 - (totalRestEnergyInterval B).1 ∧
        |M_I - m_ref| ≤ B.inertiaHi - B.inertiaLo) := by
  have hc2 : 0 < B.c ^ 2 := sq_pos_of_ne_zero hOpen.2.2.2.2.1.ne'
  constructor
  · rintro (h | h | h | h) hComp <;>
      linarith [hComp.1, hComp.2.1, hComp.2.2.1, hComp.2.2.2]
  · intro hComp E M_I hElo hEhi hMlo hMhi
    have hRefLo : (totalRestEnergyInterval B).1 ≤ m_ref * B.c ^ 2 :=
      (div_le_iff₀ hc2).1 hComp.1
    have hRefHi : m_ref * B.c ^ 2 ≤ (totalRestEnergyInterval B).2 :=
      (le_div_iff₀ hc2).1 hComp.2.1
    exact ⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩,
      abs_sub_le_iff.2 ⟨by linarith [hComp.2.2.1, hComp.2.2.2],
        by linarith [hComp.2.2.1, hComp.2.2.2]⟩⟩

/-! ### 5. Provenance guard (`T033`) and SI dimensional audit (`T001`) -/

/-- Formal provenance guard (`D0` / `D5` / `T033` / `T070`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem electronRestEnergy_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

open MechanicalDimension in
/-- SI dimensional consistency of electron rest energy (`ρ Γ² L = E`, `ρ v² r³ = E`,
`E / c² = M`, `E / (M c²) = 1`, back-mapped to `T001`). -/
theorem electronRestEnergy_dimensions :
    let mass : MechanicalDimension := ⟨1, 0, 0⟩
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    let circulation : MechanicalDimension := lengthDimension * speed
    massDensity * circulation ^ (2 : ℕ) * lengthDimension = energy ∧
    massDensity * speed ^ (2 : ℕ) * lengthDimension ^ (3 : ℕ) = energy ∧
    energy / speed ^ (2 : ℕ) = mass ∧
    energy / (mass * speed ^ (2 : ℕ)) = dimensionless := by
  decide

end

end SST
