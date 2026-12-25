import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SST.Relativity.WorldlineProperTime
import SST.ElectronClosure.FalsifiablePredictions

/-!
# SST_T085: Einstein–Æther `c₁₃ = 0`, Bernoulli–Swirl-Clock Locking, Weak-Field PPN Optical Metric, Light Deflection, Shapiro Delay & Cassini Falsifier

Formalizes the relativistic weak-field optical and PPN sector of Canon v0.8.36
(`eq:eaether_tensor_speed`, `eq:c13_constraint`, `eq:c13_internal_identity`,
`eq:canonical_emg_clock_optical_closure`, `eq:canonical_pressure_optical_locking`) with exact
calculus proofs and `T080` falsification integration:

1. **Einstein–Æther / khronometric tensor-mode speed (`GW170817`):**
   `c_T² = c² / (1 - c₁₃)` satisfies `c_T² = c² ↔ c₁ + c₃ = 0`.
2. **Canon Bernoulli–Swirl-Clock optical locking (`eq:canonical_pressure_optical_locking`):**
   proves exact quartic remainder `n_γ - 1 - (-δp / (ρ_f c²)) = (v/c)⁴ (2 + S) / (2 S (1 + S)²)`
   and certified uniform bound `≤ (3 / 2) (v/c)⁴` on `|v| ≤ c / 2`.
3. **Weak-field isotropic PPN optical metric (`γ_PPN`) & exact light deflection:**
   proves the exact Born-approximation integral on `[-L, L]` and its `L → ∞` limit
   `Δθ_PPN = (1 + γ_PPN) (2 G M / (c² b))`, proving exact factor-of-2 separation between GR
   (`γ_PPN = 1`, `4 G M / (c² b)`) and pure scalar Swirl-Clock-only refraction (`γ_PPN = 0`,
   `2 G M / (c² b)`).
4. **Exact Shapiro time-delay integral & far-field expansion:**
   proves `∫_{-x_E}^{x_R} ((1 + γ_PPN) G M / c³) / √(x² + b²) dx = ((1 + γ_PPN) G M / c³) ln(((x_E + r_E)(x_R + r_R)) / b²)`
   via FTC on `ln(x + √(x² + b²))`, with exact far-field bounds relative to `ln(4 x_E x_R / b²)`.
5. **Cassini PPN falsifier (`T080`), provenance (`T033`) & 7-component SI audit (`T001`):**
   proves pure clock-only `γ_PPN = 0` is strictly rejected (`predictionRejected` and
   `intervalDisjointRejected`) by the Cassini `3σ` window `1 + (2.1 ± 3 × 2.3) × 10⁻⁵`.
-/

namespace SST.Relativity

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

/-! ### 1. Einstein–Æther tensor speed (`GW170817`) & Bernoulli–Swirl-Clock optical locking -/

/-- Spin-2 tensor-mode speed squared `c_T² = c² / (1 - (c₁ + c₃))` (`eq:eaether_tensor_speed`). -/
def eaetherTensorSpeedSq (c c₁ c₃ : ℝ) : ℝ :=
  c ^ 2 / (1 - (c₁ + c₃))

/-- **GW170817 / Canon luminal tensor-mode equivalence (`eq:c13_constraint`, `eq:c13_internal_identity`):**
For `c > 0` and `c₁ + c₃ < 1`, `c_T² = c² ↔ c₁ + c₃ = 0`. -/
theorem eaether_tensor_speed_luminal_iff_c13_zero
    {c c₁ c₃ : ℝ} (hc : 0 < c) (hden : c₁ + c₃ < 1) :
    eaetherTensorSpeedSq c c₁ c₃ = c ^ 2 ↔ c₁ + c₃ = 0 := by
  have hpos : 0 < 1 - (c₁ + c₃) := sub_pos.mpr hden
  unfold eaetherTensorSpeedSq
  rw [div_eq_iff hpos.ne']
  constructor
  · intro h
    have h1 : 1 - (c₁ + c₃) = 1 := mul_left_cancel₀ (sq_pos_of_pos hc).ne' (by linarith)
    linarith
  · intro h; rw [h]; ring

/-- Canon optical refractive index from the Swirl Clock: `n_γ = S_t⁻¹` (`eq:canonical_emg_clock_optical_closure`). -/
def opticalIndexFromClock (v c : ℝ) : ℝ :=
  (swirlClock v c)⁻¹

/-- Passive incompressible Euler Bernoulli pressure drop `δp_swirl = -½ ρ_f v²`. -/
def bernoulliPressureDrop (ρ_f v : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ρ_f * v ^ 2

/-- **Canon Bernoulli–Swirl-Clock optical locking (`eq:canonical_pressure_optical_locking`):**
For `c > 0`, `ρ_f > 0`, and `|v| < c` (writing `S = swirlClock v c`):
1. `-δp_swirl / (ρ_f c²) = (v / c)² / 2` (parameter-free leading term);
2. Exact quartic locking residual:
   `(n_γ - 1) - (-δp_swirl / (ρ_f c²)) = (v / c)⁴ (2 + S) / (2 S (1 + S)²) ≥ 0`;
3. On `|v| ≤ c / 2`, the locking residual satisfies the uniform certified quartic bound
   `0 ≤ (n_γ - 1) - (-δp_swirl / (ρ_f c²)) ≤ (3 / 2) (v / c)⁴`. -/
theorem canonical_bernoulli_swirlClock_optical_locking
    {ρ_f v c : ℝ} (hρ : 0 < ρ_f) (hc : 0 < c) (hv : |v| < c) :
    let S := swirlClock v c
    let dn_lock := -bernoulliPressureDrop ρ_f v / (ρ_f * c ^ 2)
    dn_lock = (v / c) ^ 2 / 2 ∧
    (opticalIndexFromClock v c - 1) - dn_lock =
      (v / c) ^ 4 * (2 + S) / (2 * S * (1 + S) ^ 2) ∧
    0 ≤ (opticalIndexFromClock v c - 1) - dn_lock ∧
    (|v| ≤ c / 2 → (opticalIndexFromClock v c - 1) - dn_lock ≤ (3 / 2 : ℝ) * (v / c) ^ 4) := by
  intro S dn_lock
  have hβ : |v / c| < 1 := by rw [abs_div, abs_of_pos hc, div_lt_one hc]; exact hv
  have hRad : 0 < 1 - (v / c) ^ 2 := one_sub_sq_pos_of_abs_lt_one hβ
  have hSpos : 0 < S := Real.sqrt_pos.mpr hRad
  have hSsq : S ^ 2 = 1 - (v / c) ^ 2 := Real.sq_sqrt hRad.le
  have hSle1 : S ≤ 1 := (swirlClock_bounds_of_abs_le hc hv.le).2.2
  have hLock : dn_lock = (v / c) ^ 2 / 2 := by
    dsimp only [dn_lock]; unfold bernoulliPressureDrop; field_simp [hρ.ne', hc.ne']
  have hRem : (opticalIndexFromClock v c - 1) - dn_lock =
      (v / c) ^ 4 * (2 + S) / (2 * S * (1 + S) ^ 2) := by
    rw [hLock]
    change (S⁻¹ - 1) - (v / c) ^ 2 / 2 = (v / c) ^ 4 * (2 + S) / (2 * S * (1 + S) ^ 2)
    have h1pS : 1 + S ≠ 0 := by linarith
    have hu : (v / c) ^ 2 = (1 - S) * (1 + S) := by nlinarith [hSsq]
    have hPow4 : (v / c) ^ 4 = ((v / c) ^ 2) ^ 2 := by ring
    rw [hPow4, hu]
    field_simp [hSpos.ne', h1pS]
    ring
  have hNonneg : 0 ≤ (opticalIndexFromClock v c - 1) - dn_lock := by
    rw [hRem]; positivity
  refine ⟨hLock, hRem, hNonneg, ?_⟩
  intro hvHalf
  rw [hRem]
  have hVsq : (v / c) ^ 2 ≤ 1 / 4 := by
    have h1 : |v / c| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; linarith
    have h2 : |v / c| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (v / c)]) h1
    rw [sq_abs] at h2
    linarith
  have hSge : (1 / 2 : ℝ) ≤ S := by
    have : (1 / 2 : ℝ) ^ 2 ≤ 1 - (v / c) ^ 2 := by linarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - (v / c) ^ 2) := Real.sqrt_le_sqrt this
  have hNumLe : 2 + S ≤ 3 := by linarith
  have hDenGe : 2 ≤ 2 * S * (1 + S) ^ 2 := by nlinarith [sq_nonneg (S - 1 / 2)]
  have hFrac : (2 + S) / (2 * S * (1 + S) ^ 2) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hQ : 0 ≤ (v / c) ^ 4 := by positivity
  calc
    (v / c) ^ 4 * (2 + S) / (2 * S * (1 + S) ^ 2)
        = (v / c) ^ 4 * ((2 + S) / (2 * S * (1 + S) ^ 2)) := by ring
    _ ≤ (v / c) ^ 4 * (3 / 2) := mul_le_mul_of_nonneg_left hFrac hQ
    _ = (3 / 2) * (v / c) ^ 4 := by ring

/-! ### 2. Weak-field PPN isotropic optical metric & exact light deflection integral -/

/-- Weak-field isotropic PPN metric time component `g₀₀ = -(1 + 2 Φ / c²)`. -/
def ppnMetricG00 (c Φ : ℝ) : ℝ := -(1 + 2 * Φ / c ^ 2)

/-- Weak-field isotropic PPN metric spatial component `gᵢᵢ = 1 - 2 γ_PPN Φ / c²`. -/
def ppnMetricGii (γ_ppn c Φ : ℝ) : ℝ := 1 - 2 * γ_ppn * Φ / c ^ 2

/-- Linearized weak-field isotropic optical refractive index `n_lin = 1 - (1 + γ_PPN) Φ / c²`. -/
def ppnOpticalIndexLinear (γ_ppn c Φ : ℝ) : ℝ := 1 - (1 + γ_ppn) * (Φ / c ^ 2)

/-- Weak-field PPN light deflection angle `Δθ_PPN = (1 + γ_PPN) (2 G M / (c² b))`. -/
def ppnLightDeflection (γ_ppn G M c b : ℝ) : ℝ :=
  (1 + γ_ppn) * (2 * G * M / (c ^ 2 * b))

/-- Transverse optical-index gradient integrand `((1 + γ_PPN) G M / c²) b / (x² + b²)^(3/2)`. -/
def deflectionIntegrand (γ_ppn G M c b x : ℝ) : ℝ :=
  ((1 + γ_ppn) * G * M / c ^ 2) * (b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3)

private theorem hasDerivAt_deflectionPrimitive {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun u : ℝ => u / (b * Real.sqrt (u ^ 2 + b ^ 2)))
      (b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) x := by
  have hRad : 0 < x ^ 2 + b ^ 2 := by positivity
  have hSqPos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hRad
  have hDenNe : b * Real.sqrt (x ^ 2 + b ^ 2) ≠ 0 := mul_ne_zero hb.ne' hSqPos.ne'
  have hInner : HasDerivAt (fun u : ℝ => u ^ 2 + b ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
  have hRoot : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + b ^ 2))
      (2 * x / (2 * Real.sqrt (x ^ 2 + b ^ 2))) x := hInner.sqrt hRad.ne'
  have hDen : HasDerivAt (fun u : ℝ => b * Real.sqrt (u ^ 2 + b ^ 2))
      (b * (2 * x / (2 * Real.sqrt (x ^ 2 + b ^ 2)))) x := hRoot.const_mul b
  have hQuot := (hasDerivAt_id' x).div hDen hDenNe
  have hSqEq : Real.sqrt (x ^ 2 + b ^ 2) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt hRad.le
  refine hQuot.congr_deriv ?_
  have hCube : Real.sqrt (x ^ 2 + b ^ 2) ^ 3 = Real.sqrt (x ^ 2 + b ^ 2) * (x ^ 2 + b ^ 2) := by
    calc Real.sqrt (x ^ 2 + b ^ 2) ^ 3
        = Real.sqrt (x ^ 2 + b ^ 2) * Real.sqrt (x ^ 2 + b ^ 2) ^ 2 := by ring
      _ = Real.sqrt (x ^ 2 + b ^ 2) * (x ^ 2 + b ^ 2) := by rw [hSqEq]
  rw [hCube]
  field_simp [hb.ne', hSqPos.ne', hRad.ne']
  nlinarith [hSqEq]

/-- **Exact PPN light-deflection Born integral, `L → ∞` limit & GR vs. Clock-Only factor-of-2 separation (`SST_T085`):**
For `b > 0`:
1. Exact finite-span deflection integral on `[-L, L]` (`L > 0`):
   `∫_{-L}^{L} deflectionIntegrand = ppnLightDeflection γ_PPN G M c b * (L / √(L² + b²))`;
2. As `L → ∞`, the integral converges to the exact PPN deflection `(1 + γ_PPN) (2 G M / (c² b))`;
3. **GR vs. Clock-Only separation:** GR (`γ_PPN = 1`) yields `4 G M / (c² b)`, whereas pure scalar
   Swirl-Clock-only refraction (`γ_PPN = 0`) yields `2 G M / (c² b)` — identically half of GR. -/
theorem ppn_lightDeflection_exact_integral_and_clockOnly_factor_two
    (γ_ppn G M c : ℝ) {b : ℝ} (hb : 0 < b) :
    (∀ L : ℝ, 0 < L →
      (∫ x in (-L)..L, deflectionIntegrand γ_ppn G M c b x) =
        ppnLightDeflection γ_ppn G M c b * (L / Real.sqrt (L ^ 2 + b ^ 2))) ∧
    Tendsto (fun L : ℝ => ∫ x in (-L)..L, deflectionIntegrand γ_ppn G M c b x)
      atTop (𝓝 (ppnLightDeflection γ_ppn G M c b)) ∧
    ppnLightDeflection 1 G M c b = 4 * G * M / (c ^ 2 * b) ∧
    ppnLightDeflection 0 G M c b = 2 * G * M / (c ^ 2 * b) ∧
    ppnLightDeflection 0 G M c b = (1 / 2 : ℝ) * ppnLightDeflection 1 G M c b := by
  have hFin : ∀ L : ℝ, 0 < L →
      (∫ x in (-L)..L, deflectionIntegrand γ_ppn G M c b x) =
        ppnLightDeflection γ_ppn G M c b * (L / Real.sqrt (L ^ 2 + b ^ 2)) := by
    intro L hL
    let K := (1 + γ_ppn) * G * M / c ^ 2
    have hCont : Continuous (deflectionIntegrand γ_ppn G M c b) := by
      unfold deflectionIntegrand
      refine continuous_const.mul (continuous_const.div ?_ ?_)
      · exact (Continuous.sqrt ((continuous_pow 2).add continuous_const)).pow 3
      · intro x; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    have hDeriv (x : ℝ) (_ : x ∈ uIcc (-L) L) :
        HasDerivAt (fun u => K * (u / (b * Real.sqrt (u ^ 2 + b ^ 2))))
          (deflectionIntegrand γ_ppn G M c b x) x :=
      (hasDerivAt_deflectionPrimitive hb x).const_mul K
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable (-L) L)]
    have hNegSq : (-L) ^ 2 = L ^ 2 := neg_sq L
    rw [hNegSq]
    unfold ppnLightDeflection
    dsimp only [K]
    have hSqNe : Real.sqrt (L ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hb.ne', hSqNe]
    ring
  have hLim : Tendsto (fun L : ℝ => ∫ x in (-L)..L, deflectionIntegrand γ_ppn G M c b x)
      atTop (𝓝 (ppnLightDeflection γ_ppn G M c b)) := by
    have hRatio : Tendsto (fun L : ℝ => L / Real.sqrt (L ^ 2 + b ^ 2)) atTop (𝓝 1) := by
      have hInvSq : Tendsto (fun L : ℝ => (1 : ℝ) + b ^ 2 / L ^ 2) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hL2 : Tendsto (fun L : ℝ => L ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        exact tendsto_const_nhds.div_atTop hL2
      have hDen : Tendsto (fun L : ℝ => (Real.sqrt (1 + b ^ 2 / L ^ 2))⁻¹) atTop (𝓝 1) := by
        simpa using (hInvSq.sqrt).inv₀ (by simp)
      refine hDen.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hEq : Real.sqrt (L ^ 2 + b ^ 2) = L * Real.sqrt (1 + b ^ 2 / L ^ 2) := by
        calc Real.sqrt (L ^ 2 + b ^ 2)
            = Real.sqrt (L ^ 2 * (1 + b ^ 2 / L ^ 2)) := by congr 1; field_simp [hL.ne']
          _ = Real.sqrt (L ^ 2) * Real.sqrt (1 + b ^ 2 / L ^ 2) := Real.sqrt_mul (sq_nonneg L) _
          _ = L * Real.sqrt (1 + b ^ 2 / L ^ 2) := by rw [Real.sqrt_sq hL.le]
      rw [hEq]
      have hRne : Real.sqrt (1 + b ^ 2 / L ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hL.ne', hRne]
    have hProd := hRatio.const_mul (ppnLightDeflection γ_ppn G M c b)
    rw [mul_one] at hProd
    exact hProd.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL; exact (hFin L hL).symm)
  refine ⟨hFin, hLim, ?_, ?_, ?_⟩
  · unfold ppnLightDeflection; ring
  · unfold ppnLightDeflection; ring
  · unfold ppnLightDeflection; ring

/-! ### 3. Exact Shapiro time-delay integral & far-field expansion -/

/-- Shapiro delay integrand `((1 + γ_PPN) G M / c³) / √(x² + b²)`. -/
def shapiroDelayIntegrand (γ_ppn G M c b x : ℝ) : ℝ :=
  ((1 + γ_ppn) * G * M / c ^ 3) / Real.sqrt (x ^ 2 + b ^ 2)

/-- Exact Shapiro excess time delay
`Δt_Shapiro = ((1 + γ_PPN) G M / c³) ln(((x_E + r_E)(x_R + r_R)) / b²)`. -/
def shapiroDelayExact (γ_ppn G M c b x_E x_R : ℝ) : ℝ :=
  ((1 + γ_ppn) * G * M / c ^ 3) *
    Real.log (((x_E + Real.sqrt (x_E ^ 2 + b ^ 2)) * (x_R + Real.sqrt (x_R ^ 2 + b ^ 2))) / b ^ 2)

private theorem add_sqrt_pos {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 < x + Real.sqrt (x ^ 2 + b ^ 2) := by
  have hgt : |x| < Real.sqrt (x ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_pos hb])
  linarith [neg_abs_le x]

private theorem hasDerivAt_shapiroPrimitive {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (u + Real.sqrt (u ^ 2 + b ^ 2)))
      (1 / Real.sqrt (x ^ 2 + b ^ 2)) x := by
  have hRad : 0 < x ^ 2 + b ^ 2 := by positivity
  have hSqPos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hRad
  have hArgPos : 0 < x + Real.sqrt (x ^ 2 + b ^ 2) := add_sqrt_pos hb x
  have hInner : HasDerivAt (fun u : ℝ => u ^ 2 + b ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
  have hRoot := hInner.sqrt hRad.ne'
  have hArg := (hasDerivAt_id' x).fun_add hRoot
  have hLog := hArg.log hArgPos.ne'
  refine hLog.congr_deriv ?_
  field_simp [hSqPos.ne', hArgPos.ne']
  ring

/-- **Exact Shapiro time-delay integral & certified far-field approximation (`SST_T085`):**
For `b > 0`:
1. Exact FTC evaluation on `[-x_E, x_R]`:
   `∫_{-x_E}^{x_R} shapiroDelayIntegrand = shapiroDelayExact γ_PPN G M c b x_E x_R`;
2. For `x_E > 0, x_R > 0`, the exact logarithm exceeds the far-field `ln(4 x_E x_R / b²)` by a
   strictly positive remainder bounded above by `b² / (4 x_E²) + b² / (4 x_R²)`. -/
theorem ppn_shapiroDelay_exact_integral_and_farField
    (γ_ppn G M c : ℝ) {b : ℝ} (hb : 0 < b) (x_E x_R : ℝ) :
    (∫ x in (-x_E)..x_R, shapiroDelayIntegrand γ_ppn G M c b x) =
      shapiroDelayExact γ_ppn G M c b x_E x_R ∧
    (0 < x_E → 0 < x_R →
      let L_exact := Real.log (((x_E + Real.sqrt (x_E ^ 2 + b ^ 2)) *
        (x_R + Real.sqrt (x_R ^ 2 + b ^ 2))) / b ^ 2)
      let L_far := Real.log (4 * x_E * x_R / b ^ 2)
      0 < L_exact - L_far ∧ L_exact - L_far ≤ b ^ 2 / (4 * x_E ^ 2) + b ^ 2 / (4 * x_R ^ 2)) := by
  constructor
  · let K := (1 + γ_ppn) * G * M / c ^ 3
    have hCont : Continuous (shapiroDelayIntegrand γ_ppn G M c b) := by
      unfold shapiroDelayIntegrand
      exact continuous_const.div (Continuous.sqrt ((continuous_pow 2).add continuous_const))
        fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hDeriv (x : ℝ) (_ : x ∈ uIcc (-x_E) x_R) :
        HasDerivAt (fun u => K * Real.log (u + Real.sqrt (u ^ 2 + b ^ 2)))
          (shapiroDelayIntegrand γ_ppn G M c b x) x := by
      have h := (hasDerivAt_shapiroPrimitive hb x).const_mul K
      refine h.congr_deriv ?_; unfold shapiroDelayIntegrand; dsimp only [K]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable (-x_E) x_R)]
    rw [← mul_sub]
    have hPosR : 0 < x_R + Real.sqrt (x_R ^ 2 + b ^ 2) := add_sqrt_pos hb x_R
    have hPosE : 0 < x_E + Real.sqrt (x_E ^ 2 + b ^ 2) := add_sqrt_pos hb x_E
    have hPosNegE : 0 < -x_E + Real.sqrt ((-x_E) ^ 2 + b ^ 2) := add_sqrt_pos hb (-x_E)
    have hConj : (-x_E + Real.sqrt ((-x_E) ^ 2 + b ^ 2)) * (x_E + Real.sqrt (x_E ^ 2 + b ^ 2)) = b ^ 2 := by
      rw [neg_sq]
      have hSq := Real.sq_sqrt (show (0 : ℝ) ≤ x_E ^ 2 + b ^ 2 by positivity)
      nlinarith
    have hDiv : (x_R + Real.sqrt (x_R ^ 2 + b ^ 2)) / (-x_E + Real.sqrt ((-x_E) ^ 2 + b ^ 2)) =
        ((x_E + Real.sqrt (x_E ^ 2 + b ^ 2)) * (x_R + Real.sqrt (x_R ^ 2 + b ^ 2))) / b ^ 2 := by
      rw [div_eq_div_iff hPosNegE.ne' (sq_pos_of_pos hb).ne']
      nlinarith [hConj]
    rw [← Real.log_div hPosR.ne' hPosNegE.ne', hDiv]
    rfl
  · intro hxE hxR L_exact L_far
    have hA_pos : 0 < ((x_E + Real.sqrt (x_E ^ 2 + b ^ 2)) * (x_R + Real.sqrt (x_R ^ 2 + b ^ 2))) / b ^ 2 := by
      positivity
    have hF_pos : 0 < 4 * x_E * x_R / b ^ 2 := by positivity
    have hDiff : L_exact - L_far =
        Real.log ((x_E + Real.sqrt (x_E ^ 2 + b ^ 2)) / (2 * x_E)) +
        Real.log ((x_R + Real.sqrt (x_R ^ 2 + b ^ 2)) / (2 * x_R)) := by
      dsimp only [L_exact, L_far]
      rw [← Real.log_div hA_pos.ne' hF_pos.ne',
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [hb.ne', hxE.ne', hxR.ne']; ring
    have hOne (y : ℝ) (hy : 0 < y) :
        0 < Real.log ((y + Real.sqrt (y ^ 2 + b ^ 2)) / (2 * y)) ∧
        Real.log ((y + Real.sqrt (y ^ 2 + b ^ 2)) / (2 * y)) ≤ b ^ 2 / (4 * y ^ 2) := by
      have hry : y < Real.sqrt (y ^ 2 + b ^ 2) := by
        calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
          _ < Real.sqrt (y ^ 2 + b ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hb])
      have hgt1 : 1 < (y + Real.sqrt (y ^ 2 + b ^ 2)) / (2 * y) := by
        rw [one_lt_div (by positivity)]; linarith
      have hSqLe : Real.sqrt (y ^ 2 + b ^ 2) ≤ y + b ^ 2 / (2 * y) := by
        have h1 : y ^ 2 + b ^ 2 ≤ (y + b ^ 2 / (2 * y)) ^ 2 := by
          have : (y + b ^ 2 / (2 * y)) ^ 2 - (y ^ 2 + b ^ 2) = (b ^ 2 / (2 * y)) ^ 2 := by
            field_simp [hy.ne']; ring
          nlinarith [sq_nonneg (b ^ 2 / (2 * y))]
        calc Real.sqrt (y ^ 2 + b ^ 2) ≤ Real.sqrt ((y + b ^ 2 / (2 * y)) ^ 2) := Real.sqrt_le_sqrt h1
          _ = y + b ^ 2 / (2 * y) := Real.sqrt_sq (by positivity)
      have hLogLe : Real.log ((y + Real.sqrt (y ^ 2 + b ^ 2)) / (2 * y)) ≤
          (y + Real.sqrt (y ^ 2 + b ^ 2)) / (2 * y) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hSubLe : (y + Real.sqrt (y ^ 2 + b ^ 2)) / (2 * y) - 1 ≤ b ^ 2 / (4 * y ^ 2) := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        have hEq : (b ^ 2 / (4 * y ^ 2) + 1) * (2 * y) = 2 * y + b ^ 2 / (2 * y) := by
          field_simp [hy.ne']; ring
        rw [hEq]; linarith
      exact ⟨Real.log_pos hgt1, hLogLe.trans hSubLe⟩
    rw [hDiff]
    have hE := hOne x_E hxE
    have hR := hOne x_R hxR
    exact ⟨by linarith, by linarith⟩

/-! ### 4. Cassini PPN falsifier (`T080`), provenance (`T033`) & 7-component SI audit (`T001`) -/

/-- Cassini spacecraft Shapiro-delay benchmark `γ_PPN = 1 + 2.1 × 10⁻⁵` (Bertotti et al. 2003). -/
def cassiniGammaRef : ℝ := 1000021 / 1000000

/-- Cassini 1σ uncertainty `σ_γ = 2.3 × 10⁻⁵`. -/
def cassiniGammaSigma : ℝ := 23 / 1000000

/-- **Cassini PPN falsification theorem (`SST_T085` / `T080`):**
1. Pure scalar Swirl-Clock-only optics (`γ_PPN = 0`, missing the spatial metric term) is strictly
   rejected (`predictionRejected` at `3σ` with any model/numerical error budget `< 1/2`, and
   `intervalDisjointRejected` for any band `γ ∈ [-1/2, 1/2]` against Cassini's `3σ` window);
2. General Relativity (`γ_PPN = 1`) satisfies `predictionAccepted` within Cassini's `1σ` window. -/
theorem cassini_ppn_falsifies_clockOnly_gamma_zero :
    predictionRejected 0 (1 / 10) (1 / 10) cassiniGammaRef 3 cassiniGammaSigma ∧
    intervalDisjointRejected (-(1 / 2)) (1 / 2)
      (cassiniGammaRef - 3 * cassiniGammaSigma) (cassiniGammaRef + 3 * cassiniGammaSigma) ∧
    predictionAccepted 1 0 0 cassiniGammaRef 1 cassiniGammaSigma := by
  refine ⟨?_, ?_, ?_⟩
  · unfold predictionRejected combinedUncertaintyMargin cassiniGammaRef cassiniGammaSigma
    norm_num
  · unfold intervalDisjointRejected cassiniGammaRef cassiniGammaSigma
    left; norm_num
  · unfold predictionAccepted combinedUncertaintyMargin cassiniGammaRef cassiniGammaSigma
    norm_num

/-- Provenance guard (`T033`): weak-field PPN metric and GW170817/Cassini bounds remain conditional
bridges without a first-principles derivation of spatial metric curvature `γ_PPN = 1` from Euler. -/
theorem opticalMetricPPN_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for gravitational radius `G M / c²`, deflection angle,
Shapiro time delay `G M / c³`, and Bernoulli–optical locking `δp / (ρ_f c²)`. -/
theorem opticalMetricPPN_si_dimensions :
    let dLen : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let dTime : SIDimension := ⟨⟨0, 0, 1⟩, 0, 0, 0, 0⟩
    let dMass : SIDimension := ⟨⟨1, 0, 0⟩, 0, 0, 0, 0⟩
    let dC : SIDimension := CanonV0836.dimensionOf .lightSpeed
    let dG : SIDimension := CanonV0836.dimensionOf .gravitation
    let dDens : SIDimension := dMass / dLen ^ (3 : ℕ)
    let dPress : SIDimension := dDens * dC ^ (2 : ℕ)
    dG * dMass / dC ^ (2 : ℕ) = dLen ∧
    (dG * dMass) / (dC ^ (2 : ℕ) * dLen) = ⟨⟨0, 0, 0⟩, 0, 0, 0, 0⟩ ∧
    dG * dMass / dC ^ (3 : ℕ) = dTime ∧
    dPress / (dDens * dC ^ (2 : ℕ)) = ⟨⟨0, 0, 0⟩, 0, 0, 0, 0⟩ := by
  decide

end
end SST.Relativity
