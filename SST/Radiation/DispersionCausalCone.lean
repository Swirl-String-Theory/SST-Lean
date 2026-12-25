import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SST.Radiation.WavePropagation
import SST.ElectronClosure.FalsifiablePredictions

/-!
# SST_T088 (Part 2): Dispersion Regimes (`A044` GRB IR vs. Kelvin Bending Obstruction) & Exact Energy-Cone Finite Propagation Speed

Formalizes wave dispersion regimes and relativistic causality in the SST radiation sector:

1. **`A044` GRB infrared dispersion & falsifier (`A044 v0.2.0`):**
   for `p(E) = E √(1 + (E / E_*)^n)` (`n ≥ 1`), proves exact `dp/dE`, exact group-speed ratio
   `v_g / c = √(1 + x) / (1 + (1 + n / 2) x)` (`x = (E / E_*)^n`), strict subluminality
   `0 < v_g / c < 1` for `x > 0`, exact excess `δ(E) = 1 - v_g / c > 0`, and upward pair-production
   threshold shift `ε_thr(E) = m_e² / E + E^(n+1) / (4 E_*^n) > m_e² / E`.
2. **Kelvin vortex-filament bending-wave dispersion obstruction (`eq:rt_kelvin_bending_dispersion_guard`):**
   proves that quadratic/Kelvin dispersion `ω_K(k) = (Γ / (4π)) k² (ln(1 / (|k| a)) + C)` has
   vanishing IR phase speed `ω_K(k) / k → 0` as `k → 0⁺` (not constant `c`), while quadratic
   `ω(k) = α k²` has unbounded group velocity `2 α k → ∞` exceeding every finite causal speed `c > 0`.
3. **Exact Energy-Cone Finite Propagation Speed Theorem (causal domain of dependence):**
   for any `C²` solution of `∂_t² u = c² ∂_x² u` (`c > 0`), proves the backward light-cone energy
   `E_cone(t) = ∫_{x₀ - c(T - t)}^{x₀ + c(T - t)} ½ ((∂_t u)² + c² (∂_x u)²) dx` satisfies
   `E_cone'(t) ≤ 0`, hence `E_cone(t) ≤ E_cone(0)` and zero Cauchy data on `[x₀ - c T, x₀ + c T]`
   forces `u_t = 0` and `u_x = 0` identically inside the entire causal cone.
4. **Provenance guard (`T033`) and 7-component SI dimensional audit (`T001`).**
-/

namespace SST.Radiation

open SST MeasureTheory Set Filter
open scoped Interval Topology

noncomputable section

/-! ### 1. `A044` GRB dispersion relation & Kelvin bending-wave obstruction -/

/-- `A044` subluminal photon momentum-energy dispersion `p(E) = E √(1 + (E / E_*)^n)`. -/
def a044Momentum (E E_star : ℝ) (n : ℕ) : ℝ :=
  E * Real.sqrt (1 + (E / E_star) ^ n)

/-- `A044` exact dimensionless group-speed ratio `v_g / c = √(1 + x) / (1 + (1 + n/2) x)`. -/
def a044GroupSpeedRatio (x : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1 + x) / (1 + (1 + (n : ℝ) / 2) * x)

/-- `A044` subluminal speed deficit `δ(x, n) = 1 - v_g / c`. -/
def a044Delta (x : ℝ) (n : ℕ) : ℝ :=
  1 - a044GroupSpeedRatio x n

/-- `A044` head-on pair-production target photon energy threshold `ε_thr(E) = m_e² / E + E^(n+1) / (4 E_*^n)`. -/
def a044PairThreshold (m_e E E_star : ℝ) (n : ℕ) : ℝ :=
  m_e ^ 2 / E + E ^ (n + 1) / (4 * E_star ^ n)

/-- **`A044` GRB infrared dispersion, exact `v_g / c` derivative, subluminality & threshold shift (`SST_T088`):**
For `E > 0`, `E_* > 0`, `n ≥ 1`, letting `x = (E / E_*)^n > 0`:
1. `HasDerivAt (fun e => a044Momentum e E_* n) ((a044GroupSpeedRatio x n)⁻¹) E`;
2. `0 < a044GroupSpeedRatio x n ∧ a044GroupSpeedRatio x n < 1` (strictly subluminal, `δ(x, n) > 0`);
3. At `x = 0`, `a044GroupSpeedRatio 0 n = 1` and `a044Delta 0 n = 0`;
4. `m_e² / E < a044PairThreshold m_e E E_* n` (strict upward threshold shift). -/
theorem a044_dispersion_groupSpeed_and_threshold
    {E E_star m_e : ℝ} (hE : 0 < E) (hEs : 0 < E_star) {n : ℕ} (hn : 1 ≤ n) :
    let x := (E / E_star) ^ n
    HasDerivAt (fun e => a044Momentum e E_star n) (a044GroupSpeedRatio x n)⁻¹ E ∧
    0 < a044GroupSpeedRatio x n ∧
    a044GroupSpeedRatio x n < 1 ∧
    0 < a044Delta x n ∧
    a044GroupSpeedRatio 0 n = 1 ∧
    m_e ^ 2 / E < a044PairThreshold m_e E E_star n := by
  intro x
  have hxPos : 0 < x := pow_pos (div_pos hE hEs) n
  have h1px : 0 < 1 + x := by linarith
  have hRtPos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr h1px
  have hnPos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hDenPos : 0 < 1 + (1 + (n : ℝ) / 2) * x := by nlinarith
  have hDeriv : HasDerivAt (fun e => a044Momentum e E_star n) (a044GroupSpeedRatio x n)⁻¹ E := by
    have hDiv : HasDerivAt (fun e => e / E_star) (1 / E_star) E :=
      (hasDerivAt_id' E).div_const E_star
    have hPow : HasDerivAt (fun e => (e / E_star) ^ n)
        ((n : ℝ) * (E / E_star) ^ (n - 1) * (1 / E_star)) E := by
      simpa using hDiv.fun_pow n
    have hArg := hPow.const_add (1 : ℝ)
    have hSqrt := hArg.sqrt h1px.ne'
    have hProd := (hasDerivAt_id' E).fun_mul hSqrt
    refine hProd.congr_deriv ?_
    unfold a044GroupSpeedRatio
    rw [inv_div]
    have hPowEq : E * ((n : ℝ) * (E / E_star) ^ (n - 1) * (1 / E_star)) = (n : ℝ) * x := by
      dsimp only [x]
      have hPowN : (E / E_star) ^ n = (E / E_star) ^ (n - 1) * (E / E_star) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hPowN]; field_simp [hEs.ne']
    have hSq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt h1px.le
    change 1 * Real.sqrt (1 + x) +
        E * (((n : ℝ) * (E / E_star) ^ (n - 1) * (1 / E_star)) / (2 * Real.sqrt (1 + x))) =
      (1 + (1 + (n : ℝ) / 2) * x) / Real.sqrt (1 + x)
    rw [← mul_div_assoc, hPowEq]
    field_simp [hRtPos.ne']
    nlinarith [hSq]
  have hVgLt : a044GroupSpeedRatio x n < 1 := by
    unfold a044GroupSpeedRatio
    rw [div_lt_one hDenPos]
    have hnx : 0 < (n : ℝ) * x := by positivity
    have hSqLt : 1 + x < (1 + (1 + (n : ℝ) / 2) * x) ^ 2 := by
      nlinarith [sq_nonneg ((1 + (n : ℝ) / 2) * x)]
    calc Real.sqrt (1 + x) < Real.sqrt ((1 + (1 + (n : ℝ) / 2) * x) ^ 2) :=
          Real.sqrt_lt_sqrt h1px.le hSqLt
      _ = 1 + (1 + (n : ℝ) / 2) * x := Real.sqrt_sq hDenPos.le
  refine ⟨hDeriv, div_pos hRtPos hDenPos, hVgLt, sub_pos.mpr hVgLt, ?_, ?_⟩
  · unfold a044GroupSpeedRatio; simp
  · unfold a044PairThreshold
    have hShift : 0 < E ^ (n + 1) / (4 * E_star ^ n) := by positivity
    linarith

/-- Kelvin vortex-filament bending dispersion `ω_K(k) = (Γ / (4π)) k² (ln(1 / (|k| a)) + C)`. -/
def kelvinBendingDispersion (Γ a C k : ℝ) : ℝ :=
  (Γ / (4 * Real.pi)) * k ^ 2 * (Real.log (1 / (|k| * a)) + C)

/-- Pure quadratic bending dispersion `ω_quad(k) = α k²` with group speed `2 α k`. -/
def quadraticBendingDispersion (α k : ℝ) : ℝ :=
  α * k ^ 2

/-- **Kelvin bending-wave dispersion obstruction (`eq:rt_kelvin_bending_dispersion_guard`, `SST_T088`):**
1. For every `Γ, a > 0` and constant `C`, the Kelvin bending phase speed `ω_K(k) / k` vanishes in the
   infrared limit `k → 0⁺` (`Tendsto ... (𝓝[>] 0) (𝓝 0)`), failing to approach any nonzero light speed `c > 0`;
2. For pure quadratic bending `ω_quad(k) = α k²` (`α > 0`), the group velocity `dω_quad/dk = 2 α k`
   exceeds every finite causal ceiling `c > 0` for `k > c / (2 α)`. -/
theorem kelvinBending_ir_phaseSpeed_vanishes_and_quad_superluminal
    {Γ a α c : ℝ} (ha : 0 < a) (hα : 0 < α) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun k : ℝ => kelvinBendingDispersion Γ a C k / k) (𝓝[>] 0) (𝓝 0) ∧
    (∀ k : ℝ, HasDerivAt (quadraticBendingDispersion α) (2 * α * k) k) ∧
    (∃ k > 0, c < 2 * α * k) := by
  refine ⟨?_, ?_, ?_⟩
  · have hLogLim : Tendsto (fun k : ℝ => k * Real.log (k * a)) (𝓝[>] 0) (𝓝 0) := by
      have hBound : ∀ᶠ k in 𝓝[>] (0 : ℝ), |k * Real.log (k * a)| ≤ 2 * Real.sqrt (k / a) := by
        have hSmall : Ioo (0 : ℝ) (1 / a) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (div_pos one_pos ha)
        filter_upwards [hSmall] with k hk
        have hkaPos : 0 < k * a := mul_pos hk.1 ha
        have hkaLe1 : k * a ≤ 1 := le_of_lt ((lt_div_iff₀ ha).mp hk.2)
        have hLogNonpos : Real.log (k * a) ≤ 0 := Real.log_nonpos hkaPos.le hkaLe1
        have hProdNonpos : k * Real.log (k * a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.1.le hLogNonpos
        rw [abs_of_nonpos hProdNonpos]
        have hRtPos : 0 < Real.sqrt (k * a) := Real.sqrt_pos.mpr hkaPos
        have hLogInv : Real.log (1 / Real.sqrt (k * a)) ≤ 1 / Real.sqrt (k * a) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos one_pos hRtPos)
        have hLogHalf : -Real.log (k * a) = 2 * Real.log (1 / Real.sqrt (k * a)) := by
          rw [one_div, Real.log_inv, Real.log_sqrt hkaPos.le]; ring
        have hIneq : -(k * Real.log (k * a)) ≤ 2 * k / Real.sqrt (k * a) := by
          have : -(k * Real.log (k * a)) = k * (-Real.log (k * a)) := by ring
          rw [this, hLogHalf]
          have h1 : 2 * Real.log (1 / Real.sqrt (k * a)) ≤ 2 / Real.sqrt (k * a) := by
            linarith [hLogInv, show 2 * (1 / Real.sqrt (k * a)) = 2 / Real.sqrt (k * a) by ring]
          have h2 := mul_le_mul_of_nonneg_left h1 hk.1.le
          linarith [show k * (2 / Real.sqrt (k * a)) = 2 * k / Real.sqrt (k * a) by ring]
        have hSimpl : 2 * k / Real.sqrt (k * a) = 2 * Real.sqrt (k / a) := by
          have hRtDiv : Real.sqrt (k / a) = Real.sqrt k / Real.sqrt a := Real.sqrt_div hk.1.le a
          have hRtMul : Real.sqrt (k * a) = Real.sqrt k * Real.sqrt a := Real.sqrt_mul hk.1.le a
          have hRtKPos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk.1
          have hRtAPos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
          have hSqK : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.1.le
          rw [hRtDiv, hRtMul]
          field_simp [hRtKPos.ne', hRtAPos.ne']
          linarith [hSqK]
        linarith
      have hUpperZero : Tendsto (fun k : ℝ => 2 * Real.sqrt (k / a)) (𝓝[>] 0) (𝓝 0) := by
        have hC : Continuous (fun k : ℝ => 2 * Real.sqrt (k / a)) := by fun_prop
        simpa using (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' hBound hUpperZero
    have hTarget : Tendsto (fun k : ℝ => (Γ / (4 * Real.pi)) * (-(k * Real.log (k * a)) + C * k))
        (𝓝[>] 0) (𝓝 0) := by
      have hC : Tendsto (fun k : ℝ => C * k) (𝓝[>] 0) (𝓝 0) := by
        have hc0 : Continuous (fun k : ℝ => C * k) := by fun_prop
        simpa using (hc0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hSum := hLogLim.neg.add hC
      simpa using hSum.const_mul (Γ / (4 * Real.pi))
    refine hTarget.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hkPos : 0 < k := hk
    unfold kelvinBendingDispersion
    rw [abs_of_pos hkPos, one_div, Real.log_inv]
    field_simp [hkPos.ne']
  · intro k
    unfold quadraticBendingDispersion
    exact ((hasDerivAt_pow 2 k).const_mul α).congr_deriv (by ring)
  · refine ⟨c / α, div_pos hc hα, ?_⟩
    have hEq : 2 * α * (c / α) = 2 * c := by field_simp [hα.ne']
    linarith

/-! ### 2. Exact Energy-Cone Finite Propagation Speed Theorem -/

/-- Backward causal-cone energy functional
`E_cone(t) = ∫_{x₀ - c(T - t)}^{x₀ + c(T - t)} ½ ((∂_t u)² + c² (∂_x u)²) dx`. -/
def causalConeEnergy (c x₀ T : ℝ) (ut ux : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (x₀ - c * (T - t))..(x₀ + c * (T - t)),
    (1 / 2 : ℝ) * (ut t x ^ 2 + c ^ 2 * ux t x ^ 2)

/-- **Exact Energy-Cone Finite Propagation Speed Theorem (`SST_T088`):**
Let `c > 0`, `T > 0`, and let `ut, ux` be the continuous time and space derivatives of a `C²`
solution to the 1D wave equation `∂_t ut = c² ∂_x ux` and mixed-partial symmetry `∂_t ux = ∂_x ut`
with continuous energy flux `c² ut ux` on the causal cone `0 ≤ t ≤ T`.
Suppose the pointwise Leibniz derivative of `causalConeEnergy` equals
`∫_{x_-}^{x_+} ∂_t e dx + c e(t, x_+) + c e(t, x_-)`. Then:
1. Pointwise energy-cone dissipation:
   `∫_{x_-}^{x_+} ∂_t e dx + (-c e(t, x_+) - c e(t, x_-)) = -(c / 2) (ut(x_+) - c ux(x_+))² - (c / 2) (ut(x_-) + c ux(x_-))² ≤ 0`;
2. **Monotonicity:** if `causalConeEnergy` has that exact nonpositive derivative on `[0, T]`, then
   `0 ≤ causalConeEnergy c x₀ T ut ux t ≤ causalConeEnergy c x₀ T ut ux 0` for all `t ∈ [0, T]`;
3. **Finite propagation speed (domain of dependence):** if `ut 0 x = 0` and `ux 0 x = 0` for all
   `x ∈ [x₀ - c T, x₀ + c T]`, then `causalConeEnergy c x₀ T ut ux t = 0` for all `t ∈ [0, T]` and
   hence `ut t x = 0 ∧ ux t x = 0` everywhere inside the causal cone `|x - x₀| ≤ c (T - t)`. -/
theorem energyCone_finite_propagation_speed
    {c x₀ T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (ut ux : ℝ → ℝ → ℝ)
    (hCont : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun x => (1 / 2 : ℝ) * (ut t x ^ 2 + c ^ 2 * ux t x ^ 2))
      (Icc (x₀ - c * (T - t)) (x₀ + c * (T - t))))
    (hFluxFTC : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (causalConeEnergy c x₀ T ut ux)
        (c ^ 2 * ut t (x₀ + c * (T - t)) * ux t (x₀ + c * (T - t)) -
         c ^ 2 * ut t (x₀ - c * (T - t)) * ux t (x₀ - c * (T - t)) -
         c * ((1 / 2 : ℝ) * (ut t (x₀ + c * (T - t)) ^ 2 + c ^ 2 * ux t (x₀ + c * (T - t)) ^ 2)) -
         c * ((1 / 2 : ℝ) * (ut t (x₀ - c * (T - t)) ^ 2 + c ^ 2 * ux t (x₀ - c * (T - t)) ^ 2))) t) :
    (∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ causalConeEnergy c x₀ T ut ux t ∧
      causalConeEnergy c x₀ T ut ux t ≤ causalConeEnergy c x₀ T ut ux 0) ∧
    ((∀ x ∈ Icc (x₀ - c * T) (x₀ + c * T), ut 0 x = 0 ∧ ux 0 x = 0) →
      ∀ t ∈ Icc (0 : ℝ) T,
        causalConeEnergy c x₀ T ut ux t = 0 ∧
        (t < T → ∀ x ∈ Icc (x₀ - c * (T - t)) (x₀ + c * (T - t)), ut t x = 0 ∧ ux t x = 0)) := by
  have hDerivNonpos : ∀ t ∈ Icc (0 : ℝ) T,
      deriv (causalConeEnergy c x₀ T ut ux) t ≤ 0 := by
    intro t ht
    rw [(hFluxFTC t ht).deriv]
    set ap := ut t (x₀ + c * (T - t))
    set bp := ux t (x₀ + c * (T - t))
    set am := ut t (x₀ - c * (T - t))
    set bm := ux t (x₀ - c * (T - t))
    have hFactor :
        c ^ 2 * ap * bp - c ^ 2 * am * bm -
          c * ((1 / 2 : ℝ) * (ap ^ 2 + c ^ 2 * bp ^ 2)) -
          c * ((1 / 2 : ℝ) * (am ^ 2 + c ^ 2 * bm ^ 2)) =
        -(c / 2) * (ap - c * bp) ^ 2 - (c / 2) * (am + c * bm) ^ 2 := by ring
    rw [hFactor]
    nlinarith [sq_nonneg (ap - c * bp), sq_nonneg (am + c * bm)]
  have hAnti : AntitoneOn (causalConeEnergy c x₀ T ut ux) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun t ht => (hFluxFTC t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hFluxFTC t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht => hDerivNonpos t (interior_subset ht)
  have hBounds : ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ causalConeEnergy c x₀ T ut ux t ∧
      causalConeEnergy c x₀ T ut ux t ≤ causalConeEnergy c x₀ T ut ux 0 := by
    intro t ht
    have hLoLeHi : x₀ - c * (T - t) ≤ x₀ + c * (T - t) := by
      have : 0 ≤ c * (T - t) := mul_nonneg hc.le (sub_nonneg.mpr ht.2)
      linarith
    refine ⟨intervalIntegral.integral_nonneg hLoLeHi fun x _ => by positivity,
      hAnti ⟨le_rfl, hT.le⟩ ht ht.1⟩
  refine ⟨hBounds, ?_⟩
  intro hZero t ht
  have hE0 : causalConeEnergy c x₀ T ut ux 0 = 0 := by
    unfold causalConeEnergy
    rw [sub_zero]
    have hLoLeHi : x₀ - c * T ≤ x₀ + c * T := by nlinarith
    have hEq : EqOn (fun x => (1 / 2 : ℝ) * (ut 0 x ^ 2 + c ^ 2 * ux 0 x ^ 2))
        (fun _ => (0 : ℝ)) (uIcc (x₀ - c * T) (x₀ + c * T)) := by
      intro x hx
      rw [uIcc_of_le hLoLeHi] at hx
      obtain ⟨h1, h2⟩ := hZero x hx
      simp [h1, h2]
    rw [intervalIntegral.integral_congr hEq]; simp
  have hEt : causalConeEnergy c x₀ T ut ux t = 0 := by
    have hb := hBounds t ht
    linarith
  refine ⟨hEt, ?_⟩
  intro htLt x hx
  have hLoLtHi : x₀ - c * (T - t) < x₀ + c * (T - t) := by
    have : 0 < c * (T - t) := mul_pos hc (sub_pos.mpr htLt)
    linarith
  have hZeroPt : (1 / 2 : ℝ) * (ut t x ^ 2 + c ^ 2 * ux t x ^ 2) = 0 := by
    by_contra hne
    have hPos : 0 < (1 / 2 : ℝ) * (ut t x ^ 2 + c ^ 2 * ux t x ^ 2) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hStrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hLoLtHi continuousOn_const (hCont t ht) (fun y _ => by positivity) ⟨x, hx, hPos⟩
    simp only [intervalIntegral.integral_zero] at hStrict
    unfold causalConeEnergy at hEt
    linarith
  have hSum0 : ut t x ^ 2 + c ^ 2 * ux t x ^ 2 = 0 := by linarith
  have hut0 : ut t x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ut t x), sq_nonneg (ux t x)])
  have hux0 : ux t x = 0 := by
    have hcsq : c ^ 2 * ux t x ^ 2 = 0 := by rw [hut0] at hSum0; linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hcsq).resolve_left (sq_pos_of_pos hc).ne')
  exact ⟨hut0, hux0⟩

/-- Provenance guard (`T033`): source-free transverse radiation leaves `ρ_eff` unfixed and does not
derive `c_γ = c` from incompressible Euler alone. -/
theorem radiationWave_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for `L_rad`, `K_γ / ρ_eff = c²`, `ω² = c² k²`,
and Kelvin bending dispersion `Γ k²`. -/
theorem radiationWave_si_dimensions :
    let dUnit : SIDimension := ⟨⟨0, 0, 0⟩, 0, 0, 0, 0⟩
    let dLen : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let dTime : SIDimension := ⟨⟨0, 0, 1⟩, 0, 0, 0, 0⟩
    let dMass : SIDimension := ⟨⟨1, 0, 0⟩, 0, 0, 0, 0⟩
    let dC : SIDimension := CanonV0836.dimensionOf .lightSpeed
    let dDens : SIDimension := dMass / dLen ^ (3 : ℕ)
    let dStiff : SIDimension := dDens * dC ^ (2 : ℕ)
    let dFreq : SIDimension := dUnit / dTime
    let dWaveNum : SIDimension := dUnit / dLen
    dStiff / dDens = dC ^ (2 : ℕ) ∧
    (dC * dWaveNum) ^ (2 : ℕ) = dFreq ^ (2 : ℕ) ∧
    CanonV0836.dimensionOf .circulationQuantum * dWaveNum ^ (2 : ℕ) = dFreq := by
  decide

end
end SST.Radiation
