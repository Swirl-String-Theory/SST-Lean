import SST.ElectronClosure.IndependentCoreRadius
import SST.SwirlClock.WeakSwirl
import SST.SwirlClock.CircularKinematics
import SST.Relativity.Rapidity

/-!
# SST_T068: Independent swirl speed, Galilean frame freedom, D3 causal dispersion, and `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 08 `T068` (`IndependentSwirlSpeed`)
and Story 10 (`D3` causal propagation) contracts while linking directly back to fourteen earlier
`SST_T0xx` theorem families (`T001–T009`, `T024`, `T033`, `T066`, `T067`, `T081`) without
claiming physical closure, absolute electron mass (`T070`), or electromagnetic fine-structure
identification (`T074`):

1. **Classical Euler Galilean frame freedom (`residual_freedoms: ["frame choice"]`) and speed non-selection.**
   Unforced constant-density incompressible Euler on `ℝ × E` is invariant under arbitrary Galilean
   boosts `u_V(t, x) = u(t, x - t • V) + V`, `p_V(t, x) = p(t, x - t • V)`
   (`galileanBoost_incompressibleEulerOn`). Every Galilean boost preserves closed-loop circulation
   (`T002`/`T009`) while shifting pointwise lab-frame velocity by `+V`. Combined with T066's
   fixed-geometry similarity rescaling `(s = 1, lam)`, classical Euler selects no characteristic
   speed scale and admits exact superluminal solutions for every causal ceiling `c > 0`,
   formally motivating an external `D3` causal propagation mechanism.
2. **D3 causal dispersion relation and `T004`/`T005`/`T081` bridge.**
   For an isotropic hyperbolic dispersion `ω(k) = √(c_s² k² + m₀²)` (`c_s > 0`), proves the exact
   group velocity `v_g = dω/dk = c_s² k / ω(k)`, strict subluminality `|v_g| < c_s` for `m₀ ≠ 0`,
   low-frequency non-dispersive limit `v_phase = v_group = c_s` at `m₀ = 0`, hyperbolic identity
   `v_phase · v_group = c_s²`, and exact back-mapping to `T004` (`swirlClock v_g c_s = |m₀| / ω(k)`),
   `T081` (`lorentzGamma (v_g / c_s) = ω(k) / |m₀|`), and `T005` quartic weak-swirl bounds.
   Contrasts Einstein rapidity composition (`T081`, preserving `|β| < 1`) with Galilean addition.
3. **Non-circular speed recovery back-mapped to `T002–T006`, `T024`, `T066`, `T067`, `T081`.**
   Recovers `v` uniquely from:
   - Swirl Clock rate `S ∈ [0, 1]` and `c > 0` (`T004`/`T081`): `v = c √(1 - S²)`;
   - Circular circulation `Γ` and core frequency `ω` (`T002`/`T003`, eliminating `r_c`): `v = √(Γ ω / (2π))`;
   - Profile-generalized Option-B stationary radius (`T024`/`T066`/`T067`): `v = (|Γ| / a_*) √(A / (2 α))`;
   - Full-rank `(E, H)` and `(P, J)` observables (`T066`/`T067`): `v_char = Γ / L` via `c_E H √(H/S) / (E S)`
     and `c_J³ P⁴ / (c_P⁴ J³)`;
   - Local swirl energy density `ε = ρ v²` (`T006`): `v = √(ε / ρ)` with subluminality gate `ε / c² ≤ ρ`.
4. **Non-identifiability from mass and radius alone (`T007`/`T008`) & calibrated Canon contrast.**
   Proves that fixed `(m, r, c)` in `T007`/`T008` leave every positive speed `v' > 0` admissible
   via `ρ' = ρ (v / v')²`; links Canon's target-calibrated `v_* = α c / 2` to `T003`, `T004`, `T066`,
   and `T067`; records `UNRESOLVED` provenance (`T033`) and SI dimensional consistency (`T001`).
-/

namespace SST

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

noncomputable section

/-! ### 1. Classical Euler Galilean boost invariance (`frame choice`) and speed non-selection -/

/-- Galilean boost of an Eulerian velocity field by constant frame velocity `V`. -/
def galileanBoostVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E) (u : ℝ × E → E) (q : ℝ × E) : E :=
  u (q.1, q.2 - q.1 • V) + V

/-- Matching Galilean boost of pressure per unit mass. -/
def galileanBoostPressure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E) (p : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  p (q.1, q.2 - q.1 • V)

private def galileanMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E) (q : ℝ × E) : ℝ × E :=
  (q.1, q.2 - q.1 • V)

private def galileanLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod
    (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight V)

private theorem hasFDerivAt_galileanMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E) (q : ℝ × E) :
    HasFDerivAt (galileanMap V) (galileanLinear V) q := by
  have h1 : HasFDerivAt (fun r : ℝ × E => r.1) (ContinuousLinearMap.fst ℝ ℝ E) q :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
  have h2 : HasFDerivAt (fun r : ℝ × E => r.2 - r.1 • V)
      (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight V) q :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.sub (h1.smul_const V)
  exact h1.prodMk h2

private theorem contDiff_galileanMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E) : ContDiff ℝ 1 (galileanMap V) :=
  contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul contDiff_const))

/-- **Galilean frame invariance of classical whole-space Euler (`T009` / `T068` frame freedom):**
Unforced constant-density incompressible Euler on `ℝ × E` is invariant under every constant
Galilean boost `V : E`. -/
theorem galileanBoost_incompressibleEulerOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ × E → E} {p : ℝ × E → ℝ} (V : E)
    (hEuler : IncompressibleEulerOn u p univ univ) :
    IncompressibleEulerOn (galileanBoostVelocity V u) (galileanBoostPressure V p) univ univ := by
  have hMap := contDiff_galileanMap V
  have hUCont : ContDiff ℝ 1 u :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hEuler.velocity_smooth)
  have hPCont : ContDiff ℝ 1 p :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hEuler.pressure_smooth)
  refine ⟨isOpen_univ, ?_, ?_, ?_, ?_⟩
  · exact ((hUCont.comp hMap).add contDiff_const).contDiffOn
  · exact (hPCont.comp hMap).contDiffOn
  · intro t _ x _
    let x' : E := x - t • V
    have hSlice : DifferentiableAt ℝ (fun y : E => u (t, y)) x' :=
      (hUCont.differentiable one_ne_zero (t, x')).comp x'
        ((differentiableAt_const t).prodMk differentiableAt_id)
    have hTrans : HasFDerivAt (fun y : E => y - t • V) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const (t • V)
    have hComp : HasFDerivAt (fun y : E => galileanBoostVelocity V u (t, y))
        (fderiv ℝ (fun y : E => u (t, y)) x') x := by
      simpa only [galileanBoostVelocity, Function.comp_def, ContinuousLinearMap.comp_id] using
        (hSlice.hasFDerivAt.comp x hTrans).add_const V
    change LinearMap.trace ℝ E (fderiv ℝ (fun y : E => galileanBoostVelocity V u (t, y)) x).toLinearMap = 0
    rw [hComp.fderiv]
    exact hEuler.divergence_free t (mem_univ _) x' (mem_univ _)
  · intro t _ x _ w
    let q : ℝ × E := (t, x)
    let q' : ℝ × E := galileanMap V q
    have hΦ := hasFDerivAt_galileanMap V q
    have huAt := (hUCont.differentiable one_ne_zero q').hasFDerivAt
    have hpAt := (hPCont.differentiable one_ne_zero q').hasFDerivAt
    have hDU : fderiv ℝ (galileanBoostVelocity V u) q =
        fderiv ℝ u q' ∘L galileanLinear V :=
      ((huAt.comp q hΦ).add_const V).fderiv
    have hDP : fderiv ℝ (galileanBoostPressure V p) q =
        fderiv ℝ p q' ∘L galileanLinear V :=
      (hpAt.comp q hΦ).fderiv
    have hVec : galileanLinear V (1, galileanBoostVelocity V u q) = (1, u q') := by
      apply Prod.ext
      · simp [galileanLinear]
      · simp [galileanLinear, galileanBoostVelocity, q', galileanMap]
    have hW : galileanLinear V (0, w) = (0, w) := by
      apply Prod.ext
      · simp [galileanLinear]
      · simp [galileanLinear]
    change ⟪fderiv ℝ (galileanBoostVelocity V u) q (1, galileanBoostVelocity V u q), w⟫_ℝ =
      -fderiv ℝ (galileanBoostPressure V p) q (0, w)
    rw [hDU, hDP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hVec, hW]
    exact hEuler.momentum q'.1 (mem_univ _) q'.2 (mem_univ _) w

/-- **Galilean invariance of closed-loop circulation (`T002`/`T009` back-mapping):**
Along any closed `C¹` loop `γ` (`γ c = γ d`), boosting both the Euler velocity field and the
co-moving loop `θ ↦ γ θ + t • V` by `V` leaves the circulation strictly invariant. -/
theorem galileanBoost_preserves_closed_circulation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (u : ℝ × E → E) (V : E) (t c d : ℝ) {γ : ℝ → E}
    (hClosed : γ c = γ d)
    (hγ : ∀ θ ∈ [[c, d]], DifferentiableAt ℝ γ θ)
    (hIntU : IntervalIntegrable (fun θ => ⟪u (t, γ θ), deriv γ θ⟫_ℝ) volume c d)
    (hIntγ : IntervalIntegrable (deriv γ) volume c d) :
    circulationAlong (fun x => galileanBoostVelocity V u (t, x))
      (fun θ => γ θ + t • V) c d =
    circulationAlong (fun x => u (t, x)) γ c d := by
  unfold circulationAlong
  have hpt : EqOn (fun θ => ⟪galileanBoostVelocity V u (t, γ θ + t • V),
      deriv (fun r => γ r + t • V) θ⟫_ℝ)
      (fun θ => ⟪u (t, γ θ), deriv γ θ⟫_ℝ + ⟪V, deriv γ θ⟫_ℝ) [[c, d]] := by
    intro θ hθ
    have hd : HasDerivAt (fun r => γ r + t • V) (deriv γ θ) θ :=
      (hγ θ hθ).hasDerivAt.add_const (t • V)
    simp only [galileanBoostVelocity, add_sub_cancel_right, hd.deriv, inner_add_left]
  have hIntV : IntervalIntegrable (fun θ => ⟪V, deriv γ θ⟫_ℝ) volume c d :=
    ⟨(innerSL ℝ V).integrable_comp hIntγ.1, (innerSL ℝ V).integrable_comp hIntγ.2⟩
  have hZeroV : (∫ θ in c..d, ⟪V, deriv γ θ⟫_ℝ) = 0 := by
    have hder (θ : ℝ) (hθ : θ ∈ [[c, d]]) :
        HasDerivAt (fun r => ⟪V, γ r⟫_ℝ) ⟪V, deriv γ θ⟫_ℝ θ := by
      simpa only [inner_zero_left, add_zero] using
        (hasDerivAt_const θ V).inner ℝ (hγ θ hθ).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hIntV, hClosed, sub_self]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hIntU hIntV,
    hZeroV, add_zero]

/-- **Frame-choice speed freedom:** shifting to a Galilean frame with boost `V` shifts the
pointwise Euler velocity by `+V` (hence realizes any target vector `w` at `(t, x + t • V)` while
preserving `IncompressibleEulerOn` and all relative velocity differences). -/
theorem galileanBoost_shifts_pointwise_velocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ × E → E} {p : ℝ × E → ℝ} (hEuler : IncompressibleEulerOn u p univ univ)
    (t : ℝ) (x y w : E) :
    let V := w - u (t, x)
    IncompressibleEulerOn (galileanBoostVelocity V u) (galileanBoostPressure V p) univ univ ∧
    galileanBoostVelocity V u (t, x + t • V) = w ∧
    galileanBoostVelocity V u (t, x + t • V) - galileanBoostVelocity V u (t, y + t • V) =
      u (t, x) - u (t, y) := by
  dsimp only
  refine ⟨galileanBoost_incompressibleEulerOn (w - u (t, x)) hEuler, ?_, ?_⟩
  · simp [galileanBoostVelocity]
  · simp [galileanBoostVelocity]; abel

/-- **Classical Euler fixed-geometry speed non-selection (`T066`/`T067` back-mapping):**
At fixed spatial geometry (`s = 1`), any whole-space Euler solution with nonzero velocity
`u(t₀, x₀) ≠ 0` generates exact classical Euler solutions realizing every positive speed
magnitude `v > 0` at `x₀`. -/
theorem euler_swirlSpeed_not_selected_by_scale_invariance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ × E → E} {p : ℝ × E → ℝ} (hEuler : IncompressibleEulerOn u p univ univ)
    {t₀ : ℝ} {x₀ : E} (hu : u (t₀, x₀) ≠ 0) {v : ℝ} (hv : 0 < v) :
    let lam := v / ‖u (t₀, x₀)‖
    let t₁ := lam⁻¹ * t₀
    IncompressibleEulerOn (eulerScaledVelocity 0 1 lam u) (eulerScaledPressure 0 1 lam p) univ univ ∧
    ‖eulerScaledVelocity 0 1 lam u (t₁, x₀)‖ = v := by
  dsimp only
  have hnorm : 0 < ‖u (t₀, x₀)‖ := norm_pos_iff.mpr hu
  set lam := v / ‖u (t₀, x₀)‖
  have hlam_pos : 0 < lam := div_pos hv hnorm
  refine ⟨eulerScaled_incompressibleEulerOn 0 one_ne_zero lam hEuler, ?_⟩
  simp only [eulerScaledVelocity, one_pow, div_one, inv_one, one_smul, sub_zero]
  rw [mul_inv_cancel_left₀ hlam_pos.ne', norm_smul, Real.norm_of_nonneg hlam_pos.le]
  change (v / ‖u (t₀, x₀)‖) * ‖u (t₀, x₀)‖ = v
  field_simp [hnorm.ne']

/-- **No intrinsic causal ceiling in classical incompressible Euler (D3 motivation):**
For every causal speed limit `c > 0`, any nonzero whole-space Euler solution scales at fixed
spatial geometry to an exact classical Euler solution whose speed strictly exceeds `c`. -/
theorem euler_admits_superluminal_scale_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ × E → E} {p : ℝ × E → ℝ} (hEuler : IncompressibleEulerOn u p univ univ)
    {t₀ : ℝ} {x₀ : E} (hu : u (t₀, x₀) ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ lam t₁ : ℝ,
      IncompressibleEulerOn (eulerScaledVelocity 0 1 lam u) (eulerScaledPressure 0 1 lam p) univ univ ∧
      c < ‖eulerScaledVelocity 0 1 lam u (t₁, x₀)‖ := by
  have h := euler_swirlSpeed_not_selected_by_scale_invariance hEuler hu (v := 2 * c) (by positivity)
  refine ⟨(2 * c) / ‖u (t₀, x₀)‖, ((2 * c) / ‖u (t₀, x₀)‖)⁻¹ * t₀, h.1, ?_⟩
  rw [h.2]; linarith

/-! ### 2. D3 causal dispersion relation and `T004` / `T005` / `T081` back-mapping -/

/-- Isotropic hyperbolic D3 dispersion relation `ω(k) = √(c_s² k² + m₀²)` with characteristic
propagation speed `c_s > 0` and gap `m₀` (constitutive D3 hypothesis, not derived from Euler). -/
def causalDispersionOmega (c_s m₀ k : ℝ) : ℝ :=
  Real.sqrt (c_s ^ 2 * k ^ 2 + m₀ ^ 2)

/-- Group velocity `v_g(k) = c_s² k / √(c_s² k² + m₀²)` of the D3 hyperbolic dispersion relation. -/
def causalGroupSpeed (c_s m₀ k : ℝ) : ℝ :=
  c_s ^ 2 * k / causalDispersionOmega c_s m₀ k

/-- Exact derivative `dω/dk = v_g(k)` on the positive-radicand domain `c_s² k² + m₀² > 0`. -/
theorem hasDerivAt_causalDispersionOmega {c_s m₀ k : ℝ} (hpos : 0 < c_s ^ 2 * k ^ 2 + m₀ ^ 2) :
    HasDerivAt (causalDispersionOmega c_s m₀) (causalGroupSpeed c_s m₀ k) k := by
  have hrad : HasDerivAt (fun x : ℝ => c_s ^ 2 * x ^ 2 + m₀ ^ 2) (2 * c_s ^ 2 * k) k :=
    ((((hasDerivAt_id' k).pow 2).const_mul (c_s ^ 2)).add_const (m₀ ^ 2)).congr_deriv
      (by norm_num; ring)
  have hsqrt := hrad.sqrt hpos.ne'
  change HasDerivAt (causalDispersionOmega c_s m₀) _ k at hsqrt
  convert hsqrt using 1
  unfold causalGroupSpeed causalDispersionOmega
  have hne : Real.sqrt (c_s ^ 2 * k ^ 2 + m₀ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp [hne]

/-- **D3 causal speed bound:** `|v_g(k)| ≤ c_s` everywhere, and strictly `|v_g(k)| < c_s`
whenever the dispersion gap is nonzero (`m₀ ≠ 0`). -/
theorem causalDispersion_groupSpeed_abs_le {c_s m₀ k : ℝ} (hc : 0 < c_s) :
    |causalGroupSpeed c_s m₀ k| ≤ c_s ∧
    (m₀ ≠ 0 → |causalGroupSpeed c_s m₀ k| < c_s) := by
  have hrad_nn : 0 ≤ c_s ^ 2 * k ^ 2 + m₀ ^ 2 := by positivity
  have hω_nn : 0 ≤ causalDispersionOmega c_s m₀ k := Real.sqrt_nonneg _
  constructor
  · by_cases hω0 : causalDispersionOmega c_s m₀ k = 0
    · simp [causalGroupSpeed, hω0, hc.le]
    · have hω_pos : 0 < causalDispersionOmega c_s m₀ k := lt_of_le_of_ne hω_nn (Ne.symm hω0)
      unfold causalGroupSpeed
      rw [abs_div, abs_of_pos hω_pos, div_le_iff₀ hω_pos, abs_mul, abs_of_pos (sq_pos_of_pos hc)]
      have hsq : (c_s ^ 2 * |k|) ^ 2 ≤ (c_s * causalDispersionOmega c_s m₀ k) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, causalDispersionOmega, Real.sq_sqrt hrad_nn]
        nlinarith [sq_nonneg c_s, sq_nonneg m₀]
      nlinarith [mul_nonneg hc.le hω_pos.le, mul_nonneg (sq_nonneg c_s) (abs_nonneg k)]
  · intro hm0
    have hpos : 0 < c_s ^ 2 * k ^ 2 + m₀ ^ 2 := add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hm0)
    have hω_pos : 0 < causalDispersionOmega c_s m₀ k := Real.sqrt_pos.2 hpos
    unfold causalGroupSpeed
    rw [abs_div, abs_of_pos hω_pos, div_lt_iff₀ hω_pos, abs_mul, abs_of_pos (sq_pos_of_pos hc)]
    have hsq : (c_s ^ 2 * |k|) ^ 2 < (c_s * causalDispersionOmega c_s m₀ k) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, causalDispersionOmega, Real.sq_sqrt hrad_nn]
      have : 0 < c_s ^ 2 * m₀ ^ 2 := mul_pos (sq_pos_of_pos hc) (sq_pos_of_ne_zero hm0)
      nlinarith
    nlinarith [mul_nonneg hc.le hω_pos.le, mul_nonneg (sq_nonneg c_s) (abs_nonneg k)]

/-- **D3 gapless low-frequency acoustic limit:** at `m₀ = 0` and `k > 0`, both the phase speed
`ω(k) / k` and the group speed `v_g(k)` equal the characteristic speed `c_s`. -/
theorem causalDispersion_low_freq_limit {c_s k : ℝ} (hc : 0 < c_s) (hk : 0 < k) :
    causalDispersionOmega c_s 0 k / k = c_s ∧ causalGroupSpeed c_s 0 k = c_s := by
  have hω : causalDispersionOmega c_s 0 k = c_s * k := by
    unfold causalDispersionOmega
    rw [zero_pow two_ne_zero, add_zero, ← mul_pow, Real.sqrt_sq (mul_pos hc hk).le]
  constructor
  · rw [hω]; field_simp [hk.ne']
  · unfold causalGroupSpeed; rw [hω]; field_simp [hc.ne', hk.ne']

/-- Exact hyperbolic phase–group product `v_phase · v_group = c_s²` whenever `k ≠ 0` and
`c_s² k² + m₀² > 0`. -/
theorem causalDispersion_phase_mul_group_eq_sq {c_s m₀ k : ℝ}
    (hk : k ≠ 0) (hpos : 0 < c_s ^ 2 * k ^ 2 + m₀ ^ 2) :
    (causalDispersionOmega c_s m₀ k / k) * causalGroupSpeed c_s m₀ k = c_s ^ 2 := by
  unfold causalGroupSpeed
  have hω : causalDispersionOmega c_s m₀ k ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp [hk, hω]

/-- **D3 → `T004` / `T005` / `T081` unified bridge:**
For any nonzero dispersion gap `m₀ ≠ 0` and `c_s > 0`, the D3 group speed `v_g = causalGroupSpeed c_s m₀ k`
automatically satisfies:
1. `T004` exact Swirl Clock value `swirlClock v_g c_s = |m₀| / ω(k) ∈ (0, 1]`;
2. `T081` exact Lorentz factor `lorentzGamma (v_g / c_s) = ω(k) / |m₀|` and reciprocal law;
3. `T005` quartic weak-swirl clock approximation bounds. -/
theorem causalGroupSpeed_swirlClock_and_lorentz {c_s m₀ k : ℝ} (hc : 0 < c_s) (hm : m₀ ≠ 0) :
    let v_g := causalGroupSpeed c_s m₀ k
    let om := causalDispersionOmega c_s m₀ k
    |v_g| < c_s ∧
    swirlClock v_g c_s = |m₀| / om ∧
    Relativity.lorentzGamma (v_g / c_s) = om / |m₀| ∧
    Relativity.lorentzGamma (v_g / c_s) * swirlClock v_g c_s = 1 ∧
    (v_g / c_s) ^ 4 / 8 ≤ (1 - (v_g / c_s) ^ 2 / 2) - swirlClock v_g c_s ∧
    (1 - (v_g / c_s) ^ 2 / 2) - swirlClock v_g c_s ≤ (v_g / c_s) ^ 4 / 2 := by
  dsimp only
  have hlt := (causalDispersion_groupSpeed_abs_le (c_s := c_s) (m₀ := m₀) (k := k) hc).2 hm
  have hpos : 0 < c_s ^ 2 * k ^ 2 + m₀ ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hm)
  have hω_pos : 0 < causalDispersionOmega c_s m₀ k := Real.sqrt_pos.2 hpos
  have hω_sq : causalDispersionOmega c_s m₀ k ^ 2 = c_s ^ 2 * k ^ 2 + m₀ ^ 2 :=
    Real.sq_sqrt hpos.le
  have hClock : swirlClock (causalGroupSpeed c_s m₀ k) c_s =
      |m₀| / causalDispersionOmega c_s m₀ k := by
    unfold swirlClock causalGroupSpeed
    have hrad : 1 - (c_s ^ 2 * k / causalDispersionOmega c_s m₀ k / c_s) ^ 2 =
        (|m₀| / causalDispersionOmega c_s m₀ k) ^ 2 := by
      simp_rw [div_pow, sq_abs]
      field_simp [hc.ne', hω_pos.ne']
      nlinarith [hω_sq]
    rw [hrad, Real.sqrt_sq (div_nonneg (abs_nonneg m₀) hω_pos.le)]
  have hGamma : Relativity.lorentzGamma (causalGroupSpeed c_s m₀ k / c_s) =
      causalDispersionOmega c_s m₀ k / |m₀| := by
    have hinv := Relativity.swirlClock_eq_lorentzGamma_inv (causalGroupSpeed c_s m₀ k) c_s
    rw [hClock] at hinv
    have h1 := congrArg Inv.inv hinv
    simpa only [inv_inv, inv_div] using h1.symm
  have hProd := Relativity.lorentzGamma_mul_swirlClock hc hlt
  have hWeak := swirlClock_quadratic_error_bounds hc hlt.le
  exact ⟨hlt, hClock, hGamma, hProd, hWeak.1, hWeak.2⟩

/-- **Relativistic boost closure (`T081`) vs. Galilean violation of subluminality:**
Einstein composition `Relativity.composeBoost` keeps any two subluminal speeds strictly below `c`,
whereas Galilean addition `v₁ + v₂` exceeds `c` as soon as `v₁ = v₂ = (3 / 4) c`. -/
theorem subluminal_boost_vs_galilean_addition {c v₁ v₂ : ℝ}
    (hc : 0 < c) (hv₁ : |v₁| < c) (hv₂ : |v₂| < c) :
    |c * Relativity.composeBoost (v₁ / c) (v₂ / c)| < c ∧
    (∃ w : ℝ, 0 < w ∧ w < c ∧ c < w + w) := by
  have hβ₁ : |v₁ / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, one_mul]; exact hv₁
  have hβ₂ : |v₂ / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, one_mul]; exact hv₂
  have hcomp := Relativity.composeBoost_abs_lt_one hβ₁ hβ₂
  refine ⟨?_, ⟨3 * c / 4, by positivity, by linarith, by linarith⟩⟩
  rw [abs_mul, abs_of_pos hc]
  nlinarith

/-! ### 3. Independent swirl-speed recovery back-mapped to `T002–T006`, `T024`, `T066`, `T067`, `T081` -/

/-- **Exact `T004` / `T081` inversion:** any observed Swirl Clock rate `S ∈ [0, 1]` at causal
speed `c > 0` uniquely determines the nonnegative swirl speed `v = c √(1 - S²) ∈ [0, c]`. -/
theorem independentSwirlSpeed_of_swirlClock {c S : ℝ}
    (hc : 0 < c) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    let v := c * Real.sqrt (1 - S ^ 2)
    0 ≤ v ∧ v ≤ c ∧
    swirlClock v c = S ∧
    (0 < S → v < c ∧ Relativity.lorentzGamma (v / c) = S⁻¹) ∧
    ∀ v' : ℝ, 0 ≤ v' → v' ≤ c → swirlClock v' c = S → v' = v := by
  dsimp only
  have h1S : 0 ≤ 1 - S ^ 2 := by nlinarith
  have hv0 : 0 ≤ c * Real.sqrt (1 - S ^ 2) := mul_nonneg hc.le (Real.sqrt_nonneg _)
  have hv_le : c * Real.sqrt (1 - S ^ 2) ≤ c := by
    have hsq : Real.sqrt (1 - S ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - S ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    nlinarith
  have hClock : swirlClock (c * Real.sqrt (1 - S ^ 2)) c = S := by
    unfold swirlClock
    have hdiv : c * Real.sqrt (1 - S ^ 2) / c = Real.sqrt (1 - S ^ 2) :=
      mul_div_cancel_left₀ _ hc.ne'
    rw [hdiv, Real.sq_sqrt h1S, sub_sub_cancel, Real.sqrt_sq hS0]
  refine ⟨hv0, hv_le, hClock, ?_, ?_⟩
  · intro hSpos
    have hlt : c * Real.sqrt (1 - S ^ 2) < c := by
      have hsq : Real.sqrt (1 - S ^ 2) < 1 := by
        calc Real.sqrt (1 - S ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1S (by nlinarith)
          _ = 1 := Real.sqrt_one
      nlinarith
    have hGam : Relativity.lorentzGamma (c * Real.sqrt (1 - S ^ 2) / c) = S⁻¹ := by
      have h := Relativity.swirlClock_eq_lorentzGamma_inv (c * Real.sqrt (1 - S ^ 2)) c
      rw [hClock] at h
      have h1 := congrArg Inv.inv h
      simpa only [inv_inv] using h1.symm
    exact ⟨hlt, hGam⟩
  · intro v' hv'0 hv'c hC'
    have hrad' : 0 ≤ 1 - (v' / c) ^ 2 := (swirlClock_bounds hc hv'0 hv'c).1
    have hsq' : 1 - (v' / c) ^ 2 = S ^ 2 := by
      have h := congrArg (fun x => x ^ 2) hC'
      rwa [swirlClock, Real.sq_sqrt hrad'] at h
    have hv'sq : (v' / c) ^ 2 = 1 - S ^ 2 := by linarith
    have hv'div : v' / c = Real.sqrt (1 - S ^ 2) := by
      rw [← hv'sq, Real.sqrt_sq (div_nonneg hv'0 hc.le)]
    exact (div_eq_iff hc.ne').1 hv'div |>.trans (mul_comm _ _)

/-- **Exact radius-free speed recovery from `T002` + `T003` (`Γ` and `ω_c`):**
Along a circular path where T002 gives `Γ = 2π r_c v` and T003 gives `ω_c = v / r_c` (`r_c, v > 0`),
eliminating `r_c` uniquely determines both `v = √(Γ ω_c / (2π))` and `r_c = √(Γ / (2π ω_c))`,
and fixes the T004 Swirl Clock ratio `v / c = √(Γ ω_c / (2π)) / c`. -/
theorem independentSwirlSpeed_of_circulation_and_frequency
    (velocity : ℂ → ℂ) (center : ℂ) (c : ℝ)
    {angle : ℝ → ℝ} {r_c ω_c vStar t : ℝ}
    (hRadius : 0 < r_c) (hv : 0 < vStar)
    (hAngle : HasDerivAt angle ω_c t)
    (hVelocityAt : HasDerivAt (fun s => circleMap center r_c (angle s))
      (vStar • circleUnitTangent center r_c (angle t)) t)
    (hVelocityOnCircle : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      velocity (circleMap center r_c θ) = vStar • circleUnitTangent center r_c θ) :
    let Γ := circulationAlong velocity (circleMap center r_c) 0 (2 * Real.pi)
    0 < ω_c ∧
    vStar = Real.sqrt (Γ * ω_c / (2 * Real.pi)) ∧
    r_c = Real.sqrt (Γ / (2 * Real.pi * ω_c)) ∧
    vStar / c = Real.sqrt (Γ * ω_c / (2 * Real.pi)) / c := by
  dsimp only
  have hω : ω_c = vStar / r_c := coreFrequency_eq_speed_div_radius center hRadius hAngle hVelocityAt
  have hω_pos : 0 < ω_c := by rw [hω]; exact div_pos hv hRadius
  have hΓ : circulationAlong velocity (circleMap center r_c) 0 (2 * Real.pi) =
      2 * Real.pi * r_c * vStar :=
    circulation_circle_of_constant_tangent velocity center hRadius hVelocityOnCircle
  have hvEq : vStar = Real.sqrt
      (circulationAlong velocity (circleMap center r_c) 0 (2 * Real.pi) * ω_c / (2 * Real.pi)) := by
    rw [hΓ, hω]
    have harg : 2 * Real.pi * r_c * vStar * (vStar / r_c) / (2 * Real.pi) = vStar ^ 2 := by
      field_simp [Real.pi_ne_zero, hRadius.ne']
    rw [harg, Real.sqrt_sq hv.le]
  have hrEq : r_c = Real.sqrt
      (circulationAlong velocity (circleMap center r_c) 0 (2 * Real.pi) / (2 * Real.pi * ω_c)) := by
    rw [hΓ, hω]
    have harg : 2 * Real.pi * r_c * vStar / (2 * Real.pi * (vStar / r_c)) = r_c ^ 2 := by
      field_simp [Real.pi_ne_zero, hRadius.ne', hv.ne']
    rw [harg, Real.sqrt_sq hRadius.le]
  exact ⟨hω_pos, hvEq, hrEq, congrArg (· / c) hvEq⟩

/-- **`T024` / `T066` / `T067` speed inversion from stationary core radius:**
In the profile-generalized core model `a = profileStationaryRadius Γ A α v`, knowing `(Γ, a, A, α)`
uniquely recovers `v = (|Γ| / a) √(A / (2 α))`; at uniform Option-B (`f ≡ 1`, `A = 1 / (4π)`),
`v = |Γ| / (2π a)` (and `v = |n| κ / a` under T066 quantized circulation `Γ = 2π n κ`). -/
theorem independentSwirlSpeed_of_profile_radius {Γ A α v a : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hEq : a = profileStationaryRadius Γ A α v) :
    v = |Γ| / a * Real.sqrt (A / (2 * α)) ∧
    (A = FiniteCore.optionB_logCoefficient → α = profileCoreFactor (fun _ => 1) →
      v = |Γ| / (2 * Real.pi * a)) := by
  have hvEq : v = |Γ| / a * Real.sqrt (A / (2 * α)) := by
    unfold profileStationaryRadius at hEq
    have hmul : a * v = |Γ| * Real.sqrt (A / (2 * α)) := by
      rw [hEq]; field_simp [hv.ne']
    field_simp [ha.ne']
    linarith
  refine ⟨hvEq, fun hA hα => ?_⟩
  rw [hvEq, hA, hα, profileCoreFactor_const_one]
  have harg : FiniteCore.optionB_logCoefficient / (2 * (Real.pi / 2)) =
      (1 / (2 * Real.pi)) ^ 2 := by
    unfold FiniteCore.optionB_logCoefficient
    field_simp [Real.pi_ne_zero]
    ring
  rw [harg, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  ring

/-- **Full-rank `(E, H)` characteristic speed recovery (`T066` / `T067` back-mapping):**
From kinetic energy `E = c_E Γ² L` and helicity `H = S Γ²`, the characteristic velocity scale
`v_char = Γ / L` is uniquely determined without `m_e` or `α`. -/
theorem independentSwirlSpeed_of_energy_and_helicity {Γ L cE S E H : ℝ}
    (hΓ : 0 < Γ) (hL : 0 < L) (hcE : 0 < cE) (hS : S ≠ 0)
    (hE : E = cE * Γ ^ 2 * L) (hH : H = S * Γ ^ 2) :
    Γ / L = cE * H * Real.sqrt (H / S) / (E * S) ∧
    ∀ Γ' L' : ℝ, 0 < Γ' → 0 < L' →
      E = cE * Γ' ^ 2 * L' → H = S * Γ' ^ 2 → Γ' / L' = Γ / L := by
  obtain ⟨hΓeq, hLeq, hUniq⟩ := independentCirculation_of_energy_and_helicity hΓ hL hcE hS hE hH
  have hHne : H ≠ 0 := by rw [hH]; exact mul_ne_zero hS (pow_ne_zero 2 hΓ.ne')
  have hEne : E ≠ 0 := by rw [hE]; positivity
  refine ⟨?_, fun Γ' L' hΓ' hL' hE' hH' => ?_⟩
  · conv_lhs => rw [hΓeq, hLeq]
    field_simp [hcE.ne', hS, hHne, hEne]
  · obtain ⟨rfl, rfl⟩ := hUniq Γ' L' hΓ' hL' hE' hH'
    rfl

/-- **Full-rank `(P, J)` characteristic speed recovery (`T066` / `T067` back-mapping):**
From linear hydrodynamic impulse `P = c_P Γ L²` and angular impulse `J = c_J Γ L³`,
the characteristic velocity scale `v_char = Γ / L = c_J³ P⁴ / (c_P⁴ J³)` is uniquely determined
without energy `E`, radius `a`, `m_e`, or `α`. -/
theorem independentSwirlSpeed_of_impulse_and_angularImpulse {Γ L cP cJ P J : ℝ}
    (hΓ : 0 < Γ) (hL : 0 < L) (hcP : 0 < cP) (hcJ : 0 < cJ)
    (hP : P = cP * Γ * L ^ 2) (hJ : J = cJ * Γ * L ^ 3) :
    Γ / L = cJ ^ 3 * P ^ 4 / (cP ^ 4 * J ^ 3) ∧
    ∀ Γ' L' : ℝ, 0 < Γ' → 0 < L' →
      P = cP * Γ' * L' ^ 2 → J = cJ * Γ' * L' ^ 3 → Γ' / L' = Γ / L := by
  obtain ⟨hLeq, hΓeq, _, hUniq⟩ :=
    independentLengthAndCoreRadius_of_impulse_and_angularImpulse (η := 1) (a_core := L)
      hΓ hL hcP hcJ hP hJ (by unfold slendernessRatio; exact div_self hL.ne')
  refine ⟨?_, fun Γ' L' hΓ' hL' hP' hJ' => ?_⟩
  · rw [hP, hJ]
    field_simp [hcP.ne', hcJ.ne', hΓ.ne', hL.ne']
  · obtain ⟨rfl, rfl, _⟩ := hUniq Γ' L' L' hΓ' hL' hP' hJ'
      (by unfold slendernessRatio; exact div_self hL'.ne')
    rfl

/-- **`T006` / `T004` speed recovery from local swirl energy density `ε = ρ v²`:**
Given positive density `ρ > 0` and local swirl energy density `ε = ρ v²` (`v ≥ 0`), `v = √(ε / ρ)`;
subluminality `v ≤ c` is equivalent to the T006 mass-equivalent density bound
`massEquivalentDensity ε c ≤ ρ`, yielding `swirlClock v c = √(1 - massEquivalentDensity ε c / ρ)`. -/
theorem independentSwirlSpeed_of_swirlEnergyDensity {ρ v ε c : ℝ}
    (hρ : 0 < ρ) (hv : 0 ≤ v) (hc : 0 < c) (hε : ε = ρ * v ^ 2) :
    v = Real.sqrt (ε / ρ) ∧
    (v ≤ c ↔ massEquivalentDensity ε c ≤ ρ) ∧
    swirlClock v c = Real.sqrt (1 - massEquivalentDensity ε c / ρ) := by
  have hvEq : v = Real.sqrt (ε / ρ) := by
    rw [hε, mul_div_cancel_left₀ _ hρ.ne', Real.sqrt_sq hv]
  have hSub : v ≤ c ↔ massEquivalentDensity ε c ≤ ρ := by
    unfold massEquivalentDensity
    rw [hε, div_le_iff₀ (sq_pos_of_pos hc)]
    constructor
    · intro hvc
      have hsq : v ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hv hvc 2
      nlinarith
    · intro hle
      have hsq : v ^ 2 ≤ c ^ 2 := by nlinarith
      nlinarith
  have hClock : swirlClock v c = Real.sqrt (1 - massEquivalentDensity ε c / ρ) := by
    unfold swirlClock massEquivalentDensity
    rw [hε]
    congr 1
    field_simp [hρ.ne', hc.ne']
  exact ⟨hvEq, hSub, hClock⟩

/-! ### 4. Mass–radius non-identifiability (`T007`/`T008`), calibrated Canon contrast, and SI dimensions -/

/-- **Non-identifiability of `v` from mass and radius alone (`T007`/`T008` back-mapping):**
At any fixed positive horn mass `m = massFromHorn ρ v r c` and fixed `(r, c)`, every positive
candidate speed `v' > 0` is realized identically by the compensating density `ρ' = ρ (v / v')²`. -/
theorem swirlSpeed_not_identifiable_from_mass_and_radius_alone
    {ρ v r c v' : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (hv' : 0 < v') :
    let ρ' := ρ * (v / v') ^ 2
    0 < ρ' ∧
    massFromHorn ρ' v' r c = massFromHorn ρ v r c ∧
    (v' ≠ v → ρ' ≠ ρ) := by
  dsimp only
  have hρ'_pos : 0 < ρ * (v / v') ^ 2 := by positivity
  have hmass : massFromHorn (ρ * (v / v') ^ 2) v' r c = massFromHorn ρ v r c := by
    have hs := massFromHorn_scale (density := ρ) (v := v) (r := r) (c := c)
      (speedScale := v' / v) (radiusScale := 1) (div_ne_zero hv'.ne' hv.ne') one_ne_zero
    have hden : ρ / ((v' / v) ^ 2 * 1 ^ 3) = ρ * (v / v') ^ 2 := by
      field_simp [hv.ne', hv'.ne']
    have hspd : v' / v * v = v' := by field_simp [hv.ne']
    simpa only [hden, one_mul, hspd] using hs
  refine ⟨hρ'_pos, hmass, fun hne heq => hne ?_⟩
  have hsq : (v / v') ^ 2 = 1 := by
    have : ρ * (v / v') ^ 2 = ρ * 1 := by simpa using heq
    exact mul_left_cancel₀ hρ.ne' this
  have hratio : v / v' = 1 := by nlinarith [div_pos hv hv']
  exact ((div_eq_one_iff_eq hv'.ne').1 hratio).symm

/-- **Calibrated Canon swirl-speed bridge (`T003`, `T004`, `T066`, `T067`):**
At Canon's target-calibrated swirl speed `v_* = α c / 2`:
1. The dimensionless ratio `v_* / c` equals `α / 2` and `swirlClock v_* c = √(1 - α² / 4)`;
2. Dividing by Canon's `r_c = α ħ / (2 m_e c)` cancels `α` to give the Compton rate `m_e c² / ħ` (`T003`);
3. Multiplying `2π r_c v_*` cancels `c` to give `π α² ħ / (2 m_e)` (`T066`). -/
theorem calibratedSwirlSpeed_clock_and_compton_bridge
    {α c m_e hbar : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) (hm : m_e ≠ 0) (hhbar : hbar ≠ 0) :
    let v_star := α * c / 2
    let r_c := α * hbar / (2 * m_e * c)
    v_star / c = α / 2 ∧
    swirlClock v_star c = Real.sqrt (1 - α ^ 2 / 4) ∧
    v_star / r_c = m_e * c ^ 2 / hbar ∧
    2 * Real.pi * r_c * v_star = Real.pi * α ^ 2 * hbar / (2 * m_e) := by
  dsimp only
  have hratio : α * c / 2 / c = α / 2 := by field_simp [hc]
  have hclock : swirlClock (α * c / 2) c = Real.sqrt (1 - α ^ 2 / 4) := by
    unfold swirlClock
    rw [hratio]
    congr 1; ring
  exact ⟨hratio, hclock,
    coreFrequency_compton_calibration hα hc hm hhbar,
    calibratedCirculation_eq_alpha_sq_hbar_div_electronMass hm hc⟩

/-- Formal provenance guard (`D0` / `T033` / `T068`): unresolved and target-dependent swirl-speed
routes are distinct from verified independent provenance. -/
theorem independentSwirlSpeed_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified := by
  decide

open MechanicalDimension in
/-- SI dimensional consistency of independent swirl-speed routes (`Γ / L`, `ω L`, `P⁴ / J³`,
`ε / ρ = v²`, and `v / c = 1`, back-mapped to `T001`). -/
theorem independentSwirlSpeed_dimensions :
    let circulation : MechanicalDimension := lengthDimension * speed
    let angularRate : MechanicalDimension := ⟨0, 0, -1⟩
    let hydroImpulse : MechanicalDimension := ⟨0, 4, -1⟩
    let hydroAngularImpulse : MechanicalDimension := ⟨0, 5, -1⟩
    let energyDensity : MechanicalDimension := ⟨1, -1, -2⟩
    circulation / lengthDimension = speed ∧
    angularRate * lengthDimension = speed ∧
    hydroImpulse ^ (4 : ℕ) / hydroAngularImpulse ^ (3 : ℕ) = speed ∧
    energyDensity / massDensity = speed ^ (2 : ℕ) ∧
    speed / speed = dimensionless := by
  decide

end

end SST
