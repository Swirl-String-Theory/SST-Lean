import SST.ElectronClosure.IndependentCirculation
import SST.FiniteCore.RadiusReduction
import SST.FiniteCore.ContinuumRemainder
import SST.FiniteCore.RadialGP

/-!
# SST_T067: Independent core radius, profile-shape freedom, and identifiability

Formalizes the mathematical obligations of the RC9 Story 08 `T067` (`IndependentCoreRadius`)
contract without claiming absolute electron mass (`T070`) or electromagnetic fine-structure
identification (`T074`):

1. **Classical Euler spatial-dilation non-selection and slenderness invariance.**
   Holding circulation fixed (`lam = 1`) in the T066 two-parameter Euler similarity, any
   classical whole-space Euler solution with reference core radius `a₀ > 0` generates exact
   whole-space Euler solutions realizing every positive core radius `a > 0` at identical
   circulation and identical slenderness ratio `a / L`. A constructive Ruban `T(2,3)` witness
   realizes every positive support radius `a > 0` and nonzero circulation `Γ` with identical
   slenderness, helicity ratio, and kinetic-energy shape factor.
2. **Residual profile-shape freedom (`profileCoreFactor`).**
   Generalizing T019's cylindrical core shell integral to arbitrary radial core speed profiles
   `r ↦ v f(r / a)` replaces the constant-speed coefficient `π / 2` by
   `profileCoreFactor f = π ∫₀¹ r f(r)² dr`. The resulting normalized energy has unique global
   minimizer `y_* = √(A / (2 α))`, so two unit-boundary profiles (`f₁ ≡ 1`, `f₂(u) = u`, both
   satisfying `f(1) = 1`) at identical `(Γ, v, A = 1/(4π))` produce strictly distinct core radii
   (`a₂ = √2 · a₁ > a₁`), formally certifying the RC9 T067 profile-shape freedom.
3. **Radius separation and geometric/variational enclosures.**
   Separates the horn-envelope radius `r_c`, local core radius `a_core`, tubular metric reach
   `r_reach`, and GP/NLSE healing length `ξ = √(κ / lam)`. Proves reach-tube admissibility,
   T021 contact compression below `|Γ| / (2π v)`, T034/T035 physical-radius uncertainty enclosures,
   and independence of `ξ` from `a_core`.
4. **Full-rank D2 / TC07 independent recovery vs. mass–speed non-identifiability.**
   Recovers `a_*` and `a_* / L` uniquely from `(E, H, v)`, recovers `(L, Γ, a_core)` uniquely
   from `(P, J)` alone via `L = (c_P / c_J)(J / P)` (log-exponent determinant `-1 ≠ 0`), and
   proves that fixed `(m, v, c)` in T007/T008 leave `r_c` completely arbitrary via compensating
   density `ρ' = ρ (r / r')³`.
5. **Calibrated circularity tautology (C2/C4), provenance guard, and SI dimensions.**
   Proves that substituting Canon `Γ₀ = 2π r_c v_*` into T024 returns `r_c` tautologically for
   every `r_c > 0, v_* > 0`, exposes `r_c = (α / 2)(ħ / (m_e c))`, records `UNRESOLVED`
   provenance, and verifies SI dimensional consistency.
-/

namespace SST

open MeasureTheory Set
open scoped ContDiff Interval

noncomputable section

/-! ### 1. Classical Euler spatial-dilation non-selection and slenderness invariance -/

/-- Dimensionless tube slenderness ratio `a / L` (local core radius over global length scale). -/
def slendernessRatio (a L : ℝ) : ℝ := a / L

/-- Uniform spatial dilation `s ≠ 0` leaves the slenderness ratio strictly invariant. -/
theorem slendernessRatio_scale_invariant {s : ℝ} (hs : s ≠ 0) (a L : ℝ) :
    slendernessRatio (s * a) (s * L) = slendernessRatio a L := by
  unfold slendernessRatio
  field_simp [hs]

/-- No-go for absolute core-radius selection from classical Euler alone: holding circulation
fixed (`lam = 1`), any whole-space Euler solution with reference core radius `a₀ > 0` and
global scale `L₀ > 0` generates an exact classical whole-space Euler solution realizing any
target core radius `a > 0` with identical loop circulation and identical slenderness ratio. -/
theorem euler_coreRadius_not_selected_by_scale_invariance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ × E → E} {p : ℝ × E → ℝ} (hEuler : IncompressibleEulerOn u p univ univ)
    {γ : ℝ → E} {c d t₀ : ℝ} (hγ : ∀ θ ∈ [[c, d]], DifferentiableAt ℝ γ θ)
    (aOrigin : E) {a₀ L₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a) :
    let s := a / a₀
    let t₁ := s ^ 2 * t₀
    IncompressibleEulerOn (eulerScaledVelocity aOrigin s 1 u) (eulerScaledPressure aOrigin s 1 p)
      univ univ ∧
    s * a₀ = a ∧
    slendernessRatio (s * a₀) (s * L₀) = slendernessRatio a₀ L₀ ∧
    circulationAlong (fun x => eulerScaledVelocity aOrigin s 1 u (t₁, x))
      (fun θ => aOrigin + s • γ θ) c d =
      circulationAlong (fun x => u (t₀, x)) γ c d := by
  dsimp only
  set s := a / a₀
  have hs : s ≠ 0 := div_ne_zero ha.ne' ha₀.ne'
  refine ⟨eulerScaled_incompressibleEulerOn aOrigin hs 1 hEuler, ?_,
    slendernessRatio_scale_invariant hs a₀ L₀, ?_⟩
  · change (a / a₀) * a₀ = a
    field_simp [ha₀.ne']
  · rw [circulationAlong_eulerScaledVelocity u aOrigin hs 1 (s ^ 2 * t₀) c d hγ, one_mul]
    have ht : (1 / s ^ 2) * (s ^ 2 * t₀) = t₀ := by field_simp [hs]
    rw [ht]

/-- Constructive Ruban `T(2,3)` witness: for any certified Ruban finite-core field (`c.Γ ≠ 0`),
any target core support radius `a > 0`, and any target circulation `Γ ≠ 0`, similarity rescaling
by `s = a / c.g.aStar` and `lam = Γ / c.Γ` produces a smooth, compactly supported, divergence-free
field realizing core radius `a` and circulation `Γ`, while preserving the certified slenderness
ratio `aStar / R0` (strictly below the reach-radius fraction), dimensionless helicity ratio, and
dimensionless kinetic energy shape factor. -/
theorem ruban_realizes_arbitrary_coreRadius_with_same_slenderness
    (c : FiniteCore.RubanFiniteCoreFieldCertificate) (hcΓ : c.Γ ≠ 0)
    (aOrigin : EulerSpace3) {a Γ : ℝ} (ha : 0 < a) (hΓ : Γ ≠ 0) (t : ℝ) :
    let s := a / c.g.aStar
    let lam := Γ / c.Γ
    let ω' := circulationScaledVorticity aOrigin s lam c.omega
    ContDiff ℝ 1 ω' ∧
    HasCompactSupport ω' ∧
    (∀ y, FiniteCore.rubanFiniteCore_div_x ω' y = 0) ∧
    s * c.g.aStar = a ∧
    slendernessRatio a (s * c.g.R0) = slendernessRatio c.g.aStar c.g.R0 ∧
    slendernessRatio a (s * c.g.R0) < FiniteCore.rubanReachCandidate c.g.R0 / c.g.R0 ∧
    circulationAlong (FiniteCore.biotSavartVelocity ω')
      (fun θ => aOrigin + s • FiniteCore.rubanTubularMap c.g.R0 c.g.b t
        (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ)) 0 (2 * Real.pi) = Γ ∧
    Helicity.total (FiniteCore.rubanFiniteCoreTimeIndependentLift
        (FiniteCore.biotSavartVelocity ω')) univ 0 / Γ ^ 2 =
      Helicity.total (FiniteCore.rubanFiniteCoreTimeIndependentLift
        (FiniteCore.biotSavartVelocity c.omega)) univ 0 / c.Γ ^ 2 ∧
    FiniteCore.dimensionlessKineticEnergy ω' Γ (s * c.g.R0) =
      FiniteCore.dimensionlessKineticEnergy c.omega c.Γ c.g.R0 := by
  dsimp only
  set s := a / c.g.aStar
  have hs : 0 < s := div_pos ha c.g.haStar_pos
  have hsa : s * c.g.aStar = a := by
    change (a / c.g.aStar) * c.g.aStar = a
    field_simp [c.g.haStar_pos.ne']
  have hRuban := ruban_realizes_arbitrary_circulation_with_same_invariants c hcΓ aOrigin hs hΓ
    c.g.hR0.ne' t
  have hSlend : slendernessRatio a (s * c.g.R0) = slendernessRatio c.g.aStar c.g.R0 := by
    rw [← hsa]
    exact slendernessRatio_scale_invariant hs.ne' c.g.aStar c.g.R0
  have hReach : slendernessRatio a (s * c.g.R0) <
      FiniteCore.rubanReachCandidate c.g.R0 / c.g.R0 := by
    rw [hSlend, slendernessRatio]
    exact div_lt_div_of_pos_right c.g.aStar_lt_reach c.g.hR0
  exact ⟨hRuban.1, hRuban.2.1, hRuban.2.2.1, hsa, hSlend, hReach, hRuban.2.2.2.1,
    hRuban.2.2.2.2.1, hRuban.2.2.2.2.2⟩

/-! ### 2. Residual profile-shape freedom in the core energy functional -/

/-- Dimensionless core kinetic factor `α_core(f) = π ∫₀¹ r f(r)² dr` of a radial core speed
profile `f : [0, 1] → ℝ` normalized by the boundary speed `v` (`w(r) = v f(r / a)`). -/
def profileCoreFactor (f : ℝ → ℝ) : ℝ :=
  Real.pi * ∫ r in (0 : ℝ)..1, r * f r ^ 2

/-- Constant core speed `f ≡ 1` gives `α_core = π / 2`, matching T019's `shellKineticEnergy_core`. -/
theorem profileCoreFactor_const_one :
    profileCoreFactor (fun _ => 1) = Real.pi / 2 := by
  unfold profileCoreFactor
  simp only [one_pow, mul_one, integral_id]
  ring

/-- Linear (solid-body / Rankine) core speed `f(u) = u` gives `α_core = π / 4`. -/
theorem profileCoreFactor_linear :
    profileCoreFactor (fun u => u) = Real.pi / 4 := by
  unfold profileCoreFactor
  have hpow : (fun r : ℝ => r * r ^ 2) = fun r => r ^ (3 : ℕ) := funext fun r => by ring
  rw [hpow, integral_pow]
  norm_num
  ring

/-- Exact T019 shell-integral scaling for an arbitrary radial core speed profile `r ↦ v f(r / a)`:
the core kinetic energy equals `profileCoreFactor f * ρ * v² * a² * L`. -/
theorem shellKineticEnergy_profile_scaling (ρ L v : ℝ) {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    FiniteCore.shellKineticEnergy ρ L (fun r => (v * f (r / a)) ^ 2) 0 a =
      profileCoreFactor f * ρ * v ^ 2 * a ^ 2 * L := by
  unfold FiniteCore.shellKineticEnergy profileCoreFactor
  have hrew : (fun r : ℝ => (ρ * (v * f (r / a)) ^ 2 / 2) * (2 * Real.pi * r * L)) =
      fun r => (Real.pi * ρ * v ^ 2 * a * L) * ((r / a) * f (r / a) ^ 2) := by
    funext r
    field_simp [ha.ne']
  rw [hrew, intervalIntegral.integral_const_mul]
  have hchg := intervalIntegral.integral_comp_div (fun u : ℝ => u * f u ^ 2) ha.ne' (a := 0) (b := a)
  rw [zero_div, div_self ha.ne'] at hchg
  rw [hchg, smul_eq_mul]
  ring

/-- Profile-generalized normalized energy `A (log ell - log y) + B + α y²`, reducing to T020/T024's
`normalizedEnergy` when `α = π / 2`. -/
def profileNormalizedEnergy (A B ell α y : ℝ) : ℝ :=
  A * (Real.log ell - Real.log y) + B + α * y ^ 2

/-- Profile-generalized stationary physical core radius `a_* = (|Γ| / v) √(A / (2 α))`. -/
def profileStationaryRadius (Γ A α v : ℝ) : ℝ :=
  |Γ| / v * Real.sqrt (A / (2 * α))

private theorem profileNormalizedEnergy_eq_radiusEnergy {A B ell α : ℝ} (hα : 0 < α) :
    profileNormalizedEnergy A B ell α =
      FiniteCore.radiusEnergy 1 1 1 A (B + A * Real.log ell) (Real.sqrt (2 * α / Real.pi)) := by
  funext y
  unfold profileNormalizedEnergy FiniteCore.radiusEnergy
  have hsq : Real.sqrt (2 * α / Real.pi) ^ 2 = 2 * α / Real.pi :=
    Real.sq_sqrt (div_nonneg (by positivity) Real.pi_pos.le)
  simp only [Real.log_one, one_pow, one_mul, mul_one, hsq]
  field_simp [Real.pi_ne_zero]
  ring

private theorem stationaryRadius_profile_unit {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    FiniteCore.stationaryRadius 1 A (Real.sqrt (2 * α / Real.pi)) =
      Real.sqrt (A / (2 * α)) := by
  unfold FiniteCore.stationaryRadius
  rw [abs_one, one_div, inv_mul_eq_div, ← Real.sqrt_div (div_nonneg hA.le Real.pi_pos.le)]
  congr 1
  field_simp [Real.pi_ne_zero, hα.ne']

/-- For any positive log coefficient `A > 0` and any positive core profile factor `α > 0`,
`y_* = √(A / (2 α))` is the unique positive stationary point and unique global minimizer of
`profileNormalizedEnergy A B ell α` on `(0, ∞)`. -/
theorem profileNormalizedEnergy_unique_minimizer {A B ell α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    let y := Real.sqrt (A / (2 * α))
    0 < y ∧ deriv (profileNormalizedEnergy A B ell α) y = 0 ∧
      IsMinOn (profileNormalizedEnergy A B ell α) (Ioi 0) y ∧
      ∀ z : ℝ, 0 < z →
        (deriv (profileNormalizedEnergy A B ell α) z = 0 ∨
          IsMinOn (profileNormalizedEnergy A B ell α) (Ioi 0) z) → z = y := by
  dsimp only
  have hv : 0 < Real.sqrt (2 * α / Real.pi) := Real.sqrt_pos.2 (div_pos (by positivity) Real.pi_pos)
  rw [profileNormalizedEnergy_eq_radiusEnergy hα]
  have ⟨hPos, hMin, hUniqMin⟩ := FiniteCore.stationaryRadius_global_minimum (B := B + A * Real.log ell)
    zero_lt_one zero_lt_one one_ne_zero hA hv
  rw [stationaryRadius_profile_unit hA hα] at hPos hMin hUniqMin
  have hStat : deriv (FiniteCore.radiusEnergy 1 1 1 A (B + A * Real.log ell)
      (Real.sqrt (2 * α / Real.pi))) (Real.sqrt (A / (2 * α))) = 0 := by
    rw [FiniteCore.stationaryRadius_unique zero_lt_one zero_lt_one one_ne_zero hA hv hPos,
      stationaryRadius_profile_unit hA hα]
  refine ⟨hPos, hStat, hMin, fun z hz hOr => ?_⟩
  rcases hOr with hD | hM
  · rw [FiniteCore.stationaryRadius_unique zero_lt_one zero_lt_one one_ne_zero hA hv hz,
      stationaryRadius_profile_unit hA hα] at hD
    exact hD
  · exact hUniqMin z hz hM

/-- At the uniform profile `f ≡ 1` (`α_core = π / 2`) and Option-B log coefficient `1 / (4π)`,
`profileStationaryRadius` reproduces T024's `|Γ| / (v · 2π)` identically. -/
theorem profileStationaryRadius_uniform_eq_t024 (Γ v : ℝ) :
    profileStationaryRadius Γ FiniteCore.optionB_logCoefficient (profileCoreFactor (fun _ => 1)) v =
      FiniteCore.stationaryRadius Γ FiniteCore.optionB_logCoefficient v := by
  unfold profileStationaryRadius FiniteCore.stationaryRadius
  rw [profileCoreFactor_const_one]
  congr 2
  ring

/-- **Constructive proof of the RC9 T067 residual profile-shape freedom:**
Two distinct smooth radial core profiles — uniform `f₁(u) = 1` and linear/Rankine `f₂(u) = u` —
share the exact same boundary speed normalization `f(1) = 1`, the exact same circulation `Γ ≠ 0`,
boundary speed `v > 0`, and Option-B log coefficient `1/(4π)`, yet yield strictly different
stationary core radii `a₂ = √2 · a₁ > a₁`. -/
theorem profile_shape_freedom_shifts_coreRadius {Γ v : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v) :
    let f₁ : ℝ → ℝ := fun _ => 1
    let f₂ : ℝ → ℝ := fun u => u
    let a₁ := profileStationaryRadius Γ FiniteCore.optionB_logCoefficient (profileCoreFactor f₁) v
    let a₂ := profileStationaryRadius Γ FiniteCore.optionB_logCoefficient (profileCoreFactor f₂) v
    f₁ 1 = 1 ∧ f₂ 1 = 1 ∧
    a₁ = |Γ| / (v * (2 * Real.pi)) ∧
    a₂ = Real.sqrt 2 * a₁ ∧
    a₁ < a₂ ∧ a₂ ≠ a₁ := by
  dsimp only
  have ha₁ : profileStationaryRadius Γ FiniteCore.optionB_logCoefficient
      (profileCoreFactor (fun _ => 1)) v = |Γ| / (v * (2 * Real.pi)) := by
    rw [profileStationaryRadius_uniform_eq_t024, FiniteCore.targetFree_stationaryRadius]
  have ha₁_pos : 0 < |Γ| / (v * (2 * Real.pi)) := by
    have hAbs : 0 < |Γ| := abs_pos.mpr hΓ
    have hPi : 0 < Real.pi := Real.pi_pos
    positivity
  have hratio : profileStationaryRadius Γ FiniteCore.optionB_logCoefficient
      (profileCoreFactor (fun u => u)) v =
      Real.sqrt 2 * profileStationaryRadius Γ FiniteCore.optionB_logCoefficient
        (profileCoreFactor (fun _ => 1)) v := by
    rw [ha₁]
    unfold profileStationaryRadius FiniteCore.optionB_logCoefficient
    rw [profileCoreFactor_linear]
    have harg : (1 / (4 * Real.pi)) / (2 * (Real.pi / 4)) =
        2 * (1 / (2 * Real.pi)) ^ 2 := by
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    ring
  have hlt : profileStationaryRadius Γ FiniteCore.optionB_logCoefficient
      (profileCoreFactor (fun _ => 1)) v <
      profileStationaryRadius Γ FiniteCore.optionB_logCoefficient
        (profileCoreFactor (fun u => u)) v := by
    rw [hratio, ha₁]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith
  exact ⟨rfl, rfl, ha₁, hratio, hlt, hlt.ne'⟩

/-! ### 3. Separation of horn, local core, reach, and healing radii + T021/T034/T035 enclosures -/

/-- Reach-tube admissibility upper bound: embedding a vortex tube of core radius `a_core` inside
a certified reach fraction `η_reach * R0` (`R0 > 0`) bounds `slendernessRatio a_core R0 < η_reach`;
for an Option-B stationary radius `|Γ| / (2π v)`, this imposes `|Γ| / (2π v R0) < η_reach`. -/
theorem coreRadius_reach_upper_bound {a_core R0 η_reach Γ v : ℝ}
    (hR0 : 0 < R0) (hv : 0 < v) (hReach : a_core < η_reach * R0) :
    slendernessRatio a_core R0 < η_reach ∧
    (a_core = FiniteCore.stationaryRadius Γ FiniteCore.optionB_logCoefficient v →
      |Γ| / (2 * Real.pi * v * R0) < η_reach) := by
  have hSlend : slendernessRatio a_core R0 < η_reach := by
    unfold slendernessRatio
    exact (div_lt_iff₀ hR0).2 hReach
  refine ⟨hSlend, fun hEq => ?_⟩
  rw [hEq, FiniteCore.targetFree_stationaryRadius] at hReach
  have hden : 0 < 2 * Real.pi * v * R0 := by
    have hPi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [div_lt_iff₀ hden]
  have h1 : |Γ| < η_reach * R0 * (v * (2 * Real.pi)) :=
    (div_lt_iff₀ (mul_pos hv Real.two_pi_pos)).1 hReach
  linarith

/-- T021/T024 contact compression in physical core-radius coordinates: with positive contact penalty
and Option-B coefficient `1/(4π)`, every stationary core radius lies strictly below `|Γ| / (2π v)`. -/
theorem contact_compresses_coreRadius_below_optionB
    {Γ v B ell strength D p a : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v)
    (hStrength : 0 < strength) (hD : 0 < D) (hp : 1 ≤ p)
    (ha : FiniteCore.dimensionlessRadius Γ v a ∈ Ioo 0 (D / 2))
    (hStat : deriv (FiniteCore.contactEnergy FiniteCore.optionB_logCoefficient B ell strength D p)
      (FiniteCore.dimensionlessRadius Γ v a) = 0) :
    a < |Γ| / (v * (2 * Real.pi)) := by
  have hy := FiniteCore.contact_stationary_lt_targetFree hStrength hD hp ha hStat
  have hAbs : 0 < |Γ| := abs_pos.mpr hΓ
  have hmul := mul_lt_mul_of_pos_right hy (div_pos hAbs hv)
  rw [← mul_div_assoc, FiniteCore.physicalRadius_eq_of_dimensionless hΓ hv] at hmul
  have hrhs : 1 / (2 * Real.pi) * (|Γ| / v) = |Γ| / (v * (2 * Real.pi)) := by ring
  rwa [hrhs] at hmul

/-- T034 physical core-radius enclosure under a uniform energy remainder `|R| ≤ δ`:
any global minimizer `a > 0` satisfies `|a - |Γ| / (2π v)| ≤ 2 √(δ / π) · |Γ| / v`. -/
theorem coreRadius_enclosure_of_uniform_remainder
    {Γ v B ell δ a : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v) (hδ : 0 ≤ δ) (ha : 0 < a)
    {R : ℝ → ℝ} (hR : ∀ z, 0 < z → |R z| ≤ δ)
    (hMin : IsMinOn (fun z => FiniteCore.normalizedEnergy FiniteCore.optionB_logCoefficient B ell z + R z)
      (Ioi 0) (FiniteCore.dimensionlessRadius Γ v a)) :
    |a - |Γ| / (v * (2 * Real.pi))| ≤ (2 * Real.sqrt (δ / Real.pi)) * |Γ| / v := by
  have hy_pos : 0 < FiniteCore.dimensionlessRadius Γ v a := by
    unfold FiniteCore.dimensionlessRadius
    have hAbs : 0 < |Γ| := abs_pos.mpr hΓ
    positivity
  have hShift := FiniteCore.targetFree_global_minimizer_shift hδ hR hy_pos hMin
  have hPhys := FiniteCore.physicalRadius_shift_of_dimensionless hΓ hv hShift
  rw [FiniteCore.physicalRadius_eq_of_dimensionless hΓ hv] at hPhys
  have hEq : 1 / (2 * Real.pi) * |Γ| / v = |Γ| / (v * (2 * Real.pi)) := by ring
  rwa [hEq] at hPhys

/-- T035 physical core-radius enclosure under a local remainder-derivative package `|R'| ≤ ε`:
any stationary radius `a` in the admissible open interval satisfies
`|a - |Γ| / (2π v)| ≤ (ε / π) · |Γ| / v`. -/
theorem coreRadius_enclosure_of_remainder_deriv
    {Γ v B ell ε aLo aHi a : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v)
    {R R' : ℝ → ℝ} (hPack : FiniteCore.AdmissibleRemainderDerivative R R' ε aLo aHi)
    (ha : FiniteCore.dimensionlessRadius Γ v a ∈ Ioo aLo aHi)
    (hStat : deriv (fun z => FiniteCore.normalizedEnergy FiniteCore.optionB_logCoefficient B ell z + R z)
      (FiniteCore.dimensionlessRadius Γ v a) = 0) :
    |a - |Γ| / (v * (2 * Real.pi))| ≤ (ε / Real.pi) * |Γ| / v := by
  have hShift := FiniteCore.admissible_remainder_deriv_implies_stationary_shift hPack ha hStat
  have hPhys := FiniteCore.physicalRadius_shift_of_dimensionless hΓ hv hShift
  rw [FiniteCore.physicalRadius_eq_of_dimensionless hΓ hv] at hPhys
  have hEq : 1 / (2 * Real.pi) * |Γ| / v = |Γ| / (v * (2 * Real.pi)) := by ring
  rwa [hEq] at hPhys

/-- Explicit separation of the T030/T031 GP/NLSE healing length `ξ = √(κ / lam)` from the
T024/T066 quantized Option-B core radius `a_* = |n| κ / v`: their ratio is
`|n| √(κ lam) / v`, so fixing `ξ` alone leaves `a_*` free (varying `v`), and fixing `a_*` alone
leaves `ξ` free (varying `lam`). -/
theorem healingLength_coreRadius_ratio_freedom {κ lam v ξ : ℝ} {n : ℤ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hv : 0 < v) (hn : n ≠ 0)
    (hξ : ξ = Real.sqrt (FiniteCore.healingLengthSq κ lam)) :
    let a := FiniteCore.stationaryRadius (2 * Real.pi * (n : ℝ) * κ)
      FiniteCore.optionB_logCoefficient v
    0 < ξ ∧
    a / ξ = |(n : ℝ)| * Real.sqrt (κ * lam) / v ∧
    (∃ v' : ℝ, 0 < v' ∧
      FiniteCore.stationaryRadius (2 * Real.pi * (n : ℝ) * κ)
        FiniteCore.optionB_logCoefficient v' ≠ a) ∧
    (∃ lam' : ℝ, 0 < lam' ∧
      Real.sqrt (FiniteCore.healingLengthSq κ lam') ≠ ξ) := by
  dsimp only
  have hξ_pos : 0 < ξ := by
    rw [hξ]
    exact Real.sqrt_pos.2 (FiniteCore.healingLengthSq_pos hκ hlam)
  have ha : FiniteCore.stationaryRadius (2 * Real.pi * (n : ℝ) * κ)
      FiniteCore.optionB_logCoefficient v = |(n : ℝ)| * κ / v :=
    quantizedCirculation_selects_t024_radius hκ hv rfl
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hratio : FiniteCore.stationaryRadius (2 * Real.pi * (n : ℝ) * κ)
      FiniteCore.optionB_logCoefficient v / ξ = |(n : ℝ)| * Real.sqrt (κ * lam) / v := by
    rw [ha, hξ, FiniteCore.healingLengthSq, Real.sqrt_div hκ.le, Real.sqrt_mul hκ.le]
    have hsk : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    have hsl : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
    field_simp [hv.ne', hsk, hsl]
    exact (Real.sq_sqrt hκ.le).symm
  refine ⟨hξ_pos, hratio, ?_, ?_⟩
  · refine ⟨2 * v, by positivity, ?_⟩
    rw [quantizedCirculation_selects_t024_radius hκ (by positivity) rfl, ha]
    intro heq
    have hpos : 0 < |(n : ℝ)| * κ / v := by positivity
    have hhalf : |(n : ℝ)| * κ / (2 * v) = (|(n : ℝ)| * κ / v) / 2 := by ring
    linarith
  · refine ⟨4 * lam, by positivity, ?_⟩
    rw [hξ, FiniteCore.healingLengthSq, FiniteCore.healingLengthSq]
    intro heq
    have hsq := congrArg (fun x => x ^ 2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hpos : 0 < κ / lam := by positivity
    have hq : κ / (4 * lam) = (κ / lam) / 4 := by ring
    linarith

/-! ### 4. Full-rank D2 / TC07 independent recovery vs. mass–speed non-identifiability -/

/-- Independent core-radius and slenderness recovery from `(E, H, v)` with known shape factor
`c_E > 0`, nonzero linking `S ≠ 0`, log coefficient `A > 0`, and profile factor `α > 0`:
determines `a_*` and `a_* / L` uniquely without measured `m_e` or `α_EM`. -/
theorem independentCoreRadius_of_energy_helicity_and_speed
    {Γ L cE S E H A α v : ℝ}
    (hΓ : 0 < Γ) (hL : 0 < L) (hcE : 0 < cE) (hS : S ≠ 0)
    (hA : 0 < A) (hα : 0 < α) (hv : 0 < v)
    (hE : E = cE * Γ ^ 2 * L) (hH : H = S * Γ ^ 2) :
    let a := profileStationaryRadius Γ A α v
    a = Real.sqrt (H / S) / v * Real.sqrt (A / (2 * α)) ∧
    slendernessRatio a L =
      (cE * H * Real.sqrt (H / S)) / (E * S * v) * Real.sqrt (A / (2 * α)) ∧
    ∀ Γ' L' : ℝ, 0 < Γ' → 0 < L' →
      E = cE * Γ' ^ 2 * L' → H = S * Γ' ^ 2 →
      profileStationaryRadius Γ' A α v = a ∧
      slendernessRatio (profileStationaryRadius Γ' A α v) L' = slendernessRatio a L := by
  dsimp only
  obtain ⟨hΓeq, hLeq, hUniq⟩ := independentCirculation_of_energy_and_helicity hΓ hL hcE hS hE hH
  have ha : profileStationaryRadius Γ A α v =
      Real.sqrt (H / S) / v * Real.sqrt (A / (2 * α)) := by
    unfold profileStationaryRadius
    rw [abs_of_pos hΓ, hΓeq]
  have hHne : H ≠ 0 := by rw [hH]; exact mul_ne_zero hS (pow_ne_zero 2 hΓ.ne')
  have hEne : E ≠ 0 := by rw [hE]; positivity
  have hSlend : slendernessRatio (profileStationaryRadius Γ A α v) L =
      (cE * H * Real.sqrt (H / S)) / (E * S * v) * Real.sqrt (A / (2 * α)) := by
    unfold slendernessRatio
    rw [ha, hLeq]
    field_simp [hcE.ne', hS, hHne, hEne, hv.ne']
  refine ⟨ha, hSlend, fun Γ' L' hΓ' hL' hE' hH' => ?_⟩
  obtain ⟨rfl, rfl⟩ := hUniq Γ' L' hΓ' hL' hE' hH'
  exact ⟨rfl, rfl⟩

/-- **Full-rank `(P, J)` length and core-radius inversion (log-exponent determinant `-1 ≠ 0`):**
From linear hydrodynamic impulse `P = c_P Γ L²` and angular hydrodynamic impulse `J = c_J Γ L³`,
the ratio `J / P` cancels `Γ` identically to determine `L = c_P J / (c_J P)` and
`Γ = c_J² P³ / (c_P³ J²)` uniquely; any prescribed slenderness `η = a_core / L > 0` then uniquely
recovers `a_core = η c_P J / (c_J P)` without energy `E` or speed `v`. -/
theorem independentLengthAndCoreRadius_of_impulse_and_angularImpulse
    {Γ L cP cJ P J η a_core : ℝ}
    (hΓ : 0 < Γ) (hL : 0 < L) (hcP : 0 < cP) (hcJ : 0 < cJ)
    (hP : P = cP * Γ * L ^ 2) (hJ : J = cJ * Γ * L ^ 3)
    (hSlend : slendernessRatio a_core L = η) :
    L = cP * J / (cJ * P) ∧
    Γ = cJ ^ 2 * P ^ 3 / (cP ^ 3 * J ^ 2) ∧
    a_core = η * cP * J / (cJ * P) ∧
    ∀ Γ' L' a' : ℝ, 0 < Γ' → 0 < L' →
      P = cP * Γ' * L' ^ 2 → J = cJ * Γ' * L' ^ 3 → slendernessRatio a' L' = η →
      L' = L ∧ Γ' = Γ ∧ a' = a_core := by
  have hPpos : 0 < P := by rw [hP]; positivity
  have hJpos : 0 < J := by rw [hJ]; positivity
  have hLeq : L = cP * J / (cJ * P) := by
    rw [hP, hJ]; field_simp [hcP.ne', hcJ.ne', hΓ.ne', hL.ne']
  have hΓeq : Γ = cJ ^ 2 * P ^ 3 / (cP ^ 3 * J ^ 2) := by
    rw [hP, hJ]; field_simp [hcP.ne', hcJ.ne', hΓ.ne', hL.ne']
  have haeq : a_core = η * cP * J / (cJ * P) := by
    have haL : a_core = η * L := (div_eq_iff hL.ne').1 hSlend
    rw [haL, hLeq]; ring
  refine ⟨hLeq, hΓeq, haeq, fun Γ' L' a' hΓ' hL' hP' hJ' hS' => ?_⟩
  have hL'eq : L' = cP * J / (cJ * P) := by
    rw [hP', hJ']; field_simp [hcP.ne', hcJ.ne', hΓ'.ne', hL'.ne']
  have hL_same : L' = L := hL'eq.trans hLeq.symm
  have hΓ'eq : Γ' = cJ ^ 2 * P ^ 3 / (cP ^ 3 * J ^ 2) := by
    rw [hP', hJ']; field_simp [hcP.ne', hcJ.ne', hΓ'.ne', hL'.ne']
  have hΓ_same : Γ' = Γ := hΓ'eq.trans hΓeq.symm
  have ha_same : a' = a_core := by
    have h1 : a' = η * L' := (div_eq_iff hL'.ne').1 hS'
    have h2 : a_core = η * L := (div_eq_iff hL.ne').1 hSlend
    rw [h1, h2, hL_same]
  exact ⟨hL_same, hΓ_same, ha_same⟩

/-- Non-identifiability of `r_c` from mass and speed alone (T007/T008 / D5 boundary):
at any fixed positive horn mass `m = massFromHorn ρ v r c` and fixed `(v, c)`, every positive
candidate radius `r' > 0` is realized identically by the compensating density `ρ' = ρ (r / r')³`. -/
theorem coreRadius_not_identifiable_from_mass_and_speed_alone
    {ρ v r c r' : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hr' : 0 < r') :
    let ρ' := ρ * (r / r') ^ 3
    0 < ρ' ∧
    massFromHorn ρ' v r' c = massFromHorn ρ v r c ∧
    (r' ≠ r → ρ' ≠ ρ) := by
  dsimp only
  have hρ'_pos : 0 < ρ * (r / r') ^ 3 := by positivity
  have hmass : massFromHorn (ρ * (r / r') ^ 3) v r' c = massFromHorn ρ v r c := by
    have hs := massFromHorn_scale (density := ρ) (v := v) (r := r) (c := c)
      (speedScale := 1) (radiusScale := r' / r) one_ne_zero (div_ne_zero hr'.ne' hr.ne')
    have hden : ρ / (1 ^ 2 * (r' / r) ^ 3) = ρ * (r / r') ^ 3 := by
      field_simp [hr.ne', hr'.ne']
    have hrad : r' / r * r = r' := by field_simp [hr.ne']
    simpa only [hden, one_mul, hrad] using hs
  refine ⟨hρ'_pos, hmass, fun hne heq => hne ?_⟩
  have hcub : (r / r') ^ 3 = 1 := by
    have : ρ * (r / r') ^ 3 = ρ * 1 := by simpa using heq
    exact mul_left_cancel₀ hρ.ne' this
  have hratio : r / r' = 1 := by
    by_contra h1
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have : (r / r') ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
      linarith
    · have : (1 : ℝ) ^ 3 < (r / r') ^ 3 := pow_lt_pow_left₀ hgt zero_le_one (by decide)
      linarith
  exact ((div_eq_one_iff_eq hr'.ne').1 hratio).symm

/-! ### 5. Calibrated circularity tautology (C2/C4), provenance guard, and SI dimensions -/

/-- **Circularity tautology of inserting Canon `Γ₀ = 2π r_c v_*` into T024:**
For ANY positive input radius `r_c > 0` and ANY positive speed `v_* > 0`, evaluating T024's
Option-B stationary radius at `Γ₀ = 2π r_c v_*` returns `r_c` identically. Thus recovering `r_c`
from `Γ₀` is an algebraic tautology, not an independent derivation of the core radius. -/
theorem calibratedT024_recovers_input_radius {r_c v_star : ℝ}
    (hr : 0 < r_c) (hv : 0 < v_star) :
    FiniteCore.stationaryRadius (2 * Real.pi * r_c * v_star)
      FiniteCore.optionB_logCoefficient v_star = r_c := by
  rw [FiniteCore.targetFree_stationaryRadius]
  have hpos : 0 < 2 * Real.pi * r_c * v_star := by
    have hPi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [abs_of_pos hpos]
  field_simp [Real.pi_ne_zero, hv.ne']

/-- Calibrated Canon core-radius factorization: `r_c = α ħ / (2 m_e c) = (α / 2) · (ħ / (m_e c))`,
exposing direct algebraic dependence on measured fine-structure constant `α` and electron mass `m_e`. -/
theorem calibratedCoreRadius_eq_half_alpha_compton {α hbar m_e c : ℝ}
    (hm : m_e ≠ 0) (hc : c ≠ 0) :
    α * hbar / (2 * m_e * c) = (α / 2) * (hbar / (m_e * c)) := by
  field_simp [hm, hc]

/-- Formal provenance guard (D0 / T033 / T067): unresolved and target-dependent core-radius routes
are distinct from verified independent provenance. -/
theorem independentCoreRadius_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified := by
  decide

open MechanicalDimension in
/-- SI dimensional consistency of independent core-radius formulas (`|Γ| / v`, `J / P`,
slenderness ratio, and dimensionless radius coordinate). -/
theorem independentCoreRadius_dimensions :
    let circulation : MechanicalDimension := lengthDimension * speed
    let hydroImpulse : MechanicalDimension := ⟨0, 4, -1⟩
    let hydroAngularImpulse : MechanicalDimension := ⟨0, 5, -1⟩
    circulation / speed = lengthDimension ∧
    hydroAngularImpulse / hydroImpulse = lengthDimension ∧
    lengthDimension / lengthDimension = dimensionless ∧
    lengthDimension * speed / circulation = dimensionless := by
  decide

end

end SST
