import SST.FiniteCore.BiotSavartAsymptotics

namespace SST.FiniteCore

open Filter Set
open scoped Topology

noncomputable section

/-- Option B / continuum exterior log coefficient justified asymptotically by T023. -/
def optionB_logCoefficient : ℝ := 1 / (4 * Real.pi)

theorem optionB_logCoefficient_pos : 0 < optionB_logCoefficient := by
  unfold optionB_logCoefficient
  positivity

private theorem normalizedEnergy_eq_unit_radiusEnergy (A B ell : ℝ) :
    normalizedEnergy A B ell = radiusEnergy 1 1 1 A (B + A * Real.log ell) 1 := by
  funext y
  unfold normalizedEnergy radiusEnergy
  simp only [Real.log_one]
  ring

private theorem stationaryRadius_unit (A : ℝ) :
    stationaryRadius 1 A 1 = Real.sqrt (A / Real.pi) := by
  unfold stationaryRadius
  simp

/-- In the contact-free T019/T020 normalized model, the unique positive stationary
point of `normalizedEnergy A B ell` is `√(A / π)`. -/
theorem normalizedEnergy_stationary {A B ell : ℝ} (hA : 0 < A) {y : ℝ} (hy : 0 < y) :
    deriv (normalizedEnergy A B ell) y = 0 ↔ y = Real.sqrt (A / Real.pi) := by
  rw [normalizedEnergy_eq_unit_radiusEnergy, ← stationaryRadius_unit A]
  exact stationaryRadius_unique zero_lt_one zero_lt_one one_ne_zero hA zero_lt_one hy

/-- `√(A / π)` is also the unique global minimizer of `normalizedEnergy A B ell` on `(0, ∞)`. -/
theorem normalizedEnergy_global_minimum {A B ell : ℝ} (hA : 0 < A) :
    let y := Real.sqrt (A / Real.pi)
    0 < y ∧ IsMinOn (normalizedEnergy A B ell) (Ioi 0) y ∧
      ∀ z : ℝ, 0 < z → IsMinOn (normalizedEnergy A B ell) (Ioi 0) z → z = y := by
  dsimp only
  rw [normalizedEnergy_eq_unit_radiusEnergy, ← stationaryRadius_unit A]
  exact stationaryRadius_global_minimum zero_lt_one zero_lt_one one_ne_zero hA zero_lt_one

/-- Specializing `A` to the Option B / T023 continuum coefficient `1/(4π)` yields
the target-free dimensionless stationary radius `1/(2π)`. -/
theorem targetFree_dimensionless_stationary :
    Real.sqrt (optionB_logCoefficient / Real.pi) = 1 / (2 * Real.pi) := by
  unfold optionB_logCoefficient
  have hEq : 1 / (4 * Real.pi) / Real.pi = (1 / (2 * Real.pi)) ^ 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hEq, Real.sqrt_sq (by positivity)]

/-- T024 in normalized coordinates: at `A = 1/(4π)` with no contact term, `1/(2π)`
is the unique positive stationary point and unique global minimizer on `(0, ∞)`. -/
theorem normalizedEnergy_targetFree_unique (B ell : ℝ) :
    let y := 1 / (2 * Real.pi)
    0 < y ∧ deriv (normalizedEnergy optionB_logCoefficient B ell) y = 0 ∧
      IsMinOn (normalizedEnergy optionB_logCoefficient B ell) (Ioi 0) y ∧
      ∀ z : ℝ, 0 < z →
        (deriv (normalizedEnergy optionB_logCoefficient B ell) z = 0 ∨
          IsMinOn (normalizedEnergy optionB_logCoefficient B ell) (Ioi 0) z) → z = y := by
  dsimp only
  have ⟨hPos, hMin, hUniqMin⟩ :=
    normalizedEnergy_global_minimum (B := B) (ell := ell) optionB_logCoefficient_pos
  rw [targetFree_dimensionless_stationary] at hPos hMin hUniqMin
  have hDeriv : deriv (normalizedEnergy optionB_logCoefficient B ell) (1 / (2 * Real.pi)) = 0 := by
    rw [normalizedEnergy_stationary optionB_logCoefficient_pos hPos,
      targetFree_dimensionless_stationary]
  refine ⟨hPos, hDeriv, hMin, fun z hz hOr => ?_⟩
  rcases hOr with hStat | hMinZ
  · rw [normalizedEnergy_stationary optionB_logCoefficient_pos hz,
      targetFree_dimensionless_stationary] at hStat
    exact hStat
  · exact hUniqMin z hz hMinZ

/-- In the contact-free Option B model, the dimensionless stationary radius equals
`1/(2π)` for any nonzero circulation `Γ` and positive core speed `v`, with no
electron-mass or reference-radius input. -/
theorem dimensionlessRadius_targetFree {Γ v : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v) :
    dimensionlessRadius Γ v (stationaryRadius Γ optionB_logCoefficient v) = 1 / (2 * Real.pi) := by
  rw [dimensionlessRadius_stationaryRadius hΓ hv, targetFree_dimensionless_stationary]

/-- If the model uses the leading logarithmic coefficient of the cutoff
Biot–Savart energy, T023 fixes it and thereby fixes the normalized T020 radius. -/
theorem dimensionlessRadius_targetFree_of_BiotSavart {L : ℝ} {K : NNReal} (G : BSFilament L K)
    {κ h d A Γ v : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hhL : h ≤ L / 2) (hd : 0 < d)
    (hK : (K : ℝ) * h ≤ 1 / 2) (hSep : G.Separated h d)
    (hA : Tendsto (fun a => G.normalizedEnergy (κ * a) / Real.log (L / a)) (𝓝[>] 0) (𝓝 A))
    (hΓ : Γ ≠ 0) (hv : 0 < v) :
    dimensionlessRadius Γ v (stationaryRadius Γ A v) = 1 / (2 * Real.pi) := by
  have hCoeff : A = optionB_logCoefficient :=
    tendsto_nhds_unique hA (G.normalizedEnergy_log_coefficient hκ hh hhL hd hK hSep)
  rw [hCoeff]
  exact dimensionlessRadius_targetFree hΓ hv

/-- Dimensional form of the Option B stationary radius. Obtaining an absolute
radius still requires independent provenance for `Γ` and `v`. -/
theorem targetFree_stationaryRadius (Γ v : ℝ) :
    stationaryRadius Γ optionB_logCoefficient v = |Γ| / (v * (2 * Real.pi)) := by
  unfold stationaryRadius
  rw [targetFree_dimensionless_stationary]
  ring

/-- Link to T021: with positive contact strength and `A = 1/(4π)`, every stationary
normalized radius lies strictly below the contact-free value `1/(2π)`. -/
theorem contact_stationary_lt_targetFree {B ell strength D p y : ℝ}
    (hStrength : 0 < strength) (hD : 0 < D) (hp : 1 ≤ p)
    (hy : y ∈ Ioo 0 (D / 2))
    (hStationary : deriv (contactEnergy optionB_logCoefficient B ell strength D p) y = 0) :
    y < 1 / (2 * Real.pi) := by
  rw [← targetFree_dimensionless_stationary]
  exact contactEnergy_stationary_lt_contactFree optionB_logCoefficient_pos hStrength hD hp hy
    hStationary

/-- Link to T020 closed cutoff: on `(0, R]`, the contact-free Option B normalized
energy has unique minimizer `min (1/(2π)) R`. -/
theorem targetFree_min_Ioc {B ell R : ℝ} (hR : 0 < R) :
    let m := min (1 / (2 * Real.pi)) R
    m ∈ Ioc 0 R ∧ IsMinOn (normalizedEnergy optionB_logCoefficient B ell) (Ioc 0 R) m ∧
      ∀ y ∈ Ioc 0 R, IsMinOn (normalizedEnergy optionB_logCoefficient B ell) (Ioc 0 R) y → y = m := by
  dsimp only
  have h := radiusEnergy_existsUnique_min_Ioc (ρ := 1) (Γ := 1) (L := 1)
    (A := optionB_logCoefficient) (B := B + optionB_logCoefficient * Real.log ell) (v := 1)
    zero_lt_one zero_lt_one one_ne_zero optionB_logCoefficient_pos zero_lt_one hR
  rw [← normalizedEnergy_eq_unit_radiusEnergy, stationaryRadius_unit,
    targetFree_dimensionless_stationary] at h
  exact h

/-- Link to T020 open cutoff: on `(0, R)`, the contact-free Option B normalized
energy attains a minimum if and only if `1/(2π) < R`. -/
theorem targetFree_min_Ioo_iff (B ell R : ℝ) :
    (∃ y ∈ Ioo 0 R, IsMinOn (normalizedEnergy optionB_logCoefficient B ell) (Ioo 0 R) y) ↔
      1 / (2 * Real.pi) < R := by
  have h := radiusEnergy_min_Ioo_iff (ρ := 1) (Γ := 1) (L := 1)
    (A := optionB_logCoefficient) (B := B + optionB_logCoefficient * Real.log ell) (v := 1) (R := R)
    zero_lt_one zero_lt_one one_ne_zero optionB_logCoefficient_pos zero_lt_one
  rw [← normalizedEnergy_eq_unit_radiusEnergy, stationaryRadius_unit,
    targetFree_dimensionless_stationary] at h
  exact h

/-- Link to T022 shift-free contact barrier: anchoring at `1/(2π)` preserves the
contact-free minimum on `(0, D/2)` whenever `1/(2π) < D/2`. -/
theorem shiftFree_preserves_targetFree {B ell D p strength : ℝ}
    (hp : 1 ≤ p) (hStrength : 0 ≤ strength) (hGap : 1 / (2 * Real.pi) < D / 2) :
    let y := 1 / (2 * Real.pi)
    IsMinOn (fun z => normalizedEnergy optionB_logCoefficient B ell z +
      strength * shiftFree (contactBarrier D p) y z) (Ioo 0 (D / 2)) y := by
  dsimp only
  have ⟨hPos, _, hMin, _⟩ := normalizedEnergy_targetFree_unique B ell
  have hD : 0 < D := by linarith
  have hAnchor : 1 / (2 * Real.pi) ∈ Ioo 0 (D / 2) := ⟨hPos, hGap⟩
  exact shiftFree_add_preserves_minimum (hMin.on_subset fun _ hz => hz.1)
    (contactBarrier_convexOn hD hp) hAnchor (hasDerivAt_contactBarrier hAnchor).differentiableAt
    hStrength

/-- Derivative of the normalized contact-free energy on the positive axis. -/
theorem normalizedEnergy_hasDerivAt (A B ell : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (normalizedEnergy A B ell) (-A / y + Real.pi * y) y := by
  have hLog := ((hasDerivAt_const y (Real.log ell)).sub (Real.hasDerivAt_log hy.ne')).const_mul A
  have hCore := ((hasDerivAt_id' y).pow 2).const_mul (Real.pi / 2)
  convert (hLog.add_const B).add hCore using 1
  all_goals first | rfl | ring

/-- Pointwise stationary-shift: only `HasDerivAt` and `|G' y| ≤ ε` at the stationary
point are required (the global T024 form is a corollary). -/
theorem stationary_shift_of_remainder_at {A B ell ε : ℝ} (hA : 0 < A)
    {G G' : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hG : HasDerivAt G (G' y) y) (hε : |G' y| ≤ ε)
    (hStat : deriv (fun z => normalizedEnergy A B ell z + G z) y = 0) :
    |y - Real.sqrt (A / Real.pi)| ≤ ε / Real.pi := by
  set y0 := Real.sqrt (A / Real.pi) with hy0def
  have hy0pos : 0 < y0 := Real.sqrt_pos.2 (div_pos hA Real.pi_pos)
  have hy0sq : y0 ^ 2 = A / Real.pi := Real.sq_sqrt (div_pos hA Real.pi_pos).le
  have hA' : A = Real.pi * y0 ^ 2 := by
    rw [hy0sq]
    field_simp
  have hF := (normalizedEnergy_hasDerivAt A B ell hy).add hG
  have hStat' : deriv (normalizedEnergy A B ell + G) y = 0 := hStat
  rw [hF.deriv] at hStat'
  have hSlope : -A / y + Real.pi * y = -G' y := by linarith
  have hkey : (y - y0) * (Real.pi + A / (y * y0)) = -G' y := by
    rw [← hSlope, hA']
    field_simp
    ring
  have hNonneg : 0 ≤ A / (y * y0) := div_nonneg hA.le (mul_pos hy hy0pos).le
  have hmain : Real.pi * |y - y0| ≤ |G' y| := by
    calc Real.pi * |y - y0| ≤ |y - y0| * (Real.pi + A / (y * y0)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |(y - y0) * (Real.pi + A / (y * y0))| := by
          rw [abs_mul, abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi + A / (y * y0))]
      _ = |G' y| := by rw [hkey, abs_neg]
  rw [le_div_iff₀ Real.pi_pos]
  linarith [hmain, hε]

/-- Stationary-point sensitivity for the normalized energy plus a remainder `G`.
If `G` has derivative `G'` on `(0, ∞)` bounded by `ε`, every stationary point of
`normalizedEnergy A B ell + G` lies within `ε / π` of `√(A/π)`. -/
theorem stationary_shift_of_remainder {A B ell ε : ℝ} (hA : 0 < A)
    {G G' : ℝ → ℝ} (hG : ∀ z, 0 < z → HasDerivAt G (G' z) z)
    (hε : ∀ z, 0 < z → |G' z| ≤ ε) {y : ℝ} (hy : 0 < y)
    (hStat : deriv (fun z => normalizedEnergy A B ell z + G z) y = 0) :
    |y - Real.sqrt (A / Real.pi)| ≤ ε / Real.pi :=
  stationary_shift_of_remainder_at hA hy (hG y hy) (hε y hy) hStat

/-- Pointwise Option B specialization of the stationary-shift bound. -/
theorem targetFree_continuum_shift_at {B ell ε : ℝ}
    {G G' : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hG : HasDerivAt G (G' y) y) (hε : |G' y| ≤ ε)
    (hStat : deriv (fun z => normalizedEnergy optionB_logCoefficient B ell z + G z) y = 0) :
    |y - 1 / (2 * Real.pi)| ≤ ε / Real.pi := by
  have h := stationary_shift_of_remainder_at optionB_logCoefficient_pos hy hG hε hStat
  rwa [targetFree_dimensionless_stationary] at h

/-- The target-free specialization: with the Option B coefficient `A = 1/(4π)`, any
stationary point of the continuum-remainder energy lies within `ε/π` of `1/(2π)`. -/
theorem targetFree_continuum_shift {B ell ε : ℝ}
    {G G' : ℝ → ℝ} (hG : ∀ z, 0 < z → HasDerivAt G (G' z) z)
    (hε : ∀ z, 0 < z → |G' z| ≤ ε) {y : ℝ} (hy : 0 < y)
    (hStat : deriv (fun z => normalizedEnergy optionB_logCoefficient B ell z + G z) y = 0) :
    |y - 1 / (2 * Real.pi)| ≤ ε / Real.pi :=
  targetFree_continuum_shift_at hy (hG y hy) (hε y hy) hStat

/-- Sanity check of the sensitivity lemma with a zero remainder: the stationary point of
the bare normalized energy is exactly `√(A/π)`. -/
theorem stationary_shift_zero_remainder {A B ell : ℝ} (hA : 0 < A) {y : ℝ} (hy : 0 < y)
    (hStat : deriv (fun z => normalizedEnergy A B ell z + (fun _ => (0 : ℝ)) z) y = 0) :
    y = Real.sqrt (A / Real.pi) := by
  have h := stationary_shift_of_remainder (ε := 0) (G := fun _ => 0) (G' := fun _ => 0) hA
    (fun z _ => hasDerivAt_const z 0) (fun z _ => by simp) hy hStat
  have h0 : |y - Real.sqrt (A / Real.pi)| ≤ 0 := by simpa using h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- Normalized T020 quadratic energy gap: away from `√(A/π)` the contact-free energy
rises at least by `(π/2)(y - y₀)²`. -/
theorem normalizedEnergy_quadratic_gap {A B ell y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    let y0 := Real.sqrt (A / Real.pi)
    Real.pi / 2 * (y - y0) ^ 2 ≤
      normalizedEnergy A B ell y - normalizedEnergy A B ell y0 := by
  dsimp only
  have h := stationaryRadius_quadratic_gap (ρ := 1) (Γ := 1) (L := 1)
    (A := A) (B := B + A * Real.log ell) (v := 1) (a := y)
    zero_lt_one zero_lt_one one_ne_zero hA zero_lt_one hy
  simpa [normalizedEnergy_eq_unit_radiusEnergy, stationaryRadius_unit] using h

/-- T034: if `|R| ≤ δ` uniformly on `(0, ∞)` and `y` is a global minimizer of
`normalizedEnergy + R`, then `|y - √(A/π)| ≤ 2 √(δ/π)`. Uses only the T020 quadratic
gap and the absolute remainder bound; it does not require differentiability of `R`. -/
theorem global_minimizer_shift_of_uniform_remainder {A B ell δ : ℝ} (hA : 0 < A)
    (hδ : 0 ≤ δ) {R : ℝ → ℝ} (hR : ∀ z, 0 < z → |R z| ≤ δ) {y : ℝ} (hy : 0 < y)
    (hMin : IsMinOn (fun z => normalizedEnergy A B ell z + R z) (Ioi 0) y) :
    |y - Real.sqrt (A / Real.pi)| ≤ 2 * Real.sqrt (δ / Real.pi) := by
  set y0 := Real.sqrt (A / Real.pi) with hy0def
  have hy0pos : 0 < y0 := Real.sqrt_pos.2 (div_pos hA Real.pi_pos)
  have hGap := normalizedEnergy_quadratic_gap (A := A) (B := B) (ell := ell) (y := y) hA hy
  have hCompare : normalizedEnergy A B ell y + R y ≤ normalizedEnergy A B ell y0 + R y0 :=
    hMin (mem_Ioi.2 hy0pos)
  have hEnergy : normalizedEnergy A B ell y - normalizedEnergy A B ell y0 ≤ R y0 - R y := by
    linarith
  have hAbs : R y0 - R y ≤ 2 * δ := by
    have h1 := (abs_le.1 (hR y0 hy0pos)).2
    have h2 := (abs_le.1 (hR y hy)).1
    linarith
  have hQuad : Real.pi / 2 * (y - y0) ^ 2 ≤ 2 * δ :=
    le_trans hGap (le_trans hEnergy hAbs)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hSq : (y - y0) ^ 2 ≤ 4 * δ / Real.pi := by
    have hmul : (y - y0) ^ 2 * Real.pi ≤ 4 * δ := by nlinarith
    exact (le_div_iff₀ hπ).2 hmul
  have hnn : 0 ≤ δ / Real.pi := div_nonneg hδ hπ.le
  have hAbsSq : |y - y0| ^ 2 ≤ (2 * Real.sqrt (δ / Real.pi)) ^ 2 := by
    calc |y - y0| ^ 2 = (y - y0) ^ 2 := sq_abs _
      _ ≤ 4 * δ / Real.pi := hSq
      _ = (2 * Real.sqrt (δ / Real.pi)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnn, ← mul_div_assoc]; ring
  exact (abs_le_of_sq_le_sq' hAbsSq (by positivity)).2

/-- Target-free specialization of T034: with `A = 1/(4π)`, every global minimizer of
the continuum energy with uniform remainder bound `δ` lies within `2 √(δ/π)` of `1/(2π)`. -/
theorem targetFree_global_minimizer_shift {B ell δ : ℝ} (hδ : 0 ≤ δ) {R : ℝ → ℝ}
    (hR : ∀ z, 0 < z → |R z| ≤ δ) {y : ℝ} (hy : 0 < y)
    (hMin : IsMinOn (fun z => normalizedEnergy optionB_logCoefficient B ell z + R z)
      (Ioi 0) y) :
    |y - 1 / (2 * Real.pi)| ≤ 2 * Real.sqrt (δ / Real.pi) := by
  have h := global_minimizer_shift_of_uniform_remainder optionB_logCoefficient_pos hδ hR hy hMin
  rwa [targetFree_dimensionless_stationary] at h

/-- Zero-remainder sanity check for T034: the unique global minimizer is exactly `√(A/π)`. -/
theorem global_minimizer_shift_zero_remainder {A B ell : ℝ} (hA : 0 < A) {y : ℝ} (hy : 0 < y)
    (hMin : IsMinOn (normalizedEnergy A B ell) (Ioi 0) y) :
    y = Real.sqrt (A / Real.pi) := by
  have hLift : IsMinOn (fun z => normalizedEnergy A B ell z + (0 : ℝ)) (Ioi 0) y := by
    simpa using hMin
  have h := global_minimizer_shift_of_uniform_remainder (δ := 0) (R := fun _ => (0 : ℝ)) hA
    le_rfl (fun _ _ => by simp) hy hLift
  have : |y - Real.sqrt (A / Real.pi)| ≤ 0 := by simpa using h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- Core oscillation comparison: if `R y₀ - R y ≤ ω` and `y` is a minimizer of
`normalizedEnergy + R` on a set containing both points, then
`|y - y₀| ≤ √(2ω/π)`. -/
theorem global_minimizer_shift_of_remainder_oscillation {A B ell ω : ℝ} (hA : 0 < A)
    (hω : 0 ≤ ω) {R : ℝ → ℝ} {S : Set ℝ} {y : ℝ}
    (hy0 : Real.sqrt (A / Real.pi) ∈ S) (_hyS : y ∈ S) (hy : 0 < y)
    (hOsc : R (Real.sqrt (A / Real.pi)) - R y ≤ ω)
    (hMin : IsMinOn (fun z => normalizedEnergy A B ell z + R z) S y) :
    |y - Real.sqrt (A / Real.pi)| ≤ Real.sqrt (2 * ω / Real.pi) := by
  set y0 := Real.sqrt (A / Real.pi) with hy0def
  have hGap := normalizedEnergy_quadratic_gap (A := A) (B := B) (ell := ell) (y := y) hA hy
  have hCompare : normalizedEnergy A B ell y + R y ≤ normalizedEnergy A B ell y0 + R y0 :=
    hMin hy0
  have hEnergy : normalizedEnergy A B ell y - normalizedEnergy A B ell y0 ≤ R y0 - R y := by
    linarith
  have hQuad : Real.pi / 2 * (y - y0) ^ 2 ≤ ω :=
    le_trans hGap (le_trans hEnergy hOsc)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hSq : (y - y0) ^ 2 ≤ 2 * ω / Real.pi := by
    have hmul : (y - y0) ^ 2 * Real.pi ≤ 2 * ω := by nlinarith
    exact (le_div_iff₀ hπ).2 hmul
  have hnn : 0 ≤ 2 * ω / Real.pi := div_nonneg (by positivity) hπ.le
  have hAbsSq : |y - y0| ^ 2 ≤ (Real.sqrt (2 * ω / Real.pi)) ^ 2 := by
    calc |y - y0| ^ 2 = (y - y0) ^ 2 := sq_abs _
      _ ≤ 2 * ω / Real.pi := hSq
      _ = (Real.sqrt (2 * ω / Real.pi)) ^ 2 := (Real.sq_sqrt hnn).symm
  exact (abs_le_of_sq_le_sq' hAbsSq (by positivity)).2

/-- Uniform absolute remainder on a common admissible set `S` containing both the
contact-free root and the perturbed minimizer. -/
theorem global_minimizer_shift_on_admissible_set {A B ell δ : ℝ} (hA : 0 < A)
    (hδ : 0 ≤ δ) {R : ℝ → ℝ} {S : Set ℝ} {y : ℝ}
    (hy0 : Real.sqrt (A / Real.pi) ∈ S) (hyS : y ∈ S) (hy : 0 < y)
    (hR : ∀ z ∈ S, |R z| ≤ δ)
    (hMin : IsMinOn (fun z => normalizedEnergy A B ell z + R z) S y) :
    |y - Real.sqrt (A / Real.pi)| ≤ 2 * Real.sqrt (δ / Real.pi) := by
  set y0 := Real.sqrt (A / Real.pi)
  have hOsc : R y0 - R y ≤ 2 * δ := by
    have h1 := (abs_le.1 (hR y0 hy0)).2
    have h2 := (abs_le.1 (hR y hyS)).1
    linarith
  have h := global_minimizer_shift_of_remainder_oscillation hA (by positivity) hy0 hyS hy hOsc hMin
  have hnn : 0 ≤ δ / Real.pi := div_nonneg hδ Real.pi_pos.le
  have hEq : Real.sqrt (2 * (2 * δ) / Real.pi) = 2 * Real.sqrt (δ / Real.pi) := by
    have h4 : (0 : ℝ) ≤ 4 := by positivity
    calc Real.sqrt (2 * (2 * δ) / Real.pi)
        = Real.sqrt (4 * (δ / Real.pi)) := by ring_nf
      _ = Real.sqrt 4 * Real.sqrt (δ / Real.pi) := Real.sqrt_mul h4 _
      _ = 2 * Real.sqrt (δ / Real.pi) := by
          congr 1
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rwa [hEq] at h

/-- Target-free specialization of the oscillation minimizer bound. -/
theorem targetFree_global_minimizer_shift_of_oscillation {B ell ω : ℝ} (hω : 0 ≤ ω)
    {R : ℝ → ℝ} {S : Set ℝ} {y : ℝ}
    (hy0 : (1 / (2 * Real.pi) : ℝ) ∈ S) (hyS : y ∈ S) (hy : 0 < y)
    (hOsc : R (1 / (2 * Real.pi)) - R y ≤ ω)
    (hMin : IsMinOn (fun z => normalizedEnergy optionB_logCoefficient B ell z + R z) S y) :
    |y - 1 / (2 * Real.pi)| ≤ Real.sqrt (2 * ω / Real.pi) := by
  have hy0' : Real.sqrt (optionB_logCoefficient / Real.pi) ∈ S := by
    rwa [targetFree_dimensionless_stationary]
  have hOsc' : R (Real.sqrt (optionB_logCoefficient / Real.pi)) - R y ≤ ω := by
    rwa [targetFree_dimensionless_stationary]
  have h := global_minimizer_shift_of_remainder_oscillation optionB_logCoefficient_pos hω
    hy0' hyS hy hOsc' hMin
  rwa [targetFree_dimensionless_stationary] at h

/-- Physical radius recovered from the dimensionless coordinate: `a = y |Γ| / v`. -/
theorem physicalRadius_of_dimensionless {Γ v y : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v) :
    dimensionlessRadius Γ v (y * |Γ| / v) = y := by
  unfold dimensionlessRadius
  field_simp [abs_ne_zero.mpr hΓ, hv.ne']

/-- Converse pullback: dimensionless radius recovers the physical trial radius. -/
theorem physicalRadius_eq_of_dimensionless {Γ v a : ℝ} (hΓ : Γ ≠ 0) (hv : 0 < v) :
    dimensionlessRadius Γ v a * |Γ| / v = a := by
  unfold dimensionlessRadius
  field_simp [abs_ne_zero.mpr hΓ, hv.ne']

/-- Displacement in physical radius controlled by dimensionless displacement. -/
theorem physicalRadius_shift_of_dimensionless {Γ v y y0 : ℝ} (_hΓ : Γ ≠ 0) (hv : 0 < v)
    {η : ℝ} (hη : |y - y0| ≤ η) :
    |y * |Γ| / v - y0 * |Γ| / v| ≤ η * |Γ| / v := by
  have hfac : 0 ≤ |Γ| / v := div_nonneg (abs_nonneg _) hv.le
  have hEq : y * |Γ| / v - y0 * |Γ| / v = (y - y0) * (|Γ| / v) := by ring
  calc |y * |Γ| / v - y0 * |Γ| / v|
      = |(y - y0) * (|Γ| / v)| := by rw [hEq]
    _ = |y - y0| * (|Γ| / v) := by rw [abs_mul, abs_of_nonneg hfac]
    _ ≤ η * (|Γ| / v) := mul_le_mul_of_nonneg_right hη hfac
    _ = η * |Γ| / v := by ring

end
end SST.FiniteCore
