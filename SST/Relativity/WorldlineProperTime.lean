import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SST.Relativity.LorentzGroup
import SST.Symplectic.CanonicalPoisson
import SST.Constants.CanonV0836

/-!
# SST_T084 (Part 2): Worldline Proper Time, Strict Twin Inequality, `O(1,3)` Invariance & De Broglie Phase Cross-Check

Formalizes general-worldline proper time along `C¹` timelike curves in Minkowski spacetime,
linking `T004` (`swirlClock`), `T081`, `T082` (`actionPhaseMassShell`), and `T084` (`O(1,3)`):

1. **Worldline proper-time functional** `τ[x; t₀, t₁] = ∫_{t₀}^{t₁} swirlClock ‖x'(t)‖ c dt`:
   proves `0 ≤ τ ≤ t₁ - t₀`, exact inertial rest maximum `τ = t₁ - t₀`, and the **strict twin
   inequality** `τ < t₁ - t₀ ↔ ∃ t ∈ [t₀, t₁], x'(t) ≠ 0` on continuous subluminal curves.
2. **Exact `O(1,3)` invariance of the proper-time element** `dτ = swirlClock(‖v‖, c) dt` via the
   timelike 4-velocity norm `-u^μ u_μ = c²`.
3. **Canon Research-Track de Broglie worldline-phase cross-check (`eq:rt_action_phase_worldline_phase`):**
   proves `dΦ/dT = (P V - H)/ħ = -(E₀ / ħ) · swirlClock V c = -E₀ / (ħ γ)` while the fixed-position
   coordinate frequency is `H / ħ = γ E₀ / ħ`, strictly separating the two derivatives whenever `P ≠ 0`.
4. **Provenance guard (`T033`) and 7-component `SIDimension` audit (`T001`).**
-/

namespace SST.Relativity

open MeasureTheory Set
open SST.Symplectic
open scoped Interval

noncomputable section

/-- Proper time elapsed along a spatial worldline `x : ℝ → EulerSpace3` over `[t₀, t₁]`
using the `T004` Swirl-Clock integrand `swirlClock ‖x'(t)‖ c`. -/
def worldlineProperTime (c : ℝ) (x : ℝ → EulerSpace3) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, swirlClock ‖deriv x t‖ c

/-- **Worldline proper-time bounds, inertial maximum & strict Twin Inequality (`SST_T084` / `T004`):**
For `t₀ < t₁`, `c > 0`, and any `C¹` subluminal spatial trajectory `x : ℝ → EulerSpace3` with
continuous velocity `deriv x` satisfying `‖deriv x t‖ ≤ c` on `[t₀, t₁]`:
1. `0 ≤ τ[x; t₀, t₁] ≤ t₁ - t₀`;
2. Every stationary worldline `x(t) = x₀` attains the exact upper bound `t₁ - t₀`;
3. **Strict Twin Inequality:** `τ[x; t₀, t₁] < t₁ - t₀` if and only if `∃ t ∈ [t₀, t₁], deriv x t ≠ 0`. -/
theorem worldlineProperTime_bounds_and_strict_twin_inequality
    {c t₀ t₁ : ℝ} (hc : 0 < c) (ht : t₀ < t₁) (x₀ : EulerSpace3)
    {x : ℝ → EulerSpace3}
    (hvCont : ContinuousOn (deriv x) (Icc t₀ t₁))
    (hSub : ∀ t ∈ Icc t₀ t₁, ‖deriv x t‖ ≤ c) :
    0 ≤ worldlineProperTime c x t₀ t₁ ∧
    worldlineProperTime c x t₀ t₁ ≤ t₁ - t₀ ∧
    worldlineProperTime c (fun _ => x₀) t₀ t₁ = t₁ - t₀ ∧
    (worldlineProperTime c x t₀ t₁ < t₁ - t₀ ↔ ∃ t ∈ Icc t₀ t₁, deriv x t ≠ 0) := by
  have hClockCont : ContinuousOn (fun t => swirlClock ‖deriv x t‖ c) (Icc t₀ t₁) := by
    unfold swirlClock
    exact ContinuousOn.sqrt (continuousOn_const.sub (((hvCont.norm).div_const c).pow 2))
  have hInt : IntervalIntegrable (fun t => swirlClock ‖deriv x t‖ c) volume t₀ t₁ :=
    hClockCont.intervalIntegrable_of_Icc ht.le
  have hBnd (t : ℝ) (hmem : t ∈ Icc t₀ t₁) :
      0 ≤ swirlClock ‖deriv x t‖ c ∧ swirlClock ‖deriv x t‖ c ≤ 1 := by
    have h := swirlClock_bounds hc (norm_nonneg (deriv x t)) (hSub t hmem)
    exact ⟨h.2.1, h.2.2⟩
  have hNonneg : 0 ≤ worldlineProperTime c x t₀ t₁ :=
    intervalIntegral.integral_nonneg ht.le fun t hmem => (hBnd t hmem).1
  have hLe : worldlineProperTime c x t₀ t₁ ≤ t₁ - t₀ := by
    have h1 := intervalIntegral.integral_mono_on ht.le hInt intervalIntegrable_const
      fun t hmem => (hBnd t hmem).2
    simpa [worldlineProperTime] using h1
  have hRest : worldlineProperTime c (fun _ => x₀) t₀ t₁ = t₁ - t₀ := by
    unfold worldlineProperTime
    simp [deriv_const, swirlClock_rest]
  refine ⟨hNonneg, hLe, hRest, ?_⟩
  constructor
  · intro hLt
    by_contra hAll
    have hZero : ∀ t ∈ Icc t₀ t₁, deriv x t = 0 := by
      intro t hmem
      by_contra hne
      exact hAll ⟨t, hmem, hne⟩
    have hEq : worldlineProperTime c x t₀ t₁ = t₁ - t₀ := by
      unfold worldlineProperTime
      have hcongr : Set.EqOn (fun t => swirlClock ‖deriv x t‖ c) (fun _ => (1 : ℝ)) (uIcc t₀ t₁) := by
        intro t hmem
        rw [uIcc_of_le ht.le] at hmem
        simp [hZero t hmem, swirlClock_rest]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    linarith
  · rintro ⟨t, hmem, hne⟩
    have hPos : 0 < ‖deriv x t‖ := norm_pos_iff.mpr hne
    have hSqPos : 0 < (‖deriv x t‖ / c) ^ 2 := sq_pos_of_pos (div_pos hPos hc)
    have hRadLt : 1 - (‖deriv x t‖ / c) ^ 2 < 1 := by linarith
    have hStrictAt : swirlClock ‖deriv x t‖ c < 1 := by
      unfold swirlClock
      calc Real.sqrt (1 - (‖deriv x t‖ / c) ^ 2) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt (swirlClock_bounds hc (norm_nonneg _) (hSub t hmem)).1 hRadLt
        _ = 1 := Real.sqrt_one
    have hStrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      ht hClockCont continuousOn_const (fun s hs => (hBnd s ⟨hs.1.le, hs.2⟩).2)
      ⟨t, hmem, hStrictAt⟩
    simpa [worldlineProperTime] using hStrict

/-- **Exact `O(1,3)` invariance of the proper-time differential element (`SST_T084`):**
For any subluminal velocity `v` (`‖v‖ < c`) and any Lorentz transformation `Λ ∈ O(1,3)`,
the Minkowski quadratic invariant of `Λ · ![c, v₀, v₁, v₂]` equals `-(c * swirlClock ‖v‖ c)²`. -/
theorem properTimeElement_lorentz_invariant
    {c : ℝ} (hc : 0 < c) {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ c ^ 2)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    let u : MinkowskiSpace := ![c, v 0, v 1, v 2]
    let speed : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2);
    -minkowskiInner (Λ.mulVec u) (Λ.mulVec u) = (c * swirlClock speed c) ^ 2 := by
  intro u speed
  have hP := (lorentzGroup_closure_inverse_and_orthochronous 1 1 Λ 1).1.mp hΛ
  rw [hP]
  have hSpeedSq : speed ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hRad : 0 ≤ 1 - (speed / c) ^ 2 := by
    rw [div_pow, hSpeedSq, sub_nonneg, div_le_one (sq_pos_of_pos hc)]
    exact hv
  have hClockSq : swirlClock speed c ^ 2 = 1 - (speed / c) ^ 2 := Real.sq_sqrt hRad
  rw [mul_pow, hClockSq]
  unfold minkowskiInner u
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [div_pow, hSpeedSq]
  field_simp [hc.ne']
  ring

/-- De Broglie plane-wave worldline phase rate `dΦ/dT = (P V - H) / ħ` (`eq:rt_action_phase_worldline_phase`). -/
def worldlinePhaseRate (hbar P H V : ℝ) : ℝ :=
  (P * V - H) / hbar

/-- **Canon de Broglie worldline-phase vs. coordinate-frequency separation (`eq:rt_action_phase_worldline_phase`, `T082`/`T084`):**
Along a mass-shell carrier `H = √(P² c² + E₀²)` moving at `V = P c² / H` (`c, E₀, ħ > 0`):
1. `worldlinePhaseRate ħ P H V = -(E₀ / ħ) · swirlClock V c = -E₀ / (ħ · γ(V/c))`;
2. The fixed-position coordinate frequency is `H / ħ = (E₀ / ħ) · γ(V/c)`;
3. Whenever `P ≠ 0`, `|worldlinePhaseRate ħ P H V| < H / ħ` (strictly separating worldline clock
   slowing `1/γ` from coordinate energy blueshift `γ`). -/
theorem deBroglie_worldlinePhase_and_clock_bridge
    {c P E₀ hbar : ℝ} (hc : 0 < c) (hE₀ : 0 < E₀) (hħ : 0 < hbar) :
    let H := actionPhaseMassShell c P E₀
    let V := P * c ^ 2 / H
    worldlinePhaseRate hbar P H V = -(E₀ / hbar) * swirlClock V c ∧
    H / hbar = (E₀ / hbar) * lorentzGamma (V / c) ∧
    (P ≠ 0 → |worldlinePhaseRate hbar P H V| < H / hbar) := by
  intro H V
  have hMS := actionPhaseMassShell_hamilton_clock_and_fixedMomentum_guard
    (c := c) (P := P) (I := (0 : ℝ)) (Ω₀ := 0) (E₀ := fun _ => E₀)
    hc hE₀ (hasDerivAt_const (0 : ℝ) E₀)
  have hHpos : 0 < H := hMS.1
  have hClock : swirlClock V c = E₀ / H := hMS.2.2.2.1
  have hGamma : lorentzGamma (V / c) = H / E₀ := hMS.2.2.2.2.1
  have hHsq : H ^ 2 = P ^ 2 * c ^ 2 + E₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hRate : worldlinePhaseRate hbar P H V = -(E₀ / hbar) * swirlClock V c := by
    rw [hClock]
    unfold worldlinePhaseRate
    dsimp only [V]
    field_simp [hħ.ne', hHpos.ne']
    nlinarith [hHsq]
  have hFreq : H / hbar = (E₀ / hbar) * lorentzGamma (V / c) := by
    rw [hGamma]; field_simp [hħ.ne', hE₀.ne']
  refine ⟨hRate, hFreq, ?_⟩
  intro hP
  rw [hRate, hClock, abs_mul, abs_neg, abs_of_pos (div_pos hE₀ hħ), abs_of_pos (div_pos hE₀ hHpos)]
  have hE0ltH : E₀ < H := by
    have hsq : E₀ ^ 2 < H ^ 2 := by nlinarith [hHsq, sq_pos_of_ne_zero hP, sq_pos_of_pos hc]
    exact (sq_lt_sq₀ hE₀.le hHpos.le).mp hsq
  have hRatioLt : E₀ / H < 1 := (div_lt_one hHpos).mpr hE0ltH
  have h1 : E₀ / hbar * (E₀ / H) < E₀ / hbar := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hRatioLt (div_pos hE₀ hħ)
  have h2 : E₀ / hbar < H / hbar := div_lt_div_of_pos_right hE0ltH hħ
  linarith

/-- Provenance guard (`T033`): operational Lorentz kinematics and monometricity remain conditional
on deriving a universal infrared cone speed `c` from substrate dynamics. -/
theorem relativityLorentz_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for 4-velocity, radar coordinates, proper time,
and de Broglie worldline phase rate. -/
theorem relativityLorentz_si_dimensions :
    let dLen : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let dTime : SIDimension := ⟨⟨0, 0, 1⟩, 0, 0, 0, 0⟩
    let dVel : SIDimension := dLen / dTime
    let dEnergy : SIDimension := ⟨⟨1, 2, -2⟩, 0, 0, 0, 0⟩
    dVel = CanonV0836.dimensionOf .lightSpeed ∧
    dVel * dTime = dLen ∧
    dLen / dTime = dVel ∧
    dEnergy / CanonV0836.dimensionOf .reducedPlanck = CanonV0836.dimensionOf .comptonFrequency := by
  decide

end
end SST.Relativity
