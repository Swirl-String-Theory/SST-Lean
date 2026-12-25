import SST.FiniteCore.BiotSavartKineticEnergy
import SST.FiniteCore.TwistClosure.AffineTwistEnergy
import SST.FiniteCore.TwistClosure.IntegerTwistSector

/-!
# RC10 P3: Whole-Space Biot–Savart Affine Twist Energy Bridge (`T015` / `T046` / `T053` / `T056`)

Connects Story P3 (`story03_winding_energy_comparison.plan.md`) directly to:
- **T015** (`SST.FiniteCore.BiotSavartKineticEnergy`, `BiotSavartVelocity`):
  `L²` integrability and linearity of `biotSavartVelocity`;
- **T046** (`AffineTwistEnergy`): exact quadratic expansion of kinetic energy for
  an affine vorticity family `ω_m = ω₀ + m • ω₁`;
- **T053** (`IntegerTwistSector`): unique integer twist-sector minimizer when the
  quadratic coefficient `kineticEnergy ω₁` is strictly positive;
- **T056**: explicit separation between the topological zero-linking sector `m = pq`
  and the continuous/integer energy minimizer `m*`.

Candidate registry proposal only (no `SST_T…` ID allocated here).
-/

namespace SST.Verification.WindingEnergyBridge

open FiniteCore MeasureTheory
open scoped InnerProductSpace

noncomputable section

local notation "E" => EulerSpace3

/-- Cross-energy pairing `c₁(ω₀, ω₁) = ∫ ⟨v(ω₀), v(ω₁)⟩ dx`. -/
def biotSavartCrossEnergy (ω₀ ω₁ : E → E) : ℝ :=
  ∫ x, ⟪biotSavartVelocity ω₀ x, biotSavartVelocity ω₁ x⟫_ℝ

/-- `L¹` integrability of the Biot–Savart velocity cross-energy density from `T015` `L²` bounds
via the elementary Cauchy–Schwarz / AM–GM bound `|⟨u, w⟩| ≤ (‖u‖² + ‖w‖²)/2`. -/
theorem integrable_biotSavartCrossEnergy {ω₀ ω₁ : E → E}
    (h0c : Continuous ω₀) (h0s : HasCompactSupport ω₀)
    (h1c : Continuous ω₁) (h1s : HasCompactSupport ω₁) :
    Integrable (fun x => ⟪biotSavartVelocity ω₀ x, biotSavartVelocity ω₁ x⟫_ℝ) := by
  have hint0 := integrable_kineticEnergy_density h0c h0s
  have hint1 := integrable_kineticEnergy_density h1c h1s
  have hcont : Continuous (fun x => ⟪biotSavartVelocity ω₀ x, biotSavartVelocity ω₁ x⟫_ℝ) :=
    (biotSavartVelocity_continuous h0c h0s).inner (biotSavartVelocity_continuous h1c h1s)
  refine ((hint0.add hint1).div_const 2).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (biotSavartVelocity ω₀ x) (biotSavartVelocity ω₁ x)
  have ham : ‖biotSavartVelocity ω₀ x‖ * ‖biotSavartVelocity ω₁ x‖ ≤
      (‖biotSavartVelocity ω₀ x‖ ^ 2 + ‖biotSavartVelocity ω₁ x‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖biotSavartVelocity ω₀ x‖ - ‖biotSavartVelocity ω₁ x‖)]
  exact hcs.trans ham

/-- Linearity of `biotSavartVelocity` on sums of continuous compactly supported vorticities. -/
theorem biotSavartVelocity_add_eq {ω₀ ω₁ : E → E}
    (h0c : Continuous ω₀) (h0s : HasCompactSupport ω₀)
    (h1c : Continuous ω₁) (h1s : HasCompactSupport ω₁) (x : E) :
    biotSavartVelocity (ω₀ + ω₁) x = biotSavartVelocity ω₀ x + biotSavartVelocity ω₁ x := by
  unfold biotSavartVelocity
  have hi0 := integrable_biotSavartIntegrand h0c h0s x
  have hi1 := integrable_biotSavartIntegrand h1c h1s x
  have hpt : (fun y => (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross ((ω₀ + ω₁) y) (x - y)) =
      fun y => (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (ω₀ y) (x - y) +
        (‖x - y‖ ^ 3)⁻¹ • ThinTube.cross (ω₁ y) (x - y) := by
    funext y
    change (‖x - y‖ ^ 3)⁻¹ • crossCLM (ω₀ y + ω₁ y) (x - y) =
      (‖x - y‖ ^ 3)⁻¹ • crossCLM (ω₀ y) (x - y) + (‖x - y‖ ^ 3)⁻¹ • crossCLM (ω₁ y) (x - y)
    rw [map_add, add_apply, smul_add]
  rw [hpt, integral_add hi0 hi1, smul_add]

/-- **Exact whole-space Biot–Savart quadratic energy law (`T015` + `T046`):**
For any affine vorticity family `ω_m = ω₀ + m • ω₁` of continuous compactly supported fields,
`kineticEnergy (ω₀ + m • ω₁) = kineticEnergy ω₀ + m * biotSavartCrossEnergy ω₀ ω₁ + m² * kineticEnergy ω₁`. -/
theorem biotSavart_affine_kineticEnergy {ω₀ ω₁ : E → E}
    (h0c : Continuous ω₀) (h0s : HasCompactSupport ω₀)
    (h1c : Continuous ω₁) (h1s : HasCompactSupport ω₁) (m : ℝ) :
    kineticEnergy (ω₀ + m • ω₁) =
      kineticEnergy ω₀ + m * biotSavartCrossEnergy ω₀ ω₁ + m ^ 2 * kineticEnergy ω₁ := by
  have hm1c : Continuous (m • ω₁) := continuous_const.smul h1c
  have hm1s : HasCompactSupport (m • ω₁) := h1s.smul_left
  have hvel : ∀ x, biotSavartVelocity (ω₀ + m • ω₁) x =
      biotSavartVelocity ω₀ x + m • biotSavartVelocity ω₁ x := fun x => by
    rw [biotSavartVelocity_add_eq h0c h0s hm1c hm1s x, biotSavartVelocity_smul]
    rfl
  have hpt : (fun x => ‖biotSavartVelocity (ω₀ + m • ω₁) x‖ ^ 2) =
      fun x => ‖biotSavartVelocity ω₀ x‖ ^ 2 +
        (2 * m) * ⟪biotSavartVelocity ω₀ x, biotSavartVelocity ω₁ x⟫_ℝ +
        m ^ 2 * ‖biotSavartVelocity ω₁ x‖ ^ 2 := by
    funext x
    rw [hvel x, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hint0 := integrable_kineticEnergy_density h0c h0s
  have hint1 := integrable_kineticEnergy_density h1c h1s
  have hintc := integrable_biotSavartCrossEnergy h0c h0s h1c h1s
  have hint0c : Integrable (fun x => ‖biotSavartVelocity ω₀ x‖ ^ 2 +
      (2 * m) * ⟪biotSavartVelocity ω₀ x, biotSavartVelocity ω₁ x⟫_ℝ) :=
    hint0.add (hintc.const_mul (2 * m))
  unfold kineticEnergy biotSavartCrossEnergy
  rw [hpt, integral_add hint0c (hint1.const_mul (m ^ 2)),
    integral_add hint0 (hintc.const_mul (2 * m)),
    integral_const_mul, integral_const_mul]
  ring

/-- **Exact quadratic energy difference `ΔE(m) = E(ω₀ + m ω₁) − E(ω₀)`:**
Isolates the twist contribution directly without subtracting large total self-energies. -/
theorem biotSavart_affine_energy_increment {ω₀ ω₁ : E → E}
    (h0c : Continuous ω₀) (h0s : HasCompactSupport ω₀)
    (h1c : Continuous ω₁) (h1s : HasCompactSupport ω₁) (m : ℝ) :
    kineticEnergy (ω₀ + m • ω₁) - kineticEnergy ω₀ =
      m * biotSavartCrossEnergy ω₀ ω₁ + m ^ 2 * kineticEnergy ω₁ := by
  rw [biotSavart_affine_kineticEnergy h0c h0s h1c h1s m]
  ring

/-- **Completion-of-the-square / `T053` minimizer characterization:**
When `0 < kineticEnergy ω₁` (e.g. from `kineticEnergy_pos` when `v(ω₁) ≠ 0`),
the energy is uniquely minimized on `ℝ` at `m* = -c₁ / (2 * E₁)`, and on `ℤ` at
any integer `m₀` closest to `m*` (strictly unique when `|m* - m₀| < 1/2`). -/
theorem biotSavart_affine_complete_square {ω₀ ω₁ : E → E}
    (h0c : Continuous ω₀) (h0s : HasCompactSupport ω₀)
    (h1c : Continuous ω₁) (h1s : HasCompactSupport ω₁)
    (hE1 : 0 < kineticEnergy ω₁) (m : ℝ) :
    let mStar := -biotSavartCrossEnergy ω₀ ω₁ / (2 * kineticEnergy ω₁)
    kineticEnergy (ω₀ + m • ω₁) =
      kineticEnergy (ω₀ + mStar • ω₁) + kineticEnergy ω₁ * (m - mStar) ^ 2 := by
  intro mStar
  rw [biotSavart_affine_kineticEnergy h0c h0s h1c h1s m,
    biotSavart_affine_kineticEnergy h0c h0s h1c h1s mStar]
  dsimp only [mStar]
  field_simp [hE1.ne']
  ring

/-- **Integer twist-sector minimizer (`T053` bridge):**
If `0 < kineticEnergy ω₁` and `|m* - m₀| < 1/2`, then `m₀ : ℤ` strictly minimizes
`kineticEnergy (ω₀ + (m : ℝ) • ω₁)` over all `m : ℤ` (`m ≠ m₀`). -/
theorem biotSavart_affine_unique_int_minimizer {ω₀ ω₁ : E → E}
    (h0c : Continuous ω₀) (h0s : HasCompactSupport ω₀)
    (h1c : Continuous ω₁) (h1s : HasCompactSupport ω₁)
    (hE1 : 0 < kineticEnergy ω₁) (m₀ : ℤ)
    (hclose : |-biotSavartCrossEnergy ω₀ ω₁ / (2 * kineticEnergy ω₁) - (m₀ : ℝ)| < 1 / 2)
    (m : ℤ) (hne : m ≠ m₀) :
    kineticEnergy (ω₀ + (m₀ : ℝ) • ω₁) < kineticEnergy (ω₀ + (m : ℝ) • ω₁) := by
  set mStar := -biotSavartCrossEnergy ω₀ ω₁ / (2 * kineticEnergy ω₁)
  rw [biotSavart_affine_complete_square h0c h0s h1c h1s hE1 (m₀ : ℝ),
    biotSavart_affine_complete_square h0c h0s h1c h1s hE1 (m : ℝ)]
  have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (m₀ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |m - m₀| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast h1
  have hlt : |(m₀ : ℝ) - mStar| < |(m : ℝ) - mStar| := by
    have htri : |(m : ℝ) - (m₀ : ℝ)| ≤ |(m : ℝ) - mStar| + |(m₀ : ℝ) - mStar| := by
      calc |(m : ℝ) - (m₀ : ℝ)| = |((m : ℝ) - mStar) - ((m₀ : ℝ) - mStar)| := by ring_nf
        _ ≤ |(m : ℝ) - mStar| + |(m₀ : ℝ) - mStar| := abs_sub _ _
    have hsym : |(m₀ : ℝ) - mStar| = |mStar - (m₀ : ℝ)| := abs_sub_comm _ _
    linarith
  have hsq : ((m₀ : ℝ) - mStar) ^ 2 < ((m : ℝ) - mStar) ^ 2 := by
    rw [← sq_abs ((m₀ : ℝ) - mStar), ← sq_abs ((m : ℝ) - mStar)]
    exact (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hlt
  nlinarith

/-- **Explicit separation of topological zero-linking (`m = pq`, `T056`) from energy minimum:**
The continuous energy minimizer `m*` coincides with `pq` if and only if the cross-energy
satisfies the exact cancellation `c₁ = -2 pq · E₁` (not automatic from topology alone). -/
theorem energy_minimizer_eq_pq_iff {ω₀ ω₁ : E → E} (hE1 : 0 < kineticEnergy ω₁) (pq : ℝ) :
    (-biotSavartCrossEnergy ω₀ ω₁ / (2 * kineticEnergy ω₁) = pq) ↔
      biotSavartCrossEnergy ω₀ ω₁ = -(2 * pq * kineticEnergy ω₁) := by
  constructor
  · intro h
    have h1 := (div_eq_iff (by positivity : (2 : ℝ) * kineticEnergy ω₁ ≠ 0)).mp h
    linarith
  · intro h
    rw [h]
    field_simp [hE1.ne']

/-- Zero-circulation control (`Γ = 0 ⇒ E = 0`). -/
theorem zero_circulation_energy_control (ω : E → E) :
    kineticEnergy ((0 : ℝ) • ω) = 0 := by
  rw [kineticEnergy_smul]
  norm_num

end

end SST.Verification.WindingEnergyBridge
