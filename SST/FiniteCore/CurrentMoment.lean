import SST.FiniteCore.RubanTwistedRibbon
import SST.FiniteCore.BiotSavartMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! T058: classical charge-current and momentum-density moments. -/

namespace SST.FiniteCore

open MeasureTheory

noncomputable section

/-- First cross moment of a spatial density with respect to the given measure. -/
def currentCrossMoment (μ : Measure EulerSpace3) (J : EulerSpace3 → EulerSpace3) : EulerSpace3 :=
  ∫ x, euclidCross x (J x) ∂μ

/-- Magnetic moment in the classical current convention. -/
def magneticCurrentMoment (μ : Measure EulerSpace3) (j : EulerSpace3 → EulerSpace3) : EulerSpace3 :=
  (1 / 2 : ℝ) • currentCrossMoment μ j

/-- The momentum-density angular moment in the same orientation. -/
def momentumAngularMoment (μ : Measure EulerSpace3) (p : EulerSpace3 → EulerSpace3) : EulerSpace3 :=
  currentCrossMoment μ p

private theorem cross_sub_right (x u v : EulerSpace3) :
    euclidCross x (u - v) = euclidCross x u - euclidCross x v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, euclidCross_add_right, euclidCross_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

private theorem cross_ae_proportional {μ : Measure EulerSpace3}
    {j p : EulerSpace3 → EulerSpace3} {κ : ℝ}
    (hProp : ∀ᵐ x ∂μ, j x = κ • p x) :
    (fun x => euclidCross x (j x)) =ᵐ[μ] fun x => κ • euclidCross x (p x) := by
  filter_upwards [hProp] with x hx
  rw [hx, euclidCross_smul_right]

/-- A nonzero momentum moment ensures integrability of both first cross moments
when the charge current is proportional. -/
theorem currentCross_integrable_of_proportional {μ : Measure EulerSpace3}
    {j p : EulerSpace3 → EulerSpace3} {κ : ℝ} (hL : momentumAngularMoment μ p ≠ 0)
    (hProp : ∀ᵐ x ∂μ, j x = κ • p x) :
    Integrable (fun x => euclidCross x (p x)) μ ∧
      Integrable (fun x => euclidCross x (j x)) μ := by
  have hp := Integrable.of_integral_ne_zero hL
  exact ⟨hp, (hp.smul κ).congr (cross_ae_proportional hProp).symm⟩

/-- A globally proportional current fixes its magnetic moment to the same
proportion, with the classical factor of one half. -/
theorem magneticCurrentMoment_eq_proportional {μ : Measure EulerSpace3}
    {j p : EulerSpace3 → EulerSpace3} {κ : ℝ}
    (hProp : ∀ᵐ x ∂μ, j x = κ • p x) :
    magneticCurrentMoment μ j = (κ / 2) • momentumAngularMoment μ p := by
  unfold magneticCurrentMoment momentumAngularMoment currentCrossMoment
  rw [integral_congr_ae (cross_ae_proportional hProp), integral_smul, smul_smul]
  congr 1
  ring

/-- Proportional charge current forces `g = 1` under the signed collinear
moment relation and nondegenerate mass, charge, and angular momentum. -/
theorem proportional_current_moment_g_eq_one {μ : Measure EulerSpace3}
    {j p : EulerSpace3 → EulerSpace3} {M Q g : ℝ}
    (hM : 0 < M) (hQ : Q ≠ 0) (hL : momentumAngularMoment μ p ≠ 0)
    (hProp : ∀ᵐ x ∂μ, j x = (Q / M) • p x)
    (hRelation : magneticCurrentMoment μ j = (g * Q / (2 * M)) • momentumAngularMoment μ p) :
    g = 1 := by
  have hCoeff := (smul_left_injective ℝ hL) (hRelation.symm.trans
    (magneticCurrentMoment_eq_proportional hProp))
  have hM' := hM.ne'
  field_simp [hM', hQ] at hCoeff
  exact hCoeff

/-- A nonproportional current contributes precisely its first cross moment.
Integrability hypotheses ensure linearity of the Bochner integral. -/
theorem currentCorrectionMoment_eq_sub {μ : Measure EulerSpace3} (j p : EulerSpace3 → EulerSpace3)
    (κ : ℝ) (hj : Integrable (fun x => euclidCross x (j x)) μ)
    (hp : Integrable (fun x => euclidCross x (p x)) μ) :
    currentCrossMoment μ (fun x => j x - κ • p x) =
      currentCrossMoment μ j - κ • momentumAngularMoment μ p := by
  unfold currentCrossMoment momentumAngularMoment
  simp_rw [cross_sub_right, euclidCross_smul_right]
  have hκ : Integrable (fun x => κ • euclidCross x (p x)) μ := hp.smul κ
  rw [integral_sub hj hκ, integral_smul]
  rfl

/-- The signed collinear relation holds exactly when the correction current has
the moment `(Q/M)(g-1)L`. -/
theorem currentCorrectionMoment_criterion {μ : Measure EulerSpace3} {j p : EulerSpace3 → EulerSpace3}
    {M Q g : ℝ} (hM : 0 < M)
    (hj : Integrable (fun x => euclidCross x (j x)) μ)
    (hp : Integrable (fun x => euclidCross x (p x)) μ) :
    (magneticCurrentMoment μ j = (g * Q / (2 * M)) • momentumAngularMoment μ p) ↔
      currentCrossMoment μ (fun x => j x - (Q / M) • p x) =
        ((Q / M) * (g - 1)) • momentumAngularMoment μ p := by
  have hBase : (g * Q / (2 * M)) = (1 / 2) * (g * (Q / M)) := by
    field_simp [hM.ne']
  rw [currentCorrectionMoment_eq_sub j p (Q / M) hj hp, magneticCurrentMoment, hBase, ← smul_smul]
  have hHalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [smul_right_inj hHalf, sub_eq_iff_eq_add, ← add_smul]
  have hCoeff : (Q / M * (g - 1) + Q / M) = g * (Q / M) := by ring
  rw [hCoeff]

/-- A geometric candidate for the correction current comes from the actual
finite-core vorticity with an externally specified amplitude. -/
def rubanVorticityCurrentCorrection (c : RubanFiniteCoreFieldCertificate) (κ : ℝ) :
    EulerSpace3 → EulerSpace3 := fun x => κ • c.omega x

/-- The compact Ruban source gives an absolutely integrable cross moment
for the candidate correction. -/
theorem integrable_rubanVorticityCorrectionMoment (c : RubanFiniteCoreFieldCertificate) (κ : ℝ) :
    Integrable fun x => euclidCross x (rubanVorticityCurrentCorrection c κ x) := by
  simp_rw [rubanVorticityCurrentCorrection, euclidCross_smul_right]
  exact (integrable_hydrodynamicImpulseDensity c.omega_contDiff.continuous
    c.omega_hasCompactSupport).smul κ

/-- The geometric candidate yields the signed T058 moment relation precisely
when its cross moment supplies the required correction. -/
theorem rubanVorticityCurrentCorrection_criterion (c : RubanFiniteCoreFieldCertificate)
    (κ : ℝ) {p : EulerSpace3 → EulerSpace3} {M Q g : ℝ} (hM : 0 < M)
    (hp : Integrable fun x => euclidCross x (p x)) :
    magneticCurrentMoment volume (fun x => (Q / M) • p x + rubanVorticityCurrentCorrection c κ x) =
        (g * Q / (2 * M)) • momentumAngularMoment volume p ↔
      currentCrossMoment volume (rubanVorticityCurrentCorrection c κ) =
        ((Q / M) * (g - 1)) • momentumAngularMoment volume p := by
  let j := fun x => (Q / M) • p x + rubanVorticityCurrentCorrection c κ x
  have hj : Integrable fun x => euclidCross x (j x) := by
    simp_rw [j, euclidCross_add_right, euclidCross_smul_right]
    exact (hp.smul (Q / M)).add (integrable_rubanVorticityCorrectionMoment c κ)
  have hcorr : (fun x => j x - (Q / M) • p x) = rubanVorticityCurrentCorrection c κ := by
    funext x
    simp [j]
  change magneticCurrentMoment volume j = _ ↔ _
  rw [currentCorrectionMoment_criterion hM hj hp, hcorr]

end
end SST.FiniteCore
