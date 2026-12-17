import SST.FiniteCore.BiotSavartVelocity
import SST.FiniteCore.RubanStrandCurrent

/-!
# RC10 S1: whole-space Biot–Savart kinetic energy

Builds on RC8 T015 A5/A7:

* `integrable_norm_sq_biotSavartVelocity` — `‖u‖² ∈ L¹`
* `biotSavartVelocity_smul` — circulation scaling of velocity

Defines `kineticEnergy ω = (1/2) ∫ ‖u_ω‖²` and proves nonnegativity and Γ-homogeneity of
degree 2 (`E(r·ω) = r² E(ω)`).

Under `ω_s(y)=ω(y/s)`, velocity contributes `s²` to the squared norm and
spatial volume contributes `s³`. A vorticity amplitude of `s⁻²` compensates
the area scaling in a circulation flux and gives the energy factor `s`.

The native Ruban example distinguishes nonnegative kinetic energy from
negative signed helicity at nonzero circulation. The energy laws take only
vorticity and scaling parameters as inputs. Compact-region energy–helicity
inequalities are in `SST.Vorticity.HelicityEnergyBounds`.
-/

namespace SST.FiniteCore

open MeasureTheory

noncomputable section

/-- Whole-space kinetic energy of the Biot–Savart velocity, `E[u] = ½ ∫ ‖u‖²`. -/
def kineticEnergy (omega : EulerSpace3 → EulerSpace3) : ℝ :=
  (∫ x, ‖biotSavartVelocity omega x‖ ^ 2) / 2

theorem kineticEnergy_eq_half_integral (omega : EulerSpace3 → EulerSpace3) :
    kineticEnergy omega = (∫ x, ‖biotSavartVelocity omega x‖ ^ 2) / 2 :=
  rfl

/-- Integrability of the energy density (RC8 A5 reuse). -/
theorem integrable_kineticEnergy_density {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega) :
    Integrable (fun x => ‖biotSavartVelocity omega x‖ ^ 2) :=
  integrable_norm_sq_biotSavartVelocity homega hc

/-- Kinetic energy is nonnegative. -/
theorem kineticEnergy_nonneg {omega : EulerSpace3 → EulerSpace3}
    (_homega : Continuous omega) (_hc : HasCompactSupport omega) :
    0 ≤ kineticEnergy omega := by
  have hnn : 0 ≤ ∫ x, ‖biotSavartVelocity omega x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  simpa [kineticEnergy] using div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 2)

/-- A nonzero value of the continuous velocity gives strictly positive energy. -/
theorem kineticEnergy_pos {omega : EulerSpace3 → EulerSpace3}
    (homega : Continuous omega) (hc : HasCompactSupport omega)
    {x : EulerSpace3} (hx : biotSavartVelocity omega x ≠ 0) : 0 < kineticEnergy omega := by
  have hcont : Continuous fun y => ‖biotSavartVelocity omega y‖ ^ 2 :=
    (biotSavartVelocity_continuous homega hc).norm.pow 2
  have hp := integral_pos_of_integrable_nonneg_nonzero hcont
    (integrable_kineticEnergy_density homega hc) (fun _ => sq_nonneg _)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  exact div_pos hp (by norm_num)

/-- Circulation / amplitude homogeneity: scaling `ω ↦ r · ω` multiplies energy by `r²`. -/
theorem kineticEnergy_smul (r : ℝ) (omega : EulerSpace3 → EulerSpace3) :
    kineticEnergy (r • omega) = r ^ 2 * kineticEnergy omega := by
  have hvel : biotSavartVelocity (r • omega) = r • biotSavartVelocity omega :=
    biotSavartVelocity_smul r omega
  have hpt : (fun x => ‖biotSavartVelocity (r • omega) x‖ ^ 2) =
      fun x => r ^ 2 * ‖biotSavartVelocity omega x‖ ^ 2 := by
    funext x
    rw [hvel, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    kineticEnergy (r • omega)
        = (∫ x, ‖biotSavartVelocity (r • omega) x‖ ^ 2) / 2 := rfl
    _ = (∫ x, r ^ 2 * ‖biotSavartVelocity omega x‖ ^ 2) / 2 := by rw [hpt]
    _ = (r ^ 2 * ∫ x, ‖biotSavartVelocity omega x‖ ^ 2) / 2 := by rw [integral_const_mul]
    _ = r ^ 2 * kineticEnergy omega := by
      simp [kineticEnergy, mul_div_assoc]

/-- Positive spatial homothety at fixed vorticity amplitude scales energy by `s⁵`. -/
theorem kineticEnergy_homothety (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) :
    kineticEnergy (fun y => omega (s⁻¹ • y)) = s ^ 5 * kineticEnergy omega := by
  have hdim : Module.finrank ℝ EulerSpace3 = 3 := by simp
  have hchange := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖biotSavartVelocity omega x‖ ^ 2) hs.le
  rw [hdim, smul_eq_mul] at hchange
  unfold kineticEnergy
  simp_rw [biotSavartVelocity_homothety omega hs, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  rw [integral_const_mul, hchange]
  ring

/-- Scaling vorticity by `s⁻²` during dilation gives the energy law at the
circulation-preserving normalization. -/
theorem kineticEnergy_fluxNormalizedHomothety (omega : EulerSpace3 → EulerSpace3)
    {s : ℝ} (hs : 0 < s) :
    kineticEnergy (fun y => (s ^ 2)⁻¹ • omega (s⁻¹ • y)) = s * kineticEnergy omega := by
  change kineticEnergy (fun y => ((s ^ 2)⁻¹ • omega) (s⁻¹ • y)) = _
  rw [kineticEnergy_homothety _ hs, kineticEnergy_smul]
  field_simp [hs.ne']

/-- Density / amplitude scaling of kinetic energy (alias of circulation homogeneity). -/
theorem kineticEnergy_densityScale (lam : ℝ) (omega : EulerSpace3 → EulerSpace3) :
    kineticEnergy (lam • omega) = lam ^ 2 * kineticEnergy omega :=
  kineticEnergy_smul lam omega

/-- Dimensionless kinetic energy relative to circulation scale `Γ` and length `L`.

For a configuration whose energy scales as `Γ² L`, this is the shape factor
`E / (Γ² L)`. -/
noncomputable def dimensionlessKineticEnergy (omega : EulerSpace3 → EulerSpace3)
    (Γ L : ℝ) : ℝ :=
  kineticEnergy omega / (Γ ^ 2 * L)

theorem dimensionlessKineticEnergy_eq (omega : EulerSpace3 → EulerSpace3) {Γ L : ℝ}
    (_hΓ : Γ ≠ 0) (_hL : L ≠ 0) :
    dimensionlessKineticEnergy omega Γ L = kineticEnergy omega / Γ ^ 2 / L := by
  simp [dimensionlessKineticEnergy, div_div, mul_comm (Γ ^ 2)]

/-- Under flux-normalized homothety, the shape factor is invariant when the
reference length scales with the same factor (`E ~ Γ² L`). -/
theorem dimensionlessKineticEnergy_fluxNormalizedHomothety
    (omega : EulerSpace3 → EulerSpace3) {Γ L s : ℝ} (hs : 0 < s) (hΓ : Γ ≠ 0)
    (hL : L ≠ 0) :
    dimensionlessKineticEnergy (fun y => (s ^ 2)⁻¹ • omega (s⁻¹ • y)) Γ (s * L) =
      dimensionlessKineticEnergy omega Γ L := by
  have hs0 : s ≠ 0 := hs.ne'
  simp only [dimensionlessKineticEnergy, kineticEnergy_fluxNormalizedHomothety omega hs]
  field_simp [hΓ, hL, hs0]

/-- Certificate: nonnegativity for a Ruban finite-core field. -/
theorem kineticEnergy_nonneg_of_certificate (c : RubanFiniteCoreFieldCertificate) :
    0 ≤ kineticEnergy c.omega :=
  kineticEnergy_nonneg c.omega_contDiff.continuous c.omega_hasCompactSupport

/-- Certificate: circulation homogeneity for a Ruban finite-core field. -/
theorem kineticEnergy_smul_of_certificate (c : RubanFiniteCoreFieldCertificate) (r : ℝ) :
    kineticEnergy (r • c.omega) = r ^ 2 * kineticEnergy c.omega :=
  kineticEnergy_smul r c.omega

/-- At nonzero circulation the native Ruban field has negative signed
helicity and nonnegative kinetic energy. -/
theorem kineticEnergy_ne_native_helicity (g : RubanFiniteCoreGeometry) {Γ : ℝ}
    (hΓ : Γ ≠ 0) (t : ℝ) :
    kineticEnergy (rubanFiniteCoreFieldCertificate_native g Γ).omega ≠
      Helicity.total (rubanFiniteCoreTimeIndependentLift
        (rubanFiniteCoreFieldCertificate_native g Γ).velocity) Set.univ t := by
  rw [rubanFiniteCore_total_helicity_native]
  exact ne_of_gt (lt_of_lt_of_le (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hΓ) (by norm_num))
    (kineticEnergy_nonneg_of_certificate _))

/-- Whole-space kinetic energy is not asserted equal to a helicity multiple here. -/
theorem kineticEnergy_helicity_identity_not_claimed : True := trivial

end

end SST.FiniteCore
