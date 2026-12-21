import SST.FiniteCore.RubanVorticityRealization

/-! Whole-space translation and positive dilation of the T015 Biot–Savart
operator, with the circulation normalization used by the T061 field. -/

namespace SST.FiniteCore

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

noncomputable section

/-- Inverse-coordinate pullback under `y ↦ a + s • y`, with vorticity
amplitude scaled by the reciprocal of the area factor. -/
def fluxNormalizedVorticity (a : EulerSpace3) (s : ℝ)
    (omega : EulerSpace3 → EulerSpace3) (y : EulerSpace3) : EulerSpace3 :=
  (s ^ 2)⁻¹ • omega (s⁻¹ • (y - a))

/-- Exact covariance of the unregularized whole-space Biot–Savart integral under translation. -/
theorem biotSavartVelocity_translate (a : EulerSpace3) (omega : EulerSpace3 → EulerSpace3)
    (x : EulerSpace3) :
    biotSavartVelocity (fun y => omega (y - a)) x = biotSavartVelocity omega (x - a) := by
  have hsub (y : EulerSpace3) : x - a - (y - a) = x - y := by abel
  unfold biotSavartVelocity
  congr 1
  simpa only [hsub] using
    (integral_sub_right_eq_self (μ := volume)
      (fun z => (‖x - a - z‖ ^ 3)⁻¹ • ThinTube.cross (omega z) (x - a - z)) a)

/-- The circulation-normalized similarity multiplies velocity by `s⁻¹`. -/
theorem biotSavartVelocity_fluxNormalizedVorticity (a : EulerSpace3)
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) (x : EulerSpace3) :
    biotSavartVelocity (fluxNormalizedVorticity a s omega) x =
      s⁻¹ • biotSavartVelocity omega (s⁻¹ • (x - a)) := by
  change biotSavartVelocity (fun y => ((s ^ 2)⁻¹ • omega) (s⁻¹ • (y - a))) x = _
  rw [biotSavartVelocity_translate a (fun y => ((s ^ 2)⁻¹ • omega) (s⁻¹ • y)) x,
    biotSavartVelocity_homothety _ hs,
    biotSavartVelocity_smul, Pi.smul_apply, smul_smul]
  congr 1
  field_simp [hs.ne']

/-- The integral pairing of a Biot–Savart velocity with its prescribed source. -/
def biotSavartHelicity (omega : EulerSpace3 → EulerSpace3) : ℝ :=
  ∫ x, ⟪biotSavartVelocity omega x, omega x⟫_ℝ

/-- The helicity density is integrable for a continuous compactly supported source. -/
theorem integrable_biotSavartHelicity_density {omega : EulerSpace3 → EulerSpace3}
    (hω : Continuous omega) (hc : HasCompactSupport omega) :
    Integrable (fun x => ⟪biotSavartVelocity omega x, omega x⟫_ℝ) := by
  apply ((biotSavartVelocity_continuous hω hc).inner hω).integrable_of_hasCompactSupport
  apply hc.mono
  intro x hx
  change omega x ≠ 0
  intro hzero
  apply hx
  change ⟪biotSavartVelocity omega x, omega x⟫_ℝ = 0
  rw [hzero, inner_zero_right]

/-- Translation and circulation-normalized dilation preserve the whole-space
helicity pairing. The density factor `s⁻³` cancels the volume factor `s³`. -/
theorem biotSavartHelicity_fluxNormalizedVorticity (a : EulerSpace3)
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) :
    biotSavartHelicity (fluxNormalizedVorticity a s omega) = biotSavartHelicity omega := by
  have hdim : Module.finrank ℝ EulerSpace3 = 3 := by simp
  have hchange := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ⟪biotSavartVelocity omega x, omega x⟫_ℝ) hs.le
  rw [hdim, smul_eq_mul] at hchange
  unfold biotSavartHelicity
  simp_rw [biotSavartVelocity_fluxNormalizedVorticity a omega hs,
    fluxNormalizedVorticity, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  rw [integral_const_mul, integral_sub_right_eq_self (μ := volume)
    (fun z => ⟪biotSavartVelocity omega (s⁻¹ • z), omega (s⁻¹ • z)⟫_ℝ) a, hchange, ← mul_assoc]
  have hfactor : s⁻¹ * (s ^ 2)⁻¹ * s ^ 3 = 1 := by field_simp [hs.ne']
  rw [hfactor, one_mul]

/-- On the T015 data class the prescribed source is the actual curl, so the
Euclidean pairing equals T010's total helicity over all space. -/
theorem totalHelicity_eq_biotSavartHelicity {omega : EulerSpace3 → EulerSpace3}
    (hω : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0) (t : ℝ) :
    Helicity.total (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity omega)) univ t =
      biotSavartHelicity omega := by
  rw [ThinTube.total_eq_mixed]
  unfold ThinTube.mixedHelicity biotSavartHelicity
  simp only [setIntegral_univ, biotSavartVelocity_vorticity hω hc hdiv]
  have hVol : MeasurePreserving Helicity.fromCoordinates :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact hVol.integral_comp (Helicity.fromCoordinates.continuous.measurableEmbedding
    Helicity.fromCoordinates.injective) (fun x => ⟪biotSavartVelocity omega x, omega x⟫_ℝ)

/-- The T015 regularity hypotheses are preserved by the same similarity. -/
theorem fluxNormalizedVorticity_contDiff {n : ℕ∞} {omega : EulerSpace3 → EulerSpace3}
    (hω : ContDiff ℝ n omega) (a : EulerSpace3) (s : ℝ) :
    ContDiff ℝ n (fluxNormalizedVorticity a s omega) := by
  have hmap : ContDiff ℝ n (fun x : EulerSpace3 => s⁻¹ • (x - a)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  exact (hω.comp hmap).const_smul _

/-- Invertibility of the spatial similarity preserves compact support. -/
theorem fluxNormalizedVorticity_hasCompactSupport {omega : EulerSpace3 → EulerSpace3}
    (hc : HasCompactSupport omega) (a : EulerSpace3) {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (fluxNormalizedVorticity a s omega) := by
  have hscale : HasCompactSupport (fun y : EulerSpace3 => omega (s⁻¹ • y)) :=
    hc.comp_smul (inv_ne_zero hs.ne')
  have hshift : HasCompactSupport (fun y : EulerSpace3 => omega (s⁻¹ • (y - a))) :=
    hscale.comp_homeomorph (Homeomorph.subRight a)
  let k : EulerSpace3 → ℝ := fun _ => (s ^ 2)⁻¹
  exact HasCompactSupport.smul_left (f := k) hshift

/-- The classical spatial divergence transforms by the inverse volume factor. -/
theorem fluxNormalizedVorticity_div {omega : EulerSpace3 → EulerSpace3}
    (hω : ContDiff ℝ 1 omega) (a : EulerSpace3) (s : ℝ) (x : EulerSpace3) :
    rubanFiniteCore_div_x (fluxNormalizedVorticity a s omega) x =
      ((s ^ 2)⁻¹ * s⁻¹) * rubanFiniteCore_div_x omega (s⁻¹ • (x - a)) := by
  let F : EulerSpace3 → EulerSpace3 := fun y => s⁻¹ • (y - a)
  let D := fderiv ℝ omega (F x)
  have hF : HasFDerivAt F (s⁻¹ • ContinuousLinearMap.id ℝ EulerSpace3) x :=
    (((ContinuousLinearMap.id ℝ EulerSpace3).hasFDerivAt (x := x)).sub_const a).const_smul s⁻¹
  have hD : HasFDerivAt omega D (F x) :=
    ((hω.differentiable (by simp)) (F x)).hasFDerivAt
  have hlinear : D ∘L (s⁻¹ • ContinuousLinearMap.id ℝ EulerSpace3) = s⁻¹ • D := by
    apply ContinuousLinearMap.ext
    intro z
    change D (s⁻¹ • z) = s⁻¹ • D z
    exact D.map_smul _ _
  have hf := ((hD.comp x hF).const_smul ((s ^ 2)⁻¹)).fderiv
  change fderiv ℝ (fluxNormalizedVorticity a s omega) x = _ at hf
  unfold rubanFiniteCore_div_x
  rw [hf, hlinear, smul_smul]
  exact map_smul (LinearMap.trace ℝ EulerSpace3) _ D.toLinearMap

/-- On the T015 data class both velocities have the prescribed curl, and their
actual whole-space total helicities are equal. -/
theorem totalHelicity_fluxNormalizedVorticity {omega : EulerSpace3 → EulerSpace3}
    (hω : ContDiff ℝ 1 omega) (hc : HasCompactSupport omega)
    (hdiv : ∀ y, rubanFiniteCore_div_x omega y = 0)
    (a : EulerSpace3) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Helicity.total (rubanFiniteCoreTimeIndependentLift
      (biotSavartVelocity (fluxNormalizedVorticity a s omega))) univ t =
      Helicity.total (rubanFiniteCoreTimeIndependentLift (biotSavartVelocity omega)) univ t := by
  have hdiv' (y : EulerSpace3) : rubanFiniteCore_div_x (fluxNormalizedVorticity a s omega) y = 0 := by
    rw [fluxNormalizedVorticity_div hω, hdiv, mul_zero]
  rw [totalHelicity_eq_biotSavartHelicity (fluxNormalizedVorticity_contDiff hω a s)
    (fluxNormalizedVorticity_hasCompactSupport hc a hs) hdiv',
    biotSavartHelicity_fluxNormalizedVorticity a omega hs,
    totalHelicity_eq_biotSavartHelicity hω hc hdiv]

/-- Translations preserve whole-space Biot–Savart kinetic energy. -/
theorem kineticEnergy_translate (a : EulerSpace3) (omega : EulerSpace3 → EulerSpace3) :
    kineticEnergy (fun y => omega (y - a)) = kineticEnergy omega := by
  unfold kineticEnergy
  simp_rw [biotSavartVelocity_translate]
  rw [integral_sub_right_eq_self (μ := volume) (fun z => ‖biotSavartVelocity omega z‖ ^ 2) a]

/-- After retaining the circulation normalization, a similarity scales energy by length. -/
theorem kineticEnergy_fluxNormalizedVorticity (a : EulerSpace3)
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) :
    kineticEnergy (fluxNormalizedVorticity a s omega) = s * kineticEnergy omega := by
  unfold fluxNormalizedVorticity
  rw [kineticEnergy_translate a (fun y => (s ^ 2)⁻¹ • omega (s⁻¹ • y)),
    kineticEnergy_fluxNormalizedHomothety omega hs]

namespace RubanFiniteCoreFieldCertificate

/-- The T061 identification with the T056 `(2,3)` reference ribbon also
computes the actual helicity of each whole-space similar velocity. -/
theorem similarVelocity_totalHelicity_eq_torus_linking (c : RubanFiniteCoreFieldCertificate) :
    ∃ a₀ > 0, ∀ (m : ℤ)
      (hχ : ∀ q, c.χ (q + 2 * Real.pi) = c.χ q + (m : ℝ) * (2 * Real.pi))
      {width : ℝ}, width ∈ Ioo 0 a₀ →
      let R := torusWoundRibbon (p := 2) (q := 3) (by decide) (by decide)
        c.g.hR0 c.g.hb0_ne (abs_lt.mpr ⟨by linarith [c.g.hb0], c.g.hb1⟩) m
      ∀ (a : EulerSpace3) {s : ℝ}, 0 < s → ∀ t,
        Helicity.total (rubanFiniteCoreTimeIndependentLift
          (biotSavartVelocity (fluxNormalizedVorticity a s c.omega))) univ t =
            c.Γ ^ 2 * R.selfLinking width := by
  obtain ⟨a₀, ha₀, htorus⟩ := c.strandRibbon_and_helicity_eq_torus_linking
  refine ⟨a₀, ha₀, ?_⟩
  intro m hχ width hw
  dsimp only
  intro a s hs t
  rw [totalHelicity_fluxNormalizedVorticity c.omega_contDiff_one c.omega_hasCompactSupport
    c.omega_div_x_eq_zero a hs]
  exact (htorus m hχ hw).2 t

end RubanFiniteCoreFieldCertificate

end

end SST.FiniteCore
