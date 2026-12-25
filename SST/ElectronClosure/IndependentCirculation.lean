import SST.Vorticity.Kelvin
import SST.FiniteCore.BiotSavartSimilarity
import SST.FiniteCore.BiotSavartMoments
import SST.FiniteCore.MadelungDecomposition
import SST.ElectronClosure.IndependentMassScale

/-!
# SST_T066: Independent circulation scale, Euler similarity non-selection, and identifiability

Formalizes the mathematical structure of the `T066` (`IndependentCirculation`) research contract:

1. **Classical Euler two-parameter similarity and non-selection.** Unforced constant-density
   incompressible Euler on `ℝ × E` is invariant under the two-parameter similarity group
   `(s, lam)` scaling length by `s` and circulation by `lam`. Consequently, classical Euler
   dynamics alone cannot select an absolute circulation scale `Γ`.
2. **Whole-space Biot–Savart observables and Ruban realization.** Under the same `(s, lam)`
   vorticity similarity, velocity scales as `lam / s`, circulation as `lam`, kinetic energy as
   `lam² s`, helicity as `lam²`, linear hydrodynamic impulse as `lam s²`, and angular
   hydrodynamic impulse as `lam s³`. The dimensionless helicity ratio `H / Γ²` and kinetic
   energy shape factor `E / (Γ² L)` are strictly invariant, and the certified Ruban `T(2,3)`
   carrier realizes every nonzero circulation with identical dimensionless invariants.
3. **Scale identifiability (TC07 / D2).** The single kinematic relation `Γ = 2π r v` leaves
   continuous scale freedoms and does not equate the horn-envelope radius `r_c` to a local core
   radius `a_core`. Conversely, any full-rank observable pair `(E, H)`, `(E, P)`, or `(E, J)`
   with known dimensionless shape factors uniquely recovers both `Γ` and `L`, whereas
   circulation-only pairs `(Γ, H)` leave `L` unidentifiable.
4. **Quantized phase-winding selection (D4 / T029 / T026).** Along a `C¹` loop with integer
   phase winding `n ∈ ℤ` and Madelung circulation quantum `κ`, circulation equals `2π n κ`,
   obstructs global scalar potentials for `κ ≠ 0, n ≠ 0`, and combines with an independent
   swirl speed `v > 0` to fix the T024 Option-B stationary radius `|n| κ / v`.
5. **Provenance contrast (D0 / T007 / T033).** The Canon calibrated circulation
   `Γ₀ = 2π r_c v_*` reduces algebraically to `π α² ħ / (2 m_e)` (canceling `c` and exposing
   explicit dependence on `α` and `m_e`). Physical provenance of an independent circulation
   value remains `UNRESOLVED` until an external non-circular source is certified.
-/

namespace SST

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

noncomputable section

/-! ### 1. Classical Euler two-parameter similarity and non-selection -/

/-- Two-parameter `(s, lam)` similarity transform of an Eulerian velocity field:
spatial coordinates dilate by `s` around `a`, circulation scales by `lam`, velocity
scales by `lam / s`, and time rescales by `s² / lam`. -/
def eulerScaledVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (s lam : ℝ) (u : ℝ × E → E) (q : ℝ × E) : E :=
  (lam / s) • u ((lam / s ^ 2) * q.1, s⁻¹ • (q.2 - a))

/-- Matching two-parameter `(s, lam)` similarity transform of pressure per unit mass,
scaling by `(lam / s)²`. -/
def eulerScaledPressure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (s lam : ℝ) (p : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  (lam / s) ^ 2 * p ((lam / s ^ 2) * q.1, s⁻¹ • (q.2 - a))

private def eulerScaleMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (s lam : ℝ) (q : ℝ × E) : ℝ × E :=
  ((lam / s ^ 2) * q.1, s⁻¹ • (q.2 - a))

private def eulerScaleLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s lam : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  ((lam / s ^ 2) • ContinuousLinearMap.fst ℝ ℝ E).prod
    (s⁻¹ • ContinuousLinearMap.snd ℝ ℝ E)

private theorem hasFDerivAt_eulerScaleMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (s lam : ℝ) (q : ℝ × E) :
    HasFDerivAt (eulerScaleMap a s lam) (eulerScaleLinear s lam) q := by
  have h1 : HasFDerivAt (fun r : ℝ × E => (lam / s ^ 2) * r.1)
      ((lam / s ^ 2) • ContinuousLinearMap.fst ℝ ℝ E) q :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.const_mul (lam / s ^ 2)
  have h2 : HasFDerivAt (fun r : ℝ × E => s⁻¹ • (r.2 - a))
      (s⁻¹ • ContinuousLinearMap.snd ℝ ℝ E) q :=
    ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.sub_const a).const_smul s⁻¹
  exact h1.prodMk h2

private theorem contDiff_eulerScaleMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (s lam : ℝ) : ContDiff ℝ 1 (eulerScaleMap a s lam) :=
  (contDiff_const.mul contDiff_fst).prodMk ((contDiff_snd.sub contDiff_const).const_smul s⁻¹)

/-- Classical unforced constant-density incompressible Euler on all spacetime is invariant
under arbitrary spatial translation `a`, nonzero spatial dilation `s`, and arbitrary
circulation rescaling `lam`. -/
theorem eulerScaled_incompressibleEulerOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ × E → E} {p : ℝ × E → ℝ} (a : E) {s : ℝ} (hs : s ≠ 0) (lam : ℝ)
    (hEuler : IncompressibleEulerOn u p univ univ) :
    IncompressibleEulerOn (eulerScaledVelocity a s lam u) (eulerScaledPressure a s lam p)
      univ univ := by
  have hMap := contDiff_eulerScaleMap a s lam
  have hUCont : ContDiff ℝ 1 u :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hEuler.velocity_smooth)
  have hPCont : ContDiff ℝ 1 p :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hEuler.pressure_smooth)
  refine ⟨isOpen_univ, ?_, ?_, ?_, ?_⟩
  · have h : ContDiff ℝ 1 (eulerScaledVelocity a s lam u) :=
      (hUCont.comp hMap).const_smul (lam / s)
    exact h.contDiffOn
  · have h : ContDiff ℝ 1 (eulerScaledPressure a s lam p) :=
      contDiff_const.mul (hPCont.comp hMap)
    exact h.contDiffOn
  · intro t _ x _
    let t' : ℝ := (lam / s ^ 2) * t
    let x' : E := s⁻¹ • (x - a)
    have hSlice : DifferentiableAt ℝ (fun y : E => u (t', y)) x' :=
      (hUCont.differentiable one_ne_zero (t', x')).comp x'
        ((differentiableAt_const t').prodMk differentiableAt_id)
    have hAff : HasFDerivAt (fun y : E => s⁻¹ • (y - a))
        (s⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const a).const_smul s⁻¹
    have hComp := (hSlice.hasFDerivAt.comp x hAff).const_smul (lam / s)
    have hLinear :
        (lam / s) • (fderiv ℝ (fun y : E => u (t', y)) x' ∘L
          (s⁻¹ • ContinuousLinearMap.id ℝ E)) =
        ((lam / s) * s⁻¹) • fderiv ℝ (fun y : E => u (t', y)) x' := by
      ext v
      simp [mul_smul]
    have hComp' : fderiv ℝ (fun y : E => eulerScaledVelocity a s lam u (t, y)) x =
        (lam / s) • (fderiv ℝ (fun y : E => u (t', y)) x' ∘L
          (s⁻¹ • ContinuousLinearMap.id ℝ E)) :=
      hComp.fderiv
    change LinearMap.trace ℝ E (fderiv ℝ (fun y : E => eulerScaledVelocity a s lam u (t, y)) x).toLinearMap = 0
    rw [hComp', hLinear]
    change LinearMap.trace ℝ E (((lam / s) * s⁻¹) • (fderiv ℝ (fun y : E => u (t', y)) x').toLinearMap) = 0
    rw [map_smul, hEuler.divergence_free t' (mem_univ _) x' (mem_univ _), smul_zero]
  · intro t _ x _ w
    let q : ℝ × E := (t, x)
    let q' : ℝ × E := eulerScaleMap a s lam q
    have hΦ := hasFDerivAt_eulerScaleMap a s lam q
    have huAt := (hUCont.differentiable one_ne_zero q').hasFDerivAt
    have hpAt := (hPCont.differentiable one_ne_zero q').hasFDerivAt
    have hDU : fderiv ℝ (eulerScaledVelocity a s lam u) q =
        (lam / s) • (fderiv ℝ u q' ∘L eulerScaleLinear s lam) :=
      ((huAt.comp q hΦ).const_smul (lam / s)).fderiv
    have hDP : fderiv ℝ (eulerScaledPressure a s lam p) q =
        (lam / s) ^ 2 • (fderiv ℝ p q' ∘L eulerScaleLinear s lam) :=
      ((hpAt.comp q hΦ).const_mul ((lam / s) ^ 2)).fderiv
    have hVec : eulerScaleLinear s lam (1, eulerScaledVelocity a s lam u q) =
        (lam / s ^ 2) • (1, u q') := by
      apply Prod.ext
      · simp [eulerScaleLinear]
      · change s⁻¹ • ((lam / s) • u q') = (lam / s ^ 2) • u q'
        rw [smul_smul]
        congr 1
        field_simp [hs]
    have hW : eulerScaleLinear s lam (0, w) = s⁻¹ • (0, w) := by
      apply Prod.ext
      · simp [eulerScaleLinear]
      · simp [eulerScaleLinear]
    change ⟪fderiv ℝ (eulerScaledVelocity a s lam u) q (1, eulerScaledVelocity a s lam u q), w⟫_ℝ =
      -fderiv ℝ (eulerScaledPressure a s lam p) q (0, w)
    rw [hDU, hDP]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      hVec, hW, map_smul, smul_eq_mul, real_inner_smul_left]
    rw [hEuler.momentum q'.1 (mem_univ _) q'.2 (mem_univ _) w]
    have hCoeff : (lam / s) * (lam / s ^ 2) = (lam / s) ^ 2 * s⁻¹ := by
      field_simp [hs]
    rw [← mul_assoc, hCoeff]
    ring

/-- The two-parameter Euler similarity multiplies the oriented circulation along the
correspondingly translated and dilated curve by exactly `lam`, independent of `s ≠ 0`. -/
theorem circulationAlong_eulerScaledVelocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (u : ℝ × E → E) (a : E) {s : ℝ} (hs : s ≠ 0) (lam t c d : ℝ) {γ : ℝ → E}
    (hγ : ∀ θ ∈ [[c, d]], DifferentiableAt ℝ γ θ) :
    circulationAlong (fun x => eulerScaledVelocity a s lam u (t, x))
      (fun θ => a + s • γ θ) c d =
    lam * circulationAlong (fun x => u ((lam / s ^ 2) * t, x)) γ c d := by
  unfold circulationAlong
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hDeriv : HasDerivAt (fun r => a + s • γ r) (s • deriv γ θ) θ :=
    ((hγ θ hθ).hasDerivAt.const_smul s).const_add a
  have hInv : s⁻¹ • (a + s • γ θ - a) = γ θ := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hs]
  dsimp only [eulerScaledVelocity]
  rw [hDeriv.deriv, hInv, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  congr 1
  field_simp [hs]

/-- No-go for circulation selection from classical Euler alone: given any whole-space Euler
solution with a nonzero loop circulation `Γ₀`, every nonzero target circulation `Γ` and every
nonzero spatial scale `s` are realized by an exact classical whole-space Euler solution. -/
theorem euler_circulation_not_selected_by_scale_invariance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ × E → E} {p : ℝ × E → ℝ} (hEuler : IncompressibleEulerOn u p univ univ)
    {γ : ℝ → E} {c d t₀ : ℝ} (hγ : ∀ θ ∈ [[c, d]], DifferentiableAt ℝ γ θ)
    (hΓ₀ : circulationAlong (fun x => u (t₀, x)) γ c d ≠ 0)
    (a : E) {s Γ : ℝ} (hs : s ≠ 0) (hΓ : Γ ≠ 0) :
    let lam := Γ / circulationAlong (fun x => u (t₀, x)) γ c d
    let t₁ := (s ^ 2 / lam) * t₀
    IncompressibleEulerOn (eulerScaledVelocity a s lam u) (eulerScaledPressure a s lam p)
      univ univ ∧
    circulationAlong (fun x => eulerScaledVelocity a s lam u (t₁, x))
      (fun θ => a + s • γ θ) c d = Γ := by
  dsimp only
  set Γ₀ := circulationAlong (fun x => u (t₀, x)) γ c d
  set lam := Γ / Γ₀
  have hlam : lam ≠ 0 := div_ne_zero hΓ hΓ₀
  refine ⟨eulerScaled_incompressibleEulerOn a hs lam hEuler, ?_⟩
  rw [circulationAlong_eulerScaledVelocity u a hs lam ((s ^ 2 / lam) * t₀) c d hγ]
  have ht : (lam / s ^ 2) * ((s ^ 2 / lam) * t₀) = t₀ := by
    field_simp [hs, hlam]
  rw [ht]
  change (Γ / Γ₀) * Γ₀ = Γ
  field_simp [hΓ₀]

/-! ### 2. Whole-space Biot–Savart two-parameter similarity and Ruban realization -/

/-- Two-parameter `(s, lam)` similarity transform of a whole-space vorticity field:
`lam` scales circulation while `s` dilates space around `a` with flux normalization `s⁻²`. -/
def circulationScaledVorticity (a : EulerSpace3) (s lam : ℝ)
    (omega : EulerSpace3 → EulerSpace3) (y : EulerSpace3) : EulerSpace3 :=
  lam • FiniteCore.fluxNormalizedVorticity a s omega y

/-- The two-parameter vorticity similarity transforms Biot–Savart velocity by `lam / s`. -/
theorem biotSavartVelocity_circulationScaledVorticity (a : EulerSpace3)
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) (lam : ℝ) (x : EulerSpace3) :
    FiniteCore.biotSavartVelocity (circulationScaledVorticity a s lam omega) x =
      (lam / s) • FiniteCore.biotSavartVelocity omega (s⁻¹ • (x - a)) := by
  change FiniteCore.biotSavartVelocity (lam • FiniteCore.fluxNormalizedVorticity a s omega) x = _
  rw [FiniteCore.biotSavartVelocity_smul, Pi.smul_apply,
    FiniteCore.biotSavartVelocity_fluxNormalizedVorticity a omega hs x, smul_smul, div_eq_mul_inv]

/-- Whole-space Biot–Savart kinetic energy scales as `lam² s`. -/
theorem kineticEnergy_circulationScaledVorticity (a : EulerSpace3)
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    FiniteCore.kineticEnergy (circulationScaledVorticity a s lam omega) =
      lam ^ 2 * s * FiniteCore.kineticEnergy omega := by
  change FiniteCore.kineticEnergy (lam • FiniteCore.fluxNormalizedVorticity a s omega) = _
  rw [FiniteCore.kineticEnergy_smul, FiniteCore.kineticEnergy_fluxNormalizedVorticity a omega hs,
    mul_assoc]

/-- Whole-space Biot–Savart helicity scales as `lam²`, independent of `s > 0` and `a`. -/
theorem biotSavartHelicity_circulationScaledVorticity (a : EulerSpace3)
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    FiniteCore.biotSavartHelicity (circulationScaledVorticity a s lam omega) =
      lam ^ 2 * FiniteCore.biotSavartHelicity omega := by
  unfold FiniteCore.biotSavartHelicity
  have hpt (x : EulerSpace3) :
      ⟪FiniteCore.biotSavartVelocity (circulationScaledVorticity a s lam omega) x,
        circulationScaledVorticity a s lam omega x⟫_ℝ =
      lam ^ 2 * ⟪FiniteCore.biotSavartVelocity (FiniteCore.fluxNormalizedVorticity a s omega) x,
        FiniteCore.fluxNormalizedVorticity a s omega x⟫_ℝ := by
    change ⟪FiniteCore.biotSavartVelocity (lam • FiniteCore.fluxNormalizedVorticity a s omega) x,
        lam • FiniteCore.fluxNormalizedVorticity a s omega x⟫_ℝ = _
    rw [FiniteCore.biotSavartVelocity_smul, Pi.smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  exact congrArg (lam ^ 2 * ·) (FiniteCore.biotSavartHelicity_fluxNormalizedVorticity a omega hs)

/-- Centered hydrodynamic linear impulse `∫ x × ω(x) dx` scales as `lam s²`. -/
theorem hydrodynamicImpulse_circulationScaledVorticity
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    (∫ x, ThinTube.cross x (circulationScaledVorticity 0 s lam omega x)) =
      (lam * s ^ 2) • ∫ y, ThinTube.cross y (omega y) := by
  have hdim : Module.finrank ℝ EulerSpace3 = 3 := by simp
  have hchange := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => ThinTube.cross y (omega y)) hs.le
  rw [hdim] at hchange
  have hpt (x : EulerSpace3) :
      ThinTube.cross x (circulationScaledVorticity 0 s lam omega x) =
        (lam / s) • ThinTube.cross (s⁻¹ • x) (omega (s⁻¹ • x)) := by
    let y : EulerSpace3 := s⁻¹ • x
    have hx : x = s • y := by rw [smul_inv_smul₀ hs.ne']
    unfold circulationScaledVorticity FiniteCore.fluxNormalizedVorticity
    rw [sub_zero, smul_smul]
    change FiniteCore.crossCLM x ((lam * (s ^ 2)⁻¹) • omega y) =
      (lam / s) • FiniteCore.crossCLM y (omega y)
    rw [hx, map_smul, map_smul, smul_apply, smul_smul]
    congr 1
    field_simp [hs.ne']
  simp_rw [hpt]
  rw [integral_smul, hchange, smul_smul]
  congr 1
  field_simp [hs.ne']

/-- Centered hydrodynamic angular impulse `∫ ‖x‖² ω(x) dx` scales as `lam s³`. -/
theorem hydrodynamicAngularImpulse_circulationScaledVorticity
    (omega : EulerSpace3 → EulerSpace3) {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    (∫ x, ‖x‖ ^ 2 • circulationScaledVorticity 0 s lam omega x) =
      (lam * s ^ 3) • ∫ y, ‖y‖ ^ 2 • omega y := by
  have hdim : Module.finrank ℝ EulerSpace3 = 3 := by simp
  have hchange := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => ‖y‖ ^ 2 • omega y) hs.le
  rw [hdim] at hchange
  have hpt (x : EulerSpace3) :
      ‖x‖ ^ 2 • circulationScaledVorticity 0 s lam omega x =
        lam • (‖s⁻¹ • x‖ ^ 2 • omega (s⁻¹ • x)) := by
    unfold circulationScaledVorticity FiniteCore.fluxNormalizedVorticity
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow,
      smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hs.ne']
  simp_rw [hpt]
  rw [integral_smul, hchange, smul_smul]

/-- Both the dimensionless helicity ratio `H / Γ²` and the dimensionless kinetic energy shape
factor `E / (Γ² L)` are strictly invariant under the two-parameter similarity `(s, lam)`. -/
theorem dimensionlessInvariants_circulationScaledVorticity (a : EulerSpace3)
    (omega : EulerSpace3 → EulerSpace3) {s lam Γ L : ℝ}
    (hs : 0 < s) (hlam : lam ≠ 0) (hΓ : Γ ≠ 0) (hL : L ≠ 0) :
    FiniteCore.biotSavartHelicity (circulationScaledVorticity a s lam omega) / (lam * Γ) ^ 2 =
      FiniteCore.biotSavartHelicity omega / Γ ^ 2 ∧
    FiniteCore.dimensionlessKineticEnergy (circulationScaledVorticity a s lam omega)
        (lam * Γ) (s * L) =
      FiniteCore.dimensionlessKineticEnergy omega Γ L := by
  constructor
  · rw [biotSavartHelicity_circulationScaledVorticity a omega hs lam]
    field_simp [hlam, hΓ]
  · unfold FiniteCore.dimensionlessKineticEnergy
    rw [kineticEnergy_circulationScaledVorticity a omega hs lam]
    field_simp [hs.ne', hlam, hΓ, hL]

/-- Constructive Ruban witness: for any certified Ruban finite-core field with `c.Γ ≠ 0`,
any target circulation `Γ ≠ 0`, and any positive spatial scale `s > 0`, the similarity-scaled
Ruban field is smooth, compactly supported, divergence-free, has exact Biot–Savart circulation
`Γ` around the scaled normal cross-section boundary, and preserves both the dimensionless
whole-space total helicity ratio and the dimensionless kinetic energy shape factor. -/
theorem ruban_realizes_arbitrary_circulation_with_same_invariants
    (c : FiniteCore.RubanFiniteCoreFieldCertificate) (hcΓ : c.Γ ≠ 0)
    (a : EulerSpace3) {s Γ L : ℝ} (hs : 0 < s) (hΓ : Γ ≠ 0) (hL : L ≠ 0) (t : ℝ) :
    let lam := Γ / c.Γ
    let ω' := circulationScaledVorticity a s lam c.omega
    ContDiff ℝ 1 ω' ∧
    HasCompactSupport ω' ∧
    (∀ y, FiniteCore.rubanFiniteCore_div_x ω' y = 0) ∧
    circulationAlong (FiniteCore.biotSavartVelocity ω')
      (fun θ => a + s • FiniteCore.rubanTubularMap c.g.R0 c.g.b t
        (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ)) 0 (2 * Real.pi) = Γ ∧
    Helicity.total (FiniteCore.rubanFiniteCoreTimeIndependentLift
        (FiniteCore.biotSavartVelocity ω')) univ 0 / Γ ^ 2 =
      Helicity.total (FiniteCore.rubanFiniteCoreTimeIndependentLift
        (FiniteCore.biotSavartVelocity c.omega)) univ 0 / c.Γ ^ 2 ∧
    FiniteCore.dimensionlessKineticEnergy ω' Γ (s * L) =
      FiniteCore.dimensionlessKineticEnergy c.omega c.Γ L := by
  dsimp only
  set lam := Γ / c.Γ
  set ω' := circulationScaledVorticity a s lam c.omega
  have hlam : lam ≠ 0 := div_ne_zero hΓ hcΓ
  have hlamΓ : lam * c.Γ = Γ := by
    change (Γ / c.Γ) * c.Γ = Γ
    field_simp [hcΓ]
  have hSmooth : ContDiff ℝ 1 ω' :=
    (FiniteCore.fluxNormalizedVorticity_contDiff c.omega_contDiff_one a s).const_smul lam
  have hCompact : HasCompactSupport ω' :=
    (FiniteCore.fluxNormalizedVorticity_hasCompactSupport c.omega_hasCompactSupport a hs).smul_left
      (f := fun _ : EulerSpace3 => lam)
  have hDiv : ∀ y, FiniteCore.rubanFiniteCore_div_x ω' y = 0 := by
    intro y
    have hfn := FiniteCore.fluxNormalizedVorticity_contDiff c.omega_contDiff_one a s
    have hfd : fderiv ℝ ω' y =
        lam • fderiv ℝ (FiniteCore.fluxNormalizedVorticity a s c.omega) y := by
      exact ((hfn.differentiable one_ne_zero y).hasFDerivAt.const_smul lam).fderiv
    unfold FiniteCore.rubanFiniteCore_div_x
    rw [hfd]
    change LinearMap.trace ℝ EulerSpace3
      (lam • (fderiv ℝ (FiniteCore.fluxNormalizedVorticity a s c.omega) y).toLinearMap) = 0
    rw [map_smul]
    change lam * FiniteCore.rubanFiniteCore_div_x (FiniteCore.fluxNormalizedVorticity a s c.omega) y = 0
    rw [FiniteCore.fluxNormalizedVorticity_div c.omega_contDiff_one a s y,
      c.omega_div_x_eq_zero, mul_zero, mul_zero]
  have hCirc :
      circulationAlong (FiniteCore.biotSavartVelocity ω')
        (fun θ => a + s • FiniteCore.rubanTubularMap c.g.R0 c.g.b t
          (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ)) 0 (2 * Real.pi) = Γ := by
    unfold circulationAlong
    have hpt (θ : ℝ) :
        ⟪FiniteCore.biotSavartVelocity ω'
            (a + s • FiniteCore.rubanTubularMap c.g.R0 c.g.b t
              (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ)),
          deriv (fun r => a + s • FiniteCore.rubanTubularMap c.g.R0 c.g.b t
              (c.g.aStar * Real.cos r) (c.g.aStar * Real.sin r)) θ⟫_ℝ =
        lam * ⟪c.velocity (FiniteCore.rubanTubularMap c.g.R0 c.g.b t
              (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ)),
          c.g.aStar • FiniteCore.polarTan (FiniteCore.rubanTorusNormal t)
            (FiniteCore.rubanBinormal c.g.R0 c.g.b t) θ⟫_ℝ := by
      have hDeriv :
          HasDerivAt (fun r => a + s • FiniteCore.rubanTubularMap c.g.R0 c.g.b t
              (c.g.aStar * Real.cos r) (c.g.aStar * Real.sin r))
            (s • (c.g.aStar • FiniteCore.polarTan (FiniteCore.rubanTorusNormal t)
              (FiniteCore.rubanBinormal c.g.R0 c.g.b t) θ)) θ :=
        ((FiniteCore.hasDerivAt_rubanCrossSectionLoop c.g.R0 c.g.b t c.g.aStar θ).const_smul
          s).const_add a
      have hInv :
          s⁻¹ • (a + s • FiniteCore.rubanTubularMap c.g.R0 c.g.b t
              (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ) - a) =
            FiniteCore.rubanTubularMap c.g.R0 c.g.b t
              (c.g.aStar * Real.cos θ) (c.g.aStar * Real.sin θ) := by
        rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
      rw [hDeriv.deriv, biotSavartVelocity_circulationScaledVorticity a c.omega hs lam, hInv,
        real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
      change ((lam / s) * s) * ⟪c.velocity _, _⟫_ℝ = _
      congr 1
      field_simp [hs.ne']
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, c.velocity_boundary_circulation_eq_Gamma t, hlamΓ]
  have hInv := dimensionlessInvariants_circulationScaledVorticity a c.omega hs hlam hcΓ hL
  rw [hlamΓ] at hInv
  have hHel :
      Helicity.total (FiniteCore.rubanFiniteCoreTimeIndependentLift
          (FiniteCore.biotSavartVelocity ω')) univ 0 / Γ ^ 2 =
        Helicity.total (FiniteCore.rubanFiniteCoreTimeIndependentLift
          (FiniteCore.biotSavartVelocity c.omega)) univ 0 / c.Γ ^ 2 := by
    rw [FiniteCore.totalHelicity_eq_biotSavartHelicity hSmooth hCompact hDiv 0,
      FiniteCore.totalHelicity_eq_biotSavartHelicity c.omega_contDiff_one
        c.omega_hasCompactSupport c.omega_div_x_eq_zero 0]
    exact hInv.1
  exact ⟨hSmooth, hCompact, hDiv, hCirc, hHel, hInv.2⟩

/-! ### 3. TC07 / D2 scale identifiability and rank-2 observable inversion -/

/-- Kinematic non-identifiability (Story 08 constraint): the relation `Γ = 2π r v` leaves a
one-parameter scaling family `(μ r, v / μ)` at fixed `Γ` and does not fix `Γ` at fixed `r`. -/
theorem circulation_radius_speed_nonidentifiable {Γ r v μ : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hμ : 0 < μ) (hμ1 : μ ≠ 1)
    (hRel : Γ = 2 * Real.pi * r * v) :
    let r' := μ * r
    let v' := v / μ
    0 < r' ∧ 0 < v' ∧ r' ≠ r ∧ v' ≠ v ∧
    Γ = 2 * Real.pi * r' * v' ∧
    FiniteCore.dimensionlessRadius Γ v' r' = FiniteCore.dimensionlessRadius Γ v r := by
  dsimp only
  have hΓ : Γ = 2 * Real.pi * (μ * r) * (v / μ) := by
    rw [hRel]
    field_simp [hμ.ne']
  have hr' : μ * r ≠ r := by
    intro h
    have : (μ - 1) * r = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hμ1 (sub_eq_zero.mp h1)
    · exact hr.ne' h2
  have hv' : v / μ ≠ v := by
    intro h
    have : v = v * μ := (div_eq_iff hμ.ne').mp h
    have : v * (μ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hv.ne' h1
    · exact hμ1 (sub_eq_zero.mp h2)
  refine ⟨mul_pos hμ hr, div_pos hv hμ, hr', hv', hΓ, ?_⟩
  unfold FiniteCore.dimensionlessRadius
  field_simp [hμ.ne']

/-- Separation of the horn-envelope radius `r_c` from a local core radius `a_core`:
given `Γ = 2π r_c v`, the local radius carries an independent slenderness ratio `η = a_core / r_c`,
and two distinct local core radii can share the exact same `(Γ, r_c, v)`. -/
theorem hornRadius_coreRadius_separation {Γ r_c v a_core : ℝ}
    (hr : 0 < r_c) (hv : 0 < v) (hRel : Γ = 2 * Real.pi * r_c * v) :
    a_core = (a_core / r_c) * (Γ / (2 * Real.pi * v)) ∧
    ∀ a₁ a₂ : ℝ, 0 < a₁ → 0 < a₂ → a₁ ≠ a₂ →
      a₁ / r_c ≠ a₂ / r_c ∧ Γ = 2 * Real.pi * r_c * v := by
  constructor
  · rw [hRel]
    field_simp [hr.ne', hv.ne', Real.pi_ne_zero]
  · intro a₁ a₂ _ _ hne
    refine ⟨?_, hRel⟩
    intro heq
    apply hne
    have h := congrArg (· * r_c) heq
    field_simp [hr.ne'] at h
    exact h

/-- Rank-2 identifiability from kinetic energy `E = c_E Γ² L` and helicity `H = S Γ²`
(log-scale exponent matrix `[[1, 2], [0, 2]]`, determinant `2 ≠ 0`):
given known shape factor `c_E > 0` and nonzero topological linking `S ≠ 0`, `(E, H)` uniquely
determine both `Γ > 0` and `L > 0`. -/
theorem independentCirculation_of_energy_and_helicity {Γ L cE S E H : ℝ}
    (hΓ : 0 < Γ) (hL : 0 < L) (hcE : 0 < cE) (hS : S ≠ 0)
    (hE : E = cE * Γ ^ 2 * L) (hH : H = S * Γ ^ 2) :
    Γ = Real.sqrt (H / S) ∧
    L = E * S / (cE * H) ∧
    ∀ Γ' L' : ℝ, 0 < Γ' → 0 < L' →
      E = cE * Γ' ^ 2 * L' → H = S * Γ' ^ 2 → Γ' = Γ ∧ L' = L := by
  have hHne : H ≠ 0 := by
    rw [hH]
    exact mul_ne_zero hS (pow_ne_zero 2 hΓ.ne')
  have hΓeq : Γ = Real.sqrt (H / S) := by
    have hdiv : H / S = Γ ^ 2 := by
      rw [hH]
      field_simp [hS]
    rw [hdiv, Real.sqrt_sq hΓ.le]
  have hLeq : L = E * S / (cE * H) := by
    rw [hE, hH]
    field_simp [hcE.ne', hS, hΓ.ne']
  refine ⟨hΓeq, hLeq, ?_⟩
  intro Γ' L' hΓ' _ hE' hH'
  have hSq : Γ' ^ 2 = Γ ^ 2 := by
    have : S * Γ' ^ 2 = S * Γ ^ 2 := hH'.symm.trans hH
    exact mul_left_cancel₀ hS this
  have hΓeq' : Γ' = Γ := by
    have := congrArg Real.sqrt hSq
    rwa [Real.sqrt_sq hΓ'.le, Real.sqrt_sq hΓ.le] at this
  have hLeq' : L' = L := by
    rw [hΓeq'] at hE'
    exact mul_left_cancel₀ (mul_ne_zero hcE.ne' (pow_ne_zero 2 hΓ.ne')) (hE'.symm.trans hE)
  exact ⟨hΓeq', hLeq'⟩

private theorem eq_of_pow_odd_eq {n : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hn : 0 < n) (hpow : x ^ n = y ^ n) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_left₀ hlt hx.le hn.ne').ne hpow
  · exact (pow_lt_pow_left₀ hgt hy.le hn.ne').ne' hpow

/-- Rank-2 identifiability from kinetic energy `E = c_E Γ² L` and hydrodynamic linear impulse
`P = c_P Γ L²` (log-scale exponent matrix `[[1, 2], [2, 1]]`, determinant `-3 ≠ 0`):
`(E, P)` uniquely determine both `Γ > 0` and `L > 0`. -/
theorem independentCirculation_of_energy_and_impulse {Γ L cE cP E P : ℝ}
    (hΓ : 0 < Γ) (hL : 0 < L) (hcE : 0 < cE) (hcP : 0 < cP)
    (hE : E = cE * Γ ^ 2 * L) (hP : P = cP * Γ * L ^ 2) :
    Γ ^ 3 = cP * E ^ 2 / (cE ^ 2 * P) ∧
    L ^ 3 = cE * P ^ 2 / (cP ^ 2 * E) ∧
    ∀ Γ' L' : ℝ, 0 < Γ' → 0 < L' →
      E = cE * Γ' ^ 2 * L' → P = cP * Γ' * L' ^ 2 → Γ' = Γ ∧ L' = L := by
  have hΓ3 : Γ ^ 3 = cP * E ^ 2 / (cE ^ 2 * P) := by
    rw [hE, hP]
    field_simp [hcE.ne', hcP.ne', hΓ.ne', hL.ne']
  have hL3 : L ^ 3 = cE * P ^ 2 / (cP ^ 2 * E) := by
    rw [hE, hP]
    field_simp [hcE.ne', hcP.ne', hΓ.ne', hL.ne']
  refine ⟨hΓ3, hL3, ?_⟩
  intro Γ' L' hΓ' hL' hE' hP'
  have hΓ3' : Γ' ^ 3 = cP * E ^ 2 / (cE ^ 2 * P) := by
    rw [hE', hP']
    field_simp [hcE.ne', hcP.ne', hΓ'.ne', hL'.ne']
  have hL3' : L' ^ 3 = cE * P ^ 2 / (cP ^ 2 * E) := by
    rw [hE', hP']
    field_simp [hcE.ne', hcP.ne', hΓ'.ne', hL'.ne']
  exact ⟨eq_of_pow_odd_eq hΓ' hΓ (by decide) (hΓ3'.trans hΓ3.symm),
    eq_of_pow_odd_eq hL' hL (by decide) (hL3'.trans hL3.symm)⟩

/-- Rank-2 identifiability from kinetic energy `E = c_E Γ² L` and hydrodynamic angular impulse
`J = c_J Γ L³` (log-scale exponent matrix `[[1, 2], [3, 1]]`, determinant `-5 ≠ 0`):
`(E, J)` uniquely determine both `Γ > 0` and `L > 0`. -/
theorem independentCirculation_of_energy_and_angularImpulse {Γ L cE cJ E J : ℝ}
    (hΓ : 0 < Γ) (hL : 0 < L) (hcE : 0 < cE) (hcJ : 0 < cJ)
    (hE : E = cE * Γ ^ 2 * L) (hJ : J = cJ * Γ * L ^ 3) :
    Γ ^ 5 = cJ * E ^ 3 / (cE ^ 3 * J) ∧
    L ^ 5 = cE * J ^ 2 / (cJ ^ 2 * E) ∧
    ∀ Γ' L' : ℝ, 0 < Γ' → 0 < L' →
      E = cE * Γ' ^ 2 * L' → J = cJ * Γ' * L' ^ 3 → Γ' = Γ ∧ L' = L := by
  have hΓ5 : Γ ^ 5 = cJ * E ^ 3 / (cE ^ 3 * J) := by
    rw [hE, hJ]
    field_simp [hcE.ne', hcJ.ne', hΓ.ne', hL.ne']
  have hL5 : L ^ 5 = cE * J ^ 2 / (cJ ^ 2 * E) := by
    rw [hE, hJ]
    field_simp [hcE.ne', hcJ.ne', hΓ.ne', hL.ne']
  refine ⟨hΓ5, hL5, ?_⟩
  intro Γ' L' hΓ' hL' hE' hJ'
  have hΓ5' : Γ' ^ 5 = cJ * E ^ 3 / (cE ^ 3 * J) := by
    rw [hE', hJ']
    field_simp [hcE.ne', hcJ.ne', hΓ'.ne', hL'.ne']
  have hL5' : L' ^ 5 = cE * J ^ 2 / (cJ ^ 2 * E) := by
    rw [hE', hJ']
    field_simp [hcE.ne', hcJ.ne', hΓ'.ne', hL'.ne']
  exact ⟨eq_of_pow_odd_eq hΓ' hΓ (by decide) (hΓ5'.trans hΓ5.symm),
    eq_of_pow_odd_eq hL' hL (by decide) (hL5'.trans hL5.symm)⟩

/-- Rank-1 degeneracy witness: circulation-only observables `(Γ, S Γ²)` (exponent matrix
`[[0, 1], [0, 2]]`, determinant `0`) leave the length scale `L` completely unidentifiable. -/
theorem circulation_and_helicity_not_length_identifiable (Γ S : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ L' : ℝ, 0 < L' ∧ L' ≠ L ∧ (Γ, S * Γ ^ 2) = (Γ, S * Γ ^ 2) :=
  ⟨2 * L, by linarith, by linarith, rfl⟩

/-! ### 4. D4 / T029 / T026 quantized phase-winding route to circulation -/

/-- Madelung phase quantization along a loop: if the tangential velocity along `γ` equals
`κ θ'` for a differentiable phase `θ` with integer winding `θ(2π) - θ(0) = 2π n`, then the
oriented circulation equals `2π n κ`. -/
theorem quantizedCirculation_of_phaseWinding {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {u : E → E} {γ : ℝ → E} {θ : ℝ → ℝ} {κ : ℝ} {n : ℤ}
    (hθ : ∀ s ∈ [[(0 : ℝ), 2 * Real.pi]], DifferentiableAt ℝ θ s)
    (hInt : IntervalIntegrable (deriv θ) volume 0 (2 * Real.pi))
    (hWind : θ (2 * Real.pi) - θ 0 = 2 * Real.pi * (n : ℝ))
    (hVel : ∀ s ∈ [[(0 : ℝ), 2 * Real.pi]],
      ⟪u (γ s), deriv γ s⟫_ℝ = FiniteCore.hydroVelocity κ (deriv θ s)) :
    circulationAlong u γ 0 (2 * Real.pi) = 2 * Real.pi * (n : ℝ) * κ := by
  unfold circulationAlong
  rw [intervalIntegral.integral_congr hVel]
  simp only [FiniteCore.hydroVelocity]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => (hθ s hs).hasDerivAt) hInt,
    hWind]
  ring

/-- In the fundamental winding sector `n = ±1` with `κ > 0`, phase quantization selects
`|Γ| = 2π κ` uniquely up to orientation sign. -/
theorem fundamentalWinding_abs_circulation {κ Γ : ℝ} {n : ℤ}
    (hκ : 0 < κ) (hn : n = 1 ∨ n = -1) (hΓ : Γ = 2 * Real.pi * (n : ℝ) * κ) :
    |Γ| = 2 * Real.pi * κ ∧ Γ ≠ 0 := by
  have habs : |(n : ℝ)| = 1 := by
    rcases hn with rfl | rfl <;> norm_num
  have h1 : |Γ| = 2 * Real.pi * κ := by
    rw [hΓ, abs_mul, abs_mul, habs, abs_of_pos Real.two_pi_pos, abs_of_pos hκ]
    ring
  refine ⟨h1, ?_⟩
  intro h0
  rw [h0, abs_zero] at h1
  linarith [mul_pos Real.two_pi_pos hκ]

/-- Link to T026: a nonzero quantized circulation period (`κ ≠ 0`, `n ≠ 0`) around a closed `C¹`
loop obstructs the existence of any global `C¹` scalar potential along that loop. -/
theorem quantizedCirculation_obstructs_global_potential
    {u : Helicity.SpaceTime → EulerSpace3} {t : ℝ} {γ : ℝ → EulerSpace3} {θ : ℝ → ℝ}
    {κ : ℝ} {n : ℤ} (hClosed : γ 0 = γ (2 * Real.pi))
    (hγ : ∀ s ∈ [[(0 : ℝ), 2 * Real.pi]], DifferentiableAt ℝ γ s)
    (hθ : ∀ s ∈ [[(0 : ℝ), 2 * Real.pi]], DifferentiableAt ℝ θ s)
    (hIntθ : IntervalIntegrable (deriv θ) volume 0 (2 * Real.pi))
    (hWind : θ (2 * Real.pi) - θ 0 = 2 * Real.pi * (n : ℝ))
    (hVel : ∀ s ∈ [[(0 : ℝ), 2 * Real.pi]],
      ⟪u (t, γ s), deriv γ s⟫_ℝ = FiniteCore.hydroVelocity κ (deriv θ s))
    (hκ : κ ≠ 0) (hn : n ≠ 0) :
    ¬ ∃ φ : Helicity.ScalarField,
      (∀ s ∈ [[(0 : ℝ), 2 * Real.pi]], DifferentiableAt ℝ φ (t, γ s)) ∧
      (∀ s ∈ [[(0 : ℝ), 2 * Real.pi]], ∀ i,
        Helicity.components u i (t, γ s) = Helicity.grad φ i (t, γ s)) := by
  have hIntU : IntervalIntegrable (fun s => ⟪u (t, γ s), deriv γ s⟫_ℝ) volume 0 (2 * Real.pi) :=
    (hIntθ.const_mul κ).congr (fun s hs => (hVel s (uIoc_subset_uIcc hs)).symm)
  have hPer : FiniteCore.spatialCirculation u t γ 0 (2 * Real.pi) ≠ 0 := by
    change circulationAlong (fun x => u (t, x)) γ 0 (2 * Real.pi) ≠ 0
    rw [quantizedCirculation_of_phaseWinding hθ hIntθ hWind hVel]
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact mul_ne_zero (mul_ne_zero Real.two_pi_pos.ne' hnR) hκ
  exact FiniteCore.no_global_potential_of_nonzero_period hClosed hγ hIntU hPer

/-- Combining an independent quantized circulation `Γ = 2π n κ` (`κ > 0`) with an independent
swirl speed `v > 0` fixes the T024 Option-B stationary core radius to `|n| κ / v`. -/
theorem quantizedCirculation_selects_t024_radius {κ v Γ : ℝ} {n : ℤ}
    (hκ : 0 < κ) (hv : 0 < v) (hΓ : Γ = 2 * Real.pi * (n : ℝ) * κ) :
    FiniteCore.stationaryRadius Γ FiniteCore.optionB_logCoefficient v =
      |(n : ℝ)| * κ / v := by
  rw [FiniteCore.targetFree_stationaryRadius, hΓ, abs_mul, abs_mul,
    abs_of_pos Real.two_pi_pos, abs_of_pos hκ]
  field_simp [Real.pi_ne_zero, hv.ne']

/-! ### 5. D0 / T007 / T033 provenance contrast and SI dimensions -/

/-- Calibrated contrast: the Canon formula `Γ₀ = 2π r_c v_*` with `r_c = α ħ / (2 m_e c)` and
`v_* = α c / 2` cancels `c` identically and equals `π α² ħ / (2 m_e)`, exposing its algebraic
dependence on `α` and `m_e`. -/
theorem calibratedCirculation_eq_alpha_sq_hbar_div_electronMass
    {α hbar m_e c : ℝ} (hm : m_e ≠ 0) (hc : c ≠ 0) :
    let v_star := α * c / 2
    let r_c := α * hbar / (2 * m_e * c)
    2 * Real.pi * r_c * v_star = Real.pi * α ^ 2 * hbar / (2 * m_e) := by
  dsimp only
  field_simp [hm, hc]

/-- Formal provenance guard (D0 / T033): unresolved and target-dependent circulation routes are
distinct from verified independent provenance. -/
theorem independentCirculation_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified := by
  decide

open MechanicalDimension in
/-- SI dimensional consistency of circulation and its two-parameter Biot–Savart observables. -/
theorem independentCirculation_dimensions :
    let circulation : MechanicalDimension := lengthDimension * speed
    let specificEnergy : MechanicalDimension := ⟨0, 5, -2⟩
    let specificHelicity : MechanicalDimension := ⟨0, 4, -2⟩
    let hydroImpulse : MechanicalDimension := ⟨0, 4, -1⟩
    let hydroAngularImpulse : MechanicalDimension := ⟨0, 5, -1⟩
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    circulation = ⟨0, 2, -1⟩ ∧
    specificEnergy / (circulation ^ (2 : ℕ) * lengthDimension) = dimensionless ∧
    specificHelicity / circulation ^ (2 : ℕ) = dimensionless ∧
    hydroImpulse / (circulation * lengthDimension ^ (2 : ℕ)) = dimensionless ∧
    hydroAngularImpulse / (circulation * lengthDimension ^ (3 : ℕ)) = dimensionless ∧
    massDensity * specificEnergy = energy := by
  decide

end

end SST
