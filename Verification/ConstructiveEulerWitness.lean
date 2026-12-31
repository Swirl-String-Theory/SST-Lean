import Verification.RubanPressureResidual

/-! Whole-space and local analytic controls for the T064 equilibrium criterion. -/

namespace SST.Verification.ConstructiveEulerWitness

open FiniteCore Set MeasureTheory
open scoped ContDiff InnerProductSpace Interval

noncomputable section

local notation "E" => EulerSpace3
private abbrev coord (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem fromCoordinates_apply (a : Fin 3 → ℝ) (i : Fin 3) :
    Helicity.fromCoordinates a i = a i := rfl

private theorem fderiv_coordinate {v : E → E} {x : E} (hv : DifferentiableAt ℝ v x)
    (w : E) (i : Fin 3) :
    fderiv ℝ v x w i = fderiv ℝ (fun y => v y i) x w := by
  have h := (coord i).hasFDerivAt.comp x hv.hasFDerivAt
  change HasFDerivAt (fun y => v y i) _ x at h
  rw [h.fderiv]
  rfl

private theorem div_eq_diagonal (v : E → E) (x : E) :
    rubanFiniteCore_div_x v x =
      ∑ i : Fin 3, (fderiv ℝ v x ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) i := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [rubanFiniteCore_div_x, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

/-- The unit-amplitude ABC velocity in the standard right-handed frame. -/
def abcBeltramiVelocity (x : E) : E :=
  Helicity.fromCoordinates ![Real.sin (x 2) + Real.cos (x 1),
    Real.sin (x 0) + Real.cos (x 2), Real.sin (x 1) + Real.cos (x 0)]

theorem abcBeltramiVelocity_contDiff : ContDiff ℝ ∞ abcBeltramiVelocity := by
  let F : E → Helicity.Coordinates := fun x => ![Real.sin (x 2) + Real.cos (x 1),
    Real.sin (x 0) + Real.cos (x 2), Real.sin (x 1) + Real.cos (x 0)]
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (coord 2).contDiff.sin.add (coord 1).contDiff.cos
    · exact (coord 0).contDiff.sin.add (coord 2).contDiff.cos
    · exact (coord 1).contDiff.sin.add (coord 0).contDiff.cos
  exact Helicity.fromCoordinates.toContinuousLinearMap.contDiff.comp hF

theorem abcBeltramiVelocity_ne_zero : abcBeltramiVelocity ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : E => v 0) (congrFun h (0 : E))
  norm_num [abcBeltramiVelocity, fromCoordinates_apply] at h0

private theorem abc_derivative (x w : E) (i : Fin 3) :
    fderiv ℝ abcBeltramiVelocity x w i =
      (![Real.cos (x 2) * w 2 - Real.sin (x 1) * w 1,
        Real.cos (x 0) * w 0 - Real.sin (x 2) * w 2,
        Real.cos (x 1) * w 1 - Real.sin (x 0) * w 0] : Fin 3 → ℝ) i := by
  rw [fderiv_coordinate (abcBeltramiVelocity_contDiff.differentiable (by simp) x)]
  have hs (j : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).sin
  have hc (j : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).cos
  fin_cases i
  · change fderiv ℝ (fun y => Real.sin (coord 2 y) + Real.cos (coord 1 y)) x w = _
    have h := (hs 2).add (hc 1)
    change HasFDerivAt (fun y => Real.sin (coord 2 y) + Real.cos (coord 1 y)) _ x at h
    rw [h.fderiv]
    change Real.cos (x 2) * w 2 + -Real.sin (x 1) * w 1 = Real.cos (x 2) * w 2 - Real.sin (x 1) * w 1
    ring
  · change fderiv ℝ (fun y => Real.sin (coord 0 y) + Real.cos (coord 2 y)) x w = _
    have h := (hs 0).add (hc 2)
    change HasFDerivAt (fun y => Real.sin (coord 0 y) + Real.cos (coord 2 y)) _ x at h
    rw [h.fderiv]
    change Real.cos (x 0) * w 0 + -Real.sin (x 2) * w 2 = Real.cos (x 0) * w 0 - Real.sin (x 2) * w 2
    ring
  · change fderiv ℝ (fun y => Real.sin (coord 1 y) + Real.cos (coord 0 y)) x w = _
    have h := (hs 1).add (hc 0)
    change HasFDerivAt (fun y => Real.sin (coord 1 y) + Real.cos (coord 0 y)) _ x at h
    rw [h.fderiv]
    change Real.cos (x 1) * w 1 + -Real.sin (x 0) * w 0 = Real.cos (x 1) * w 1 - Real.sin (x 0) * w 0
    ring

theorem abcBeltramiVelocity_div (x : E) : rubanFiniteCore_div_x abcBeltramiVelocity x = 0 := by
  rw [div_eq_diagonal, Fin.sum_univ_three]
  simp [abc_derivative, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private theorem stationary_partial {v : E → E} (hv : DifferentiableAt ℝ v x)
    (t : ℝ) (i j : Fin 3) :
    Helicity.spacePartial i (Helicity.components (fun q => v q.2) j) (t, x) =
      fderiv ℝ v x (EuclideanSpace.basisFun (Fin 3) ℝ i) j := by
  have hS : HasFDerivAt (fun q : ℝ × E => q.2) (ContinuousLinearMap.snd ℝ ℝ E) (t, x) :=
    hasFDerivAt_snd
  have h := ((coord j).hasFDerivAt.comp x hv.hasFDerivAt).comp (t, x) hS
  change HasFDerivAt (fun q : ℝ × E => (v q.2) j) _ (t, x) at h
  change fderiv ℝ (fun q : ℝ × E => (v q.2) j) (t, x) (Helicity.spaceDirection i) = _
  rw [h.fderiv]
  rfl

theorem abcBeltramiVelocity_curl (t : ℝ) (x : E) :
    ThinTube.vorticity (fun q => abcBeltramiVelocity q.2) (t, x) = abcBeltramiVelocity x := by
  have hv := abcBeltramiVelocity_contDiff.differentiable (by simp) x
  let u := Helicity.components (fun q => abcBeltramiVelocity q.2)
  ext i
  fin_cases i
  · change Helicity.spacePartial 1 (u 2) (t, x) - Helicity.spacePartial 2 (u 1) (t, x) = _
    rw [stationary_partial hv, stationary_partial hv]
    simp [abc_derivative, abcBeltramiVelocity, fromCoordinates_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, add_comm]
  · change Helicity.spacePartial 2 (u 0) (t, x) - Helicity.spacePartial 0 (u 2) (t, x) = _
    rw [stationary_partial hv, stationary_partial hv]
    simp [abc_derivative, abcBeltramiVelocity, fromCoordinates_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, add_comm]
  · change Helicity.spacePartial 0 (u 1) (t, x) - Helicity.spacePartial 1 (u 0) (t, x) = _
    rw [stationary_partial hv, stationary_partial hv]
    simp [abc_derivative, abcBeltramiVelocity, fromCoordinates_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, add_comm]

/-- Bernoulli pressure of the stationary Beltrami witness. -/
def abcPressure (x : E) : ℝ := -(‖abcBeltramiVelocity x‖ ^ 2 * (1 / 2))

theorem abcPressure_contDiff : ContDiff ℝ ∞ abcPressure :=
  ((abcBeltramiVelocity_contDiff.norm_sq ℝ).mul contDiff_const).neg

private theorem abc_convective_pairing (x w : E) :
    ⟪fderiv ℝ abcBeltramiVelocity x (abcBeltramiVelocity x), w⟫_ℝ =
      ⟪abcBeltramiVelocity x, fderiv ℝ abcBeltramiVelocity x w⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, abc_derivative, abcBeltramiVelocity,
    fromCoordinates_apply]
  ring

theorem abcPressure_hasFDerivAt (x : E) : HasFDerivAt abcPressure
    ((EulerRigidMotion.translation (0 : E)).pressureForm abcBeltramiVelocity x) x := by
  have hsq := ((abcBeltramiVelocity_contDiff.differentiable (by simp) x).hasFDerivAt).norm_sq
  have h := (hsq.mul_const (1 / 2)).neg
  refine h.congr_fderiv ?_
  ext w
  simp [EulerRigidMotion.pressureForm, EulerRigidMotion.translation_bodyAcceleration,
    innerSL_apply_apply, abc_convective_pairing]

/-- A nonzero global smooth Euler solution, periodic in the three coordinates. -/
theorem abcBeltramiVelocity_euler :
    IncompressibleEulerOn (fun q => abcBeltramiVelocity q.2)
      (fun q => abcPressure q.2) univ univ := by
  let M := EulerRigidMotion.translation (0 : E)
  have he := M.euler_of_bodyPressure abcBeltramiVelocity_contDiff abcBeltramiVelocity_div
    abcPressure_contDiff abcPressure_hasFDerivAt
  have hv : M.velocity abcBeltramiVelocity = fun q => abcBeltramiVelocity q.2 := by
    funext q
    simp [M, EulerRigidMotion.velocity, EulerRigidMotion.bodyPoint, EulerRigidMotion.translation]
    rfl
  have hp : abcPressure ∘ M.bodyPoint = fun q => abcPressure q.2 := by
    funext q
    simp [M, EulerRigidMotion.bodyPoint, EulerRigidMotion.translation]
    rfl
  rwa [hv, hp] at he

private def radialSq (x : E) : ℝ := x 0 ^ 2 + x 1 ^ 2

private theorem radialSq_smooth : ContDiff ℝ ∞ radialSq :=
  ((coord 0).contDiff.pow 2).add ((coord 1).contDiff.pow 2)

private theorem radialSq_derivative (x w : E) :
    fderiv ℝ radialSq x w = 2 * (x 0 * w 0 + x 1 * w 1) := by
  have h := (((coord 0).hasFDerivAt (x := x)).pow 2).add
    (((coord 1).hasFDerivAt (x := x)).pow 2)
  change HasFDerivAt radialSq _ x at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Nat.reduceSub, pow_one]
  change (2 • x 0) * w 0 + (2 • x 1) * w 1 = _
  simp only [two_nsmul]
  ring

/-- Cylindrical swirl with the same smooth flat cutoff used for Ruban cores. -/
def swirlColumnVelocity (x : E) : E :=
  let f := rubanFiniteCoreRho (radialSq x)
  Helicity.fromCoordinates ![-f * x 1, f * x 0, 0]

theorem swirlColumnVelocity_contDiff : ContDiff ℝ ∞ swirlColumnVelocity := by
  let f := fun x => rubanFiniteCoreRho (radialSq x)
  let F : E → Helicity.Coordinates := fun x => ![-f x * x 1, f x * x 0, 0]
  have hf : ContDiff ℝ ∞ f := rubanFiniteCoreRho_contDiff.comp radialSq_smooth
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf.neg.mul (coord 1).contDiff
    · exact hf.mul (coord 0).contDiff
    · exact contDiff_const
  exact Helicity.fromCoordinates.toContinuousLinearMap.contDiff.comp hF

/-- The column vanishes outside the closed unit disk in the transverse plane. -/
theorem swirlColumnVelocity_eq_zero_of_one_le (x : E) (h : 1 ≤ x 0 ^ 2 + x 1 ^ 2) :
    swirlColumnVelocity x = 0 := by
  ext i
  have hf := rubanFiniteCoreRho_eq_zero_of_one_le (show 1 ≤ radialSq x from h)
  fin_cases i <;> simp [swirlColumnVelocity, hf, fromCoordinates_apply]

theorem swirlColumnVelocity_ne_zero : swirlColumnVelocity ≠ 0 := by
  intro h
  let x := Helicity.fromCoordinates ![(1 : ℝ) / 2, 0, 0]
  have hs : radialSq x < 1 := by norm_num [x, radialSq, fromCoordinates_apply]
  have hf := rubanFiniteCoreRho_pos_of_lt_one hs
  have hz := congrArg (fun v : E => v 1) (congrFun h x)
  have hx : x 0 = 1 / 2 := rfl
  change rubanFiniteCoreRho (radialSq x) * x 0 = 0 at hz
  rw [hx] at hz
  linarith

private theorem swirl_derivative (x w : E) (i : Fin 3) :
    let f := rubanFiniteCoreRho (radialSq x)
    let df := deriv rubanFiniteCoreRho (radialSq x) *
      (2 * (x 0 * w 0 + x 1 * w 1))
    fderiv ℝ swirlColumnVelocity x w i =
      (![-df * x 1 - f * w 1, df * x 0 + f * w 0, 0] : Fin 3 → ℝ) i := by
  dsimp only
  rw [fderiv_coordinate (swirlColumnVelocity_contDiff.differentiable (by simp) x)]
  let g := fun y : E => rubanFiniteCoreRho (radialSq y)
  let D := deriv rubanFiniteCoreRho (radialSq x) • fderiv ℝ radialSq x
  have hg : HasFDerivAt g D x :=
    ((rubanFiniteCoreRho_contDiff.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
      ((radialSq_smooth.differentiable (by simp) x).hasFDerivAt)
  have hgApply : D w = deriv rubanFiniteCoreRho (radialSq x) *
      (2 * (x 0 * w 0 + x 1 * w 1)) := by
    change deriv rubanFiniteCoreRho (radialSq x) * fderiv ℝ radialSq x w = _
    rw [radialSq_derivative]
  fin_cases i
  · change fderiv ℝ (fun y => -g y * coord 1 y) x w = _
    have h := hg.neg.mul (coord 1).hasFDerivAt
    change HasFDerivAt (fun y => -g y * coord 1 y) _ x at h
    rw [h.fderiv]
    change -g x * w 1 + x 1 * -(D w) = _
    rw [hgApply]
    change _ = -(deriv rubanFiniteCoreRho (radialSq x) * (2 * (x 0 * w 0 + x 1 * w 1))) *
      x 1 - g x * w 1
    ring
  · change fderiv ℝ (fun y => g y * coord 0 y) x w = _
    have h := hg.mul (coord 0).hasFDerivAt
    change HasFDerivAt (fun y => g y * coord 0 y) _ x at h
    rw [h.fderiv]
    change g x * w 0 + x 0 * D w = _
    rw [hgApply]
    change _ = (deriv rubanFiniteCoreRho (radialSq x) * (2 * (x 0 * w 0 + x 1 * w 1))) *
      x 0 + g x * w 0
    ring
  · change fderiv ℝ (fun _ : E => (0 : ℝ)) x w = 0
    simp

theorem swirlColumnVelocity_div (x : E) : rubanFiniteCore_div_x swirlColumnVelocity x = 0 := by
  rw [div_eq_diagonal, Fin.sum_univ_three]
  simp [swirl_derivative, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  ring

open RubanPressureResidual in
private theorem spin_coordinate (Ω : ℝ) (x : E) (i : Fin 3) :
    (zAxisRigidMotion 0 Ω).spin x i = (![-Ω * x 1, Ω * x 0, 0] : Fin 3 → ℝ) i := by
  rw [zAxisRigidMotion_spin_apply]
  fin_cases i <;> simp [axis, fromCoordinates_apply, cross_apply_zero,
    cross_apply_one, cross_apply_two, mul_neg]

open RubanPressureResidual in
theorem swirlColumn_bodyAcceleration (Ω : ℝ) (x : E) :
    (zAxisRigidMotion 0 Ω).bodyAcceleration swirlColumnVelocity x =
      Helicity.fromCoordinates ![-(rubanFiniteCoreRho (radialSq x))^2 * x 0,
        -(rubanFiniteCoreRho (radialSq x))^2 * x 1, 0] := by
  have hDrift : (zAxisRigidMotion 0 Ω).drift = 0 := rfl
  ext i
  simp only [EulerRigidMotion.bodyAcceleration, hDrift, sub_zero, PiLp.add_apply, fromCoordinates_apply]
  rw [swirl_derivative, spin_coordinate]
  fin_cases i <;>
    simp [swirlColumnVelocity, spin_coordinate, PiLp.sub_apply, fromCoordinates_apply] <;> ring

private def columnPressurePrimitive (s : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..s, rubanFiniteCoreRho a ^ 2 / 2

private theorem columnPressurePrimitive_deriv (s : ℝ) :
    HasDerivAt columnPressurePrimitive (rubanFiniteCoreRho s ^ 2 / 2) s := by
  have h : Continuous (fun a => rubanFiniteCoreRho a ^ 2 / 2) :=
    (rubanFiniteCoreRho_continuous.pow 2).div_const 2
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Centrifugal pressure, normalized at the column axis. -/
def swirlColumnPressure (x : E) : ℝ := columnPressurePrimitive (radialSq x)

theorem swirlColumnPressure_contDiff : ContDiff ℝ ∞ swirlColumnPressure := by
  have hPrimitive : ContDiff ℝ ∞ columnPressurePrimitive := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (columnPressurePrimitive_deriv s).differentiableAt, ?_⟩
    have h : deriv columnPressurePrimitive = fun s => rubanFiniteCoreRho s ^ 2 / 2 :=
      funext fun s => (columnPressurePrimitive_deriv s).deriv
    rw [h]
    exact (rubanFiniteCoreRho_contDiff.pow 2).div_const 2
  exact hPrimitive.comp radialSq_smooth

open RubanPressureResidual in
theorem swirlColumnPressure_hasFDerivAt (Ω : ℝ) (x : E) :
    HasFDerivAt swirlColumnPressure ((zAxisRigidMotion 0 Ω).pressureForm swirlColumnVelocity x) x := by
  have h := (columnPressurePrimitive_deriv (radialSq x)).comp_hasFDerivAt x
    ((radialSq_smooth.differentiable (by simp) x).hasFDerivAt)
  refine h.congr_fderiv ?_
  ext w
  simp [EulerRigidMotion.pressureForm, swirlColumn_bodyAcceleration, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_three, fromCoordinates_apply, radialSq_derivative]
  ring

open RubanPressureResidual in
theorem swirlColumnVelocity_euler (Ω : ℝ) :
    IncompressibleEulerOn ((zAxisRigidMotion 0 Ω).velocity swirlColumnVelocity)
      (swirlColumnPressure ∘ (zAxisRigidMotion 0 Ω).bodyPoint) univ univ :=
  (zAxisRigidMotion 0 Ω).euler_of_bodyPressure swirlColumnVelocity_contDiff
    swirlColumnVelocity_div swirlColumnPressure_contDiff (swirlColumnPressure_hasFDerivAt Ω)

/-- Translation changes the meridional streamfunction by the harmonic rigid-drift term. -/
def relativeStream (ψ : ℝ × ℝ → ℝ) (U : ℝ) (x : ℝ × ℝ) : ℝ :=
  ψ x - U * x.1 ^ 2 / 2

def bernoulliPrimitive (F : ℝ → ℝ) (s : ℝ) : ℝ := -(∫ a in (0 : ℝ)..s, F a)

/-- In the frame (radial, azimuthal, axial), the Lamb vector of a swirl-free
meridional field with ωφ/r = F(q) is the gradient of −∫₀^q F, where
q = ψ − Ur²/2. The cylinder axis and distributional interfaces are excluded. -/
theorem axisymmetric_gradShafranov_lamb_is_gradient {ψ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hF : Continuous F) {U : ℝ} {x : ℝ × ℝ} (hr : 0 < x.1)
    (hq : DifferentiableAt ℝ (relativeStream ψ U) x) :
    ∃ B : ℝ × ℝ → ℝ, B = bernoulliPrimitive F ∘ relativeStream ψ U ∧
      HasFDerivAt B
        (-F (relativeStream ψ U x) • fderiv ℝ (relativeStream ψ U) x) x ∧
      let D := fderiv ℝ (relativeStream ψ U) x
      let v := Helicity.fromCoordinates ![-D (0, 1) / x.1, 0, D (1, 0) / x.1]
      let vort := Helicity.fromCoordinates ![0, x.1 * F (relativeStream ψ U x), 0]
      ThinTube.cross v vort =
        Helicity.fromCoordinates ![fderiv ℝ B x (1, 0), 0, fderiv ℝ B x (0, 1)] := by
  let q := relativeStream ψ U
  have hPrimitive : HasDerivAt (bernoulliPrimitive F) (-F (q x)) (q x) :=
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).neg
  have hB := hPrimitive.comp_hasFDerivAt x hq.hasFDerivAt
  refine ⟨bernoulliPrimitive F ∘ q, rfl, hB, ?_⟩
  dsimp only
  rw [hB.fderiv]
  ext i
  fin_cases i <;>
    simp [fromCoordinates_apply, cross_apply_zero, cross_apply_one, cross_apply_two] <;>
    field_simp [hr.ne'] <;> ring

private def unitAxis (i : Fin 3) : E := EuclideanSpace.single i 1

private def shearStretch : E →L[ℝ] E :=
  (coord 0 + coord 1).smulRight (unitAxis 0) +
    (coord 1).smulRight (unitAxis 1) - (coord 2).smulRight (2 • unitAxis 2)

def pressureDefect (v : E → E) (x : E) : ℝ :=
  let D := fderiv ℝ ((EulerRigidMotion.translation (0 : E)).pressureForm v) x
  D (unitAxis 0) (unitAxis 1) - D (unitAxis 1) (unitAxis 0)

private theorem shearStretch_div (k : ℝ) (x : E) :
    rubanFiniteCore_div_x (k • shearStretch : E →L[ℝ] E) x = 0 := by
  rw [div_eq_diagonal, (k • shearStretch : E →L[ℝ] E).hasFDerivAt.fderiv, Fin.sum_univ_three]
  simp [shearStretch, unitAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  ring

private theorem shearStretch_pressureDefect (k : ℝ) (x : E) :
    pressureDefect (k • shearStretch : E →L[ℝ] E) x = 2 * k^2 := by
  let L : E →L[ℝ] E := k • shearStretch
  let P : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp (-(L ∘L L))
  have hform : (EulerRigidMotion.translation (0 : E)).pressureForm L = P := by
    funext y
    simp [P, EulerRigidMotion.pressureForm, EulerRigidMotion.translation_bodyAcceleration,
      L.hasFDerivAt.fderiv]
  change fderiv ℝ ((EulerRigidMotion.translation (0 : E)).pressureForm L) x (unitAxis 0)
    (unitAxis 1) - fderiv ℝ ((EulerRigidMotion.translation (0 : E)).pressureForm L) x
      (unitAxis 1) (unitAxis 0) = _
  rw [hform, P.hasFDerivAt.fderiv]
  simp [P, L, innerSL_apply_apply, PiLp.inner_apply,
    shearStretch, unitAxis, EuclideanSpace.single]
  ring

/-- Incompressibility and an arbitrarily small nonzero T064 closedness defect
in a fixed unit coordinate plane can coexist with absence of global smooth
Euler pressure. The defect is uniform in space for this linear field. -/
theorem numericalResidualSmall_not_existence_proof (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : E → E, ContDiff ℝ ∞ v ∧ (∀ x, rubanFiniteCore_div_x v x = 0) ∧
      (∀ x, 0 < pressureDefect v x ∧ pressureDefect v x < δ) ∧
      ¬ (∃ p : Helicity.ScalarField, ContDiff ℝ ∞ p ∧
        IncompressibleEulerOn ((EulerRigidMotion.translation (0 : E)).velocity v) p univ univ) := by
  let k := min δ 1 / 4
  have hk : 0 < k := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have hkδ : k ≤ δ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hk1 : k ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let L : E →L[ℝ] E := k • shearStretch
  refine ⟨L, L.contDiff, shearStretch_div k, ?_, ?_⟩
  · intro x
    change 0 < pressureDefect (k • shearStretch : E →L[ℝ] E) x ∧ _
    rw [shearStretch_pressureDefect]
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left hk1 hk.le]
  · rintro ⟨p, hp, he⟩
    have hc := (EulerRigidMotion.translation (0 : E)).pressureForm_closed_of_euler
      L.contDiff (hp.of_le (by simp)) he 0 (unitAxis 0) (unitAxis 1)
    have hz : pressureDefect L 0 = 0 := sub_eq_zero.mpr hc
    change pressureDefect (k • shearStretch : E →L[ℝ] E) 0 = 0 at hz
    rw [shearStretch_pressureDefect] at hz
    exact (by positivity : 0 < 2 * k^2).ne' hz

#print axioms abcBeltramiVelocity_contDiff
#print axioms abcBeltramiVelocity_ne_zero
#print axioms abcBeltramiVelocity_div
#print axioms abcBeltramiVelocity_curl
#print axioms abcBeltramiVelocity_euler
#print axioms swirlColumnVelocity_contDiff
#print axioms swirlColumnVelocity_eq_zero_of_one_le
#print axioms swirlColumnVelocity_ne_zero
#print axioms swirlColumnVelocity_div
#print axioms swirlColumnPressure_hasFDerivAt
#print axioms swirlColumnVelocity_euler
#print axioms axisymmetric_gradShafranov_lamb_is_gradient
#print axioms numericalResidualSmall_not_existence_proof

end
end SST.Verification.ConstructiveEulerWitness
