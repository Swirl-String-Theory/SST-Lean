import Mathlib.LinearAlgebra.Matrix.PosDef
import SST.FiniteCore.RubanTubularCovariance
import SST.FiniteCore.RubanTubularImage
import SST.FiniteCore.RubanFiniteCoreFieldCertificate

/-! Local Gram metrics of the twisted Ruban tube. The existing chart uses an
angular longitudinal parameter. Rescaling its longitudinal tangent by the
reciprocal speed expresses the metric in arclength directions. -/

namespace SST.FiniteCore

open Matrix
open scoped ContDiff InnerProductSpace

noncomputable section

/-- The phase-frame tangential Jacobian factor at the given rotated labels. -/
def rubanRotatedFactor (R b : ℝ) (χ : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  let k := TwistClosure.rotatedCurvature (rubanKappa1 R b t) (rubanKappa2 R b t) (χ t)
  TwistClosure.tubularJacobian k.1 k.2 x y

/-- Rotation rate per unit arclength of the rotated normal plane. -/
def rubanRotatedConnection (R b : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (⟪rubanBinormal R b t, deriv rubanTorusNormal t⟫_ℝ + deriv χ t) / rubanSpeed R b t

/-- Equal-arclength winding adds a constant connection `2πm/L`, where the
physical period length is `R * rubanSpeedFactorPeriod b`. -/
theorem rubanRotatedConnection_arclength {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (m : ℤ) (t : ℝ) :
    rubanRotatedConnection R b (rubanArclengthWindingPhase b m) t =
      rubanRotatedConnection R b (fun _ => 0) t +
        (2 * Real.pi * m) / (R * rubanSpeedFactorPeriod b) := by
  have hs := (rubanSpeedFactor_pos (t := t) hb0 hb1).ne'
  have hL := (rubanSpeedFactorPeriod_pos hb0 hb1).ne'
  rw [rubanRotatedConnection, rubanRotatedConnection, deriv_const, add_zero,
    rubanArclengthWindingPhase_deriv_eq m hb0 hb1, rubanSpeed_eq_R0_speedFactor hR.le]
  field_simp [hR.ne', hs, hL]

private theorem nativeLongitudinal {R b : ℝ} (hR : 0 < R) (hb : |b| < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (t x y : ℝ) :
    deriv (rubanCenterline R b) t + x • deriv rubanTorusNormal t +
        y • deriv (rubanBinormal R b) t =
      (rubanSpeed R b t * rubanTubularJacobianFactor R b t x y) • rubanUnitTangent R b t +
        ⟪rubanBinormal R b t, deriv rubanTorusNormal t⟫_ℝ •
          ((-y) • rubanTorusNormal t + x • rubanBinormal R b t) := by
  let T := rubanUnitTangent R b t
  let N := rubanTorusNormal t
  let B := rubanBinormal R b t
  let w := deriv (rubanCenterline R b) t + x • deriv rubanTorusNormal t +
    y • deriv (rubanBinormal R b) t
  let basis := OrthonormalBasis.mk (v := ![T, N, B])
    (ruban_frame_orthonormalBasis hR hb) (ruban_frame_span_top hR hb)
  have hsum : w = ⟪T, w⟫_ℝ • T + ⟪N, w⟫_ℝ • N + ⟪B, w⟫_ℝ • B := by
    simpa [basis, Fin.sum_univ_three] using (basis.sum_repr' w).symm
  obtain ⟨hNN, hBB, hNB⟩ := orthonormal_frame_deriv_relations (t := t)
    (N := rubanTorusNormal) (B := rubanBinormal R b)
    rubanTorusNormal_norm (fun _ => rubanBinormal_norm hR hb)
    (fun _ => rubanBinormal_orthogonal_normal)
    (rubanTorusNormal_contDiff.differentiable (by simp) t)
    ((rubanBinormal_contDiff hR hb0 hb1).differentiable (by simp) t)
  have hXN : ⟪N, deriv (rubanCenterline R b) t⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact ((rubanTorusNormal_geometry R b).2.2 t).2
  have hXB : ⟪B, deriv (rubanCenterline R b) t⟫_ℝ = 0 := by
    rw [(hasDerivAt_rubanCenterline R b t).deriv, real_inner_comm]
    have h := rubanBinormal_orthogonal_tangent (R0 := R) (b := b) (t := t)
    rw [rubanUnitTangent_eq_norm_inv hR.le, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (rubanVelocity_norm_pos hR hb).ne')
  have hT : ⟪T, w⟫_ℝ = rubanSpeed R b t * rubanTubularJacobianFactor R b t x y :=
    inner_unitTangent_tubularLongitudinal hR hb0 hb1
  have hN : ⟪N, w⟫_ℝ = -y * ⟪B, deriv rubanTorusNormal t⟫_ℝ := by
    dsimp only [w]
    simp only [inner_add_right, real_inner_smul_right, hXN, N, hNN, hNB, B,
      mul_zero, zero_add]
    ring
  have hB : ⟪B, w⟫_ℝ = x * ⟪B, deriv rubanTorusNormal t⟫_ℝ := by
    dsimp only [w]
    simp only [inner_add_right, real_inner_smul_right, hXB, B, hBB, mul_zero, zero_add, add_zero]
  change w = _
  rw [hsum, hT, hN, hB]
  dsimp only [N, B, T]
  module

/-- The actual twisted chart differential expressed in its rotated frame.
The angular first input is multiplied by the arclength speed. -/
theorem rubanTubularMapRotated_fderiv_frame {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t x y : ℝ) (h : ℝ × ℝ × ℝ) :
    let F := rubanRotatedFrame R b t (χ t)
    let dt := rubanSpeed R b t * h.1
    let A := rubanRotatedConnection R b χ t
    fderiv ℝ (rubanTubularMapRotatedProd R b χ) (t, x, y) h =
      (rubanRotatedFactor R b χ t x y * dt) • rubanUnitTangent R b t +
        (h.2.1 - y * A * dt) • F.1 + (h.2.2 + x * A * dt) • F.2 := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  let σ := rubanSpeed R b t
  let c := Real.cos (χ t)
  let s := Real.sin (χ t)
  let X := c * x - s * y
  let Y := s * x + c * y
  have hcoords : rubanCoordRotation (fun z => -χ z) (t, x, y) = (t, X, Y) := by
    simp only [rubanCoordRotation, X, Y, c, s, Real.cos_neg, Real.sin_neg]
    congr 2 <;> ring
  have hK : rubanTubularJacobianFactor R b t X Y = rubanRotatedFactor R b χ t x y := by
    have h := rubanTubularJacobianFactor_frame_invariant_path R b t X Y χ
    unfold rubanRotatedFactor
    have hxy : TwistClosure.rotatedNormalCoords X Y (χ t) = (x, y) := by
      have hcs := Real.cos_sq_add_sin_sq (χ t)
      apply Prod.ext <;> dsimp [TwistClosure.rotatedNormalCoords, X, Y, c, s]
      · linear_combination x * hcs
      · linear_combination y * hcs
    rw [hxy] at h
    exact h.symm
  have hσ : σ ≠ 0 := (rubanSpeed_pos hR hb).ne'
  have hA : rubanRotatedConnection R b χ t * σ =
      ⟪rubanBinormal R b t, deriv rubanTorusNormal t⟫_ℝ + deriv χ t := by
    exact div_mul_cancel₀ _ hσ
  have hd := (rubanTubularMapRotated_hasFDerivAt hR hb0 hb1 hχ t x y).fderiv
  dsimp only at hd ⊢
  rw [hd, ContinuousLinearMap.comp_apply, hcoords, rubanTubularMapCLM_apply,
    nativeLongitudinal hR hb hb0 hb1, hK, rubanCoordRotationCLM_apply]
  have hneg : deriv (fun z => -χ z) t = -deriv χ t :=
    ((hχ.differentiable (by simp) t).hasDerivAt.neg).deriv
  simp only [Real.cos_neg, Real.sin_neg, hneg, neg_neg, rubanRotatedFrame,
    TwistClosure.rotatedFrame]
  change _ = _
  have hAa (v : ℝ) : v * rubanRotatedConnection R b χ t * (σ * h.1) =
      v * (⟪rubanBinormal R b t, deriv rubanTorusNormal t⟫_ℝ + deriv χ t) * h.1 := by
    rw [← hA]
    ring
  rw [hAa y, hAa x]
  dsimp only [X, Y, c, s, σ]
  module

/-- Cartesian Jacobian with derivative vectors as rows in the oriented frame.
`L` is the longitudinal component (`K` in arclength, `σK` in angle) and
`A` is the connection in the same parameter. -/
def rubanCartesianJacobian (L A x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![L, -y * A, x * A; 0, 1, 0; 0, 0, 1]

/-- Polar Jacobian in the frame tangent, radial, azimuthal. -/
def rubanPolarJacobian (L A a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![L, 0, a * A; 0, 1, 0; 0, 0, a]

theorem rubanCartesianJacobian_gram (L A x y : ℝ) :
    rubanCartesianJacobian L A x y * (rubanCartesianJacobian L A x y)ᵀ =
      !![L ^ 2 + A ^ 2 * (x ^ 2 + y ^ 2), -y * A, x * A;
        -y * A, 1, 0; x * A, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rubanCartesianJacobian, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals ring

theorem rubanPolarJacobian_gram (L A a : ℝ) :
    rubanPolarJacobian L A a * (rubanPolarJacobian L A a)ᵀ =
      !![L ^ 2 + a ^ 2 * A ^ 2, 0, a ^ 2 * A;
        0, 1, 0; a ^ 2 * A, 0, a ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rubanPolarJacobian, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals ring

theorem rubanCartesianJacobian_det (L A x y : ℝ) : (rubanCartesianJacobian L A x y).det = L := by
  simp [rubanCartesianJacobian, Matrix.det_fin_three]

theorem rubanPolarJacobian_det (L A a : ℝ) : (rubanPolarJacobian L A a).det = a * L := by
  simp [rubanPolarJacobian, Matrix.det_fin_three, mul_comm]

private theorem posDef_gram_iff_det_ne_zero (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (J * Jᵀ).PosDef ↔ J.det ≠ 0 := by
  constructor
  · intro h hJ
    have hu := (Matrix.isUnit_iff_isUnit_det (A := J * Jᵀ)).mp h.isUnit
    rw [Matrix.det_mul, Matrix.det_transpose, hJ, mul_zero] at hu
    exact not_isUnit_zero hu
  · intro hJ
    have hT : (Jᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
    simpa using Matrix.PosDef.conjTranspose_mul_self Jᵀ (Matrix.mulVec_injective_of_det_ne_zero hT)

theorem rubanCartesianGram_posDef_iff (L A x y : ℝ) :
    (rubanCartesianJacobian L A x y * (rubanCartesianJacobian L A x y)ᵀ).PosDef ↔ L ≠ 0 := by
  rw [posDef_gram_iff_det_ne_zero, rubanCartesianJacobian_det]

theorem rubanPolarGram_posDef_iff (L A a : ℝ) :
    (rubanPolarJacobian L A a * (rubanPolarJacobian L A a)ᵀ).PosDef ↔ a ≠ 0 ∧ L ≠ 0 := by
  rw [posDef_gram_iff_det_ne_zero, rubanPolarJacobian_det, mul_ne_zero_iff]

theorem rubanCartesianGram_det (L A x y : ℝ) :
    (rubanCartesianJacobian L A x y * (rubanCartesianJacobian L A x y)ᵀ).det = L ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, rubanCartesianJacobian_det, pow_two]

theorem rubanPolarGram_det (L A a : ℝ) :
    (rubanPolarJacobian L A a * (rubanPolarJacobian L A a)ᵀ).det = a ^ 2 * L ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, rubanPolarJacobian_det]
  ring

private def metricDirections (scale : ℝ) : Fin 3 → ℝ × ℝ × ℝ :=
  ![(scale, 0, 0), (0, 1, 0), (0, 0, 1)]

private def tubeMetric (D : (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3) (scale : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ⟪D (metricDirections scale i), D (metricDirections scale j)⟫_ℝ

private theorem tubeMetric_eq_gram (D : (ℝ × ℝ × ℝ) →L[ℝ] EulerSpace3) (scale : ℝ)
    {T N B : EulerSpace3} (hT : ‖T‖ = 1) (hN : ‖N‖ = 1) (hB : ‖B‖ = 1)
    (hTN : ⟪T, N⟫_ℝ = 0) (hTB : ⟪T, B⟫_ℝ = 0) (hNB : ⟪N, B⟫_ℝ = 0)
    (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ i, D (metricDirections scale i) = J i 0 • T + J i 1 • N + J i 2 • B) :
    tubeMetric D scale = J * Jᵀ := by
  have hNT := (real_inner_comm T N).trans hTN
  have hBT := (real_inner_comm T B).trans hTB
  have hBN := (real_inner_comm N B).trans hNB
  ext i j
  simp [tubeMetric, hD, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hT, hN, hB, hTN, hTB, hNB, hNT, hBT,
    hBN, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

private theorem rotatedFrame_unit_orthogonal {R b : ℝ} (hR : 0 < R) (hb : |b| < 1)
    (t θ : ℝ) :
    let T := rubanUnitTangent R b t
    let F := rubanRotatedFrame R b t θ
    ‖T‖ = 1 ∧ ‖F.1‖ = 1 ∧ ‖F.2‖ = 1 ∧ ⟪T, F.1⟫_ℝ = 0 ∧
      ⟪T, F.2⟫_ℝ = 0 ∧ ⟪F.1, F.2⟫_ℝ = 0 := by
  obtain ⟨hT, hN, hB, hTN, hTB, hNB, _⟩ := rubanFrame_orthonormal (t := t) hR hb
  exact ⟨hT, rotated_frame_orthonormal (χ := θ) hT hN hB hTN hTB hNB⟩

/-- Pullback metric for the actual Cartesian twisted tube map, with the
longitudinal direction expressed per unit arclength. -/
def rubanCartesianMetric (R b : ℝ) (χ : ℝ → ℝ) (t x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  tubeMetric (fderiv ℝ (rubanTubularMapRotatedProd R b χ) (t, x, y)) (rubanSpeed R b t)⁻¹

theorem rubanCartesianMetric_eq_gram {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t x y : ℝ) :
    let J := rubanCartesianJacobian (rubanRotatedFactor R b χ t x y)
      (rubanRotatedConnection R b χ t) x y
    rubanCartesianMetric R b χ t x y = J * Jᵀ := by
  let F := rubanRotatedFrame R b t (χ t)
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  obtain ⟨hT, hN, hB, hTN, hTB, hNB⟩ := rotatedFrame_unit_orthogonal hR hb t (χ t)
  have hs : rubanSpeed R b t ≠ 0 := (rubanSpeed_pos hR hb).ne'
  apply tubeMetric_eq_gram _ _ (N := F.1) (B := F.2) hT hN hB hTN hTB hNB
  intro i
  rw [rubanTubularMapRotated_fderiv_frame hR hb0 hb1 hχ]
  fin_cases i <;> simp [metricDirections, rubanCartesianJacobian, F, hs, mul_comm, neg_mul]

/-- The actual twisted chart in polar plane coordinates `(t,a,φ)`. -/
def rubanTubularPolarMap (R b : ℝ) (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : EulerSpace3 :=
  rubanTubularMapRotatedProd R b χ
    (p.1, p.2.1 * Real.cos p.2.2, p.2.1 * Real.sin p.2.2)

private theorem rubanTubularPolarMap_fderiv_apply {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t a φ : ℝ) (h : ℝ × ℝ × ℝ) :
    fderiv ℝ (rubanTubularPolarMap R b χ) (t, a, φ) h =
      fderiv ℝ (rubanTubularMapRotatedProd R b χ) (t, a * Real.cos φ, a * Real.sin φ)
        (h.1, h.2.1 * Real.cos φ - a * Real.sin φ * h.2.2,
          h.2.1 * Real.sin φ + a * Real.cos φ * h.2.2) := by
  let p : ℝ × ℝ × ℝ := (t, a, φ)
  have hT := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hS := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hA := (hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p hS
  have hφ := (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p hS
  have hP := hT.prodMk ((hA.mul hφ.cos).prodMk (hA.mul hφ.sin))
  change HasFDerivAt (fun q : ℝ × ℝ × ℝ =>
    (q.1, q.2.1 * Real.cos q.2.2, q.2.1 * Real.sin q.2.2)) _ p at hP
  have hF := rubanTubularMapRotated_hasFDerivAt hR hb0 hb1 hχ t (a * Real.cos φ) (a * Real.sin φ)
  have hd := (hF.comp p hP).fderiv
  change fderiv ℝ (rubanTubularMapRotatedProd R b χ ∘ (fun q : ℝ × ℝ × ℝ =>
    (q.1, q.2.1 * Real.cos q.2.2, q.2.1 * Real.sin q.2.2))) p h = _
  rw [hd, ContinuousLinearMap.comp_apply, hF.fderiv]
  congr 1
  ext <;> simp [p] <;> ring

/-- Polar derivative rows in the oriented tangent, radial and azimuthal frame.
The angular longitudinal derivative has the speed factor, and the azimuthal
derivative vanishes at radius zero. -/
theorem rubanTubularPolarMap_fderiv_frame {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t a φ : ℝ) (h : ℝ × ℝ × ℝ) :
    let F := rubanRotatedFrame R b t (χ t)
    let E := TwistClosure.rotatedFrame F.1 F.2 φ
    let dt := rubanSpeed R b t * h.1
    let A := rubanRotatedConnection R b χ t
    let K := rubanRotatedFactor R b χ t (a * Real.cos φ) (a * Real.sin φ)
    fderiv ℝ (rubanTubularPolarMap R b χ) (t, a, φ) h =
      (K * dt) • rubanUnitTangent R b t + h.2.1 • E.1 + (a * (h.2.2 + A * dt)) • E.2 := by
  dsimp only
  rw [rubanTubularPolarMap_fderiv_apply hR hb0 hb1 hχ, rubanTubularMapRotated_fderiv_frame hR hb0 hb1 hχ]
  dsimp only [TwistClosure.rotatedFrame]
  module

/-- Pullback metric for the actual polar twisted tube map, including the
singular extension to the axis. -/
def rubanPolarMetric (R b : ℝ) (χ : ℝ → ℝ) (t a φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  tubeMetric (fderiv ℝ (rubanTubularPolarMap R b χ) (t, a, φ)) (rubanSpeed R b t)⁻¹

theorem rubanPolarMetric_eq_gram {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t a φ : ℝ) :
    let J := rubanPolarJacobian (rubanRotatedFactor R b χ t (a * Real.cos φ) (a * Real.sin φ))
      (rubanRotatedConnection R b χ t) a
    rubanPolarMetric R b χ t a φ = J * Jᵀ := by
  let F := rubanRotatedFrame R b t (χ t)
  let E := TwistClosure.rotatedFrame F.1 F.2 φ
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  obtain ⟨hT, hN, hB, hTN, hTB, hNB⟩ := rotatedFrame_unit_orthogonal hR hb t (χ t)
  obtain ⟨hEr, hEφ, hTEr, hTEφ, hErEφ⟩ := rotated_frame_orthonormal (χ := φ) hT hN hB hTN hTB hNB
  have hs : rubanSpeed R b t ≠ 0 := (rubanSpeed_pos hR hb).ne'
  apply tubeMetric_eq_gram _ _ (N := E.1) (B := E.2) hT hEr hEφ hTEr hTEφ hErEφ
  intro i
  rw [rubanTubularPolarMap_fderiv_frame hR hb0 hb1 hχ]
  fin_cases i <;> simp [metricDirections, rubanPolarJacobian, E, F, hs, mul_comm]

theorem rubanCartesianMetric_det {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t x y : ℝ) :
    (rubanCartesianMetric R b χ t x y).det = rubanRotatedFactor R b χ t x y ^ 2 := by
  rw [rubanCartesianMetric_eq_gram hR hb0 hb1 hχ, rubanCartesianGram_det]

theorem rubanPolarMetric_det {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t a φ : ℝ) :
    (rubanPolarMetric R b χ t a φ).det =
      a ^ 2 * rubanRotatedFactor R b χ t (a * Real.cos φ) (a * Real.sin φ) ^ 2 := by
  rw [rubanPolarMetric_eq_gram hR hb0 hb1 hχ, rubanPolarGram_det]

theorem rubanCartesianMetric_posDef_iff {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t x y : ℝ) :
    (rubanCartesianMetric R b χ t x y).PosDef ↔ rubanRotatedFactor R b χ t x y ≠ 0 := by
  rw [rubanCartesianMetric_eq_gram hR hb0 hb1 hχ, rubanCartesianGram_posDef_iff]

theorem rubanPolarMetric_posDef_iff {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t a φ : ℝ) :
    (rubanPolarMetric R b χ t a φ).PosDef ↔
      a ≠ 0 ∧ rubanRotatedFactor R b χ t (a * Real.cos φ) (a * Real.sin φ) ≠ 0 := by
  rw [rubanPolarMetric_eq_gram hR hb0 hb1 hχ, rubanPolarGram_posDef_iff]

/-- At the axis the Cartesian arclength basis gives the identity metric. -/
theorem rubanCartesianMetric_axis {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t : ℝ) : rubanCartesianMetric R b χ t 0 0 = 1 := by
  rw [rubanCartesianMetric_eq_gram hR hb0 hb1 hχ]
  have hK : rubanRotatedFactor R b χ t 0 0 = 1 := by
    simp [rubanRotatedFactor, TwistClosure.tubularJacobian]
  rw [hK]
  have hJ : rubanCartesianJacobian 1 (rubanRotatedConnection R b χ t) 0 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rubanCartesianJacobian]
  simp [hJ]

/-- At the axis only the polar azimuthal direction degenerates. -/
theorem rubanPolarMetric_axis {R b : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t φ : ℝ) :
    rubanPolarMetric R b χ t 0 φ = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  rw [rubanPolarMetric_eq_gram hR hb0 hb1 hχ, rubanPolarJacobian_gram]
  simp [rubanRotatedFactor, TwistClosure.tubularJacobian]

end

end SST.FiniteCore
