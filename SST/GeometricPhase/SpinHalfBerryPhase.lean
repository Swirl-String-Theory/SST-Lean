import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SST.GeometricPhase.BerryHolonomy
import SST.ElectronClosure.SpinHalf

open Matrix MeasureTheory
open scoped Interval ComplexConjugate

/-! Spin-half Berry connection, curvature and latitude holonomy (SST_T090). -/

namespace SST.GeometricPhase

noncomputable section

/-- Spherical coordinates of the unit Bloch vector. -/
def blochDirection (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- North-chart sections of the positive and negative eigenspaces. -/
def spinPlus (θ φ : ℝ) : Fin 2 → ℂ :=
  ![Real.cos (θ / 2), phaseFactor φ * Real.sin (θ / 2)]

def spinMinus (θ φ : ℝ) : Fin 2 → ℂ :=
  ![-(phaseFactor (-φ) * Real.sin (θ / 2)), Real.cos (θ / 2)]

private theorem bloch_off_diagonal (θ φ : ℝ) :
    (↑(blochDirection θ φ 0) : ℂ) + Complex.I * ↑(blochDirection θ φ 1) =
      phaseFactor φ * Real.sin θ ∧
    (↑(blochDirection θ φ 0) : ℂ) - Complex.I * ↑(blochDirection θ φ 1) =
      phaseFactor (-φ) * Real.sin θ := by
  have hre (t : ℝ) : (phaseFactor t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have him (t : ℝ) : (phaseFactor t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  constructor <;> apply Complex.ext <;>
    simp [blochDirection, hre, him, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

private theorem half_angle_relations (θ : ℝ) :
    Real.cos θ * Real.cos (θ / 2) + Real.sin θ * Real.sin (θ / 2) =
      Real.cos (θ / 2) ∧
    Real.sin θ * Real.cos (θ / 2) - Real.cos θ * Real.sin (θ / 2) =
      Real.sin (θ / 2) := by
  rw [← Real.cos_sub, ← Real.sin_sub, show θ - θ / 2 = θ / 2 by ring]
  exact ⟨rfl, rfl⟩

theorem blochSpinors_eigenvectors (θ φ : ℝ) :
    (pauliVec (blochDirection θ φ)).mulVec (spinPlus θ φ) = spinPlus θ φ ∧
    (pauliVec (blochDirection θ φ)).mulVec (spinMinus θ φ) = -spinMinus θ φ := by
  obtain ⟨hf, hb⟩ := bloch_off_diagonal θ φ
  have hc := congrArg Complex.ofReal (half_angle_relations θ).1
  have hs := congrArg Complex.ofReal (half_angle_relations θ).2
  simp only [Complex.ofReal_add, Complex.ofReal_mul] at hc
  simp only [Complex.ofReal_sub, Complex.ofReal_mul] at hs
  have hh := phaseFactor_neg_mul_self φ
  constructor <;> funext i <;> fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change ↑(Real.cos θ) * ↑(Real.cos (θ / 2)) +
        (↑(blochDirection θ φ 0) - Complex.I * ↑(blochDirection θ φ 1)) *
          (phaseFactor φ * ↑(Real.sin (θ / 2))) = ↑(Real.cos (θ / 2))
    rw [hb]
    linear_combination hc + (↑(Real.sin θ) * ↑(Real.sin (θ / 2))) * hh
  · change (↑(blochDirection θ φ 0) + Complex.I * ↑(blochDirection θ φ 1)) *
        ↑(Real.cos (θ / 2)) + (-↑(Real.cos θ)) * (phaseFactor φ * ↑(Real.sin (θ / 2))) =
        phaseFactor φ * ↑(Real.sin (θ / 2))
    rw [hf]
    linear_combination phaseFactor φ * hs
  · change ↑(Real.cos θ) * (-(phaseFactor (-φ) * ↑(Real.sin (θ / 2)))) +
        (↑(blochDirection θ φ 0) - Complex.I * ↑(blochDirection θ φ 1)) *
          ↑(Real.cos (θ / 2)) = -(-(phaseFactor (-φ) * ↑(Real.sin (θ / 2))))
    rw [hb]
    linear_combination phaseFactor (-φ) * hs
  · change (↑(blochDirection θ φ 0) + Complex.I * ↑(blochDirection θ φ 1)) *
        (-(phaseFactor (-φ) * ↑(Real.sin (θ / 2)))) +
          (-↑(Real.cos θ)) * ↑(Real.cos (θ / 2)) = -↑(Real.cos (θ / 2))
    rw [hf]
    linear_combination -hc - (↑(Real.sin θ) * ↑(Real.sin (θ / 2))) * hh

theorem blochSpinors_normalized (θ φ : ℝ) :
    spinorPairing (spinPlus θ φ) (spinPlus θ φ) = 1 ∧
    spinorPairing (spinMinus θ φ) (spinMinus θ φ) = 1 := by
  have ht := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq (θ / 2))
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at ht
  have hp := phaseFactor_neg_mul_self φ
  have hm := phaseFactor_neg_mul_self (-φ)
  rw [neg_neg] at hm
  constructor
  · simp only [spinorPairing, spinPlus, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, conj_phaseFactor, Complex.conj_ofReal, map_mul]
    linear_combination ht + (↑(Real.sin (θ / 2)) : ℂ) ^ 2 * hp
  · simp only [spinorPairing, spinMinus, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, conj_phaseFactor, Complex.conj_ofReal, map_mul, map_neg, neg_neg, neg_mul_neg]
    linear_combination ht + (↑(Real.sin (θ / 2)) : ℂ) ^ 2 * hm

/-- Physical angular connection i⟨ψ,dψ⟩ for a normalized state, with the
minus sign relative to the imaginary-part convention of berryConnection. -/
def spinPlusConnection (θ φ : ℝ) : ℝ :=
  -berryConnection (spinPlus θ φ) (fun i => deriv (fun t => spinPlus θ t i) φ)

def spinMinusConnection (θ φ : ℝ) : ℝ :=
  -berryConnection (spinMinus θ φ) (fun i => deriv (fun t => spinMinus θ t i) φ)

theorem spinConnections_exact (θ φ : ℝ) :
    spinPlusConnection θ φ = -(1 - Real.cos θ) / 2 ∧
    spinMinusConnection θ φ = (1 - Real.cos θ) / 2 := by
  have hp := hasDerivAt_phaseFactor (hasDerivAt_id φ)
  have hm := hasDerivAt_phaseFactor ((hasDerivAt_id φ).neg)
  have dp := (hp.mul_const (Real.sin (θ / 2) : ℂ)).deriv
  simp only [id_eq, Complex.ofReal_one, one_mul] at dp
  have dm : deriv (fun t => -(phaseFactor (-t) * ↑(Real.sin (θ / 2)))) φ =
      -(-Complex.I * phaseFactor (-φ) * ↑(Real.sin (θ / 2))) := by
    simpa [id_eq] using ((hm.mul_const (Real.sin (θ / 2) : ℂ)).neg).deriv
  have htrig : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul_eq_one_sub]
  have hcancel := phaseFactor_neg_mul_self φ
  have hcancel' := phaseFactor_neg_mul_self (-φ)
  rw [neg_neg] at hcancel'
  have pterm : conj (phaseFactor φ * ↑(Real.sin (θ / 2))) *
      (Complex.I * phaseFactor φ * ↑(Real.sin (θ / 2))) =
      Complex.I * (↑(Real.sin (θ / 2)) : ℂ) ^ 2 := by
    rw [map_mul, conj_phaseFactor, Complex.conj_ofReal]
    linear_combination (Complex.I * (↑(Real.sin (θ / 2)) : ℂ) ^ 2) * hcancel
  have mterm : conj (-(phaseFactor (-φ) * ↑(Real.sin (θ / 2)))) *
      (-(-Complex.I * phaseFactor (-φ) * ↑(Real.sin (θ / 2)))) =
      -Complex.I * (↑(Real.sin (θ / 2)) : ℂ) ^ 2 := by
    rw [map_neg, map_mul, conj_phaseFactor, neg_neg, Complex.conj_ofReal]
    linear_combination (-Complex.I * (↑(Real.sin (θ / 2)) : ℂ) ^ 2) * hcancel'
  constructor
  · unfold spinPlusConnection berryConnection spinorPairing
    simp only [Fin.sum_univ_two, spinPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
      deriv_const, mul_zero, zero_add]
    rw [dp, pterm, htrig, ← Complex.ofReal_pow]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add]
    ring
  · unfold spinMinusConnection berryConnection spinorPairing
    simp only [Fin.sum_univ_two, spinMinus, Matrix.cons_val_zero, Matrix.cons_val_one,
      deriv_const, mul_zero, add_zero]
    rw [dm, mterm, htrig, ← Complex.ofReal_pow]
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    ring

theorem spinCurvatures_exact (θ φ : ℝ) :
    deriv (fun t => spinPlusConnection t φ) θ = -Real.sin θ / 2 ∧
    deriv (fun t => spinMinusConnection t φ) θ = Real.sin θ / 2 := by
  simp_rw [(spinConnections_exact _ φ).1, (spinConnections_exact _ φ).2]
  constructor <;> simp

/-- Solid angle of the north polar cap. -/
def solidAngle (θ : ℝ) : ℝ := 2 * Real.pi * (1 - Real.cos θ)

theorem solidAngle_polar_area (θ : ℝ) :
    2 * Real.pi * (∫ t in (0 : ℝ)..θ, Real.sin t) = solidAngle θ := by
  rw [integral_sin, Real.cos_zero, solidAngle]
theorem spinPhases_solidAngle (θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), spinPlusConnection θ φ) = -solidAngle θ / 2 ∧
    (∫ φ in (0 : ℝ)..(2 * Real.pi), spinMinusConnection θ φ) = solidAngle θ / 2 := by
  simp_rw [(spinConnections_exact θ _).1, (spinConnections_exact θ _).2]
  constructor <;> simp [intervalIntegral.integral_const, solidAngle, smul_eq_mul] <;> ring

theorem spinPhases_equator :
    phaseFactor (∫ φ in (0 : ℝ)..(2 * Real.pi), spinPlusConnection (Real.pi / 2) φ) = -1 ∧
    phaseFactor (∫ φ in (0 : ℝ)..(2 * Real.pi), spinMinusConnection (Real.pi / 2) φ) = -1 := by
  obtain ⟨hp, hm⟩ := spinPhases_solidAngle (Real.pi / 2)
  rw [hp, hm]
  have h : solidAngle (Real.pi / 2) / 2 = Real.pi := by
    simp [solidAngle]
  rw [neg_div, h]
  have hpos : phaseFactor Real.pi = -1 := Complex.exp_pi_mul_I
  have hneg : phaseFactor (-Real.pi) = -1 := by
    rw [← conj_phaseFactor, hpos]
    simp
  exact ⟨hneg, hpos⟩

/-- The equatorial Berry factor is the same central element in the T075
spin lift as a full spatial turn, for either normalized eigenline. -/
theorem spinPhases_equator_matches_spinLift {n : EulerSpace3} (hn : ‖n‖ = 1) :
    spinorToSU2 (spinorRotAxis n (2 * Real.pi)) =
      phaseFactor (∫ φ in (0 : ℝ)..(2 * Real.pi), spinPlusConnection (Real.pi / 2) φ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    spinorToSU2 (spinorRotAxis n (2 * Real.pi)) =
      phaseFactor (∫ φ in (0 : ℝ)..(2 * Real.pi), spinMinusConnection (Real.pi / 2) φ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [(spinorRotAxis_holonomy_twoPi_vs_fourPi hn 0 0 0).2.2.2.1,
    spinPhases_equator.1, spinPhases_equator.2]
  have h : spinorToSU2 (-spinorOne) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [spinorToSU2, spinorOne]
  exact ⟨h, h⟩
end
end SST.GeometricPhase
