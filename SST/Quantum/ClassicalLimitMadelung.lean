import SST.FiniteCore.MadelungDecomposition
import SST.Constants.CanonV0836
import SST.GeometricPhase.BerryHolonomy

/-! Local polar decomposition and bounded classical limit of the effective
Schrödinger bridge (SST_T093). -/

namespace SST.Quantum

open Filter
open scoped Topology ComplexConjugate

noncomputable section

/-- Labels for the three density inputs in the Canon quantum bridge. -/
inductive BridgeDensityRole where
  | modeSupport
  | substrate
  | hydrodynamic
  deriving DecidableEq

theorem bridgeDensityRoles_distinct :
    BridgeDensityRole.modeSupport ≠ .substrate ∧
    BridgeDensityRole.modeSupport ≠ .hydrodynamic ∧
    BridgeDensityRole.substrate ≠ .hydrodynamic := by decide

/-- The polar wave uses the same phase factor as the geometric-phase family. -/
theorem madelungWave_phaseFactor (F θ : ℝ) :
    SST.FiniteCore.madelungWave F θ = (F : ℂ) * SST.GeometricPhase.phaseFactor θ := by
  unfold SST.FiniteCore.madelungWave SST.GeometricPhase.phaseFactor
  congr 1
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re, -Complex.ofReal_cos]
  · simp [Complex.exp_ofReal_mul_I_im, -Complex.ofReal_sin]

/-- The two branch amplitudes of the effective Canon bridge. -/
def twoBranchMadelung (ρ θ : Fin 2 → ℝ) (i : Fin 2) : ℂ :=
  SST.GeometricPhase.phaseFactor (θ i) * Real.sqrt (ρ i)

theorem twoBranchMadelung_totalDensity (ρ θ : Fin 2 → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    SST.GeometricPhase.spinorPairing (twoBranchMadelung ρ θ) (twoBranchMadelung ρ θ) =
      ((ρ 0 + ρ 1 : ℝ) : ℂ) := by
  have hterm (i : Fin 2) : conj (twoBranchMadelung ρ θ i) * twoBranchMadelung ρ θ i =
      (ρ i : ℂ) := by
    unfold twoBranchMadelung
    rw [map_mul, SST.GeometricPhase.conj_phaseFactor, Complex.conj_ofReal]
    calc
      _ = (SST.GeometricPhase.phaseFactor (-θ i) * SST.GeometricPhase.phaseFactor (θ i)) *
        (↑(Real.sqrt (ρ i)) * ↑(Real.sqrt (ρ i))) := by ring
      _ = _ := by
        rw [SST.GeometricPhase.phaseFactor_neg_mul_self, one_mul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hρ i)]
  simp only [SST.GeometricPhase.spinorPairing, hterm, Fin.sum_univ_two, Complex.ofReal_add]

/-- Bohm potential at positive amplitude, with an explicit effective mass. -/
def bohmPotential (hbar mass ΔF F : ℝ) : ℝ :=
  -(hbar ^ 2 / (2 * mass)) * SST.FiniteCore.quantumPressure_density ΔF F

/-- Local polar derivative data for the bridge equation after dividing by
the nonzero phase factor. Gradient products are spatial scalar contractions. -/
structure MadelungJet where
  amplitude : ℝ
  amplitudeTime : ℝ
  amplitudeLaplace : ℝ
  phaseTime : ℝ
  phaseLaplace : ℝ
  phaseGradientSq : ℝ
  gradientCross : ℝ

/-- Residual of the Schrödinger-form bridge after removing the phase factor. -/
def schrodingerPolarResidual (hbar mass V : ℝ) (j : MadelungJet) : ℂ :=
  (hbar : ℂ) * Complex.I *
      ((j.amplitudeTime : ℂ) + ((j.amplitude * j.phaseTime : ℝ) : ℂ) * Complex.I) +
    ((hbar ^ 2 / (2 * mass) : ℝ) : ℂ) *
      (((j.amplitudeLaplace - j.amplitude * j.phaseGradientSq : ℝ) : ℂ) +
        ((2 * j.gradientCross + j.amplitude * j.phaseLaplace : ℝ) : ℂ) * Complex.I) -
    ((V * j.amplitude : ℝ) : ℂ)

/-- The real part is Hamilton–Jacobi for action S = ℏθ and the imaginary
part is the polar amplitude equation. Multiplying the latter by 2F yields
the continuity equation with density F². -/
theorem schrodingerPolar_equivalence {hbar mass : ℝ} (hh : hbar ≠ 0) (hm : mass ≠ 0)
    (j : MadelungJet) (hF : j.amplitude ≠ 0) (V : ℝ) :
    schrodingerPolarResidual hbar mass V j = 0 ↔
      (hbar * j.phaseTime + hbar ^ 2 / (2 * mass) * j.phaseGradientSq + V +
        bohmPotential hbar mass j.amplitudeLaplace j.amplitude = 0) ∧
      (j.amplitudeTime + (hbar / mass) *
        (j.gradientCross + j.amplitude * j.phaseLaplace / 2) = 0) := by
  have hre : (schrodingerPolarResidual hbar mass V j).re =
      -j.amplitude * (hbar * j.phaseTime + hbar ^ 2 / (2 * mass) * j.phaseGradientSq + V +
        bohmPotential hbar mass j.amplitudeLaplace j.amplitude) := by
    simp [schrodingerPolarResidual, bohmPotential, SST.FiniteCore.quantumPressure_density,
      Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow, -Complex.ofReal_mul,
      -Complex.ofReal_div, -Complex.ofReal_sub, -Complex.ofReal_add]
    field_simp [hm, hF]
    ring
  have him : (schrodingerPolarResidual hbar mass V j).im =
      hbar * (j.amplitudeTime + (hbar / mass) *
        (j.gradientCross + j.amplitude * j.phaseLaplace / 2)) := by
    simp [schrodingerPolarResidual, Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow,
      -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_sub, -Complex.ofReal_add]
    field_simp [hm]
  rw [Complex.ext_iff, hre, him, Complex.zero_re, Complex.zero_im,
    mul_eq_zero, mul_eq_zero, neg_eq_zero]
  simp [hh, hF]

/-- The amplitude continuity statement is equivalent to conservation of mode
support density wherever the amplitude is nonzero. -/
theorem madelung_amplitude_iff_density {F Ft cross lap hbar mass : ℝ} (hF : F ≠ 0) :
    Ft + (hbar / mass) * (cross + F * lap / 2) = 0 ↔
      2 * F * Ft + (hbar / mass) * (2 * F * cross + F ^ 2 * lap) = 0 := by
  rw [show 2 * F * Ft + (hbar / mass) * (2 * F * cross + F ^ 2 * lap) =
    (2 * F) * (Ft + (hbar / mass) * (cross + F * lap / 2)) by ring]
  simp [hF]

/-- Uniform O(ℏ²) bound on any region with a uniformly bounded Laplacian
to amplitude ratio and positive effective mass. -/
theorem bohmPotential_uniform_bound {X : Type*} (F ΔF : X → ℝ) {mass C : ℝ}
    (hm : 0 < mass) (hC : ∀ x, |SST.FiniteCore.quantumPressure_density (ΔF x) (F x)| ≤ C)
    (hbar : ℝ) (x : X) :
    |bohmPotential hbar mass (ΔF x) (F x)| ≤ (C / (2 * mass)) * hbar ^ 2 := by
  rw [bohmPotential, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc
    _ ≤ hbar ^ 2 / (2 * mass) * C := mul_le_mul_of_nonneg_left (hC x) (by positivity)
    _ = _ := by ring

/-- At fixed mass and local amplitude data, the Hamilton–Jacobi correction
vanishes as the action scale tends to zero. -/
theorem bohmPotential_tendsto_zero (mass ΔF F : ℝ) :
    Tendsto (fun hbar => bohmPotential hbar mass ΔF F) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun hbar => bohmPotential hbar mass ΔF F) := by
    unfold bohmPotential
    fun_prop
  simpa [bohmPotential] using (h.continuousAt (x := (0 : ℝ))).tendsto

/-- The local phase-to-velocity relationship alone admits a continuous
rescaling of the action scale. -/
theorem phaseVelocity_scale_nonuniqueness (hbar mass dθ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    SST.FiniteCore.hydroVelocity ((hbar / s) / mass) (s * dθ) =
      SST.FiniteCore.hydroVelocity (hbar / mass) dθ := by
  by_cases hm : mass = 0
  · simp [hm, SST.FiniteCore.hydroVelocity]
  · unfold SST.FiniteCore.hydroVelocity
    field_simp [hs, hm]

/-- The phase derivative has inverse-time units. The Canon Hamilton–Jacobi
energy equation uses the action derivative ℏ∂tθ. -/
theorem madelung_phaseTime_dimensions :
    let si (m l t : ℤ) : SIDimension := ⟨⟨m, l, t⟩, 0, 0, 0, 0⟩
    let phaseRate := si 0 0 (-1)
    let energy := si 1 2 (-2)
    phaseRate ≠ energy ∧ (CanonV0836.entry .reducedPlanck).dimension * phaseRate = energy := by
  decide

end
end SST.Quantum
