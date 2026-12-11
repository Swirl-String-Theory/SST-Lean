import SST.FiniteCore.ExteriorHarmonic
import SST.Dimensions.Mechanical

namespace SST.FiniteCore

open scoped InnerProductSpace

noncomputable section

/-- Uniform Euclidean dilation by a scale factor `lam`. -/
def dilate (lam : ℝ) (x : EulerSpace3) : EulerSpace3 := lam • x

/-- Surface-area scaling factor under uniform dilation (continuous identity). -/
def surfaceAreaScale (lam : ℝ) : ℝ := lam ^ 2

theorem surfaceAreaScale_pos {lam : ℝ} (hlam : 0 < lam) : 0 < surfaceAreaScale lam := by
  unfold surfaceAreaScale; positivity

/-- Unit normals are invariant under positive dilation: `(lam • n) / ‖lam • n‖ = n`. -/
theorem normal_invariant {lam : ℝ} (hlam : 0 < lam) {n : EulerSpace3} (hn : ‖n‖ = 1) :
    ‖lam • n‖ ≠ 0 ∧ (‖lam • n‖)⁻¹ • (lam • n) = n := by
  have hnorm : ‖lam • n‖ = lam := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le, hn, mul_one]
  refine ⟨by rw [hnorm]; exact hlam.ne', ?_⟩
  rw [hnorm, inv_smul_smul₀ hlam.ne']

/-- Continuum harmonic-gradient scaling: lengths `× lam` send gradients to `lam⁻¹`. -/
theorem harmonicGradient_scale (g lam : ℝ) (_hlam : lam ≠ 0) :
    g / lam = (1 / lam) * g := by ring

/-- Circulation scales linearly with the dilation factor under the Route-B
continuous convention `Γ ↦ lam · Γ`. -/
theorem circulation_scale (Γ lam : ℝ) : lam * Γ = Γ * lam := mul_comm _ _

/-- Volume convention: if energy scales as `lam³`, the normalized ratio is invariant. -/
theorem normalizedEnergy_scale_volume {E ρ Γ L lam : ℝ} (hρ : ρ ≠ 0) (hΓ : Γ ≠ 0) (hL : L ≠ 0)
    (hlam : lam ≠ 0) :
    (lam ^ 3 * E) / (ρ * (lam * Γ) ^ 2 * (lam * L)) = E / (ρ * Γ ^ 2 * L) := by
  field_simp [hlam, hρ, hΓ, hL]

/-- Filament convention: rebuilding `E' = ρ (lam Γ)² (lam L) A` from dilated
circulation and length leaves the normalized coefficient `A` invariant. -/
theorem normalizedEnergy_scale {ρ Γ L A lam : ℝ} (hρ : ρ ≠ 0) (hΓ : Γ ≠ 0) (hL : L ≠ 0)
    (hlam : lam ≠ 0) :
    (ρ * (lam * Γ) ^ 2 * (lam * L) * A) / (ρ * (lam * Γ) ^ 2 * (lam * L)) = A := by
  have hDen : ρ * (lam * Γ) ^ 2 * (lam * L) ≠ 0 := by positivity
  field_simp [hDen]

/-- Archived BEM scale role: local tube radius from horn radius and aspect `χ_h`. -/
def a_tube (R_horn χ_h : ℝ) : ℝ := R_horn / χ_h

theorem a_tube_of_horn (R_horn χ_h : ℝ) : a_tube R_horn χ_h = R_horn / χ_h := rfl

/-- Physical knot length from certified dimensionless ropelength and tube radius. -/
def physicalLength (aTube L_cert : ℝ) : ℝ := 2 * aTube * L_cert

theorem physicalLength_of_certified (R_horn χ_h L_cert : ℝ) :
    physicalLength (a_tube R_horn χ_h) L_cert = 2 * (R_horn / χ_h) * L_cert := by
  unfold physicalLength a_tube
  ring

/-- Route-B dimensionless normalizer. Physical identification remains unresolved. -/
def routeB_normalizer (M_max L_cert : ℝ) : ℝ := M_max * L_cert ^ 2

theorem routeB_normalizer_scale (M_max L_cert lam : ℝ) :
    routeB_normalizer M_max (lam * L_cert) = lam ^ 2 * routeB_normalizer M_max L_cert := by
  unfold routeB_normalizer
  ring

/-- Horn-effective normalizer is a separate scan mode, not the certified default. -/
def routeB_hornEffective (M_max L_cert χ_h : ℝ) : ℝ :=
  M_max * (L_cert / χ_h) ^ 2

theorem routeB_hornEffective_ne_certified {M_max L_cert χ_h : ℝ}
    (hM : 0 < M_max) (hL : 0 < L_cert) (hχ : 0 < χ_h) (hne : χ_h ≠ 1) :
    routeB_hornEffective M_max L_cert χ_h ≠ routeB_normalizer M_max L_cert := by
  unfold routeB_hornEffective routeB_normalizer
  intro h
  have hCancel := mul_left_cancel₀ hM.ne' h
  have hpos : 0 < L_cert / χ_h := div_pos hL hχ
  have hEq : L_cert / χ_h = L_cert := by
    have := congrArg Real.sqrt hCancel
    rwa [Real.sqrt_sq hpos.le, Real.sqrt_sq hL.le] at this
  have : χ_h = 1 := by
    have := congrArg (fun z => z * χ_h) hEq
    field_simp [hχ.ne'] at this
    linarith
  exact hne this

/-- Physical squared length reconstruction from certified ropelength and horn radius. -/
theorem physicalLength_sq (R_horn χ_h L_cert : ℝ) (hχ : χ_h ≠ 0) :
    (physicalLength (a_tube R_horn χ_h) L_cert) ^ 2 =
      4 * R_horn ^ 2 / χ_h ^ 2 * L_cert ^ 2 := by
  unfold physicalLength a_tube
  field_simp [hχ]
  ring

/-- T026 link: cut-domain energy `(1/2) ρ Γ Φ` scales as `lam³` under
`Γ ↦ lam·Γ`, `Φ ↦ lam²·Φ` with density fixed. -/
theorem cut_domain_energy_scale (ρ Γ Φ lam : ℝ) :
    (1 / 2) * ρ * (lam * Γ) * (lam ^ 2 * Φ) = lam ^ 3 * ((1 / 2) * ρ * Γ * Φ) := by ring

open MechanicalDimension in
theorem bemScale_dimensions :
    let ell := lengthDimension
    let circulation := ell * speed
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    ell * ell = ell ^ (2 : ℕ) ∧
      massDensity * circulation ^ (2 : ℕ) * ell = energy := by decide

end
end SST.FiniteCore
