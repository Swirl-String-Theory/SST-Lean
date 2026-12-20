import SST.FiniteCore.BiotSavartKineticEnergy
import SST.FiniteCore.TorusMeridionalLinking

/-! The T061 finite-core realization uses the existing T036 field and the T015
whole-space velocity. The exact T056 linking value is compared with the actual
coherent strands of the Ruban realization. -/

namespace SST.FiniteCore.RubanFiniteCoreFieldCertificate

open Set ThinTube

noncomputable section

variable (c : RubanFiniteCoreFieldCertificate)

/-- The certified field vanishes exactly at zero cross-sectional circulation. -/
theorem omega_eq_zero_iff_circulation_eq_zero : c.omega = 0 ↔ c.Γ = 0 := by
  constructor
  · intro hω
    have h := c.circulation_eq_Gamma 0
    change rubanFiniteCoreOmegaGlobal c.g c.Γ c.χ = 0 at hω
    simpa [rubanFiniteCoreCirculationIntegral, rubanFiniteCoreCrossSectionIntegrand, hω] using h.symm
  · intro hΓ
    funext x
    change rubanFiniteCoreOmegaGlobal c.g c.Γ c.χ x = 0
    have hW (p : ℝ × ℝ × ℝ) : rubanFiniteCoreW c.Γ c.g.aStar c.χ p = 0 := by
      simp [hΓ, rubanFiniteCoreW, rubanFiniteCoreG_uv, rubanFiniteCoreG]
    by_cases hx : x ∈ rubanMetricTube c.g.R0 c.g.b c.g.a
    · rw [rubanFiniteCoreOmegaGlobal, dite_eq_left hx, rubanFiniteCoreOmegaParam, hW,
        map_zero, smul_zero]
    · exact rubanFiniteCoreOmegaGlobal_eq_zero_of_not_mem_tube c.g c.Γ c.χ hx

/-- For the actual Biot–Savart velocity, positive energy is equivalent to nonzero flux. -/
theorem kineticEnergy_pos_iff_circulation_ne_zero : 0 < kineticEnergy c.omega ↔ c.Γ ≠ 0 := by
  constructor
  · intro hE hΓ
    have hω := (c.omega_eq_zero_iff_circulation_eq_zero).2 hΓ
    have hzero : biotSavartVelocity (0 : EulerSpace3 → EulerSpace3) = 0 := by
      simpa using biotSavartVelocity_smul 0 c.omega
    simp [kineticEnergy, hω, hzero] at hE
  · intro hΓ
    have hU : c.velocity ≠ 0 := by
      intro hzero
      apply hΓ
      apply (c.omega_eq_zero_iff_circulation_eq_zero).1
      funext x
      have h := c.velocity_vorticity_eq_omega 0 x
      rw [hzero] at h
      have h0 : vorticity (rubanFiniteCoreTimeIndependentLift 0) (0, x) = 0 := by
        change Helicity.fromCoordinates (fun i => Helicity.curl (fun _ _ => 0) i (0, x)) = 0
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp [Helicity.fromCoordinates, Helicity.curl, Helicity.directional]
      exact h.symm.trans h0
    obtain ⟨x, hx⟩ : ∃ x, c.velocity x ≠ 0 := by
      by_contra! h
      exact hU (funext h)
    exact kineticEnergy_pos c.omega_contDiff.continuous c.omega_hasCompactSupport hx

/-- The actual coherent Ruban reference ribbon and the general T056 normal ribbon
at `(p,q) = (2,3)` have the same Gauss self-linking. Consequently the latter also
computes the helicity of the concrete finite-core Biot–Savart field. -/
theorem strandRibbon_and_helicity_eq_torus_linking :
    ∃ a₀ > 0, ∀ (m : ℤ)
      (hχ : ∀ s, c.χ (s + 2 * Real.pi) = c.χ s + (m : ℝ) * (2 * Real.pi))
      {width : ℝ}, width ∈ Ioo 0 a₀ →
      let R := torusWoundRibbon (p := 2) (q := 3) (by decide) (by decide)
        c.g.hR0 c.g.hb0_ne (abs_lt.mpr ⟨by linarith [c.g.hb0], c.g.hb1⟩) m
      (c.strandRibbon m hχ).selfLinking (c.g.aStar / 3) = R.selfLinking width ∧
        ∀ t, Helicity.total (rubanFiniteCoreTimeIndependentLift c.velocity) univ t =
          c.Γ ^ 2 * R.selfLinking width := by
  have hb : 0 < c.g.b := lt_of_le_of_ne c.g.hb0 c.g.hb0_ne.symm
  obtain ⟨a₀, ha₀, htorus⟩ := torusWoundRibbon_selfLinking_eq_m_sub_pq
    (p := 2) (q := 3) (by decide) (by decide) (by decide) c.g.hR0 hb c.g.hb1
  refine ⟨a₀, ha₀, ?_⟩
  intro m hχ width hw
  dsimp only
  have hlink := (htorus m width hw).trans
    (show (m : ℝ) - ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) = (m : ℝ) - 6 by norm_num)
  constructor
  · rw [c.strandRibbon_selfLinking_eq_winding_sub_six m hχ, hlink]
  · intro t
    rw [c.strandTube_total_helicity m hχ t, hlink]

end

end SST.FiniteCore.RubanFiniteCoreFieldCertificate
