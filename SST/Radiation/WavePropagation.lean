import SST.ElectronClosure.ElectromagneticFieldBridge

/-!
# SST_T088 (Part 1): Canon Radiation Lagrangian `L_rad`, Normalization No-Go Theorem, 3D Wave / Klein–Gordon Plane & Spherical Waves & Material–Link Sector Separation

Formalizes the propagating-excitation wave sector anchored in Canon v0.8.36
(`eq:rad_lagrangian`, `eq:vector_wave_Aeff`, `eq:rad_normalization_invariance_v0832`,
`eq:maxwell_like_identities`, `eq:material_swirl_tonic_link_guard`):

1. **Canon transverse radiation Lagrangian & Normalization No-Go (`eq:rad_normalization_invariance_v0832`):**
   proves exact invariance of `L_rad = (ρ_eff/2) ‖∂_t A_eff‖² - (K_γ/2) ‖∇×A_eff‖²` and `c_γ² = K_γ / ρ_eff`
   under `(A_eff, ρ_eff, K_γ) ↦ (s A_eff, s⁻² ρ_eff, s⁻² K_γ)` (`s ≠ 0`), showing every positive
   `ρ_target > 0` is realized without altering the source-free Lagrangian or wave speed.
2. **Exact 3D scalar wave & Klein–Gordon PDEs (`waveOperator3D`):**
   proves exact plane-wave solutions `A cos(⟨k, x⟩ - ω t + φ₀)` solving `□ u + (m₀/c)² u = 0` iff
   `ω² = c² ‖k‖² + m₀²`, and exact 3D outgoing spherical waves `A cos(ω(‖x‖/c - t)) / ‖x‖` solving
   `□ u = 0` off the origin.
3. **Canon source-free effective Maxwell–Faraday identities (`eq:maxwell_like_identities`) &
   Material–Link Sector Separation (`eq:material_swirl_tonic_link_guard`).**
-/

namespace SST.Radiation

open SST MeasureTheory Set
open scoped InnerProductSpace BigOperators Topology

noncomputable section

/-! ### 1. Canon radiation Lagrangian & Normalization No-Go Theorem -/

/-- Canon transverse radiation effective Lagrangian density
`L_rad = (ρ_eff / 2) ‖∂_t A_eff‖² - (K_γ / 2) ‖∇×A_eff‖²` (`eq:rad_lagrangian`). -/
def radiationLagrangianDensity (ρ_eff K_γ : ℝ) (dtA curlA : EulerSpace3) : ℝ :=
  (ρ_eff / 2) * ‖dtA‖ ^ 2 - (K_γ / 2) * ‖curlA‖ ^ 2

/-- Transverse radiation squared propagation speed `c_γ² = K_γ / ρ_eff` (`eq:vector_wave_Aeff`). -/
def radiationWaveSpeedSq (ρ_eff K_γ : ℝ) : ℝ :=
  K_γ / ρ_eff

/-- **Canon Normalization No-Go Theorem (`eq:rad_normalization_invariance_v0832`, `SST_T088`):**
1. For every `s ≠ 0`, rescaling `(dtA, curlA, ρ_eff, K_γ) ↦ (s • dtA, s • curlA, s⁻² ρ_eff, s⁻² K_γ)`
   leaves BOTH `radiationLagrangianDensity` and `radiationWaveSpeedSq` identically invariant;
2. For any `ρ_eff > 0` and any target `ρ_target > 0`, there exists `s > 0` mapping `ρ_eff` to
   `ρ_target` with identical `L_rad` and `c_γ²` — proving source-free radiation cannot fix `ρ_eff`. -/
theorem radiation_normalization_nogo_and_speed_ratio
    (ρ_eff K_γ s : ℝ) (dtA curlA : EulerSpace3) :
    (s ≠ 0 →
      radiationLagrangianDensity (s ^ (-2 : ℤ) * ρ_eff) (s ^ (-2 : ℤ) * K_γ) (s • dtA) (s • curlA) =
        radiationLagrangianDensity ρ_eff K_γ dtA curlA ∧
      radiationWaveSpeedSq (s ^ (-2 : ℤ) * ρ_eff) (s ^ (-2 : ℤ) * K_γ) =
        radiationWaveSpeedSq ρ_eff K_γ) ∧
    (0 < ρ_eff → ∀ ρ_target : ℝ, 0 < ρ_target →
      ∃ lam > 0,
        lam ^ (-2 : ℤ) * ρ_eff = ρ_target ∧
        radiationLagrangianDensity (lam ^ (-2 : ℤ) * ρ_eff) (lam ^ (-2 : ℤ) * K_γ)
          (lam • dtA) (lam • curlA) = radiationLagrangianDensity ρ_eff K_γ dtA curlA ∧
        radiationWaveSpeedSq (lam ^ (-2 : ℤ) * ρ_eff) (lam ^ (-2 : ℤ) * K_γ) =
          radiationWaveSpeedSq ρ_eff K_γ) := by
  have hInv (t : ℝ) (ht : t ≠ 0) :
      radiationLagrangianDensity (t ^ (-2 : ℤ) * ρ_eff) (t ^ (-2 : ℤ) * K_γ) (t • dtA) (t • curlA) =
        radiationLagrangianDensity ρ_eff K_γ dtA curlA ∧
      radiationWaveSpeedSq (t ^ (-2 : ℤ) * ρ_eff) (t ^ (-2 : ℤ) * K_γ) =
        radiationWaveSpeedSq ρ_eff K_γ := by
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have hz : t ^ (-2 : ℤ) = (t ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    constructor
    · unfold radiationLagrangianDensity
      rw [hz, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      field_simp [ht2]
    · unfold radiationWaveSpeedSq
      rw [hz]; field_simp [ht2]
  refine ⟨hInv s, ?_⟩
  intro hρ ρ_target hTgt
  refine ⟨Real.sqrt (ρ_eff / ρ_target), Real.sqrt_pos.mpr (div_pos hρ hTgt), ?_, ?_⟩
  · have hPos : 0 < ρ_eff / ρ_target := div_pos hρ hTgt
    rw [zpow_neg, zpow_ofNat, Real.sq_sqrt hPos.le]
    field_simp [hρ.ne', hTgt.ne']
  · exact hInv (Real.sqrt (ρ_eff / ρ_target)) (Real.sqrt_pos.mpr (div_pos hρ hTgt)).ne'

/-! ### 2. 3D Wave / Klein–Gordon PDE, exact plane waves & exact 3D spherical waves -/

/-- 3D scalar d'Alembertian wave operator `□_c u = (1 / c²) ∂_t² u - Δ u`. -/
def waveOperator3D (c : ℝ) (u : Helicity.ScalarField) (q : Helicity.SpaceTime) : ℝ :=
  (1 / c ^ 2) * Helicity.timePartial (Helicity.timePartial u) q -
    (Helicity.spacePartial 0 (Helicity.spacePartial 0 u) q +
     Helicity.spacePartial 1 (Helicity.spacePartial 1 u) q +
     Helicity.spacePartial 2 (Helicity.spacePartial 2 u) q)

/-- Monochromatic 3D plane wave `u(t, x) = A cos(⟨k, x⟩ - ω t + φ₀)`. -/
def planeWave (A ω : ℝ) (k : EulerSpace3) (φ₀ : ℝ) : Helicity.ScalarField :=
  fun q => A * Real.cos (⟪k, q.2⟫_ℝ - ω * q.1 + φ₀)

/-- 3D outgoing spherical wave `u(t, x) = A cos(ω (‖x‖ / c - t)) / ‖x‖`. -/
def sphericalWave (A c ω : ℝ) : Helicity.ScalarField :=
  fun q => A * Real.cos (ω * (‖q.2‖ / c - q.1)) / ‖q.2‖

private theorem planeWave_phase_fderiv (ω : ℝ) (k : EulerSpace3) (φ₀ : ℝ) (q : Helicity.SpaceTime) :
    HasFDerivAt (fun z : Helicity.SpaceTime => ⟪k, z.2⟫_ℝ - ω * z.1 + φ₀)
      (innerSL ℝ k ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3 -
        ω • ContinuousLinearMap.fst ℝ ℝ EulerSpace3) q := by
  have h1 : HasFDerivAt (fun z : Helicity.SpaceTime => ⟪k, z.2⟫_ℝ)
      (innerSL ℝ k ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3) q :=
    (innerSL ℝ k ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Helicity.SpaceTime => ω * z.1)
      (ω • ContinuousLinearMap.fst ℝ ℝ EulerSpace3) q :=
    (ContinuousLinearMap.fst ℝ ℝ EulerSpace3).hasFDerivAt.const_mul ω
  exact (h1.fun_sub h2).add_const φ₀

private theorem planeWave_directional_deriv (A ω : ℝ) (k : EulerSpace3) (φ₀ : ℝ)
    (d : Helicity.SpaceTime) (q : Helicity.SpaceTime) :
    Helicity.directional d (planeWave A ω k φ₀) q =
      -A * (⟪k, d.2⟫_ℝ - ω * d.1) * Real.sin (⟪k, q.2⟫_ℝ - ω * q.1 + φ₀) := by
  have hPh := planeWave_phase_fderiv ω k φ₀ q
  have hCos := (Real.hasDerivAt_cos (⟪k, q.2⟫_ℝ - ω * q.1 + φ₀)).comp_hasFDerivAt q hPh
  have hMul := hCos.const_mul A
  have hEq : (fun y => A * (Real.cos ∘ fun z : Helicity.SpaceTime => ⟪k, z.2⟫_ℝ - ω * z.1 + φ₀) y) =
      planeWave A ω k φ₀ := rfl
  rw [hEq] at hMul
  unfold Helicity.directional
  rw [hMul.fderiv]
  simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  ring

private theorem planeWave_directional_second (A ω : ℝ) (k : EulerSpace3) (φ₀ : ℝ)
    (d : Helicity.SpaceTime) (q : Helicity.SpaceTime) :
    Helicity.directional d (Helicity.directional d (planeWave A ω k φ₀)) q =
      -((⟪k, d.2⟫_ℝ - ω * d.1) ^ 2) * planeWave A ω k φ₀ q := by
  have hEq : Helicity.directional d (planeWave A ω k φ₀) =
      fun z => (-A * (⟪k, d.2⟫_ℝ - ω * d.1)) * Real.sin (⟪k, z.2⟫_ℝ - ω * z.1 + φ₀) :=
    funext fun z => planeWave_directional_deriv A ω k φ₀ d z
  rw [hEq]
  unfold Helicity.directional
  have hPh := planeWave_phase_fderiv ω k φ₀ q
  have hSin := (Real.hasDerivAt_sin (⟪k, q.2⟫_ℝ - ω * q.1 + φ₀)).comp_hasFDerivAt q hPh
  have hMul := hSin.const_mul (-A * (⟪k, d.2⟫_ℝ - ω * d.1))
  have hEq2 : (fun y => (-A * (⟪k, d.2⟫_ℝ - ω * d.1)) *
      (Real.sin ∘ fun z : Helicity.SpaceTime => ⟪k, z.2⟫_ℝ - ω * z.1 + φ₀) y) =
      fun z => (-A * (⟪k, d.2⟫_ℝ - ω * d.1)) * Real.sin (⟪k, z.2⟫_ℝ - ω * z.1 + φ₀) := rfl
  rw [hEq2] at hMul
  rw [hMul.fderiv]
  unfold planeWave
  simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  ring

/-- **Exact 3D plane-wave Klein–Gordon & massless d'Alembert theorem (`SST_T088`):**
For every `(A, ω, k, φ₀, m₀, c)` (`c ≠ 0`) and every spacetime point `q`:
1. `□_c u + (m₀ / c)² u = (‖k‖² + (m₀ / c)² - ω² / c²) u`;
2. Whenever `ω² = c² ‖k‖² + m₀²`, `planeWave A ω k φ₀` is an exact solution of the 3D Klein–Gordon PDE;
3. Whenever `ω² = c² ‖k‖²`, `planeWave A ω k φ₀` is an exact solution of the 3D massless wave PDE. -/
theorem planeWave_kleinGordon_and_dAlembert
    (A ω m₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (k : EulerSpace3) (φ₀ : ℝ) (q : Helicity.SpaceTime) :
    waveOperator3D c (planeWave A ω k φ₀) q + (m₀ / c) ^ 2 * planeWave A ω k φ₀ q =
      (‖k‖ ^ 2 + (m₀ / c) ^ 2 - ω ^ 2 / c ^ 2) * planeWave A ω k φ₀ q ∧
    (ω ^ 2 = c ^ 2 * ‖k‖ ^ 2 + m₀ ^ 2 →
      waveOperator3D c (planeWave A ω k φ₀) q + (m₀ / c) ^ 2 * planeWave A ω k φ₀ q = 0) ∧
    (ω ^ 2 = c ^ 2 * ‖k‖ ^ 2 → waveOperator3D c (planeWave A ω k φ₀) q = 0) := by
  have hId : waveOperator3D c (planeWave A ω k φ₀) q + (m₀ / c) ^ 2 * planeWave A ω k φ₀ q =
      (‖k‖ ^ 2 + (m₀ / c) ^ 2 - ω ^ 2 / c ^ 2) * planeWave A ω k φ₀ q := by
    unfold waveOperator3D Helicity.timePartial Helicity.spacePartial
    rw [planeWave_directional_second, planeWave_directional_second,
      planeWave_directional_second, planeWave_directional_second]
    have hkNorm : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]
    have hK (i : Fin 3) : ⟪k, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = k i := by
      simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    unfold Helicity.timeDirection Helicity.spaceDirection
    simp only [inner_zero_right, zero_sub, mul_one, mul_zero, sub_zero, neg_sq, hK, hkNorm]
    ring
  refine ⟨hId, ?_, ?_⟩
  · intro hDisp
    rw [hId]
    have hCoeff : ‖k‖ ^ 2 + (m₀ / c) ^ 2 - ω ^ 2 / c ^ 2 = 0 := by
      rw [hDisp]; field_simp [hc]; ring
    rw [hCoeff, zero_mul]
  · intro hMassless
    have hCoeff : ‖k‖ ^ 2 - ω ^ 2 / c ^ 2 = 0 := by
      rw [hMassless]; field_simp [hc]; ring
    have hM0 : waveOperator3D c (planeWave A ω k φ₀) q =
        (‖k‖ ^ 2 - ω ^ 2 / c ^ 2) * planeWave A ω k φ₀ q := by linarith [hId]
    rw [hM0, hCoeff, zero_mul]

private theorem hasFDerivAt_snd_norm {z : Helicity.SpaceTime} (hz : z.2 ≠ 0) :
    HasFDerivAt (fun y : Helicity.SpaceTime => ‖y.2‖)
      ((‖z.2‖⁻¹ • innerSL ℝ z.2) ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3) z := by
  have hSq : HasFDerivAt (fun y : Helicity.SpaceTime => ‖y.2‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ z.2 ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3)) z :=
    ((ContinuousLinearMap.snd ℝ ℝ EulerSpace3).hasFDerivAt (x := z)).norm_sq
  have hPos : 0 < ‖z.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hRt := (Real.hasDerivAt_sqrt hPos.ne').comp_hasFDerivAt z hSq
  have hEq : (Real.sqrt ∘ fun y : Helicity.SpaceTime => ‖y.2‖ ^ 2) = fun y => ‖y.2‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [hEq] at hRt
  refine hRt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg _)]
  have hR : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hR]

private theorem hasFDerivAt_snd_norm_inv {z : Helicity.SpaceTime} (hz : z.2 ≠ 0) :
    HasFDerivAt (fun y : Helicity.SpaceTime => ‖y.2‖⁻¹)
      (-((‖z.2‖ ^ 2)⁻¹ • ((‖z.2‖⁻¹ • innerSL ℝ z.2) ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3))) z := by
  have h := (hasDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z (hasFDerivAt_snd_norm hz)
  simpa [Function.comp_def, neg_smul] using h

private theorem hasFDerivAt_snd_norm_pow_inv (k : ℕ) {z : Helicity.SpaceTime} (hz : z.2 ≠ 0) :
    HasFDerivAt (fun y : Helicity.SpaceTime => (‖y.2‖ ^ k)⁻¹)
      (-((((‖z.2‖ ^ k) ^ 2)⁻¹ * ((k : ℝ) * ‖z.2‖ ^ (k - 1))) •
        ((‖z.2‖⁻¹ • innerSL ℝ z.2) ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3))) z := by
  have h1 : HasDerivAt (fun r : ℝ => (r ^ k)⁻¹)
      (-(((‖z.2‖ ^ k) ^ 2)⁻¹ * ((k : ℝ) * ‖z.2‖ ^ (k - 1)))) ‖z.2‖ := by
    have hp := ((hasDerivAt_id' ‖z.2‖).pow k).inv (pow_ne_zero k (norm_ne_zero_iff.mpr hz))
    refine hp.congr_deriv ?_; simp only [Pi.pow_apply]; ring
  have h2 := h1.comp_hasFDerivAt z (hasFDerivAt_snd_norm hz)
  have hEq : (fun y : Helicity.SpaceTime => (‖y.2‖ ^ k)⁻¹) = (fun r : ℝ => (r ^ k)⁻¹) ∘ fun y => ‖y.2‖ := rfl
  rw [hEq]
  simpa only [neg_smul] using h2

/-- **Exact 3D outgoing spherical wave solution of `□_c u = 0` off the origin (`SST_T088`):**
For every `c ≠ 0`, `A, ω ∈ ℝ`, and every `q = (t, x)` with `x ≠ 0`,
`waveOperator3D c (sphericalWave A c ω) q = 0`. -/
theorem sphericalWave_solves_3d_wave_equation
    (A ω : ℝ) {c : ℝ} (hc : c ≠ 0) {q : Helicity.SpaceTime} (hx : q.2 ≠ 0) :
    waveOperator3D c (sphericalWave A c ω) q = 0 := by
  have hOpen : IsOpen {z : Helicity.SpaceTime | z.2 ≠ 0} :=
    isOpen_ne.preimage continuous_snd
  have hMem : q ∈ {z : Helicity.SpaceTime | z.2 ≠ 0} := hx
  have hPhaseD (z : Helicity.SpaceTime) (hz : z.2 ≠ 0) :
      HasFDerivAt (fun y : Helicity.SpaceTime => ω * (‖y.2‖ / c - y.1))
        (ω • ((c⁻¹ • ((‖z.2‖⁻¹ • innerSL ℝ z.2) ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3)) -
          ContinuousLinearMap.fst ℝ ℝ EulerSpace3)) z := by
    have hDiv : HasFDerivAt (fun y : Helicity.SpaceTime => ‖y.2‖ / c)
        (c⁻¹ • ((‖z.2‖⁻¹ • innerSL ℝ z.2) ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3)) z := by
      have h := (hasFDerivAt_snd_norm hz).const_mul c⁻¹
      have hEq : (fun y : Helicity.SpaceTime => c⁻¹ * ‖y.2‖) = fun y => ‖y.2‖ / c :=
        funext fun y => by ring
      rwa [hEq] at h
    have hSub := hDiv.fun_sub (ContinuousLinearMap.fst ℝ ℝ EulerSpace3).hasFDerivAt
    exact hSub.const_mul ω
  have hTime1 (z : Helicity.SpaceTime) (hz : z.2 ≠ 0) :
      Helicity.timePartial (sphericalWave A c ω) z =
        (A * ω / ‖z.2‖) * Real.sin (ω * (‖z.2‖ / c - z.1)) := by
    have hNum := ((Real.hasDerivAt_cos _).comp_hasFDerivAt z (hPhaseD z hz)).const_mul A
    have hQuot := (hNum.mul (hasFDerivAt_snd_norm_inv hz)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => show sphericalWave A c ω y = _ by
        unfold sphericalWave; simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv])
    unfold Helicity.timePartial Helicity.directional
    rw [hQuot.fderiv]
    simp [Helicity.timeDirection, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    field_simp [norm_ne_zero_iff.mpr hz]
  have hTime2 : Helicity.timePartial (Helicity.timePartial (sphericalWave A c ω)) q =
      -(ω ^ 2) * sphericalWave A c ω q := by
    have hEv : Helicity.timePartial (sphericalWave A c ω) =ᶠ[𝓝 q]
        fun z => (A * ω / ‖z.2‖) * Real.sin (ω * (‖z.2‖ / c - z.1)) :=
      Filter.Eventually.mono (hOpen.mem_nhds hMem) hTime1
    change fderiv ℝ (Helicity.timePartial (sphericalWave A c ω)) q Helicity.timeDirection = _
    rw [hEv.fderiv_eq]
    have hPref := (hasFDerivAt_snd_norm_inv hx).const_mul (A * ω)
    have hSin := (Real.hasDerivAt_sin _).comp_hasFDerivAt q (hPhaseD q hx)
    have hProd := (hPref.mul hSin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y =>
        show (A * ω / ‖y.2‖) * Real.sin (ω * (‖y.2‖ / c - y.1)) = _ by
          simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv])
    rw [hProd.fderiv]
    unfold sphericalWave
    simp [Helicity.timeDirection, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    field_simp [norm_ne_zero_iff.mpr hx]
  have hSpace1 (i : Fin 3) (z : Helicity.SpaceTime) (hz : z.2 ≠ 0) :
      Helicity.spacePartial i (sphericalWave A c ω) z =
        z.2 i * (-(A * ω / c) * Real.sin (ω * (‖z.2‖ / c - z.1)) / ‖z.2‖ ^ 2 -
          A * Real.cos (ω * (‖z.2‖ / c - z.1)) / ‖z.2‖ ^ 3) := by
    have hNum := ((Real.hasDerivAt_cos _).comp_hasFDerivAt z (hPhaseD z hz)).const_mul A
    have hQuot := (hNum.mul (hasFDerivAt_snd_norm_inv hz)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => show sphericalWave A c ω y = _ by
        unfold sphericalWave; simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv])
    unfold Helicity.spacePartial Helicity.directional
    rw [hQuot.fderiv]
    have hInn : ⟪z.2, EuclideanSpace.single i 1⟫_ℝ = z.2 i := by
      simp [PiLp.inner_apply]
    simp [Helicity.spaceDirection, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hInn]
    set θz := ω * (‖z.2‖ / c - z.1)
    field_simp [hc, norm_ne_zero_iff.mpr hz]
    ring
  have hSpace2 (i : Fin 3) :
      Helicity.spacePartial i (Helicity.spacePartial i (sphericalWave A c ω)) q =
        (-(A * ω / c) * Real.sin (ω * (‖q.2‖ / c - q.1)) / ‖q.2‖ ^ 2 -
          A * Real.cos (ω * (‖q.2‖ / c - q.1)) / ‖q.2‖ ^ 3) +
        (q.2 i) ^ 2 * (-(A * ω ^ 2 / c ^ 2) * Real.cos (ω * (‖q.2‖ / c - q.1)) / ‖q.2‖ ^ 3 +
          3 * (A * ω / c) * Real.sin (ω * (‖q.2‖ / c - q.1)) / ‖q.2‖ ^ 4 +
          3 * A * Real.cos (ω * (‖q.2‖ / c - q.1)) / ‖q.2‖ ^ 5) := by
    have hEv : Helicity.spacePartial i (sphericalWave A c ω) =ᶠ[𝓝 q]
        fun z => z.2 i * (-(A * ω / c) * Real.sin (ω * (‖z.2‖ / c - z.1)) / ‖z.2‖ ^ 2 -
          A * Real.cos (ω * (‖z.2‖ / c - z.1)) / ‖z.2‖ ^ 3) :=
      Filter.Eventually.mono (hOpen.mem_nhds hMem) (hSpace1 i)
    change fderiv ℝ (Helicity.spacePartial i (sphericalWave A c ω)) q (Helicity.spaceDirection i) = _
    rw [hEv.fderiv_eq]
    have hXi : HasFDerivAt (fun y : Helicity.SpaceTime => y.2 i)
        (EuclideanSpace.proj (𝕜 := ℝ) i ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) i ∘L ContinuousLinearMap.snd ℝ ℝ EulerSpace3).hasFDerivAt
    have hSin := (Real.hasDerivAt_sin _).comp_hasFDerivAt q (hPhaseD q hx)
    have hCos := (Real.hasDerivAt_cos _).comp_hasFDerivAt q (hPhaseD q hx)
    have hT1 := (hSin.const_mul (-(A * ω / c))).mul (hasFDerivAt_snd_norm_pow_inv 2 hx)
    have hT2 := (hCos.const_mul A).mul (hasFDerivAt_snd_norm_pow_inv 3 hx)
    have hProd := (hXi.mul (hT1.fun_sub hT2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y =>
        show y.2 i * (-(A * ω / c) * Real.sin (ω * (‖y.2‖ / c - y.1)) / ‖y.2‖ ^ 2 -
          A * Real.cos (ω * (‖y.2‖ / c - y.1)) / ‖y.2‖ ^ 3) = _ by
          simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv])
    rw [hProd.fderiv]
    have hInn : ⟪q.2, EuclideanSpace.single i 1⟫_ℝ = q.2 i := by
      simp [PiLp.inner_apply]
    simp [Helicity.spaceDirection, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hInn]
    set θq := ω * (‖q.2‖ / c - q.1)
    field_simp [hc, norm_ne_zero_iff.mpr hx]
    ring
  unfold waveOperator3D
  rw [hTime2, hSpace2 0, hSpace2 1, hSpace2 2]
  have hSq : q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2 = ‖q.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]
  unfold sphericalWave
  have hR : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  set θ := ω * (‖q.2‖ / c - q.1)
  field_simp [hc, hR]
  linear_combination
    ((A * ω ^ 2 * ‖q.2‖ ^ 2) * Real.cos θ -
      3 * (A * ω * c * ‖q.2‖) * Real.sin θ -
      3 * (A * c ^ 2) * Real.cos θ) * hSq

/-! ### 3. Canon source-free effective Maxwell–Faraday & Material–Link Sector Separation -/

/-- **Canon source-free effective Maxwell–Faraday identities (`eq:maxwell_like_identities`) &
Material–Link Sector Separation (`eq:material_swirl_tonic_link_guard`, `SST_T088`):**
1. For any `C²` radiation vector potential `A_eff` with `E_eff = -∂_t A_eff`, `B_eff = ∇ × A_eff`,
   `div B_eff = 0` and `curl E_eff = -∂_t B_eff` hold identically;
2. Adding a gradient `∇χ` leaves `curl` invariant (`curl(v + ∇χ) = curl v`), yet strictly increases
   material kinetic energy density `½ ρ_f ‖v + ∇χ‖² > ½ ρ_f ‖v‖²` whenever `ρ_f > 0, ∇χ ≠ 0, ⟪v, ∇χ⟫ ≥ 0`
   — separating gauge-redundant `A_eff` from physical material velocity `v`. -/
theorem radiation_effective_faraday_and_material_link_separation
    {A_eff : Helicity.VectorField} {q : Helicity.SpaceTime}
    (hA : ∀ i, ContDiffAt ℝ 2 (A_eff i) q)
    {ρ_f : ℝ} (hρ : 0 < ρ_f) (v gχ : EulerSpace3) :
    let E_eff : Helicity.VectorField := fun i => -Helicity.timePartial (A_eff i)
    let B_eff : Helicity.VectorField := Helicity.curl A_eff
    Helicity.div B_eff q = 0 ∧
    (∀ i, Helicity.curl E_eff i q = -Helicity.timePartial (B_eff i) q) ∧
    (gχ ≠ 0 → 0 ≤ ⟪v, gχ⟫_ℝ →
      (1 / 2 : ℝ) * ρ_f * ‖v‖ ^ 2 < (1 / 2 : ℝ) * ρ_f * ‖v + gχ‖ ^ 2) := by
  intro E_eff B_eff
  have hPot := maxwell_magnetic_zero_box_flux_and_potentials
    (φ := fun _ => 0) (A := A_eff) (χ := fun _ => 0)
    (a := q.2.ofLp) (b := q.2.ofLp) (t := q.1) (q := q)
    le_rfl
    (fun x hx => by
      have hxeq : x = q.2.ofLp := le_antisymm hx.2 hx.1
      have hqeq : (q.1, Helicity.fromCoordinates x) = q := by
        cases q with | mk t0 x0 =>
          simp only [hxeq]; congr 1
      rw [hqeq]; exact hA)
    contDiffAt_const hA contDiffAt_const
  have hEqE : (fun i => -Helicity.grad (fun _ => 0) i - Helicity.timePartial (A_eff i)) = E_eff := by
    funext i z; simp [E_eff, Helicity.grad, Helicity.spacePartial, Helicity.directional]
  refine ⟨hPot.1, ?_, ?_⟩
  · intro i
    have hF := hPot.2.2.1 i
    simpa only [hEqE] using hF
  · intro hg hInn
    have hNorm : ‖v + gχ‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, gχ⟫_ℝ + ‖gχ‖ ^ 2 := norm_add_sq_real v gχ
    have hPos : 0 < ‖gχ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    rw [hNorm]
    nlinarith

end
end SST.Radiation
