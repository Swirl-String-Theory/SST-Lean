import SST.ElectronClosure.EffectiveElectricCharge
import SST.FiniteCore.RouteB.BoundaryOperators
import SST.FiniteCore.RouteB.PrincipalSymbolMinusTwo

/-!
# SST_T072: Coulomb interaction (`D7`), Newtonian potential–field calculus, screening & dipole separation, and `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 14 (`T072` / `D7`:
`CoulombInteraction`, requiring `T071`) contract while linking directly back to seventeen
registered earlier `SST_T0xx` theorem families (`T001`, `T006–T008`, `T015`, `T026`, `T033`,
`T037–T038`, `T041`, `T045`, `T066–T071`). No independent derivation of `e`, `ε₀`, or `α`,
Workbench numerical execution (`G8`), or physical EM closure is claimed:

1. **3D Coulomb potential, electric field & distributional Gauss/irrotationality (`T015` / `T026` / `T038` / `T071`).**
   Builds `coulombPotential` directly on `T038`'s `laplaceKernel3D` and `coulombField` directly on
   `T015`'s `newtonKernel`, proves the exact 3D Fréchet gradient law `E(z) = -∇φ(z)` off the
   origin, lifts `T015`'s weak identities to distributional point-charge Gauss's law
   `∫ ∇ψ · E = -(Q / ε₀) ψ(0)` and electrostatic irrotationality `curl E = 0`, and proves
   inverse-square decay `‖E(z)‖ = |Q / ε₀| / (4π ‖z‖²)`, superposition, and spherical Gauss shell
   flux invariance `4π R² E_r(R) = Q / ε₀`.
2. **Pairwise Coulomb force, Newton's third law, polarity, conservative work integral & far-field decay (`T015` / `T026` / `T071`).**
   Proves exact action–reaction symmetry `F₁₂(-z) = -F₂₁(z)`, radial repulsion for like charges
   (`Q₁ Q₂ > 0`) and attraction for opposite charges (`Q₁ Q₂ < 0`), conservative force derivative
   `-dU/dr = Q₁ Q₂ / (4π ε₀ r²)`, exact work–energy integral `∫_{r₁}^{r₂} F_r dr = U(r₁) - U(r₂)`,
   potential gauge-shift invariance (`T026`), and far-field vanishing `φ(R), ‖E(R)‖ → 0` (`T026`).
3. **Long-range `1/r²` Coulomb vs. Yukawa screening (`T038` / `T041`) and `1/r³` vortex dipoles (`T015` / `T066` / `T067`).**
   Proves `yukawaKernel3D 0 r = laplaceKernel3D r`, strict exponential screening for `μ > 0` with
   `yukawaKernel3D μ r / laplaceKernel3D r → 0` as `r → ∞` (ruling out massive mediators for an
   unscreened long-range Coulomb limit), asymptotic dominance of `1/r²` monopolar Coulomb forces
   over `1/r³` dipolar/vortex decay at large `r`, and scale-exponent separation between Coulomb
   energy (`s⁻¹`) and `T066` constant-circulation Biot–Savart energy (`s⁺¹`).
4. **Fine-structure energy `U = α ħ c / r`, Canon `F_pp(r_c)` & `Λ_SST` circularity (`C5`), and `T069`/`T070` acceleration coupling.**
   Connects pairwise Coulomb energy to `T071`'s `siFineStructureFromCharge`, proves that Canon's
   `Λ_SST = 4π ρ_horn v_*² r_c⁴` and `U_C(r_c)` reduce tautologically to `α ħ c` and `2 m_e c²`
   at calibrated `(v_*, r_c, ρ_horn, ε₀)`, proves `(Q, ε₀) ↦ (λ Q, λ² ε₀)` invariance of Coulomb
   energy and force, and couples Coulomb test-particle acceleration `a_C = F / M_I` to `T069`/`T070`
   via `K = M_I c² / E₀`.
5. **`D7` (`T072`) gate contract, comparison falsifier, live `CanonV0836` audit, `UNRESOLVED` provenance & 7-component `SIDimension` (`T001` / `T033`).**
-/

namespace SST

open Filter MeasureTheory Set
open SST.FiniteCore
open SST.FiniteCore.RouteB
open scoped InnerProductSpace Interval Topology

noncomputable section

/-! ### 1. 3D Coulomb potential, electric field & distributional Gauss / irrotationality -/

/-- Electrostatic Coulomb scalar potential `φ(r) = Q / (4π ε₀ r)` built on `T038`'s
3D Laplace fundamental solution `laplaceKernel3D`. -/
def coulombPotential (Q eps0 r : ℝ) : ℝ :=
  (Q / eps0) * laplaceKernel3D r

/-- Electrostatic 3D Coulomb vector field `E(z) = (Q / (4π ε₀ ‖z‖³)) z` built on `T015`'s
whole-space Newtonian kernel `newtonKernel`. -/
def coulombField (Q eps0 : ℝ) (z : EulerSpace3) : EulerSpace3 :=
  (Q / eps0) • newtonKernel z

/-- Pairwise electrostatic Coulomb potential energy `U(r) = Q₁ Q₂ / (4π ε₀ r)`. -/
def coulombPairEnergy (Q₁ Q₂ eps0 r : ℝ) : ℝ :=
  Q₁ * Q₂ / (4 * Real.pi * eps0 * r)

/-- Electrostatic Coulomb force on charge `Q₂` at displacement `z` from source charge `Q₁`:
`F(z) = Q₂ E₁(z) = (Q₁ Q₂ / (4π ε₀ ‖z‖³)) z`. -/
def coulombPairForce (Q₁ Q₂ eps0 : ℝ) (z : EulerSpace3) : EulerSpace3 :=
  Q₂ • coulombField Q₁ eps0 z

/-- **Exact 3D Fréchet gradient law `E(z) = -∇φ(z)` off the origin (`T015` / `T038`):**
At every nonzero displacement `z ≠ 0`, the Fréchet derivative of `x ↦ coulombPotential Q eps0 ‖x‖`
is the inner-product functional `-⟨coulombField Q eps0 z, ·⟩`. -/
theorem coulombField_eq_neg_fderiv_potential (Q eps0 : ℝ) {z : EulerSpace3} (hz : z ≠ 0) :
    HasFDerivAt (fun x : EulerSpace3 => coulombPotential Q eps0 ‖x‖)
      (-innerSL ℝ (coulombField Q eps0 z)) z := by
  have hNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hSqPos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hNormPos
  have hSqDeriv : HasFDerivAt (fun x : EulerSpace3 => ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hPowDeriv := hSqDeriv.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hSqPos.ne')
  have hScaled := hPowDeriv.const_mul ((Q / eps0) * (4 * Real.pi)⁻¹)
  have hEq : (fun x : EulerSpace3 => coulombPotential Q eps0 ‖x‖) =ᶠ[𝓝 z]
      fun x : EulerSpace3 => ((Q / eps0) * (4 * Real.pi)⁻¹) * (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    have hPowEq : (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖x‖⁻¹ := by
      rw [Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    unfold coulombPotential laplaceKernel3D
    rw [hPowEq, mul_inv]
    ring
  refine (hScaled.congr_of_eventuallyEq hEq).congr_fderiv ?_
  ext v
  have hPow3 : (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (‖z‖ ^ 3)⁻¹ := by
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
    exact norm_sq_rpow_neg_three_halves z
  simp only [smul_apply, neg_apply,
    innerSL_apply_apply, hPow3, coulombField, newtonKernel,
    real_inner_smul_left, smul_eq_mul, two_smul, add_apply, mul_inv]
  ring

/-- **Exact 3D distributional point-charge Gauss's law (`div E = (Q / ε₀) δ₀`) and weak
electrostatic irrotationality (`curl E = 0`) (`T015` / `T071` back-mapping):**
For every `ψ ∈ C¹_c(ℝ³)` and `v, w ∈ ℝ³`,
`∫ ∇ψ(t) · E(t) dt = -(Q / ε₀) ψ(0)` and `∫ ⟪w, E⟫ ∂_v ψ = ∫ ⟪v, E⟫ ∂_w ψ`. -/
theorem coulombField_weak_gauss_and_irrotational (Q eps0 : ℝ)
    (v w : EulerSpace3) {ψ : EulerSpace3 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    (∫ t, fderiv ℝ ψ t (coulombField Q eps0 t)) = -(Q / eps0) * ψ 0 ∧
    (∫ t, ⟪w, coulombField Q eps0 t⟫_ℝ * fderiv ℝ ψ t v) =
      ∫ t, ⟪v, coulombField Q eps0 t⟫_ℝ * fderiv ℝ ψ t w := by
  constructor
  · have hpt : (fun t => fderiv ℝ ψ t (coulombField Q eps0 t)) =
        fun t => (Q / eps0) * fderiv ℝ ψ t (newtonKernel t) := by
      funext t
      simp only [coulombField, map_smul, smul_eq_mul]
    rw [hpt, integral_const_mul, integral_fderiv_apply_newtonKernel hψ hc]
    ring
  · have hpt (u a : EulerSpace3) :
        (fun t => ⟪u, coulombField Q eps0 t⟫_ℝ * fderiv ℝ ψ t a) =
          fun t => (Q / eps0) * (⟪u, newtonKernel t⟫_ℝ * fderiv ℝ ψ t a) := by
      funext t
      simp only [coulombField, real_inner_smul_right]
      ring
    rw [hpt w v, hpt v w, integral_const_mul, integral_const_mul,
      integral_inner_newtonKernel_mul_fderiv_symm v w hψ hc]

/-- **Inverse-square magnitude and linear charge superposition (`T015` / `T038` / `T071`):**
For `z ≠ 0`, `‖coulombField Q eps0 z‖ = |Q / eps0| / (4π ‖z‖²)`, and both `coulombField` and
`coulombPotential` are additive in source charge `Q₁ + Q₂`. -/
theorem coulombField_norm_inverse_square_and_superposition (Q Q₁ Q₂ eps0 r : ℝ)
    (z : EulerSpace3) :
    ‖coulombField Q eps0 z‖ = |Q / eps0| / (4 * Real.pi * ‖z‖ ^ 2) ∧
    coulombField (Q₁ + Q₂) eps0 z = coulombField Q₁ eps0 z + coulombField Q₂ eps0 z ∧
    coulombPotential (Q₁ + Q₂) eps0 r =
      coulombPotential Q₁ eps0 r + coulombPotential Q₂ eps0 r := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coulombField
    rw [norm_smul, Real.norm_eq_abs, norm_newtonKernel]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hPi : 0 < Real.pi := Real.pi_pos
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      field_simp [hPi.ne', hn.ne']
  · unfold coulombField
    rw [add_div, add_smul]
  · unfold coulombPotential
    rw [add_div, add_mul]

/-- **Exact spherical Gauss shell flux invariance (`T071` back-mapping):**
On a sphere of any positive radius `R > 0`, the surface area `4π R²` times the radial Coulomb
field `Q / (4π ε₀ R²)` equals `Q / ε₀` identically, independent of `R`. -/
theorem coulombField_spherical_gauss_shell_flux {Q eps0 R : ℝ}
    (heps : eps0 ≠ 0) (hR : 0 < R) :
    (4 * Real.pi * R ^ 2) * (Q / (4 * Real.pi * eps0 * R ^ 2)) = Q / eps0 := by
  field_simp [Real.pi_ne_zero, heps, hR.ne']

/-! ### 2. Pairwise Coulomb force, Newton's 3rd law, polarity, work integral & far-field decay -/

/-- **Newton's third law (`F₁₂(-z) = -F₂₁(z)`) and like-repel / unlike-attract polarity:**
The pairwise Coulomb force is antisymmetric under particle exchange + displacement inversion;
for `ε₀ > 0` and `z ≠ 0`, its radial projection equals `Q₁ Q₂ / (4π ε₀ ‖z‖)`, hence like charges
repel (`0 < ⟪F, z⟫`), opposite charges attract (`⟪F, z⟫ < 0`), and neutral charges feel zero force. -/
theorem coulombPairForce_newton_third_law_and_polarity (Q₁ Q₂ eps0 : ℝ) (z : EulerSpace3) :
    coulombPairForce Q₁ Q₂ eps0 (-z) = -coulombPairForce Q₂ Q₁ eps0 z ∧
    (z ≠ 0 → ⟪coulombPairForce Q₁ Q₂ eps0 z, z⟫_ℝ = Q₁ * Q₂ / (4 * Real.pi * eps0 * ‖z‖)) ∧
    (0 < eps0 → z ≠ 0 → 0 < Q₁ * Q₂ → 0 < ⟪coulombPairForce Q₁ Q₂ eps0 z, z⟫_ℝ) ∧
    (0 < eps0 → z ≠ 0 → Q₁ * Q₂ < 0 → ⟪coulombPairForce Q₁ Q₂ eps0 z, z⟫_ℝ < 0) ∧
    ((Q₁ = 0 ∨ Q₂ = 0) → coulombPairForce Q₁ Q₂ eps0 z = 0) := by
  have hRad : z ≠ 0 → ⟪coulombPairForce Q₁ Q₂ eps0 z, z⟫_ℝ =
      Q₁ * Q₂ / (4 * Real.pi * eps0 * ‖z‖) := by
    intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    unfold coulombPairForce coulombField newtonKernel
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp [hn.ne']
  refine ⟨?_, hRad, ?_, ?_, ?_⟩
  · unfold coulombPairForce coulombField newtonKernel
    rw [norm_neg, smul_neg, smul_neg, smul_neg]
    congr 1
    simp only [smul_smul]
    congr 1
    ring
  · intro heps hz hProd
    rw [hRad hz]
    have hDen : 0 < 4 * Real.pi * eps0 * ‖z‖ := by
      have hPi : 0 < Real.pi := Real.pi_pos
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      positivity
    exact div_pos hProd hDen
  · intro heps hz hProd
    rw [hRad hz]
    have hDen : 0 < 4 * Real.pi * eps0 * ‖z‖ := by
      have hPi : 0 < Real.pi := Real.pi_pos
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      positivity
    exact div_neg_of_neg_of_pos hProd hDen
  · rintro (rfl | rfl) <;> simp [coulombPairForce, coulombField]

/-- **Conservative radial force derivative `-dU/dr = Q₁ Q₂ / (4π ε₀ r²)` and pair symmetry:**
For `r > 0`, `coulombPairEnergy` has exact derivative `-(Q₁ Q₂ / (4π ε₀ r²))` and satisfies
`U(r) = Q₂ φ₁(r) = Q₁ φ₂(r)`. -/
theorem hasDerivAt_coulombPairEnergy_eq_neg_radialForce (Q₁ Q₂ eps0 : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (coulombPairEnergy Q₁ Q₂ eps0) (-(Q₁ * Q₂ / (4 * Real.pi * eps0 * r ^ 2))) r ∧
    coulombPairEnergy Q₁ Q₂ eps0 r = Q₂ * coulombPotential Q₁ eps0 r ∧
    coulombPairEnergy Q₁ Q₂ eps0 r = Q₁ * coulombPotential Q₂ eps0 r := by
  refine ⟨?_, ?_, ?_⟩
  · have hInv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have hScaled := hInv.const_mul (Q₁ * Q₂ / (4 * Real.pi * eps0))
    have hFun : (fun x : ℝ => (Q₁ * Q₂ / (4 * Real.pi * eps0)) * x⁻¹) =
        coulombPairEnergy Q₁ Q₂ eps0 := by
      funext x
      unfold coulombPairEnergy
      rw [div_mul_eq_div_div_swap, div_eq_mul_inv]
      ring
    rw [hFun] at hScaled
    refine hScaled.congr_deriv ?_
    ring
  · unfold coulombPairEnergy coulombPotential laplaceKernel3D
    ring
  · unfold coulombPairEnergy coulombPotential laplaceKernel3D
    ring

/-- **Electrostatic work–energy theorem on `[r₁, r₂]` (`0 < r₁ ≤ r₂`):**
Integrating the radial Coulomb force `Q₁ Q₂ / (4π ε₀ r²)` from `r₁` to `r₂` equals the potential
energy drop `U(r₁) - U(r₂)`. -/
theorem coulombEnergy_two_body_work_integral (Q₁ Q₂ eps0 : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    (∫ r in r₁..r₂, Q₁ * Q₂ / (4 * Real.pi * eps0 * r ^ 2)) =
      coulombPairEnergy Q₁ Q₂ eps0 r₁ - coulombPairEnergy Q₁ Q₂ eps0 r₂ := by
  have hPos : ∀ x ∈ uIcc r₁ r₂, 0 < x := by
    intro x hx
    rw [uIcc_of_le hr₁₂] at hx
    exact lt_of_lt_of_le hr₁ hx.1
  have hDeriv : ∀ x ∈ uIcc r₁ r₂,
      HasDerivAt (-coulombPairEnergy Q₁ Q₂ eps0)
        (Q₁ * Q₂ / (4 * Real.pi * eps0 * x ^ 2)) x := by
    intro x hx
    simpa only [neg_neg] using
      (hasDerivAt_coulombPairEnergy_eq_neg_radialForce Q₁ Q₂ eps0 (hPos x hx)).1.neg
  have hCont : ContinuousOn (fun r : ℝ => Q₁ * Q₂ / (4 * Real.pi * eps0 * r ^ 2)) (uIcc r₁ r₂) := by
    have hEq : EqOn (fun r : ℝ => Q₁ * Q₂ / (4 * Real.pi * eps0 * r ^ 2))
        (fun r : ℝ => (Q₁ * Q₂ / (4 * Real.pi * eps0)) * (r ^ 2)⁻¹) (uIcc r₁ r₂) := by
      intro x _
      ring
    refine ContinuousOn.congr ?_ hEq
    exact continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (hPos x hx).ne')
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable
  simp only [Pi.neg_apply] at hInt
  linarith

/-- **Potential gauge shift and far-field vanishing (`T026` `ExteriorHarmonic` back-mapping):**
Adding a constant voltage offset `V₀` preserves the spatial gradient and every two-point voltage
drop (`potential_gauge_shift_preserves_grad`), while both `coulombPotential Q eps0 R` (`O(R⁻¹)`)
and `‖coulombField Q eps0 (R • e)‖` (`O(R⁻²)`) tend to `0` as `R → ∞`
(`far_field_flux_vanishes_of_decay`). -/
theorem coulombPotential_gauge_shift_and_farField_decay (Q eps0 V₀ : ℝ)
    (φ : Helicity.ScalarField) (q q₁ q₂ : Helicity.SpaceTime)
    {e : EulerSpace3} (he : ‖e‖ = 1) :
    (∀ i, Helicity.grad (fun x => φ x + V₀) i q = Helicity.grad φ i q) ∧
    ((φ q₁ + V₀) - (φ q₂ + V₀) = φ q₁ - φ q₂) ∧
    Tendsto (fun R : ℝ => coulombPotential Q eps0 R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => ‖coulombField Q eps0 (R • e)‖) atTop (𝓝 0) := by
  have ⟨hGrad, hDiff⟩ := potential_gauge_shift_preserves_grad φ V₀ q q₁ q₂
  refine ⟨hGrad, hDiff, ?_, ?_⟩
  · refine far_field_flux_vanishes_of_decay (C := |Q / eps0| / (4 * Real.pi)) (δ := 1)
      (R₀ := 1) one_pos fun R hR => ?_
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    have hPi : 0 < Real.pi := Real.pi_pos
    unfold coulombPotential laplaceKernel3D
    rw [Real.rpow_one, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 4 * Real.pi * R)]
    apply le_of_eq
    field_simp [hPi.ne', hRpos.ne']
  · refine far_field_flux_vanishes_of_decay (C := |Q / eps0| / (4 * Real.pi)) (δ := 2)
      (R₀ := 1) two_pos fun R hR => ?_
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    have hPi : 0 < Real.pi := Real.pi_pos
    have hNorm : ‖R • e‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos, he, mul_one]
    rw [(coulombField_norm_inverse_square_and_superposition Q 0 0 eps0 1 (R • e)).1,
      hNorm, abs_of_nonneg (by positivity), Real.rpow_two]
    apply le_of_eq
    field_simp [hPi.ne', hRpos.ne']

/-! ### 3. Long-range `1/r²` Coulomb vs. Yukawa screening (`T038`/`T041`) & vortex dipoles (`T015`/`T066`) -/

/-- **Unscreened Coulomb limit vs. Yukawa exponential screening (`T038` / `T041` back-mapping):**
(a) At zero screening mass `μ = 0`, `yukawaKernel3D 0 r = laplaceKernel3D r`;
(b) For every `μ > 0` and `r > 0`, `0 < yukawaKernel3D μ r < laplaceKernel3D r`;
(c) `yukawaKernel3D μ r / laplaceKernel3D r = exp(-μ r) → 0` as `r → ∞`, proving that a massive
Yukawa mediator cannot reproduce unscreened long-range `1/r` Coulomb interaction. -/
theorem yukawa_screens_coulomb_and_massless_limit {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    yukawaKernel3D 0 r = laplaceKernel3D r ∧
    0 < yukawaKernel3D μ r ∧
    yukawaKernel3D μ r < laplaceKernel3D r ∧
    Tendsto (fun R : ℝ => yukawaKernel3D μ R / laplaceKernel3D R) atTop (𝓝 0) := by
  have hPi : 0 < Real.pi := Real.pi_pos
  have h0 : yukawaKernel3D 0 r = laplaceKernel3D r := by
    unfold yukawaKernel3D laplaceKernel3D
    simp [div_eq_mul_inv]
  have hPos : 0 < yukawaKernel3D μ r := by
    unfold yukawaKernel3D
    positivity
  have hLt : yukawaKernel3D μ r < laplaceKernel3D r := by
    unfold yukawaKernel3D laplaceKernel3D
    rw [div_eq_mul_inv]
    have hExp : Real.exp (-μ * r) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have hInvPos : 0 < (4 * Real.pi * r)⁻¹ := by positivity
    simpa only [one_mul] using mul_lt_mul_of_pos_right hExp hInvPos
  have hLim : Tendsto (fun R : ℝ => yukawaKernel3D μ R / laplaceKernel3D R) atTop (𝓝 0) := by
    have hExpLim : Tendsto (fun R : ℝ => Real.exp (-μ * R)) atTop (𝓝 0) := by
      have hNegInf : Tendsto (fun R : ℝ => -μ * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hμ) tendsto_id
      exact Real.tendsto_exp_atBot.comp hNegInf
    refine hExpLim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    unfold yukawaKernel3D laplaceKernel3D
    have hDen : 4 * Real.pi * R ≠ 0 := by positivity
    field_simp [hDen]
  exact ⟨h0, hPos, hLt, hLim⟩

/-- **Long-range `1/r²` Coulomb dominance over `1/r³` dipolar/vortex far-field decay (`T015`):**
For any positive Coulomb coupling `C_C > 0` and any nonnegative dipolar/vortex coefficient
`C_D ≥ 0`, there exists `R₀ > 0` such that `C_D / r³ < C_C / r²` for all `r > R₀`, and the ratio
`(C_D / r³) / (C_C / r²)` vanishes as `r → ∞`. -/
theorem coulomb_inverse_square_dominates_dipole_far_field {C_C C_D : ℝ}
    (hCC : 0 < C_C) (hCD : 0 ≤ C_D) :
    (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ < r → C_D / r ^ 3 < C_C / r ^ 2) ∧
    Tendsto (fun r : ℝ => (C_D / r ^ 3) / (C_C / r ^ 2)) atTop (𝓝 0) := by
  constructor
  · refine ⟨C_D / C_C + 1, by positivity, fun r hr => ?_⟩
    have hrPos : 0 < r := lt_of_lt_of_le (by positivity) hr.le
    have hCDlt : C_D < C_C * r := by
      have h1 : C_D / C_C < r := by linarith
      have := (div_lt_iff₀ hCC).1 h1
      linarith
    rw [div_lt_div_iff₀ (pow_pos hrPos 3) (sq_pos_of_pos hrPos)]
    nlinarith [sq_pos_of_pos hrPos]
  · refine far_field_flux_vanishes_of_decay (C := C_D / C_C) (δ := 1) (R₀ := 1) one_pos
      fun R hR => ?_
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    have hEq : (C_D / R ^ 3) / (C_C / R ^ 2) = C_D / C_C / R := by
      field_simp [hCC.ne', hRpos.ne']
    rw [hEq, Real.rpow_one, abs_of_nonneg (by positivity)]

/-- **Scale-exponent separation between Coulomb (`s⁻¹`) and `T066` Biot–Savart energy (`s⁺¹`):**
Under uniform spatial dilation `s > 0` at fixed charge/circulation, Coulomb pair energy scales as
`s⁻¹` and Coulomb force scales as `s⁻²`, whereas `T066` constant-circulation Biot–Savart kinetic
energy scales as `s`. -/
theorem coulomb_vs_euler_scale_covariance (Q₁ Q₂ eps0 r : ℝ) (omega : EulerSpace3 → EulerSpace3)
    (z : EulerSpace3) {s : ℝ} (hs : 0 < s) :
    coulombPairEnergy Q₁ Q₂ eps0 (s * r) = s⁻¹ * coulombPairEnergy Q₁ Q₂ eps0 r ∧
    coulombPairForce Q₁ Q₂ eps0 (s • z) = (s ^ 2)⁻¹ • coulombPairForce Q₁ Q₂ eps0 z ∧
    kineticEnergy (circulationScaledVorticity 0 s 1 omega) = s * kineticEnergy omega := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coulombPairEnergy
    field_simp [hs.ne']
  · unfold coulombPairForce coulombField newtonKernel
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
    simp only [smul_smul]
    congr 1
    have hsInv : (s ^ 3)⁻¹ * s = (s ^ 2)⁻¹ := by field_simp [hs.ne']
    rw [mul_inv, mul_inv, mul_inv]
    linear_combination (Q₂ * (Q₁ / eps0) * (4 * Real.pi)⁻¹ * (‖z‖ ^ 3)⁻¹) * hsInv
  · rw [kineticEnergy_circulationScaledVorticity 0 omega hs 1, one_pow, one_mul]

/-! ### 4. Fine-structure `U = α ħ c / r`, Canon `F_pp(r_c)` & `Λ_SST` circularity, `T069`/`T070` coupling -/

/-- **Link to `T071` (`siFineStructureFromCharge`):**
Like-charge and opposite-charge Coulomb pair energies equal `± α_SI(Q, ε₀, ħ, c) · ħ c / r`. -/
theorem coulombPairEnergy_eq_siFineStructure_hbar_c_div_r {Q eps0 hbar c r : ℝ}
    (heps : 0 < eps0) (hhbar : 0 < hbar) (hc : 0 < c) (hr : 0 < r) :
    coulombPairEnergy Q Q eps0 r = siFineStructureFromCharge Q eps0 hbar c * hbar * c / r ∧
    coulombPairEnergy Q (-Q) eps0 r = -(siFineStructureFromCharge Q eps0 hbar c * hbar * c / r) := by
  have hPi : 0 < Real.pi := Real.pi_pos
  unfold coulombPairEnergy siFineStructureFromCharge
  constructor
  · field_simp [hPi.ne', heps.ne', hhbar.ne', hc.ne', hr.ne']
  · field_simp [hPi.ne', heps.ne', hhbar.ne', hc.ne', hr.ne']

/-- **Canon `Λ_SST` soft-core coupling and `F_pp(r_c)` calibrated-closure bridge
(`T001` / `T007` / `T071` back-mapping):**
At Canon's calibrated `v_* = α c / 2`, `r_c = α ħ / (2 m_e c)`, `ρ_horn = hornDensity m_e v_* r_c c`,
and `ε₀ = canonVacuumPermittivity e α hbar c`:
1. `Λ_SST = 4π ρ_horn v_*² r_c⁴` cancels `m_e` identically and equals `α ħ c`;
2. `coulombPairEnergy e e ε₀ r_c = 2 m_e c²` (classical horn-radius tautology `r_c = r_e / 2`);
3. `e² / (4π ε₀ r_c²) = α ħ c / r_c² = 4 (m_e c² / (2 r_c))` (exact ratio `F_pp(r_c) = 4 F_swirl^max`). -/
theorem canon_coulombForceAtHorn_and_softCoreCoupling_bridge {e m_e α hbar c : ℝ}
    (he : e ≠ 0) (hMass : m_e ≠ 0) (hα : α ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) :
    let v := α * c / 2
    let r := α * hbar / (2 * m_e * c)
    let ρ := hornDensity m_e v r c
    let eps0 := canonVacuumPermittivity e α hbar c
    4 * Real.pi * ρ * v ^ 2 * r ^ 4 = α * hbar * c ∧
    coulombPairEnergy e e eps0 r = 2 * m_e * c ^ 2 ∧
    e ^ 2 / (4 * Real.pi * eps0 * r ^ 2) = 4 * (m_e * c ^ 2 / (2 * r)) := by
  dsimp only
  have hLam : 4 * Real.pi * hornDensity m_e (α * c / 2) (α * hbar / (2 * m_e * c)) c *
      (α * c / 2) ^ 2 * (α * hbar / (2 * m_e * c)) ^ 4 = α * hbar * c := by
    unfold hornDensity hornFactor
    field_simp [Real.pi_ne_zero, hMass, hα, hhbar, hc]
    ring
  have hU : coulombPairEnergy e e (canonVacuumPermittivity e α hbar c)
      (α * hbar / (2 * m_e * c)) = 2 * m_e * c ^ 2 := by
    unfold coulombPairEnergy canonVacuumPermittivity
    field_simp [Real.pi_ne_zero, he, hMass, hα, hhbar, hc]
  have hF : e ^ 2 / (4 * Real.pi * canonVacuumPermittivity e α hbar c *
      (α * hbar / (2 * m_e * c)) ^ 2) =
      4 * (m_e * c ^ 2 / (2 * (α * hbar / (2 * m_e * c)))) := by
    unfold canonVacuumPermittivity
    field_simp [Real.pi_ne_zero, he, hMass, hα, hhbar, hc]
    ring
  exact ⟨hLam, hU, hF⟩

/-- **Anti-circularity `C5` for Coulomb interaction (`T071` / `T037` / `T045`):**
(a) Using Canon's calibrated permittivity `ε₀ = canonVacuumPermittivity e α hbar c` reduces
`coulombPairEnergy e e ε₀ r` to `α ħ c / r` identically for every nonzero `(e, α, ħ, c, r)`
(canceling `e` completely);
(b) Simultaneous rescaling `(Q₁, Q₂, ε₀) ↦ (λ Q₁, λ Q₂, λ² ε₀)` (`λ ≠ 0`) leaves both
`coulombPairEnergy` and `coulombPairForce` strictly invariant. -/
theorem calibrated_coulombForce_circularity_C5 {e Q₁ Q₂ eps0 α hbar c r lam : ℝ}
    (he : e ≠ 0) (hα : α ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0)
    (hlam : lam ≠ 0) (z : EulerSpace3) :
    coulombPairEnergy e e (canonVacuumPermittivity e α hbar c) r = α * hbar * c / r ∧
    coulombPairEnergy (lam * Q₁) (lam * Q₂) (lam ^ 2 * eps0) r =
      coulombPairEnergy Q₁ Q₂ eps0 r ∧
    coulombPairForce (lam * Q₁) (lam * Q₂) (lam ^ 2 * eps0) z =
      coulombPairForce Q₁ Q₂ eps0 z := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coulombPairEnergy canonVacuumPermittivity
    field_simp [Real.pi_ne_zero, he, hα, hhbar, hc, hr]
  · unfold coulombPairEnergy
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    have hnum : lam * Q₁ * (lam * Q₂) / (4 * Real.pi * (lam ^ 2 * eps0) * r) =
        (lam ^ 2 * (Q₁ * Q₂)) / (lam ^ 2 * (4 * Real.pi * eps0 * r)) := by ring
    rw [hnum, mul_div_mul_left _ _ hlam2]
  · unfold coulombPairForce coulombField
    rw [smul_smul, smul_smul]
    congr 1
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    have hnum : lam * Q₂ * (lam * Q₁ / (lam ^ 2 * eps0)) =
        (lam ^ 2 * (Q₂ * Q₁)) / (lam ^ 2 * eps0) := by ring
    have hden : Q₂ * (Q₁ / eps0) = (Q₂ * Q₁) / eps0 := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hlam2]

/-- **Dynamical `D1` + `D5` + `D7` test-particle acceleration coupling (`T069` / `T070` / `T071`):**
Radial Coulomb acceleration `a_C = F_r / M_I` satisfies `a_C = (F_r / (E₀ / c²)) / K`, matching
the rest-energy benchmark acceleration iff `K = M_I c² / E₀ = 1` (for nonzero charges). -/
theorem coulomb_acceleration_links_T069_T070 {Q₁ Q₂ eps0 r M_I E₀ c : ℝ}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (heps : 0 < eps0) (hr : 0 < r)
    (hM : 0 < M_I) (hE : 0 < E₀) (hc : 0 < c) :
    let F_r := Q₁ * Q₂ / (4 * Real.pi * eps0 * r ^ 2)
    let K := dimensionlessInertiaRatio M_I c E₀
    F_r / M_I = (F_r / massEquivalentDensity E₀ c) / K ∧
    (F_r / M_I = F_r / massEquivalentDensity E₀ c ↔ K = 1) := by
  dsimp only
  have hFne : Q₁ * Q₂ / (4 * Real.pi * eps0 * r ^ 2) ≠ 0 := by
    have hPi : 0 < Real.pi := Real.pi_pos
    exact div_ne_zero (mul_ne_zero hQ₁ hQ₂) (by positivity)
  exact chargeToMass_ratio_links_T069_T070 hFne hM hE hc

/-! ### 5. `D7` (`T072`) gate contract, falsifier, live `CanonV0836` audit & 7-component SI dimensions -/

/-- RC9 Story 14 `BLOCKED → OPEN` gate contract for `D7` / `T072` (`CoulombInteraction`):
requires `T071` effective charge readiness, verified long-range `1/r²` force scaling, unscreened
(`μ = 0`) mediator, action–reaction symmetry, no `α`/`ε₀` circularity leakage, and positive SI
comparison scales `(ε₀, ħ, c)`. -/
def d7CoulombGateOpen
    (t071ChargeReady hasLongRangeInverseSquare hasUnscreenedMediator
      hasActionReaction nonCircularNoAlphaLeak : Bool)
    (eps0 hbar c : ℝ) : Prop :=
  t071ChargeReady = true ∧
  hasLongRangeInverseSquare = true ∧
  hasUnscreenedMediator = true ∧
  hasActionReaction = true ∧
  nonCircularNoAlphaLeak = true ∧
  0 < eps0 ∧ 0 < hbar ∧ 0 < c

/-- **RC9 Story 14 `BLOCKED` falsifier for `D7` / `T072`:**
Missing any single prerequisite keeps `d7CoulombGateOpen` closed. -/
theorem d7CoulombGate_blocked_if_any_prerequisite_missing
    (t071ChargeReady hasLongRangeInverseSquare hasUnscreenedMediator
      hasActionReaction nonCircularNoAlphaLeak : Bool)
    (eps0 hbar c : ℝ) :
    (t071ChargeReady = false ∨
      hasLongRangeInverseSquare = false ∨
      hasUnscreenedMediator = false ∨
      hasActionReaction = false ∨
      nonCircularNoAlphaLeak = false ∨
      eps0 ≤ 0 ∨ hbar ≤ 0 ∨ c ≤ 0) →
    ¬ d7CoulombGateOpen t071ChargeReady hasLongRangeInverseSquare hasUnscreenedMediator
        hasActionReaction nonCircularNoAlphaLeak eps0 hbar c := by
  rintro (h | h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2]

/-- **Comparison-only Coulomb force falsifier and polarity certification:**
An external reference force `F_ref` outside an independent force interval `[F_lo, F_hi]` falsifies
compatibility; compatibility bounds `|F - F_ref| ≤ F_hi - F_lo`; and strict intervals certify
repulsive (`0 < F_lo`) or attractive (`F_hi < 0`) polarity across the entire error budget. -/
theorem coulomb_force_comparison_falsifier {F_lo F_hi F_ref : ℝ} :
    ((F_ref < F_lo ∨ F_hi < F_ref) → ¬ (F_lo ≤ F_ref ∧ F_ref ≤ F_hi)) ∧
    ((F_lo ≤ F_ref ∧ F_ref ≤ F_hi) →
      ∀ F : ℝ, F_lo ≤ F → F ≤ F_hi → |F - F_ref| ≤ F_hi - F_lo) ∧
    (0 < F_lo → ∀ F : ℝ, F_lo ≤ F → F ≤ F_hi → 0 < F) ∧
    (F_hi < 0 → ∀ F : ℝ, F_lo ≤ F → F ≤ F_hi → F < 0) := by
  refine ⟨?_, ?_, fun hPos F hFlo _ => lt_of_lt_of_le hPos hFlo,
    fun hNeg F _ hFhi => lt_of_le_of_lt hFhi hNeg⟩
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  · rintro ⟨h1, h2⟩ F hFlo hFhi
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Direct audit against `T001` (`SST.CanonV0836`) Coulomb constant provenance:**
Verifies in the live Canon inventory that `coulombForceAtHorn` is `.canonCalibrated` with
inherited `m_e` dependence and force dimension `[1,1,-2,0,0,0,0]`, `softCoreCoupling` is
`.conditionalModel` with `m_e` canceling in reduced form and dimension `[1,3,-2,0,0,0,0]`, and
`swirlTension` is `.canonCalibrated` with force dimension `[1,1,-2,0,0,0,0]`. -/
theorem canon_coulomb_inventory_provenance_audit :
    (CanonV0836.entry .coulombForceAtHorn).origin = .canonCalibrated ∧
    CanonV0836.electronMassUse .coulombForceAtHorn = .inherited ∧
    (CanonV0836.entry .coulombForceAtHorn).dimension.exponents = [1, 1, -2, 0, 0, 0, 0] ∧
    (CanonV0836.entry .softCoreCoupling).origin = .conditionalModel ∧
    CanonV0836.electronMassUse .softCoreCoupling = .cancelsInReducedForm ∧
    (CanonV0836.entry .softCoreCoupling).dimension.exponents = [1, 3, -2, 0, 0, 0, 0] ∧
    (CanonV0836.entry .swirlTension).origin = .canonCalibrated ∧
    (CanonV0836.entry .swirlTension).dimension.exponents = [1, 1, -2, 0, 0, 0, 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Formal provenance guard (`D0` / `D7` / `T033` / `T072`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem coulombInteraction_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for Coulomb interaction (`T001` `SIDimension`):**
Verifies electrostatic potential `φ = Q / (ε₀ L)` (`V`), electric field `E = φ / L` (`V / m`),
Coulomb pair energy `U = Q² / (ε₀ L)` (`J`), Coulomb force `F = Q² / (ε₀ L²)` (`N`, matching
`CanonV0836.entry .coulombForceAtHorn`), and soft-core coupling `Λ = Q² / ε₀ = ħ c` (`J · m`,
matching `CanonV0836.entry .softCoreCoupling`). -/
theorem coulombInteraction_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let Q := si 0 0 1 1
    let eps0 := si (-1) (-3) 4 2
    let hbar := si 1 2 (-1) 0
    let c := L / T
    let phi := Q / (eps0 * L)
    let eField := phi / L
    let energy := M * L ^ (2 : ℕ) / T ^ (2 : ℕ)
    let force := M * L / T ^ (2 : ℕ)
    phi = energy / Q ∧
    eField = force / Q ∧
    Q ^ (2 : ℕ) / (eps0 * L) = energy ∧
    Q ^ (2 : ℕ) / (eps0 * L ^ (2 : ℕ)) = (CanonV0836.entry .coulombForceAtHorn).dimension ∧
    Q ^ (2 : ℕ) / eps0 = (CanonV0836.entry .softCoreCoupling).dimension ∧
    hbar * c = (CanonV0836.entry .softCoreCoupling).dimension := by
  decide

end

end SST
