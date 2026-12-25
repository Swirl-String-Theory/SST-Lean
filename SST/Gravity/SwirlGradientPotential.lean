import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SST.Relativity.OpticalMetricPPN
import SST.ElectronClosure.CoulombInteraction
import SST.FiniteCore.TwistClosure.EulerPressureChirality

/-!
# SST_T086 (Part 1): Swirl-Density / Clock-Gradient Poisson Gravity, Newton Shell Theorem, SST-73 No-Monopole / No-Dipole Theorem & Triadic Response Separation

Formalizes the weak-field gravitational field equations and structural no-go theorems of
Canon v0.8.36 (`eq:poisson_clock`, `eq:effective_gravity_clock`, `eq:canonical_sst_grav_force_density`,
`eq:canonical_weak_gravity_closure`, `eq:swirl_pressure_law`) and `SST-73`
(*A Poisson-Type Gravity Program from Organized Swirl Transport*):

1. **Newtonian point-mass gravity field & weak Poisson closure (`T015`/`T038`/`T072`/`T005`):**
   proves the exact 3D Fréchet gradient law `g(z) = -∇Φ(z)` off the origin, distributional Poisson
   law `∫ ∇ψ · g = 4π G M ψ(0)` (`∇·g = -4π G M δ₀`), irrotationality `curl g = 0`, inverse-square
   inward attraction, and the `T005` Swirl-Clock weak-potential bridge `S_t = 1 + Φ_clock / c² + O((v/c)⁴)`.
2. **Exact 3D Newton Shell Theorem (exterior point-mass equivalence & interior zero field):**
   evaluates the exact polar-angle shell potential integral via FTC on `[-1, 1]`, proving
   `Φ_shell(r) = -G M / r` for `r > R` and `Φ_shell(r) = -G M / R` (constant, hence zero force)
   for `0 < r < R`.
3. **SST-73 Pressure-Equivalence Lemma & No-Monopole / No-Dipole Theorem (`T050`):**
   proves algebraic identification of `∂_i ∂_j (ρ_f u_i u_j)` with `-pressurePoissonSource` (`T050`)
   for divergence-free velocity, harmonic equivalence `Δ(Φ_tr + λ p) = 0`, and by exact whole-space
   integration by parts on `ℝ³` proves that EVERY `C²` compactly supported stress tensor `Σ_{ij}`
   has identically vanishing monopole `∫ ∂_i ∂_j Σ_{ij} = 0` AND vanishing dipole
   `∫ x_k ∂_i ∂_j Σ_{ij} = 0` (proving smooth compact Euler transport stress alone cannot source
   a Newtonian `1/r` monopole).
4. **Canon axisymmetric swirl-pressure `1/r³` scaling (`SST-73` Claim 2) & Triadic Response / `δp ≠ δρ_E` guard (`v0.8.35`).**
-/

namespace SST.Gravity

open MeasureTheory Set Filter
open SST.FiniteCore SST.FiniteCore.RouteB SST.FiniteCore.TwistClosure
open scoped ContDiff InnerProductSpace Interval BigOperators Topology

noncomputable section

local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### 1. Newtonian potential, weak Poisson law & `T005` Swirl-Clock potential bridge -/

/-- Newtonian point-mass gravitational potential `Φ(r) = -G M / r`. -/
def newtonianGravPotential (G M r : ℝ) : ℝ :=
  -(G * M) / r

/-- Newtonian 3D gravitational acceleration field `g(z) = -(4π G M) K(z) = -(G M / ‖z‖³) z`
built directly on `T015`'s `newtonKernel`. -/
def newtonianGravField (G M : ℝ) (z : EulerSpace3) : EulerSpace3 :=
  -(4 * Real.pi * G * M) • newtonKernel z

/-- Leading weak-swirl clock potential `Φ_clock(v) = -½ v²` (`T005` / `eq:poisson_clock`). -/
def swirlClockPotentialApprox (v : ℝ) : ℝ :=
  -(v ^ 2 / 2)

/-- **Newtonian point-mass gradient law `g = -∇Φ`, weak Poisson closure `∇·g = -4π G M δ₀`,
irrotationality, inward inverse-square attraction & `T005` Swirl-Clock bridge (`SST_T086`):**
1. Off the origin (`z ≠ 0`), `HasFDerivAt (fun x => Φ ‖x‖) (-innerSL ℝ (g z)) z`, i.e., `g = -∇Φ`;
2. For every `ψ ∈ C¹_c(ℝ³)`, `∫ ∇ψ · g = 4π G M ψ(0)` and `curl g = 0` weakly;
3. For `G > 0, M > 0, z ≠ 0`, `‖g(z)‖ = G M / ‖z‖²` and `⟪z, g(z)⟫ = -(G M) / ‖z‖ < 0`;
4. `T005` Swirl-Clock potential bridge: for `c > 0, |v| ≤ c`,
   `swirlClock v c - (1 + swirlClockPotentialApprox v / c²) = -((v / c)⁴) / (2 (1 + swirlClock v c)²)`. -/
theorem newtonianGravField_grad_weakPoisson_and_clockBridge
    (G M c v : ℝ) (z vDir wDir : EulerSpace3)
    {ψ : EulerSpace3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    (z ≠ 0 → HasFDerivAt (fun x : EulerSpace3 => newtonianGravPotential G M ‖x‖)
      (-innerSL ℝ (newtonianGravField G M z)) z) ∧
    (∫ t, fderiv ℝ ψ t (newtonianGravField G M t)) = 4 * Real.pi * G * M * ψ 0 ∧
    (∫ t, ⟪wDir, newtonianGravField G M t⟫_ℝ * fderiv ℝ ψ t vDir) =
      ∫ t, ⟪vDir, newtonianGravField G M t⟫_ℝ * fderiv ℝ ψ t wDir ∧
    (0 < G → 0 < M → z ≠ 0 →
      ‖newtonianGravField G M z‖ = G * M / ‖z‖ ^ 2 ∧
      ⟪z, newtonianGravField G M z⟫_ℝ = -(G * M) / ‖z‖ ∧
      ⟪z, newtonianGravField G M z⟫_ℝ < 0) ∧
    (0 < c → |v| ≤ c →
      swirlClock v c - (1 + swirlClockPotentialApprox v / c ^ 2) =
        -((v / c) ^ 4) / (2 * (1 + swirlClock v c) ^ 2)) := by
  have hPotEq (r : ℝ) : newtonianGravPotential G M r = coulombPotential (-(4 * Real.pi * G * M)) 1 r := by
    unfold newtonianGravPotential coulombPotential laplaceKernel3D
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    field_simp [hpi]
  have hFldEq (x : EulerSpace3) : newtonianGravField G M x = coulombField (-(4 * Real.pi * G * M)) 1 x := by
    unfold newtonianGravField coulombField
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    have h := coulombField_eq_neg_fderiv_potential (-(4 * Real.pi * G * M)) 1 hz
    simpa only [← hPotEq, ← hFldEq] using h
  · have h := (coulombField_weak_gauss_and_irrotational (-(4 * Real.pi * G * M)) 1 vDir wDir hψ hψc).1
    simp only [← hFldEq] at h
    linarith
  · have h := (coulombField_weak_gauss_and_irrotational (-(4 * Real.pi * G * M)) 1 vDir wDir hψ hψc).2
    simpa only [← hFldEq] using h
  · intro hG hM hz
    have hNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpi : 0 < 4 * Real.pi := by positivity
    have hNorm : ‖newtonianGravField G M z‖ = G * M / ‖z‖ ^ 2 := by
      unfold newtonianGravField
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), norm_newtonKernel]
      field_simp [hpi.ne', hNormPos.ne']
    have hInn : ⟪z, newtonianGravField G M z⟫_ℝ = -(G * M) / ‖z‖ := by
      unfold newtonianGravField newtonKernel
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpi.ne', hNormPos.ne']
    refine ⟨hNorm, hInn, ?_⟩
    rw [hInn]
    exact div_neg_of_neg_of_pos (by nlinarith) hNormPos
  · intro hc hv
    have hRem := swirlClock_quadratic_remainder hc hv
    have hEq : 1 + swirlClockPotentialApprox v / c ^ 2 = 1 - (v / c) ^ 2 / 2 := by
      unfold swirlClockPotentialApprox; field_simp [hc.ne']; ring
    rw [hEq]
    exact hRem

/-! ### 2. Exact 3D Newton Shell Theorem (exterior `1/r`, interior constant / zero field) -/

/-- Polar-angle (`u = cos θ ∈ [-1, 1]`) integrand of the gravitational potential of a uniform
thin spherical shell of radius `R` and mass `M` at distance `r` from its center. -/
def shellPotentialIntegrand (G M R r u : ℝ) : ℝ :=
  -(G * M / 2) / Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * u)

/-- Exact spherical-shell gravitational potential `Φ_shell(r) = ∫_{-1}^{1} shellPotentialIntegrand du`. -/
def shellPotential (G M R r : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, shellPotentialIntegrand G M R r u

private theorem hasDerivAt_shellPrimitive {G M R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hne : r ≠ R) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => (G * M / (2 * r * R)) * Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * s))
      (shellPotentialIntegrand G M R r u) u := by
  have hRad : 0 < r ^ 2 + R ^ 2 - 2 * r * R * u := by
    have hDiffPos : 0 < (r - R) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith [hu.2, mul_pos hr hR]
  have hSqPos : 0 < Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * u) := Real.sqrt_pos.mpr hRad
  have hInner : HasDerivAt (fun s : ℝ => r ^ 2 + R ^ 2 - 2 * r * R * s) (-(2 * r * R)) u := by
    simpa using ((hasDerivAt_id' u).const_mul (2 * r * R)).const_sub (r ^ 2 + R ^ 2)
  have hRoot := hInner.sqrt hRad.ne'
  have hScaled := hRoot.const_mul (G * M / (2 * r * R))
  refine hScaled.congr_deriv ?_
  unfold shellPotentialIntegrand
  have hDen : 2 * r * R ≠ 0 := by positivity
  field_simp [hDen, hSqPos.ne']

/-- **Exact 3D Newton Shell Theorem (`SST_T086`):**
For any uniform spherical shell of radius `R > 0`, mass `M`, and radial distance `r > 0` (`r ≠ R`):
1. Exact unified evaluation: `Φ_shell(r) = -(G M / (2 r R)) ((r + R) - |r - R|)`;
2. **Exterior equivalence (`R < r`):** `Φ_shell(r) = -G M / r = newtonianGravPotential G M r`;
3. **Interior null-field theorem (`r < R`):** `Φ_shell(r) = -G M / R` (independent of `r`,
   so `deriv (shellPotential G M R) r = 0` identically inside the hollow cavity). -/
theorem newton_shell_theorem (G M : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hne : r ≠ R) :
    shellPotential G M R r = -(G * M / (2 * r * R)) * ((r + R) - |r - R|) ∧
    (R < r → shellPotential G M R r = newtonianGravPotential G M r) ∧
    (r < R → shellPotential G M R r = -(G * M) / R) := by
  have hCont : ContinuousOn (shellPotentialIntegrand G M R r) (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    unfold shellPotentialIntegrand
    refine continuousOn_const.div (ContinuousOn.sqrt ?_) ?_
    · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    · intro u hu
      have hDiffPos : 0 < (r - R) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      exact (Real.sqrt_pos.mpr (by nlinarith [hu.2, mul_pos hr hR])).ne'
  have hDeriv (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => (G * M / (2 * r * R)) * Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * s))
        (shellPotentialIntegrand G M R r u) u := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact hasDerivAt_shellPrimitive hr hR hne hu
  have hInt : shellPotential G M R r = -(G * M / (2 * r * R)) * ((r + R) - |r - R|) := by
    unfold shellPotential
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable)]
    have hP : Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * 1) = |r - R| := by
      have : r ^ 2 + R ^ 2 - 2 * r * R * 1 = (r - R) ^ 2 := by ring
      rw [this, Real.sqrt_sq_eq_abs]
    have hM : Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * (-1)) = r + R := by
      have : r ^ 2 + R ^ 2 - 2 * r * R * (-1) = (r + R) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    rw [hP, hM]
    ring
  refine ⟨hInt, ?_, ?_⟩
  · intro hGt
    rw [hInt, abs_of_pos (sub_pos.mpr hGt)]
    unfold newtonianGravPotential
    have hDen : 2 * r * R ≠ 0 := by positivity
    field_simp [hDen, hr.ne']
    ring
  · intro hLt
    rw [hInt, abs_of_neg (sub_neg.mpr hLt)]
    have hDen : 2 * r * R ≠ 0 := by positivity
    field_simp [hDen, hR.ne']
    ring

/-! ### 3. SST-73 Pressure-Equivalence Lemma & No-Monopole / No-Dipole Theorem -/

/-- Cartesian 3D Laplacian `Δ f(x) = ∑ᵢ ∂ᵢ² f(x)` on `EulerSpace3`. -/
def scalarLaplacian3 (f : EulerSpace3 → ℝ) (x : EulerSpace3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (e3 i)) x (e3 i)

/-- Double spatial divergence `∂ᵢ ∂ⱼ Sᵢⱼ(x)` of a 3×3 tensor field on `EulerSpace3`. -/
def stressDoubleDiv (S : Fin 3 → Fin 3 → EulerSpace3 → ℝ) (x : EulerSpace3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ (S i j) y (e3 j)) x (e3 i)

private theorem hasCompactSupport_fderiv_dir {f : EulerSpace3 → ℝ}
    (hc : HasCompactSupport f) (v : EulerSpace3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
  intro x hx
  by_contra hnot
  have hev : f =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (tsupport f)ᶜ := isClosed_tsupport f |>.isOpen_compl
    filter_upwards [hopen.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hf0 : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq]; simp
  exact hx (by simp [hf0])

private theorem integral_partial_eq_zero_of_compactSupport {h : EulerSpace3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (v : EulerSpace3) :
    (∫ x : EulerSpace3, fderiv ℝ h x v) = 0 := by
  have hInt1 : Integrable (fun x : EulerSpace3 => (1 : ℝ) * fderiv ℝ h x v) := by
    simpa only [one_mul] using
      ((hh.fderiv_right (m := (0 : ℕ)) (by norm_num)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_dir hc v)
  have hInt2 : Integrable (fun x : EulerSpace3 => fderiv ℝ (fun _ : EulerSpace3 => (1 : ℝ)) x v * h x) := by
    simp
  have hInt3 : Integrable (fun x : EulerSpace3 => (1 : ℝ) * h x) := by
    simpa only [one_mul] using hh.continuous.integrable_of_hasCompactSupport hc
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : EulerSpace3 => (1 : ℝ)) (g := h) (v := v)
    hInt2 hInt1 hInt3 (fun x _ => differentiableAt_const (1 : ℝ))
    (fun x _ => hh.differentiable one_ne_zero x)
  simpa using hibp

private theorem integral_coord_mul_partial_eq_neg {h : EulerSpace3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (k i : Fin 3) :
    (∫ x : EulerSpace3, x k * fderiv ℝ h x (e3 i)) =
      -(if k = i then (∫ x : EulerSpace3, h x) else 0) := by
  have hProj (x : EulerSpace3) :
      HasFDerivAt (fun y : EulerSpace3 => y k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hDerivVal (x : EulerSpace3) :
      fderiv ℝ (fun y : EulerSpace3 => y k) x (e3 i) = if k = i then (1 : ℝ) else 0 := by
    rw [(hProj x).fderiv]
    change (e3 i) k = if k = i then 1 else 0
    simp [EuclideanSpace.basisFun_apply]
  have hInt1 : Integrable (fun x : EulerSpace3 => x k * fderiv ℝ h x (e3 i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul
      ((hh.fderiv_right (m := (0 : ℕ)) (by norm_num)).continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_dir hc (e3 i)).mul_left
  have hInt2 : Integrable (fun x : EulerSpace3 => fderiv ℝ (fun y : EulerSpace3 => y k) x (e3 i) * h x) := by
    simp_rw [hDerivVal]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, one_mul]; exact hh.continuous.integrable_of_hasCompactSupport hc
    · simp [hki]
  have hInt3 : Integrable (fun x : EulerSpace3 => x k * h x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul hh.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : EulerSpace3 => y k) (g := h) (v := e3 i)
    hInt2 hInt1 hInt3 (fun x _ => (hProj x).differentiableAt)
    (fun x _ => hh.differentiable one_ne_zero x)
  rw [hibp]
  simp_rw [hDerivVal]
  by_cases hki : k = i
  · simp [hki]
  · simp [hki]

/-- **SST-73 Pressure-Equivalence Lemma & No-Monopole / No-Dipole Theorem (`SST_T086` / `T050`):**
1. **Algebraic pressure-source link (`T050`):** For any velocity gradient `gradU` with zero trace
   (`∑ i, gradU i i = 0`) and `∑_{i,j} ∂_i ∂_j (ρ_f u_i u_j) = ρ_f ∑_{i,j} (∂_i u_j)(∂_j u_i)`,
   the organized transport double divergence equals `-pressurePoissonSource ρ_f gradU`;
2. **Pressure-Equivalence Lemma:** Whenever `Δ Φ_tr = λ (-Δ p)` (i.e. `Δ Φ_tr + λ Δ p = 0`) on
   `C²` fields `Φ_tr, p`, the combined potential `Φ_tr + λ p` is strictly harmonic:
   `scalarLaplacian3 (fun x => Φ_tr x + lam * p x) x = 0`;
3. **No-Monopole Theorem (`Q₀ = 0`):** For EVERY `C²` compactly supported stress tensor `Σ_{ij}` on `ℝ³`,
   `∫ x, stressDoubleDiv Σ x = 0`;
4. **No-Dipole Theorem (`Q_k = 0`):** For EVERY `C²` compactly supported stress tensor `Σ_{ij}` on `ℝ³`
   and every coordinate `k : Fin 3`, `∫ x, x k * stressDoubleDiv Σ x = 0`. -/
theorem sst73_pressureEquivalence_and_noMonopole_noDipole
    (ρ_f lam : ℝ) (gradU : Fin 3 → Fin 3 → ℝ)
    (Φ_tr p : EulerSpace3 → ℝ) (x₀ : EulerSpace3)
    (hΦ : ContDiffAt ℝ 2 Φ_tr x₀) (hp : ContDiffAt ℝ 2 p x₀)
    (hPoi : scalarLaplacian3 Φ_tr x₀ = lam * (-scalarLaplacian3 p x₀))
    (S : Fin 3 → Fin 3 → EulerSpace3 → ℝ)
    (hSs : ∀ i j, ContDiff ℝ 2 (S i j)) (hSc : ∀ i j, HasCompactSupport (S i j)) :
    ρ_f * (∑ i : Fin 3, ∑ j : Fin 3, gradU i j * gradU j i) = -pressurePoissonSource ρ_f gradU ∧
    scalarLaplacian3 (fun y => Φ_tr y + lam * p y) x₀ = 0 ∧
    (∫ x : EulerSpace3, stressDoubleDiv S x) = 0 ∧
    (∀ k : Fin 3, (∫ x : EulerSpace3, x k * stressDoubleDiv S x) = 0) := by
  refine ⟨by unfold pressurePoissonSource; ring, ?_, ?_, ?_⟩
  · have hTerm (i : Fin 3) :
        fderiv ℝ (fun y => fderiv ℝ (fun z => Φ_tr z + lam * p z) y (e3 i)) x₀ (e3 i) =
          fderiv ℝ (fun y => fderiv ℝ Φ_tr y (e3 i)) x₀ (e3 i) +
            lam * fderiv ℝ (fun y => fderiv ℝ p y (e3 i)) x₀ (e3 i) := by
      have hEv : (fun y => fderiv ℝ (fun z => Φ_tr z + lam * p z) y (e3 i)) =ᶠ[𝓝 x₀]
          fun y => fderiv ℝ Φ_tr y (e3 i) + lam * fderiv ℝ p y (e3 i) := by
        have h1 : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ Φ_tr y :=
          (hΦ.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
        have h2 : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ p y :=
          (hp.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
        filter_upwards [h1, h2] with y hyΦ hyp
        have hA := hyΦ.hasFDerivAt.fun_add (hyp.hasFDerivAt.const_mul lam)
        rw [hA.fderiv]
        simp
      rw [hEv.fderiv_eq]
      have hdΦ : DifferentiableAt ℝ (fun y => fderiv ℝ Φ_tr y (e3 i)) x₀ :=
        ((hΦ.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
      have hdp : DifferentiableAt ℝ (fun y => fderiv ℝ p y (e3 i)) x₀ :=
        ((hp.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
      rw [(hdΦ.hasFDerivAt.fun_add (hdp.hasFDerivAt.const_mul lam)).fderiv]
      simp
    unfold scalarLaplacian3 at hPoi ⊢
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · have hD1 (i j : Fin 3) : ContDiff ℝ 1 (fun y => fderiv ℝ (S i j) y (e3 j)) :=
      ((hSs i j).fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiff_const
    have hD1c (i j : Fin 3) : HasCompactSupport (fun y => fderiv ℝ (S i j) y (e3 j)) :=
      hasCompactSupport_fderiv_dir (hSc i j) (e3 j)
    have hIntIJ (i j : Fin 3) :
        Integrable (fun x : EulerSpace3 => fderiv ℝ (fun y => fderiv ℝ (S i j) y (e3 j)) x (e3 i)) :=
      (((hD1 i j).fderiv_right (m := (0 : ℕ)) (by norm_num)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_dir (hD1c i j) (e3 i))
    unfold stressDoubleDiv
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIntIJ i j]
    apply Finset.sum_eq_zero; intro i _
    rw [integral_finsetSum _ fun j _ => hIntIJ i j]
    apply Finset.sum_eq_zero; intro j _
    exact integral_partial_eq_zero_of_compactSupport (hD1 i j) (hD1c i j) (e3 i)
  · intro k
    have hD1 (i j : Fin 3) : ContDiff ℝ 1 (fun y => fderiv ℝ (S i j) y (e3 j)) :=
      ((hSs i j).fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiff_const
    have hD1c (i j : Fin 3) : HasCompactSupport (fun y => fderiv ℝ (S i j) y (e3 j)) :=
      hasCompactSupport_fderiv_dir (hSc i j) (e3 j)
    have hIntIJ (i j : Fin 3) :
        Integrable (fun x : EulerSpace3 => x k * fderiv ℝ (fun y => fderiv ℝ (S i j) y (e3 j)) x (e3 i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul
        (((hD1 i j).fderiv_right (m := (0 : ℕ)) (by norm_num)).continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_dir (hD1c i j) (e3 i)).mul_left
    have hPull : (fun x : EulerSpace3 => x k * stressDoubleDiv S x) =
        fun x => ∑ i : Fin 3, ∑ j : Fin 3, x k * fderiv ℝ (fun y => fderiv ℝ (S i j) y (e3 j)) x (e3 i) := by
      funext x; unfold stressDoubleDiv; simp [Finset.mul_sum]
    rw [hPull, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIntIJ i j]
    apply Finset.sum_eq_zero; intro i _
    rw [integral_finsetSum _ fun j _ => hIntIJ i j]
    apply Finset.sum_eq_zero; intro j _
    rw [integral_coord_mul_partial_eq_neg (hD1 i j) (hD1c i j) k i]
    have hZero : (∫ x : EulerSpace3, fderiv ℝ (S i j) x (e3 j)) = 0 :=
      integral_partial_eq_zero_of_compactSupport ((hSs i j).of_le (by norm_num)) (hSc i j) (e3 j)
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, hZero, neg_zero]
    · simp only [hki, ↓reduceIte, neg_zero]

/-! ### 4. Canon axisymmetric swirl-pressure `1/r³` scaling & `δp_swirl ≠ δρ_E` guard -/

/-- Exterior irrotational swirl pressure profile `p(r) = p_∞ - ρ_f Γ² / (8π² r²)` (`eq:swirl_pressure_irrotational`). -/
def irrotationalSwirlPressure (p_inf ρ_f Γ r : ℝ) : ℝ :=
  p_inf - ρ_f * Γ ^ 2 / (8 * Real.pi ^ 2 * r ^ 2)

/-- Local kinetic swirl energy density `δρ_E = +½ ρ_f v²`. -/
def localKineticEnergyDensity (ρ_f v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ_f * v ^ 2

/-- **Axisymmetric swirl-pressure `1/r³` obstruction (`SST-73` Claim 2), triadic response separation
& Canon `δp_swirl ≠ δρ_E` guard (`v0.8.35`):**
1. The exterior irrotational swirl profile `v_θ(r) = Γ / (2π r)` satisfies the exact radial Euler
   balance `dp/dr = ρ_f v_θ(r)² / r = ρ_f Γ² / (4π² r³)`, decaying as `1/r³` rather than Newtonian `1/r²`;
2. **Triadic far-field separation (`R_plume` vs. `R_Π`):** the ratio of the `1/r³` swirl-pressure
   gradient to the `1/r²` Newtonian gravity force vanishes as `r → ∞` (`Tendsto ... atTop (𝓝 0)`),
   separating local plume pressure gradients from long-range Poisson gravity;
3. `bernoulliPressureDrop ρ_f v = -localKineticEnergyDensity ρ_f v`: although both carry identical
   SI units (`Pa = J m⁻³`), they have opposite signs and are strictly unequal whenever `ρ_f > 0, v ≠ 0`. -/
theorem swirlPressure_cubic_decay_and_energyDensity_guard
    (p_inf ρ_f Γ v G M : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (irrotationalSwirlPressure p_inf ρ_f Γ) (ρ_f * (Γ / (2 * Real.pi * r)) ^ 2 / r) r ∧
    (G * M ≠ 0 →
      Tendsto (fun s : ℝ => (ρ_f * (Γ / (2 * Real.pi * s)) ^ 2 / s) / (G * M / s ^ 2))
        atTop (𝓝 0)) ∧
    SST.Relativity.bernoulliPressureDrop ρ_f v = -localKineticEnergyDensity ρ_f v ∧
    (0 < ρ_f → v ≠ 0 →
      SST.Relativity.bernoulliPressureDrop ρ_f v ≠ localKineticEnergyDensity ρ_f v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold irrotationalSwirlPressure
    have hPow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have hDen : HasDerivAt (fun s : ℝ => 8 * Real.pi ^ 2 * s ^ 2) (8 * Real.pi ^ 2 * (2 * r)) r :=
      hPow.const_mul (8 * Real.pi ^ 2)
    have hDenNe : 8 * Real.pi ^ 2 * r ^ 2 ≠ 0 := by positivity
    have hQ := (hasDerivAt_const r (ρ_f * Γ ^ 2)).div hDen hDenNe
    have hSub := hQ.const_sub p_inf
    refine hSub.congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hr.ne', hpi]
    ring
  · intro hGM
    have hLim : Tendsto (fun s : ℝ => (ρ_f * Γ ^ 2 / (4 * Real.pi ^ 2 * G * M)) / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine hLim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hs.ne', hpi, hGM]
    ring
  · unfold SST.Relativity.bernoulliPressureDrop localKineticEnergyDensity; ring
  · intro hρ hv hEq
    unfold SST.Relativity.bernoulliPressureDrop localKineticEnergyDensity at hEq
    have hPos : 0 < ρ_f * v ^ 2 := mul_pos hρ (sq_pos_of_ne_zero hv)
    linarith

end
end SST.Gravity
