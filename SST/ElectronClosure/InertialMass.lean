import SST.ElectronClosure.IndependentSwirlSpeed
import SST.FiniteCore.TwistClosure.SchurComplement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# SST_T069: Translational inertial mass, energy–momentum Hessian, density-rescaling audit, and `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 09 (`T069` / `D1`) and RC10 Story 04
(`S4`) inertial-mass contracts while linking directly back to fourteen earlier `SST_T0xx`
theorem families (`T001`, `T004–T008`, `T015`, `T025`, `T033`, `T048`, `T066–T068`, `T081`).
No Workbench numerical execution (`G8`), absolute electron mass (`T070`), or physical closure
is claimed:

1. **Energy–momentum Hessian stencils and Legendre duality (`D1a`).**
   For a constrained energy–momentum branch `E : (Fin 3 → ℝ) → ℝ`, the central-difference
   diagonal and mixed stencils (`hessianDiagStencil`, `hessianMixedStencil`) recover any
   symmetric quadratic inverse-inertia matrix `A` identically for every `h ≠ 0`, achieve exact
   `O(h²)` accuracy under quartic remainders, and satisfy Legendre kinetic duality
   `½ ⟨P, A P⟩ = ½ ⟨v, (⅟A) v⟩` with `(⅟A) v = P` (`legendre_kinetic_duality`).
2. **Euler-only density-rescaling audit (`λ = 0.1, 1, 10`) & `T066`/`T067`/`T068` similarity.**
   Proves that rescaling fluid density by `lam > 0` scales `E ∝ lam`, `P ∝ lam`, `H = ∇²_P E ∝ lam⁻¹`,
   and `M_I = H⁻¹ ∝ lam`, leaving the dimensionless inertia–energy ratio `K = M_I c² / E₀`
   strictly invariant (`densityRescaled_inertia_and_K_invariant`). Under T066's two-parameter
   Biot–Savart similarity `(s, lam_Γ)`, hydrodynamic inertia `P² / E` cancels `lam_Γ` identically
   and scales purely as fluid mass `ρ s³` (`similarityScaled_hydrodynamic_inertia_eq_fluid_mass_scaling`),
   while `K_rel = M_I c² / E₀` scales as `(c / v_char)²` (`euler_dimensionless_K_rel_scales_with_speed`).
3. **Exact `T006` / `T068` / `T004` / `T081` relativistic energy–momentum Hessian bridge.**
   Proves `M_I = massEquivalentDensity E₀ c ↔ K = 1` (`inertialMass_eq_restEnergyMass_iff_K_eq_one`)
   and explicitly separates `K = 1` (`E₀ / c²`) from `K = 2` (`2 E₀ / c²`, RC10 S4 stop rule).
   For an explicit constitutive D3 dispersion branch `E(p) = √(c² p² + E₀²)` (`T068`), proves
   exact first derivative `v_g`, exact second derivative `(c² / E₀) (swirlClock v_g c)³`,
   rest-frame inertia `M_I(0) = E₀ / c²` (`K = 1`), and moving longitudinal inertia
   `M_L(p) = (E₀ / c²) (lorentzGamma (v_g / c))³` (`T004` + `T081`).
4. **Constrained block-Hessian compression (`T048` Schur complement) and axis-relabeling invariance.**
   Links constrained internal-shape relaxation directly to `T048` (`schur_inverse_compression`,
   `schur_isUnit_iff`, `permutation_det_covariance`): eliminating stable internal shape modes
   compresses the inverse-inertia block to the Schur complement `D - C (⅟A) B` and strictly
   increases scalar effective inertial mass (`M_eff ≥ M_bare`, `constrained_inertia_internal_softening`).
5. **`SO(3)` equivariance of hydrodynamic moments (`T015` / RC10 S4), collinear effective mass,
   circularity guard (`T007`/`T008`/`T025`/`T033`), and SI dimensions (`T001`).**
   Proves orthogonal equivariance of `∫ x × ω` and `∫ ‖x‖² ω` under orientation-preserving
   isometries, exact collinear `ρ • P_hd = m_eff • d` scaling, circulation-invariance of
   `m_eff`, the T007/T008 calibrated density circularity guard, `UNRESOLVED` provenance, and
   SI dimensional consistency.
-/

namespace SST

open Matrix MeasureTheory Set
open SST.FiniteCore.TwistClosure
open scoped InnerProductSpace

noncomputable section

/-! ### 1. Energy–momentum Hessian stencils and Legendre kinetic duality (`D1a`) -/

private def stdBasis3 (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- Second-order central-difference diagonal Hessian stencil for an energy–momentum branch
`E : (Fin 3 → ℝ) → ℝ` at step size `h` along coordinate axis `i`. -/
def hessianDiagStencil (E : (Fin 3 → ℝ) → ℝ) (h : ℝ) (i : Fin 3) : ℝ :=
  (E (h • stdBasis3 i) - 2 * E 0 + E ((-h) • stdBasis3 i)) / h ^ 2

/-- Second-order central-difference mixed Hessian stencil at step size `h` for axes `(i, j)`. -/
def hessianMixedStencil (E : (Fin 3 → ℝ) → ℝ) (h : ℝ) (i j : Fin 3) : ℝ :=
  (E (h • stdBasis3 i + h • stdBasis3 j) - E (h • stdBasis3 i - h • stdBasis3 j) -
    E ((-h) • stdBasis3 i + h • stdBasis3 j) + E ((-h) • stdBasis3 i - h • stdBasis3 j)) /
    (4 * h ^ 2)

/-- Quadratic energy–momentum branch `E(P) = E₀ + ⟨v₀, P⟩ + ½ ⟨P, A P⟩`. -/
def quadraticBranchEnergy (E₀ : ℝ) (v₀ : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (P : Fin 3 → ℝ) : ℝ :=
  E₀ + dotProduct v₀ P + (1 / 2 : ℝ) * dotProduct P (A.mulVec P)

private theorem dotProduct_stdBasis3_left (i : Fin 3) (w : Fin 3 → ℝ) :
    dotProduct (stdBasis3 i) w = w i := by
  simp [stdBasis3, dotProduct, Pi.single_apply]

private theorem dotProduct_stdBasis3_right (w : Fin 3 → ℝ) (i : Fin 3) :
    dotProduct w (stdBasis3 i) = w i := by
  simp [stdBasis3, dotProduct, Pi.single_apply]

private theorem mulVec_stdBasis3 (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    A.mulVec (stdBasis3 j) = fun i => A i j := by
  funext i
  simp [Matrix.mulVec, stdBasis3, dotProduct, Pi.single_apply]

/-- On any quadratic branch `E₀ + ⟨v₀, P⟩ + ½ ⟨P, A P⟩`, the diagonal Hessian stencil recovers
`A i i` identically for every nonzero step `h ≠ 0` (independent of `E₀` and linear drift `v₀`). -/
theorem hessianDiagStencil_exact_on_quadratic (E₀ : ℝ) (v₀ : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) {h : ℝ} (hh : h ≠ 0) (i : Fin 3) :
    hessianDiagStencil (quadraticBranchEnergy E₀ v₀ A) h i = A i i := by
  unfold hessianDiagStencil quadraticBranchEnergy
  simp only [dotProduct_zero, mulVec_zero, mul_zero, add_zero,
    dotProduct_smul, smul_dotProduct, mulVec_smul, smul_eq_mul,
    dotProduct_stdBasis3_left, dotProduct_stdBasis3_right, mulVec_stdBasis3]
  field_simp [hh]
  ring

/-- On any symmetric quadratic branch (`Aᵀ = A`), the mixed Hessian stencil recovers `A i j`
identically for every nonzero step `h ≠ 0`. -/
theorem hessianMixedStencil_exact_on_quadratic (E₀ : ℝ) (v₀ : Fin 3 → ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : A.IsSymm) {h : ℝ} (hh : h ≠ 0) (i j : Fin 3) :
    hessianMixedStencil (quadraticBranchEnergy E₀ v₀ A) h i j = A i j := by
  have hAji : A j i = A i j := congrFun (congrFun hSymm i) j
  unfold hessianMixedStencil quadraticBranchEnergy
  simp only [sub_eq_add_neg, ← neg_smul, dotProduct_add, add_dotProduct, mulVec_add,
    dotProduct_smul, smul_dotProduct, mulVec_smul, smul_eq_mul,
    dotProduct_stdBasis3_left, dotProduct_stdBasis3_right, mulVec_stdBasis3, hAji]
  field_simp [hh]
  ring

/-- **Exact `O(h²)` convergence bound for nested D1a stencils:**
If `E(P) = quadraticBranchEnergy E₀ v₀ A P + R(P)` with quartic remainder `|R(±h e_i)| ≤ C h⁴`
and `R(0) = 0`, then `|hessianDiagStencil E h i - A i i| ≤ 2 C h²`. -/
theorem hessianDiagStencil_quartic_remainder_bound (E₀ : ℝ) (v₀ : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) {R : (Fin 3 → ℝ) → ℝ} {C h : ℝ} (hh : h ≠ 0)
    (hR0 : R 0 = 0)
    (hRp : |R (h • stdBasis3 i)| ≤ C * h ^ 4)
    (hRm : |R ((-h) • stdBasis3 i)| ≤ C * h ^ 4) :
    |hessianDiagStencil (fun P => quadraticBranchEnergy E₀ v₀ A P + R P) h i - A i i| ≤
      2 * C * h ^ 2 := by
  have hQuad := hessianDiagStencil_exact_on_quadratic E₀ v₀ A hh i
  have hDiff : hessianDiagStencil (fun P => quadraticBranchEnergy E₀ v₀ A P + R P) h i - A i i =
      (R (h • stdBasis3 i) + R ((-h) • stdBasis3 i)) / h ^ 2 := by
    rw [← hQuad]
    unfold hessianDiagStencil
    dsimp only
    rw [hR0]
    ring
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [hDiff, abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
  calc |R (h • stdBasis3 i) + R ((-h) • stdBasis3 i)|
      ≤ |R (h • stdBasis3 i)| + |R ((-h) • stdBasis3 i)| := abs_add_le _ _
    _ ≤ C * h ^ 4 + C * h ^ 4 := add_le_add hRp hRm
    _ = 2 * C * h ^ 2 * h ^ 2 := by ring

/-- **Legendre duality between inverse-inertia Hessian `A` and inertial mass tensor `M_I = ⅟A`:**
When `A` is symmetric and invertible and `v = A P`, the inertial mass tensor `M_I = ⅟A` is
symmetric, recovers `M_I v = P`, and satisfies `½ ⟨v, M_I v⟩ = ½ ⟨P, A P⟩`. -/
theorem legendre_kinetic_duality (A : Matrix (Fin 3) (Fin 3) ℝ) [Invertible A]
    (hSymm : A.IsSymm) (P : Fin 3 → ℝ) :
    let v := A.mulVec P
    let M_I := ⅟A
    M_I.IsSymm ∧
    M_I.mulVec v = P ∧
    (1 / 2 : ℝ) * dotProduct v (M_I.mulVec v) = (1 / 2 : ℝ) * dotProduct P (A.mulVec P) := by
  dsimp only
  have hMSymm : (⅟A).IsSymm := by
    change (⅟A)ᵀ = ⅟A
    calc (⅟A)ᵀ = (⅟A)ᵀ * (A * ⅟A) := by rw [mul_invOf_self, Matrix.mul_one]
      _ = ((⅟A)ᵀ * Aᵀ) * ⅟A := by rw [hSymm.eq, Matrix.mul_assoc]
      _ = (A * ⅟A)ᵀ * ⅟A := by rw [← Matrix.transpose_mul]
      _ = ⅟A := by rw [mul_invOf_self, Matrix.transpose_one, Matrix.one_mul]
  have hMv : (⅟A).mulVec (A.mulVec P) = P := by
    rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
  refine ⟨hMSymm, hMv, ?_⟩
  rw [hMv]
  congr 1
  exact dotProduct_comm _ _

/-! ### 2. Density-rescaling audit (`λ = 0.1, 1, 10`) & `T066`/`T067`/`T068` similarity -/

/-- Dimensionless inertia–energy ratio `K = M_I · v_ref² / E₀` (at `v_ref = c`, tests
Einstein rest-energy equivalence `K = 1`; at hydrodynamic speed `v_*`, gives shape factor `K_hyd`). -/
def dimensionlessInertiaRatio (M_I v_ref E₀ : ℝ) : ℝ :=
  M_I * v_ref ^ 2 / E₀

/-- **D1a Euler-only density-rescaling audit (`λ = 0.1, 1, 10`):**
Rescaling constant fluid density by `lam > 0` scales `E₀ ∝ lam`, `P ∝ lam`, the inverse-inertia
Hessian `H_phys(P) = (1 / lam) H_unit` by `lam⁻¹`, and the inertial mass `M_I ∝ lam`, leaving
`dimensionlessInertiaRatio M_I v_ref E₀` strictly invariant for every `lam > 0`. -/
theorem densityRescaled_inertia_and_K_invariant
    (E₀ H_unit M_unit v_ref : ℝ) {lam : ℝ} (hlam : 0 < lam) (hHM : H_unit * M_unit = 1) :
    let E' := lam * E₀
    let H' := H_unit / lam
    let M' := lam * M_unit
    H' * M' = 1 ∧
    dimensionlessInertiaRatio M' v_ref E' = dimensionlessInertiaRatio M_unit v_ref E₀ := by
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [hlam.ne']
    exact hHM
  · unfold dimensionlessInertiaRatio
    field_simp [hlam.ne']

/-- **Two-parameter `T066` / `T067` Biot–Savart similarity of hydrodynamic inertia `P² / E`:**
Under `circulationScaledVorticity 0 s lam_Γ ω` at density `ρ > 0`, the ratio
`(ρ · ‖∫ x × ω‖)² / (ρ · E(ω))` cancels the circulation factor `lam_Γ` **identically** and
scales purely as fluid mass `ρ · s³`. -/
theorem similarityScaled_hydrodynamic_inertia_eq_fluid_mass_scaling
    (omega : EulerSpace3 → EulerSpace3) {ρ s lam_Γ : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hlam : lam_Γ ≠ 0) :
    let ω' := circulationScaledVorticity 0 s lam_Γ omega
    let P_phys := ρ * ‖(1 / 2 : ℝ) • ∫ x, ThinTube.cross x (ω' x)‖
    let E_phys := ρ * FiniteCore.kineticEnergy ω'
    let P₀ := ‖(1 / 2 : ℝ) • ∫ y, ThinTube.cross y (omega y)‖
    let E₀ := FiniteCore.kineticEnergy omega
    P_phys ^ 2 / E_phys = (ρ * s ^ 3) * (P₀ ^ 2 / E₀) := by
  dsimp only
  rw [hydrodynamicImpulse_circulationScaledVorticity omega hs lam_Γ,
    kineticEnergy_circulationScaledVorticity 0 omega hs lam_Γ,
    smul_comm (1 / 2 : ℝ) (lam_Γ * s ^ 2), norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (sq_pos_of_pos hs)]
  have hsq : (ρ * (|lam_Γ| * s ^ 2 * ‖(1 / 2 : ℝ) • ∫ y, ThinTube.cross y (omega y)‖)) ^ 2 =
      (ρ ^ 2 * lam_Γ ^ 2 * s ^ 4) * ‖(1 / 2 : ℝ) • ∫ y, ThinTube.cross y (omega y)‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  rw [hsq]
  by_cases hE0 : FiniteCore.kineticEnergy omega = 0
  · simp [hE0]
  · field_simp [hρ.ne', hs.ne', hlam, hE0]

/-- **D1a decision-tree scaling (`Euler-only` cannot fix `K_rel = 1` without a speed scale):**
When `E_phys = c_E ρ Γ² L`, `M_I = c_M ρ L³`, and `v_char = Γ / L` (`T066`/`T067`/`T068`),
the hydrodynamic ratio `K_hyd = M_I v_char² / E_phys = c_M / c_E` is pure geometry, whereas the
relativistic ratio `K_rel = M_I c² / E_phys = K_hyd · (c / v_char)²` depends on `v_char / c`
and equals `1` if and only if `(v_char / c)² = K_hyd`. -/
theorem euler_dimensionless_K_rel_scales_with_speed
    {ρ Γ L cE cM c : ℝ} (hρ : 0 < ρ) (hΓ : 0 < Γ) (hL : 0 < L)
    (hcE : 0 < cE) (hc : 0 < c) :
    let E_phys := cE * ρ * Γ ^ 2 * L
    let M_I := cM * ρ * L ^ 3
    let v_char := Γ / L
    dimensionlessInertiaRatio M_I v_char E_phys = cM / cE ∧
    dimensionlessInertiaRatio M_I c E_phys = (cM / cE) * (c / v_char) ^ 2 ∧
    (dimensionlessInertiaRatio M_I c E_phys = 1 ↔ (v_char / c) ^ 2 = cM / cE) := by
  dsimp only
  have hKhyd : dimensionlessInertiaRatio (cM * ρ * L ^ 3) (Γ / L) (cE * ρ * Γ ^ 2 * L) = cM / cE := by
    unfold dimensionlessInertiaRatio
    field_simp [hρ.ne', hΓ.ne', hL.ne', hcE.ne']
  have hKrel : dimensionlessInertiaRatio (cM * ρ * L ^ 3) c (cE * ρ * Γ ^ 2 * L) =
      (cM / cE) * (c / (Γ / L)) ^ 2 := by
    unfold dimensionlessInertiaRatio
    field_simp [hρ.ne', hΓ.ne', hL.ne', hcE.ne']
  refine ⟨hKhyd, hKrel, ?_⟩
  rw [hKrel]
  have hv_pos : 0 < Γ / L := div_pos hΓ hL
  constructor
  · intro h1
    have hmul := congrArg (· * (Γ / L / c) ^ 2) h1
    rw [one_mul] at hmul
    rw [← hmul]
    field_simp [hc.ne', hv_pos.ne']
  · intro h2
    have h2' : cM / cE = (Γ / L / c) ^ 2 := h2.symm
    rw [h2']
    field_simp [hc.ne', hv_pos.ne']

/-! ### 3. Exact `T006` / `T068` / `T004` / `T081` relativistic energy–momentum Hessian bridge -/

/-- **Link to `T006` (`massEquivalentDensity`):** inertial mass equals rest-energy equivalent
mass `E₀ / c²` if and only if the dimensionless D1a ratio `K = M_I c² / E₀` equals `1`. -/
theorem inertialMass_eq_restEnergyMass_iff_K_eq_one {M_I E₀ c : ℝ}
    (hE : E₀ ≠ 0) (hc : c ≠ 0) :
    M_I = massEquivalentDensity E₀ c ↔ dimensionlessInertiaRatio M_I c E₀ = 1 := by
  unfold massEquivalentDensity dimensionlessInertiaRatio
  rw [div_eq_one_iff_eq hE, eq_div_iff (pow_ne_zero 2 hc)]

/-- **RC10 S4 stop-rule guard:** `M_I = E₀ / c²` (`K = 1`) and `M_I = 2 E₀ / c²` (`K = 2`)
are mutually exclusive for any positive rest energy `E₀ > 0` and speed `c > 0`. -/
theorem inertialMass_one_vs_two_energy_ratios_distinct {M_I E₀ c : ℝ}
    (hE : 0 < E₀) (hc : 0 < c) :
    (M_I = 2 * massEquivalentDensity E₀ c ↔ dimensionlessInertiaRatio M_I c E₀ = 2) ∧
    ¬ (M_I = massEquivalentDensity E₀ c ∧ M_I = 2 * massEquivalentDensity E₀ c) := by
  have h2 : M_I = 2 * massEquivalentDensity E₀ c ↔ dimensionlessInertiaRatio M_I c E₀ = 2 := by
    unfold massEquivalentDensity dimensionlessInertiaRatio
    rw [div_eq_iff hE.ne']
    constructor
    · intro h; rw [h]; field_simp [hc.ne']
    · intro h; field_simp [hc.ne']; linarith
  refine ⟨h2, ?_⟩
  rintro ⟨h1, h2'⟩
  rw [inertialMass_eq_restEnergyMass_iff_K_eq_one hE.ne' hc.ne'] at h1
  rw [h2] at h2'
  linarith

/-- Explicit constitutive D3 relativistic energy–momentum branch `E(p) = √(c² p² + E₀²)`
(same hyperbolic structure as `T068`'s `causalDispersionOmega c E₀ p`). -/
def relativisticBranchEnergy (c E₀ p : ℝ) : ℝ :=
  causalDispersionOmega c E₀ p

/-- First derivative of the D3 branch `dE/dp = v_g(p) = c² p / E(p)`. -/
theorem hasDerivAt_relativisticBranchEnergy {c E₀ p : ℝ} (hE : 0 < E₀) :
    HasDerivAt (relativisticBranchEnergy c E₀) (causalGroupSpeed c E₀ p) p :=
  hasDerivAt_causalDispersionOmega (add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos hE))

/-- Exact second derivative of the D3 branch: `d(v_g)/dp = c² E₀² / E(p)³`. -/
theorem hasDerivAt_relativisticGroupSpeed {c E₀ p : ℝ} (hE : 0 < E₀) :
    HasDerivAt (causalGroupSpeed c E₀)
      (c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ p ^ 3) p := by
  have hpos : 0 < c ^ 2 * p ^ 2 + E₀ ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos hE)
  have hω_pos : 0 < causalDispersionOmega c E₀ p := Real.sqrt_pos.2 hpos
  have hω_sq : causalDispersionOmega c E₀ p ^ 2 = c ^ 2 * p ^ 2 + E₀ ^ 2 :=
    Real.sq_sqrt hpos.le
  have hnum : HasDerivAt (fun x : ℝ => c ^ 2 * x) (c ^ 2) p := by
    simpa only [mul_one] using (hasDerivAt_id' p).const_mul (c ^ 2)
  have hden := hasDerivAt_causalDispersionOmega (c_s := c) (m₀ := E₀) (k := p) hpos
  have hquot := hnum.div hden hω_pos.ne'
  change HasDerivAt (causalGroupSpeed c E₀) _ p at hquot
  refine hquot.congr_deriv ?_
  unfold causalGroupSpeed relativisticBranchEnergy
  field_simp [hω_pos.ne']
  nlinarith [hω_sq]

/-- **Unified `T069` ↔ `T068` ↔ `T006` ↔ `T004` ↔ `T081` D3 inertia theorem:**
Along the constitutive D3 hyperbolic branch `E(p) = √(c² p² + E₀²)` (`c > 0`, `E₀ > 0`):
1. At rest (`p = 0`), `E(0) = E₀`, `dE/dp(0) = 0`, and the inverse-inertia Hessian equals
   `H(0) = c² / E₀`, so `M_I(0) = H(0)⁻¹ = massEquivalentDensity E₀ c` and `K = 1`;
2. At arbitrary momentum `p`, `H(p) = (c² / E₀) · (swirlClock v_g c)³` (`T004`), so the
   longitudinal inertial mass equals `M_L(p) = H(p)⁻¹ = massEquivalentDensity E₀ c · (lorentzGamma (v_g / c))³` (`T081`). -/
theorem relativisticBranch_rest_hessian_and_longitudinal_inertia
    {c E₀ : ℝ} (hc : 0 < c) (hE : 0 < E₀) (p : ℝ) :
    let v_g := causalGroupSpeed c E₀ p
    let H_p := c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ p ^ 3
    let H_0 := c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ 0 ^ 3
    relativisticBranchEnergy c E₀ 0 = E₀ ∧
    causalGroupSpeed c E₀ 0 = 0 ∧
    H_0 = c ^ 2 / E₀ ∧
    H_0⁻¹ = massEquivalentDensity E₀ c ∧
    dimensionlessInertiaRatio H_0⁻¹ c E₀ = 1 ∧
    H_p = (c ^ 2 / E₀) * swirlClock v_g c ^ 3 ∧
    H_p⁻¹ = massEquivalentDensity E₀ c * Relativity.lorentzGamma (v_g / c) ^ 3 := by
  dsimp only
  have hE0 : relativisticBranchEnergy c E₀ 0 = E₀ := by
    unfold relativisticBranchEnergy causalDispersionOmega
    simp [Real.sqrt_sq hE.le]
  have hv0 : causalGroupSpeed c E₀ 0 = 0 := by
    unfold causalGroupSpeed; simp
  have hH0 : c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ 0 ^ 3 = c ^ 2 / E₀ := by
    rw [hE0]; field_simp [hE.ne']
  have hH0inv : (c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ 0 ^ 3)⁻¹ =
      massEquivalentDensity E₀ c := by
    rw [hH0, inv_div]; rfl
  have hK1 : dimensionlessInertiaRatio
      (c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ 0 ^ 3)⁻¹ c E₀ = 1 :=
    (inertialMass_eq_restEnergyMass_iff_K_eq_one hE.ne' hc.ne').1 hH0inv
  have hBridge := causalGroupSpeed_swirlClock_and_lorentz (c_s := c) (m₀ := E₀) (k := p) hc hE.ne'
  have hClock : swirlClock (causalGroupSpeed c E₀ p) c =
      E₀ / relativisticBranchEnergy c E₀ p := by
    simpa only [abs_of_pos hE, relativisticBranchEnergy] using hBridge.2.1
  have hGamma : Relativity.lorentzGamma (causalGroupSpeed c E₀ p / c) =
      relativisticBranchEnergy c E₀ p / E₀ := by
    simpa only [abs_of_pos hE, relativisticBranchEnergy] using hBridge.2.2.1
  have hpos : 0 < c ^ 2 * p ^ 2 + E₀ ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos hE)
  have hEp_pos : 0 < relativisticBranchEnergy c E₀ p := Real.sqrt_pos.2 hpos
  have hHp : c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ p ^ 3 =
      (c ^ 2 / E₀) * swirlClock (causalGroupSpeed c E₀ p) c ^ 3 := by
    rw [hClock, div_pow]
    field_simp [hE.ne', hEp_pos.ne']
  have hHpinv : (c ^ 2 * E₀ ^ 2 / relativisticBranchEnergy c E₀ p ^ 3)⁻¹ =
      massEquivalentDensity E₀ c * Relativity.lorentzGamma (causalGroupSpeed c E₀ p / c) ^ 3 := by
    rw [hGamma, div_pow, inv_div]
    unfold massEquivalentDensity
    field_simp [hc.ne', hE.ne', hEp_pos.ne']
  exact ⟨hE0, hv0, hH0, hH0inv, hK1, hHp, hHpinv⟩

/-! ### 4. Constrained block-Hessian compression (`T048` Schur complement) & axis invariance -/

/-- **Link to `T048` (`SchurComplement`):**
In a constrained energy–momentum Hessian coupling internal shape modes (`A`) to translational
momentum (`D`), eliminating the internal modes compresses the effective inverse-inertia block to
the Schur complement `schurComplement A B C D = D - C ⅟A B`, whose inverse equals the momentum
block of the full inverse Hessian. -/
theorem constrained_inertia_schur_compression {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    [Invertible A] [Invertible (D - C * ⅟A * B)] [Invertible (fromBlocks A B C D)] :
    schurComplement A B C D = D - C * ⅟A * B ∧
    (⅟(fromBlocks A B C D)).toBlocks₂₂ = ⅟(D - C * ⅟A * B) ∧
    (IsUnit (fromBlocks A B C D) ↔ IsUnit (schurComplement A B C D)) :=
  ⟨rfl, schur_inverse_compression A B C D, schur_isUnit_iff A B C D⟩

/-- **Internal-shape relaxation increases effective inertial mass (`T048` scalar Schur softening):**
For stable internal stiffness `a > 0`, positive bare inverse inertia `d > 0`, and coupling `b`
preserving stability (`0 < d - b² / a`), eliminating the internal mode reduces inverse inertia
(`H_eff = d - b² / a ≤ d`) and therefore increases effective inertial mass (`M_eff = H_eff⁻¹ ≥ d⁻¹`),
strictly whenever `b ≠ 0`. -/
theorem constrained_inertia_internal_softening {a b d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hStab : 0 < d - b ^ 2 / a) :
    let H_eff := d - b * a⁻¹ * b
    H_eff = d - b ^ 2 / a ∧
    H_eff ≤ d ∧
    d⁻¹ ≤ H_eff⁻¹ ∧
    (b ≠ 0 → d⁻¹ < H_eff⁻¹) := by
  dsimp only
  have hEq : d - b * a⁻¹ * b = d - b ^ 2 / a := by
    have h := schurComplement_2x2 a b b d ha.ne'
    simpa only [pow_two] using h
  have hNonneg : 0 ≤ b ^ 2 / a := div_nonneg (sq_nonneg b) ha.le
  have hLe : d - b * a⁻¹ * b ≤ d := by rw [hEq]; linarith
  have hPos : 0 < d - b * a⁻¹ * b := by rwa [hEq]
  refine ⟨hEq, hLe, (inv_le_inv₀ hd hPos).2 hLe, fun hb => ?_⟩
  have hLt : d - b * a⁻¹ * b < d := by
    rw [hEq]
    have hB : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hb) ha
    linarith
  exact (inv_lt_inv₀ hd hPos).2 hLt

/-- **Axis-relabeling covariance of the D1a translational Hessian determinant (`T048`):**
Permuting the three spatial axes preserves `det H` identically. -/
theorem hessian_axis_permutation_det_invariant
    (H : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    (H.submatrix σ σ).det = H.det :=
  permutation_det_covariance H σ

/-! ### 5. `SO(3)` moment equivariance (`T015` / RC10 S4), collinear effective mass & provenance -/

/-- **Orthogonal (`SO(3)`) equivariance of hydrodynamic linear and angular impulses (`T015` / RC10 S4):**
For any linear isometry equivalence `R : EulerSpace3 ≃ₗᵢ[ℝ] EulerSpace3` preserving `ThinTube.cross`
and any continuous compactly supported vorticity `ω`, rotating the vorticity field
`ω_R(y) = R (ω (R⁻¹ y))` rotates both `∫ x × ω` and `∫ ‖x‖² ω` equivariantly by `R`. -/
theorem hydrodynamicMoments_orthogonal_equivariance
    (R : EulerSpace3 ≃ₗᵢ[ℝ] EulerSpace3)
    (hCross : ∀ a b : EulerSpace3, R (ThinTube.cross a b) = ThinTube.cross (R a) (R b))
    {omega : EulerSpace3 → EulerSpace3} (hωc : Continuous omega) (hωs : HasCompactSupport omega) :
    (∫ x, ThinTube.cross x (R (omega (R.symm x)))) = R (∫ y, ThinTube.cross y (omega y)) ∧
    (∫ x, ‖x‖ ^ 2 • R (omega (R.symm x))) = R (∫ y, ‖y‖ ^ 2 • omega y) := by
  have hP_int := FiniteCore.integrable_hydrodynamicImpulseDensity hωc hωs
  have hJ_int := FiniteCore.integrable_hydrodynamicAngularImpulseDensity hωc hωs
  constructor
  · have hchg := R.measurePreserving.integral_comp' (f := R.toHomeomorph.toMeasurableEquiv)
      (g := fun x => ThinTube.cross x (R (omega (R.symm x))))
    change (∫ y, ThinTube.cross (R y) (R (omega (R.symm (R y))))) =
      ∫ x, ThinTube.cross x (R (omega (R.symm x))) at hchg
    rw [← hchg]
    have hpt : (fun y => ThinTube.cross (R y) (R (omega (R.symm (R y))))) =
        fun y => R (ThinTube.cross y (omega y)) := by
      funext y; rw [R.symm_apply_apply, hCross]
    rw [hpt]
    exact R.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hP_int
  · have hchg := R.measurePreserving.integral_comp' (f := R.toHomeomorph.toMeasurableEquiv)
      (g := fun x => ‖x‖ ^ 2 • R (omega (R.symm x)))
    change (∫ y, ‖R y‖ ^ 2 • R (omega (R.symm (R y)))) =
      ∫ x, ‖x‖ ^ 2 • R (omega (R.symm x)) at hchg
    rw [← hchg]
    have hpt : (fun y => ‖R y‖ ^ 2 • R (omega (R.symm (R y)))) =
        fun y => R (‖y‖ ^ 2 • omega y) := by
      funext y; rw [R.norm_map, R.symm_apply_apply, map_smul]
    rw [hpt]
    exact R.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hJ_int

/-- **Collinear hydrodynamic effective inertial mass:**
For any nonzero drift `d ≠ 0`, fluid density `ρ > 0`, and unit-density linear impulse `P_hd`
collinear with `d` (`d × P_hd = 0`), setting `m_eff = ρ ⟨P_hd, d⟩ / ‖d‖²` yields
`ρ • P_hd = m_eff • d` identically, with `m_eff` scaling linearly in `ρ`. -/
theorem collinear_effective_inertial_mass_law {d P_hd : EulerSpace3} {ρ lam : ℝ}
    (hd : d ≠ 0) (hCol : ThinTube.cross d P_hd = 0) :
    let m_eff := ρ * ⟪P_hd, d⟫_ℝ / ‖d‖ ^ 2
    ρ • P_hd = m_eff • d ∧
    (lam * ρ) * ⟪P_hd, d⟫_ℝ / ‖d‖ ^ 2 = lam * m_eff := by
  dsimp only
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hbac : ThinTube.cross d (ThinTube.cross d P_hd) =
      ⟪P_hd, d⟫_ℝ • d - ‖d‖ ^ 2 • P_hd := by
    ext i
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_three, star_trivial, dotProduct, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two] <;> ring
  have hzero : ThinTube.cross d (ThinTube.cross d P_hd) = 0 := by
    rw [hCol]; exact (FiniteCore.crossCLM d).map_zero
  have hP : ‖d‖ ^ 2 • P_hd = ⟪P_hd, d⟫_ℝ • d :=
    (sub_eq_zero.mp (hbac.symm.trans hzero)).symm
  refine ⟨?_, by ring⟩
  rw [div_eq_inv_mul, ← mul_assoc, mul_smul, ← hP, smul_smul]
  congr 1
  field_simp [hdn]

/-- **Circulation-invariance of hydrodynamic added/inertial mass (`P_phys / d`):**
When physical impulse scales as `c_P ρ Γ L²` and drift velocity scales as `c_d Γ / L`
(`T066`/`T067`/`T068`), their ratio `P_phys / d = (c_P / c_d) ρ L³` cancels `Γ` identically. -/
theorem collinear_effective_mass_circulation_invariant
    {ρ Γ L cP cd : ℝ} (hΓ : Γ ≠ 0) (hL : L ≠ 0) (hcd : cd ≠ 0) :
    (cP * ρ * Γ * L ^ 2) / (cd * (Γ / L)) = (cP / cd) * ρ * L ^ 3 := by
  field_simp [hΓ, hL, hcd]

/-- **Non-circularity guard (`T007` / `T008` / `T025` / D1a):**
Computing a horn mass from the electron-anchored `hornDensity m_e v r c` recovers `m_e`
tautologically (`T007`), and full positive cavitation (`T025`, `χE = χK + π²`) forces the
dimensionless ratio `χE / (2π)` strictly above `1`. Thus neither calibrated density nor hollow
cavitation provides an independent inertial-mass closure. -/
theorem calibrated_horn_inertia_circularity_guard
    {m_e v r c χK χE : ℝ} (hv : v ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (hK : 0 ≤ χK) (hEnergy : χE = χK + Real.pi ^ 2) :
    massFromHorn (hornDensity m_e v r c) v r c = m_e ∧
    1 < χE / (2 * Real.pi) := by
  have hGt := (hollowCore_cavitation_excludes_two_pi hK hEnergy).2.1
  exact ⟨massFromHorn_hornDensity hv hr hc, (one_lt_div Real.two_pi_pos).2 hGt⟩

/-- Formal provenance guard (`D0` / `D1` / `T033` / `T069`): unresolved and target-dependent
inertial-mass routes are distinct from verified independent provenance. -/
theorem inertialMass_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified := by
  decide

open MechanicalDimension in
/-- SI dimensional consistency of translational inertial mass (`P² / E = M`, `∇²_P E = M⁻¹`,
`M_I c² / E = 1`, `ρ L³ = M`, back-mapped to `T001`). -/
theorem inertialMass_dimensions :
    let mass : MechanicalDimension := ⟨1, 0, 0⟩
    let energy : MechanicalDimension := ⟨1, 2, -2⟩
    let momentum : MechanicalDimension := mass * speed
    let invMass : MechanicalDimension := ⟨-1, 0, 0⟩
    momentum ^ (2 : ℕ) / energy = mass ∧
    energy / momentum ^ (2 : ℕ) = invMass ∧
    mass * speed ^ (2 : ℕ) / energy = dimensionless ∧
    massDensity * lengthDimension ^ (3 : ℕ) = mass := by
  decide

end

end SST
