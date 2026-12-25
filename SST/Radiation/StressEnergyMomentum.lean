import SST.Radiation.DispersionCausalCone

/-!
# SST_T089: Symmetric Wave Stress–Energy–Momentum `T^{μν}`, Maxwell Stress Tensor `σ_{ij}`, Local & Box 3D EM Momentum Balance & Radiation Pressure

Formalizes relativistic energy–momentum transport for both scalar radiation waves and the full
3D continuum Maxwell system (`T073` `MaxwellFieldsOn`), linking directly to `T001`, `T010`, `T017`,
`T033`, `T073`, and `T088`:

1. **Symmetric scalar-wave stress–energy tensor `T^{μν}`:**
   proves spatial symmetry `T_{ij} = T_{ji}`, exact local energy conservation
   `∂_t u_w + ∇·S_w = 0`, exact local momentum conservation `∂_t (g_w)_j + ∑_i ∂_i T_{ij} = 0`
   on every `C²` solution of `□_c u = 0`, and the dominant energy condition `‖S_w‖ / c ≤ u_w`.
2. **Maxwell stress tensor `σ_{ij}` & radiation pressure:**
   proves symmetry `σ_{ij} = σ_{ji}`, exact trace `∑_i σ_{ii} = -u_EM` (hence isotropic radiation
   pressure `P_iso = u_EM / 3`), and plane-wave absorption/reflection pressure (`-σ_{00} = u_EM`,
   `σ_{11} = σ_{22} = 0`).
3. **Exact 3D local EM momentum balance & integral box momentum conservation on `T073` `MaxwellFieldsOn`:**
   proves `∂_t (ε₀ (E × B))_k - ∑_i ∂_i σ_{ik} = -(ρ_q E_k + (j × B)_k)` pointwise on `C¹` Maxwell
   fields and integrates over any closed 3D box `[a, b]` via `Helicity.integral_time_derivative`
   and `Helicity.integral_div_eq_boxBoundaryFlux`.
4. **Provenance guard (`T033`) and 7-component SI dimensional audit (`T001`).**
-/

namespace SST.Radiation

open SST MeasureTheory Set
open scoped ContDiff InnerProductSpace BigOperators

noncomputable section

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem partial_add_at (d : Helicity.SpaceTime) {f g : Helicity.ScalarField}
    {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    Helicity.directional d (f + g) q =
      Helicity.directional d f q + Helicity.directional d g q := by
  unfold Helicity.directional; rw [fderiv_add hf hg, add_apply]

private theorem partial_sub_at (d : Helicity.SpaceTime) {f g : Helicity.ScalarField}
    {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    Helicity.directional d (f - g) q =
      Helicity.directional d f q - Helicity.directional d g q := by
  unfold Helicity.directional; rw [fderiv_sub hf hg, sub_apply]

private theorem partial_mul_at (d : Helicity.SpaceTime) {f g : Helicity.ScalarField}
    {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    Helicity.directional d (f * g) q =
      Helicity.directional d f q * g q + f q * Helicity.directional d g q := by
  unfold Helicity.directional
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

private theorem partial_const_mul_at (d : Helicity.SpaceTime) (a : ℝ)
    {f : Helicity.ScalarField} {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) :
    Helicity.directional d (fun x => a * f x) q = a * Helicity.directional d f q := by
  unfold Helicity.directional; rw [fderiv_const_mul hf, smul_apply, smul_eq_mul]

private theorem partial_commute_at {f : Helicity.ScalarField} {q : Helicity.SpaceTime}
    (hf : ContDiffAt ℝ 2 f q) (d e : Helicity.SpaceTime) :
    Helicity.directional d (Helicity.directional e f) q =
      Helicity.directional e (Helicity.directional d f) q := by
  have hd := (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have hp (v : Helicity.SpaceTime) :
      HasFDerivAt (Helicity.directional v f) ((fderiv ℝ (fderiv ℝ f) q).flip v) q := by
    change HasFDerivAt (fun y => (fderiv ℝ f y) v) _ q
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  change fderiv ℝ (Helicity.directional e f) q d = fderiv ℝ (Helicity.directional d f) q e
  rw [(hp e).fderiv, (hp d).fderiv]
  exact hf.isSymmSndFDerivAt (by simp) d e

/-! ### 1. Symmetric scalar-wave stress–energy tensor `T^{μν}` -/

/-- Scalar-wave energy density `u_w = ½ ((∂_t u)² / c² + ‖∇u‖²)`. -/
def waveEnergyDensity (c : ℝ) (u : Helicity.ScalarField) : Helicity.ScalarField :=
  fun q => (1 / 2 : ℝ) * (Helicity.timePartial u q ^ 2 / c ^ 2 +
    Helicity.dot (Helicity.grad u) (Helicity.grad u) q)

/-- Scalar-wave energy flux `S_w = -(∂_t u) ∇u`. -/
def waveEnergyFlux (u : Helicity.ScalarField) : Helicity.VectorField :=
  fun i q => -(Helicity.timePartial u q * Helicity.spacePartial i u q)

/-- Scalar-wave spatial stress tensor `T_{ij} = (∂_i u)(∂_j u) + δ_{ij} ½ ((∂_t u)² / c² - ‖∇u‖²)`. -/
def waveStressTensor (c : ℝ) (u : Helicity.ScalarField) (i j : Fin 3) : Helicity.ScalarField :=
  fun q => Helicity.spacePartial i u q * Helicity.spacePartial j u q +
    if i = j then
      (1 / 2 : ℝ) * (Helicity.timePartial u q ^ 2 / c ^ 2 -
        Helicity.dot (Helicity.grad u) (Helicity.grad u) q)
    else 0

/-- **Symmetric scalar-wave `T^{μν}` conservation & dominant energy condition (`SST_T089`):**
For any `C²` solution of `waveOperator3D c u q = 0` (`c > 0`):
1. Spatial symmetry `T_{ij} = T_{ji}`;
2. Exact local energy conservation `∂_t u_w + div S_w = 0`;
3. Exact local momentum conservation `(1 / c²) ∂_t (S_w)_k + div (fun i => T_{ik}) = 0` for all `k`;
4. Dominant energy condition: `‖S_w‖ / c ≤ u_w` (equivalently `‖S_w‖² ≤ c² u_w²`). -/
theorem waveStressEnergy_conservation_and_dominantEnergy
    {c : ℝ} (hc : 0 < c) {u : Helicity.ScalarField} {q : Helicity.SpaceTime}
    (hu : ContDiffAt ℝ 2 u q) (hWave : waveOperator3D c u q = 0) :
    (∀ i j, waveStressTensor c u i j q = waveStressTensor c u j i q) ∧
    Helicity.timePartial (waveEnergyDensity c u) q + Helicity.div (waveEnergyFlux u) q = 0 ∧
    (∀ k : Fin 3,
      (1 / c ^ 2) * Helicity.timePartial (waveEnergyFlux u k) q +
        Helicity.div (fun i => waveStressTensor c u i k) q = 0) ∧
    Helicity.dot (waveEnergyFlux u) (waveEnergyFlux u) q ≤ c ^ 2 * waveEnergyDensity c u q ^ 2 := by
  have hDiffD (d : Helicity.SpaceTime) : DifferentiableAt ℝ (Helicity.directional d u) q :=
    ((hu.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hDt := hDiffD Helicity.timeDirection
  have hDx (i : Fin 3) := hDiffD (Helicity.spaceDirection i)
  have hSqD (d e : Helicity.SpaceTime) :
      Helicity.directional d (fun z => Helicity.directional e u z ^ 2) q =
        2 * Helicity.directional e u q * Helicity.directional d (Helicity.directional e u) q := by
    have hEq : (fun z => Helicity.directional e u z ^ 2) =
        Helicity.directional e u * Helicity.directional e u := funext fun z => sq _
    rw [hEq, partial_mul_at d (hDiffD e) (hDiffD e)]; ring
  have hDotD (d : Helicity.SpaceTime) :
      Helicity.directional d (Helicity.dot (Helicity.grad u) (Helicity.grad u)) q =
        2 * (Helicity.spacePartial 0 u q * Helicity.directional d (Helicity.spacePartial 0 u) q +
             Helicity.spacePartial 1 u q * Helicity.directional d (Helicity.spacePartial 1 u) q +
             Helicity.spacePartial 2 u q * Helicity.directional d (Helicity.spacePartial 2 u) q) := by
    have hm (i : Fin 3) : DifferentiableAt ℝ (Helicity.spacePartial i u * Helicity.spacePartial i u) q :=
      (hDx i).mul (hDx i)
    unfold Helicity.dot Helicity.grad
    rw [partial_add_at d ((hm 0).add (hm 1)) (hm 2), partial_add_at d (hm 0) (hm 1),
      partial_mul_at d (hDx 0) (hDx 0), partial_mul_at d (hDx 1) (hDx 1),
      partial_mul_at d (hDx 2) (hDx 2)]
    ring
  have hDotDiff : DifferentiableAt ℝ (Helicity.dot (Helicity.grad u) (Helicity.grad u)) q :=
    (((hDx 0).mul (hDx 0)).add ((hDx 1).mul (hDx 1))).add ((hDx 2).mul (hDx 2))
  have hDtSqDiff : DifferentiableAt ℝ (fun z => Helicity.timePartial u z ^ 2 / c ^ 2) q := by
    have : (fun z => Helicity.timePartial u z ^ 2 / c ^ 2) = fun z => (c ^ 2)⁻¹ * (Helicity.timePartial u z * Helicity.timePartial u z) :=
      funext fun z => by ring
    rw [this]; exact ((hDt.mul hDt).const_mul _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; unfold waveStressTensor
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, mul_comm]
  · have hE : Helicity.timePartial (waveEnergyDensity c u) q =
        Helicity.timePartial u q * ((1 / c ^ 2) * Helicity.timePartial (Helicity.timePartial u) q) +
        Helicity.spacePartial 0 u q * Helicity.timePartial (Helicity.spacePartial 0 u) q +
        Helicity.spacePartial 1 u q * Helicity.timePartial (Helicity.spacePartial 1 u) q +
        Helicity.spacePartial 2 u q * Helicity.timePartial (Helicity.spacePartial 2 u) q := by
      change Helicity.directional Helicity.timeDirection
        (fun z => (1 / 2 : ℝ) * ((fun y => Helicity.timePartial u y ^ 2 / c ^ 2) +
          Helicity.dot (Helicity.grad u) (Helicity.grad u)) z) q = _
      rw [partial_const_mul_at _ (1 / 2) (hDtSqDiff.add hDotDiff),
        partial_add_at _ hDtSqDiff hDotDiff, hDotD]
      have hT : Helicity.directional Helicity.timeDirection (fun y => Helicity.timePartial u y ^ 2 / c ^ 2) q =
          (c ^ 2)⁻¹ * (2 * Helicity.timePartial u q * Helicity.timePartial (Helicity.timePartial u) q) := by
        have hEq : (fun y => Helicity.timePartial u y ^ 2 / c ^ 2) =
            fun y => (c ^ 2)⁻¹ * ((fun z => Helicity.directional Helicity.timeDirection u z ^ 2) y) :=
          funext fun y => by unfold Helicity.timePartial; ring
        rw [hEq, partial_const_mul_at _ _ (hDt.fun_pow 2), hSqD]
      rw [hT]; ring
    have hDivS : Helicity.div (waveEnergyFlux u) q =
        -(Helicity.spacePartial 0 (Helicity.timePartial u) q * Helicity.spacePartial 0 u q +
          Helicity.timePartial u q * Helicity.spacePartial 0 (Helicity.spacePartial 0 u) q +
          Helicity.spacePartial 1 (Helicity.timePartial u) q * Helicity.spacePartial 1 u q +
          Helicity.timePartial u q * Helicity.spacePartial 1 (Helicity.spacePartial 1 u) q +
          Helicity.spacePartial 2 (Helicity.timePartial u) q * Helicity.spacePartial 2 u q +
          Helicity.timePartial u q * Helicity.spacePartial 2 (Helicity.spacePartial 2 u) q) := by
      have hComp (i : Fin 3) :
          Helicity.spacePartial i (waveEnergyFlux u i) q =
            -(Helicity.spacePartial i (Helicity.timePartial u) q * Helicity.spacePartial i u q +
              Helicity.timePartial u q * Helicity.spacePartial i (Helicity.spacePartial i u) q) := by
        have hEq : waveEnergyFlux u i = fun z => (-1 : ℝ) * (Helicity.timePartial u * Helicity.spacePartial i u) z :=
          funext fun z => by simp [waveEnergyFlux]
        unfold Helicity.spacePartial
        rw [hEq, partial_const_mul_at _ (-1) (hDt.mul (hDx i)), partial_mul_at _ hDt (hDx i)]
        ring
      unfold Helicity.div; simp only [Pi.add_apply]; rw [hComp 0, hComp 1, hComp 2]; ring
    rw [hE, hDivS]
    unfold waveOperator3D at hWave
    unfold Helicity.timePartial Helicity.spacePartial at hWave ⊢
    rw [partial_commute_at hu Helicity.timeDirection (Helicity.spaceDirection 0),
      partial_commute_at hu Helicity.timeDirection (Helicity.spaceDirection 1),
      partial_commute_at hu Helicity.timeDirection (Helicity.spaceDirection 2)]
    linear_combination Helicity.directional Helicity.timeDirection u q * hWave
  · intro k
    have hFluxT : Helicity.timePartial (waveEnergyFlux u k) q =
        -(Helicity.timePartial (Helicity.timePartial u) q * Helicity.spacePartial k u q +
          Helicity.timePartial u q * Helicity.timePartial (Helicity.spacePartial k u) q) := by
      have hEq : waveEnergyFlux u k = fun z => (-1 : ℝ) * (Helicity.timePartial u * Helicity.spacePartial k u) z :=
        funext fun z => by simp [waveEnergyFlux]
      unfold Helicity.timePartial
      rw [hEq, partial_const_mul_at _ (-1) (hDt.mul (hDx k)), partial_mul_at _ hDt (hDx k)]; ring
    have hStressTerm (i : Fin 3) :
        Helicity.spacePartial i (waveStressTensor c u i k) q =
          Helicity.spacePartial i (Helicity.spacePartial i u) q * Helicity.spacePartial k u q +
          Helicity.spacePartial i u q * Helicity.spacePartial i (Helicity.spacePartial k u) q +
          if i = k then
            (1 / c ^ 2) * Helicity.timePartial u q * Helicity.spacePartial i (Helicity.timePartial u) q -
            (Helicity.spacePartial 0 u q * Helicity.spacePartial i (Helicity.spacePartial 0 u) q +
             Helicity.spacePartial 1 u q * Helicity.spacePartial i (Helicity.spacePartial 1 u) q +
             Helicity.spacePartial 2 u q * Helicity.spacePartial i (Helicity.spacePartial 2 u) q)
          else 0 := by
      by_cases hik : i = k
      · have hEq : waveStressTensor c u i k =
            (Helicity.spacePartial i u * Helicity.spacePartial k u) +
              fun z => (1 / 2 : ℝ) * ((fun y => Helicity.timePartial u y ^ 2 / c ^ 2) -
                Helicity.dot (Helicity.grad u) (Helicity.grad u)) z := by
          funext z; simp [waveStressTensor, hik]
        unfold Helicity.spacePartial
        rw [hEq, partial_add_at _ ((hDx i).mul (hDx k)) ((hDtSqDiff.sub hDotDiff).const_mul _),
          partial_mul_at _ (hDx i) (hDx k),
          partial_const_mul_at _ (1 / 2) (hDtSqDiff.sub hDotDiff),
          partial_sub_at _ hDtSqDiff hDotDiff, hDotD]
        have hT : Helicity.directional (Helicity.spaceDirection i) (fun y => Helicity.timePartial u y ^ 2 / c ^ 2) q =
            (c ^ 2)⁻¹ * (2 * Helicity.timePartial u q * Helicity.spacePartial i (Helicity.timePartial u) q) := by
          have hEq2 : (fun y => Helicity.timePartial u y ^ 2 / c ^ 2) =
              fun y => (c ^ 2)⁻¹ * ((fun z => Helicity.directional Helicity.timeDirection u z ^ 2) y) :=
            funext fun y => by unfold Helicity.timePartial; ring
          rw [hEq2, partial_const_mul_at _ _ (hDt.fun_pow 2), hSqD]
        rw [hT]; simp only [hik, ↓reduceIte]; ring
      · have hEq : waveStressTensor c u i k = Helicity.spacePartial i u * Helicity.spacePartial k u := by
          funext z; simp [waveStressTensor, hik]
        unfold Helicity.spacePartial
        rw [hEq, partial_mul_at _ (hDx i) (hDx k)]
        simp only [hik, ↓reduceIte, add_zero]
    unfold Helicity.div
    simp only [Pi.add_apply]
    rw [hFluxT, hStressTerm 0, hStressTerm 1, hStressTerm 2]
    unfold waveOperator3D at hWave
    unfold Helicity.timePartial Helicity.spacePartial at hWave ⊢
    rcases fin3_cases k with rfl | rfl | rfl
    · simp only [↓reduceIte, Fin.reduceEq, add_zero]
      rw [partial_commute_at hu Helicity.timeDirection (Helicity.spaceDirection 0),
        partial_commute_at hu (Helicity.spaceDirection 0) (Helicity.spaceDirection 1),
        partial_commute_at hu (Helicity.spaceDirection 0) (Helicity.spaceDirection 2)]
      linear_combination -Helicity.directional (Helicity.spaceDirection 0) u q * hWave
    · simp only [↓reduceIte, Fin.reduceEq, add_zero]
      rw [partial_commute_at hu Helicity.timeDirection (Helicity.spaceDirection 1),
        partial_commute_at hu (Helicity.spaceDirection 1) (Helicity.spaceDirection 0),
        partial_commute_at hu (Helicity.spaceDirection 1) (Helicity.spaceDirection 2)]
      linear_combination -Helicity.directional (Helicity.spaceDirection 1) u q * hWave
    · simp only [↓reduceIte, Fin.reduceEq, add_zero]
      rw [partial_commute_at hu Helicity.timeDirection (Helicity.spaceDirection 2),
        partial_commute_at hu (Helicity.spaceDirection 2) (Helicity.spaceDirection 0),
        partial_commute_at hu (Helicity.spaceDirection 2) (Helicity.spaceDirection 1)]
      linear_combination -Helicity.directional (Helicity.spaceDirection 2) u q * hWave
  · unfold waveEnergyFlux waveEnergyDensity Helicity.dot Helicity.grad
    simp only [Pi.add_apply, Pi.mul_apply]
    set a := Helicity.timePartial u q ^ 2 / c ^ 2
    set b := Helicity.spacePartial 0 u q ^ 2 + Helicity.spacePartial 1 u q ^ 2 + Helicity.spacePartial 2 u q ^ 2
    have hL : -(Helicity.timePartial u q * Helicity.spacePartial 0 u q) * -(Helicity.timePartial u q * Helicity.spacePartial 0 u q) +
        -(Helicity.timePartial u q * Helicity.spacePartial 1 u q) * -(Helicity.timePartial u q * Helicity.spacePartial 1 u q) +
        -(Helicity.timePartial u q * Helicity.spacePartial 2 u q) * -(Helicity.timePartial u q * Helicity.spacePartial 2 u q) =
        c ^ 2 * (a * b) := by
      dsimp only [a, b]; field_simp [hc.ne']
    have hR : c ^ 2 * ((1 / 2 : ℝ) * (a + b)) ^ 2 - c ^ 2 * (a * b) =
        c ^ 2 * ((a - b) / 2) ^ 2 := by ring
    have hSq : 0 ≤ c ^ 2 * ((a - b) / 2) ^ 2 := by positivity
    linarith

/-! ### 2. Maxwell stress tensor `σ_{ij}`, radiation pressure & local/box 3D EM momentum balance -/

/-- Maxwell stress tensor `σ_{ij} = ε₀ E_i E_j + (1/μ₀) B_i B_j - δ_{ij} u_EM`. -/
def maxwellStressTensor (E B : Helicity.VectorField) (eps0 mu0 : ℝ) (i j : Fin 3) :
    Helicity.ScalarField :=
  fun q => eps0 * E i q * E j q + (1 / mu0) * B i q * B j q -
    if i = j then emEnergyDensity E B eps0 mu0 q else 0

/-- Electromagnetic field momentum density `g_EM = ε₀ (E × B)`. -/
def emMomentumDensity (E B : Helicity.VectorField) (eps0 : ℝ) : Helicity.VectorField :=
  fun i q => eps0 * Helicity.cross E B i q

/-- Lorentz force density `f_L = ρ_q E + j × B`. -/
def lorentzForceDensity (E B j : Helicity.VectorField) (ρ_q : Helicity.ScalarField) :
    Helicity.VectorField :=
  fun i q => ρ_q q * E i q + Helicity.cross j B i q

/-- **Maxwell stress-tensor symmetry, exact trace `-u_EM` (`P_iso = u_EM / 3`) & plane-wave radiation pressure (`SST_T089`):**
1. `σ_{ij} = σ_{ji}` for all `i, j`;
2. Exact trace identity `σ_{00} + σ_{11} + σ_{22} = -u_EM` (isotropic pressure `-(1/3) Tr σ = u_EM / 3`);
3. For a plane wave along `x` (`E = (0, E₀, 0)`, `B = (0, 0, E₀ / c)`, `ε₀ μ₀ c² = 1`),
   `-σ_{00} = u_EM` (directed radiation pressure equals energy density) and `σ_{11} = σ_{22} = 0`. -/
theorem maxwell_stressTensor_symmetry_trace_and_radiationPressure
    (E B : Helicity.VectorField) (eps0 mu0 E₀ c : ℝ) (q : Helicity.SpaceTime) :
    (∀ i j, maxwellStressTensor E B eps0 mu0 i j q = maxwellStressTensor E B eps0 mu0 j i q) ∧
    maxwellStressTensor E B eps0 mu0 0 0 q + maxwellStressTensor E B eps0 mu0 1 1 q +
      maxwellStressTensor E B eps0 mu0 2 2 q = -emEnergyDensity E B eps0 mu0 q ∧
    (eps0 ≠ 0 → mu0 ≠ 0 → c ≠ 0 → eps0 * mu0 * c ^ 2 = 1 →
      let E_pw : Helicity.VectorField := ![(fun _ => 0), (fun _ => E₀), (fun _ => 0)];
      let B_pw : Helicity.VectorField := ![(fun _ => 0), (fun _ => 0), (fun _ => E₀ / c)];
      (-maxwellStressTensor E_pw B_pw eps0 mu0 0 0 q = emEnergyDensity E_pw B_pw eps0 mu0 q) ∧
      maxwellStressTensor E_pw B_pw eps0 mu0 1 1 q = 0 ∧
      maxwellStressTensor E_pw B_pw eps0 mu0 2 2 q = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; unfold maxwellStressTensor
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; ring
  · unfold maxwellStressTensor emEnergyDensity Helicity.dot
    simp only [↓reduceIte, Pi.add_apply, Pi.mul_apply]; ring
  · intro heps hmu hc hEM E_pw B_pw
    have hInv : 1 / mu0 = eps0 * c ^ 2 := by
      field_simp [hmu]; linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold maxwellStressTensor emEnergyDensity Helicity.dot
      dsimp only [E_pw, B_pw]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
        Pi.add_apply, Pi.mul_apply, hInv]
      field_simp [hc]; ring
    · unfold maxwellStressTensor emEnergyDensity Helicity.dot
      dsimp only [E_pw, B_pw]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
        Pi.add_apply, Pi.mul_apply, hInv]
      field_simp [hc]; linear_combination E₀ ^ 2 * hEM
    · unfold maxwellStressTensor emEnergyDensity Helicity.dot
      dsimp only [E_pw, B_pw]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
        Pi.add_apply, Pi.mul_apply, hInv]
      field_simp [hc]; linear_combination E₀ ^ 2 * hEM

/-- **Exact 3D local EM momentum balance on `T073` `MaxwellFieldsOn` (`SST_T089`):**
Under `MaxwellFieldsOn E B j ρ_q eps0 mu0 times domain` with `C¹` `E, B` and `ε₀ ≠ 0, μ₀ ≠ 0`,
for every coordinate `k : Fin 3`:
`∂_t (ε₀ (E × B))_k - ∑_i ∂_i σ_{ik} = -(ρ_q E_k + (j × B)_k)`. -/
theorem maxwell_local_momentum_balance
    {E B j : Helicity.VectorField} {ρ_q : Helicity.ScalarField}
    {eps0 mu0 : ℝ} {times : Set ℝ} {domain : Set EulerSpace3} {q : Helicity.SpaceTime}
    (hq : q ∈ times ×ˢ domain) (heps : eps0 ≠ 0) (hmu : mu0 ≠ 0)
    (hE : ∀ i, DifferentiableAt ℝ (E i) q) (hB : ∀ i, DifferentiableAt ℝ (B i) q)
    (hMax : MaxwellFieldsOn E B j ρ_q eps0 mu0 times domain) (k : Fin 3) :
    Helicity.timePartial (emMomentumDensity E B eps0 k) q -
      Helicity.div (fun i => maxwellStressTensor E B eps0 mu0 i k) q =
      -lorentzForceDensity E B j ρ_q k q := by
  obtain ⟨hGauss, hDivB, hFar, hAmp⟩ := hMax q hq
  have hDotE : DifferentiableAt ℝ (Helicity.dot E E) q :=
    (((hE 0).mul (hE 0)).add ((hE 1).mul (hE 1))).add ((hE 2).mul (hE 2))
  have hDotB : DifferentiableAt ℝ (Helicity.dot B B) q :=
    (((hB 0).mul (hB 0)).add ((hB 1).mul (hB 1))).add ((hB 2).mul (hB 2))
  have hDotDir (u : Helicity.VectorField) (hu : ∀ i, DifferentiableAt ℝ (u i) q) (d : Helicity.SpaceTime) :
      Helicity.directional d (Helicity.dot u u) q =
        2 * (u 0 q * Helicity.directional d (u 0) q +
             u 1 q * Helicity.directional d (u 1) q +
             u 2 q * Helicity.directional d (u 2) q) := by
    unfold Helicity.dot
    rw [partial_add_at d (((hu 0).mul (hu 0)).add ((hu 1).mul (hu 1))) ((hu 2).mul (hu 2)),
      partial_add_at d ((hu 0).mul (hu 0)) ((hu 1).mul (hu 1)),
      partial_mul_at d (hu 0) (hu 0), partial_mul_at d (hu 1) (hu 1),
      partial_mul_at d (hu 2) (hu 2)]
    ring
  have hTimeG : Helicity.timePartial (emMomentumDensity E B eps0 k) q =
      eps0 * (Helicity.cross (fun i => Helicity.timePartial (E i)) B k q +
        Helicity.cross E (fun i => Helicity.timePartial (B i)) k q) := by
    have hCrossDiff : DifferentiableAt ℝ (Helicity.cross E B k) q := by
      rcases fin3_cases k with rfl | rfl | rfl
      · exact ((hE 1).mul (hB 2)).sub ((hE 2).mul (hB 1))
      · exact ((hE 2).mul (hB 0)).sub ((hE 0).mul (hB 2))
      · exact ((hE 0).mul (hB 1)).sub ((hE 1).mul (hB 0))
    unfold emMomentumDensity Helicity.timePartial
    rw [partial_const_mul_at _ eps0 hCrossDiff]
    congr 1
    rcases fin3_cases k with rfl | rfl | rfl
    · unfold Helicity.cross; simp only [Matrix.cons_val_zero]
      rw [partial_sub_at _ ((hE 1).mul (hB 2)) ((hE 2).mul (hB 1)),
        partial_mul_at _ (hE 1) (hB 2), partial_mul_at _ (hE 2) (hB 1)]
      simp only [Pi.sub_apply, Pi.mul_apply]; ring
    · unfold Helicity.cross; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [partial_sub_at _ ((hE 2).mul (hB 0)) ((hE 0).mul (hB 2)),
        partial_mul_at _ (hE 2) (hB 0), partial_mul_at _ (hE 0) (hB 2)]
      simp only [Pi.sub_apply, Pi.mul_apply]; ring
    · unfold Helicity.cross; simp only [Matrix.cons_val]
      rw [partial_sub_at _ ((hE 0).mul (hB 1)) ((hE 1).mul (hB 0)),
        partial_mul_at _ (hE 0) (hB 1), partial_mul_at _ (hE 1) (hB 0)]
      simp only [Pi.sub_apply, Pi.mul_apply]; ring
  have hDivSigTerm (i : Fin 3) :
      Helicity.spacePartial i (maxwellStressTensor E B eps0 mu0 i k) q =
        eps0 * (Helicity.spacePartial i (E i) q * E k q + E i q * Helicity.spacePartial i (E k) q) +
        (1 / mu0) * (Helicity.spacePartial i (B i) q * B k q + B i q * Helicity.spacePartial i (B k) q) -
        if i = k then
          eps0 * (E 0 q * Helicity.spacePartial i (E 0) q + E 1 q * Helicity.spacePartial i (E 1) q +
            E 2 q * Helicity.spacePartial i (E 2) q) +
          (1 / mu0) * (B 0 q * Helicity.spacePartial i (B 0) q + B 1 q * Helicity.spacePartial i (B 1) q +
            B 2 q * Helicity.spacePartial i (B 2) q)
        else 0 := by
    have hEprod : DifferentiableAt ℝ (fun z => eps0 * (E i * E k) z) q := ((hE i).mul (hE k)).const_mul eps0
    have hBprod : DifferentiableAt ℝ (fun z => (1 / mu0) * (B i * B k) z) q := ((hB i).mul (hB k)).const_mul (1 / mu0)
    have hUdiff : DifferentiableAt ℝ (emEnergyDensity E B eps0 mu0) q :=
      (hDotE.const_mul (eps0 / 2)).add (hDotB.const_mul (1 / (2 * mu0)))
    by_cases hik : i = k
    · have hEq : maxwellStressTensor E B eps0 mu0 i k =
          ((fun z => eps0 * (E i * E k) z) + fun z => (1 / mu0) * (B i * B k) z) -
            emEnergyDensity E B eps0 mu0 := by
        funext z; simp only [maxwellStressTensor, hik, ↓reduceIte, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
      unfold Helicity.spacePartial
      rw [hEq, partial_sub_at _ (hEprod.add hBprod) hUdiff,
        partial_add_at _ hEprod hBprod,
        partial_const_mul_at _ eps0 ((hE i).mul (hE k)),
        partial_const_mul_at _ (1 / mu0) ((hB i).mul (hB k)),
        partial_mul_at _ (hE i) (hE k), partial_mul_at _ (hB i) (hB k)]
      have hU : Helicity.directional (Helicity.spaceDirection i) (emEnergyDensity E B eps0 mu0) q =
          (eps0 / 2) * Helicity.directional (Helicity.spaceDirection i) (Helicity.dot E E) q +
          (1 / (2 * mu0)) * Helicity.directional (Helicity.spaceDirection i) (Helicity.dot B B) q := by
        change Helicity.directional _ ((fun z => (eps0 / 2) * Helicity.dot E E z) +
          fun z => (1 / (2 * mu0)) * Helicity.dot B B z) q = _
        rw [partial_add_at _ (hDotE.const_mul _) (hDotB.const_mul _),
          partial_const_mul_at _ _ hDotE, partial_const_mul_at _ _ hDotB]
      rw [hU, hDotDir E hE, hDotDir B hB]
      simp only [hik, ↓reduceIte]; ring
    · have hEq : maxwellStressTensor E B eps0 mu0 i k =
          (fun z => eps0 * (E i * E k) z) + fun z => (1 / mu0) * (B i * B k) z := by
        funext z; simp only [maxwellStressTensor, hik, ↓reduceIte, sub_zero, Pi.add_apply, Pi.mul_apply]; ring
      unfold Helicity.spacePartial
      rw [hEq, partial_add_at _ hEprod hBprod,
        partial_const_mul_at _ eps0 ((hE i).mul (hE k)),
        partial_const_mul_at _ (1 / mu0) ((hB i).mul (hB k)),
        partial_mul_at _ (hE i) (hE k), partial_mul_at _ (hB i) (hB k)]
      simp only [hik, ↓reduceIte, sub_zero]
  have hDtE (i : Fin 3) : eps0 * Helicity.timePartial (E i) q =
      (1 / mu0) * Helicity.curl B i q - j i q := by
    have h := hAmp i; field_simp [hmu] at h ⊢; linarith
  have hDtB (i : Fin 3) : Helicity.timePartial (B i) q = -Helicity.curl E i q := by
    have h := hFar i; linarith
  have hRhoE : ρ_q q = eps0 * Helicity.div E q := by
    rw [hGauss]; field_simp [heps]
  rw [hTimeG]
  unfold Helicity.div
  simp only [Pi.add_apply]
  rw [hDivSigTerm 0, hDivSigTerm 1, hDivSigTerm 2]
  unfold lorentzForceDensity
  rw [hRhoE]
  unfold Helicity.div at hDivB ⊢
  have h0 := hDtE 0; have h1 := hDtE 1; have h2 := hDtE 2
  have hb0 := hDtB 0; have hb1 := hDtB 1; have hb2 := hDtB 2
  unfold Helicity.curl at h0 h1 h2 hb0 hb1 hb2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at h0 h1 h2 hb0 hb1 hb2
  have hDivB' : Helicity.spacePartial 0 (B 0) q + Helicity.spacePartial 1 (B 1) q +
      Helicity.spacePartial 2 (B 2) q = 0 := hDivB
  rcases fin3_cases k with rfl | rfl | rfl
  · simp only [↓reduceIte, Fin.reduceEq, sub_zero, Helicity.cross,
      Matrix.cons_val_zero, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    linear_combination B 2 q * h1 - B 1 q * h2 + eps0 * E 1 q * hb2 - eps0 * E 2 q * hb1 -
      (1 / mu0) * B 0 q * hDivB'
  · simp only [↓reduceIte, Fin.reduceEq, sub_zero, Helicity.cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    linear_combination B 0 q * h2 - B 2 q * h0 + eps0 * E 2 q * hb0 - eps0 * E 0 q * hb2 -
      (1 / mu0) * B 1 q * hDivB'
  · simp only [↓reduceIte, Fin.reduceEq, sub_zero, Helicity.cross,
      Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    linear_combination B 1 q * h0 - B 0 q * h1 + eps0 * E 0 q * hb1 - eps0 * E 1 q * hb0 -
      (1 / mu0) * B 2 q * hDivB'

/-- **Integral 3D box EM momentum balance (`SST_T089` / `T010` / `T017` / `T073`):**
Integrating `maxwell_local_momentum_balance` over a closed box `[a, b]` yields
`d/dt ∫_{[a,b]} g_EM,k dx = ∮_{∂[a,b]} σ_{ik} dS_i - ∫_{[a,b]} f_{L,k} dx`. -/
theorem maxwell_box_momentum_balance
    {E B j : Helicity.VectorField} {ρ_q : Helicity.ScalarField}
    {eps0 mu0 : ℝ} {a b : Helicity.Coordinates} {times : Set ℝ} {domain : Set EulerSpace3} {t : ℝ}
    (k : Fin 3)
    (hab : a ≤ b) (ht : t ∈ times) (hTimes : IsOpen times) (hDomain : IsOpen domain)
    (hInside : ∀ x ∈ Icc a b, Helicity.fromCoordinates x ∈ domain)
    (heps : eps0 ≠ 0) (hmu : mu0 ≠ 0)
    (hE : ∀ s ∈ times, ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (E i) (s, Helicity.fromCoordinates x))
    (hB : ∀ s ∈ times, ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (B i) (s, Helicity.fromCoordinates x))
    (hG : ContDiffOn ℝ 1 (emMomentumDensity E B eps0 k) (times ×ˢ domain))
    (hSig : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (maxwellStressTensor E B eps0 mu0 i k) (t, Helicity.fromCoordinates x))
    (hForceInt : IntegrableOn (fun x => lorentzForceDensity E B j ρ_q k (t, Helicity.fromCoordinates x)) (Icc a b))
    (hMax : MaxwellFieldsOn E B j ρ_q eps0 mu0 times domain) :
    HasDerivAt (fun s => ∫ x in Icc a b, emMomentumDensity E B eps0 k (s, Helicity.fromCoordinates x))
      (Helicity.boxBoundaryFlux (fun i => maxwellStressTensor E B eps0 mu0 i k) a b t -
        ∫ x in Icc a b, lorentzForceDensity E B j ρ_q k (t, Helicity.fromCoordinates x)) t := by
  have hDtInt : HasDerivAt (fun s => ∫ x in Icc a b, emMomentumDensity E B eps0 k (s, Helicity.fromCoordinates x))
      (∫ x in Icc a b, Helicity.timePartial (emMomentumDensity E B eps0 k) (t, Helicity.fromCoordinates x)) t :=
    Helicity.integral_time_derivative hTimes hDomain ht isCompact_Icc hInside hG
  have hDivInt : (∫ x in Icc a b, Helicity.div (fun i => maxwellStressTensor E B eps0 mu0 i k) (t, Helicity.fromCoordinates x)) =
      Helicity.boxBoundaryFlux (fun i => maxwellStressTensor E B eps0 mu0 i k) a b t :=
    Helicity.integral_div_eq_boxBoundaryFlux hab hSig
  have hDivIntegrable : IntegrableOn
      (fun x => Helicity.div (fun i => maxwellStressTensor E B eps0 mu0 i k) (t, Helicity.fromCoordinates x))
      (Icc a b) := by
    unfold Helicity.div
    simp only [Pi.add_apply]
    have hEach (i : Fin 3) : IntegrableOn
        (fun x => Helicity.spacePartial i (maxwellStressTensor E B eps0 mu0 i k) (t, Helicity.fromCoordinates x))
        (Icc a b) := by
      refine ContinuousOn.integrableOn_Icc ?_
      intro x hx
      have hC := ((hSig x hx i).fderiv_right (m := (0 : ℕ)) (by norm_num)).continuousAt
      have hMap : ContinuousAt (fun y : Helicity.Coordinates => (t, Helicity.fromCoordinates y)) x :=
        continuousAt_const.prodMk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt (x := x))
      have hComp : ContinuousAt
          (fun y : Helicity.Coordinates =>
            fderiv ℝ (maxwellStressTensor E B eps0 mu0 i k) (t, Helicity.fromCoordinates y)
              (Helicity.spaceDirection i)) x :=
        ContinuousAt.comp
          (g := fun p : Helicity.SpaceTime =>
            fderiv ℝ (maxwellStressTensor E B eps0 mu0 i k) p (Helicity.spaceDirection i))
          (f := fun y : Helicity.Coordinates => (t, Helicity.fromCoordinates y))
          (hC.clm_apply continuousAt_const) hMap
      exact hComp.continuousWithinAt
    exact ((hEach 0).add (hEach 1)).add (hEach 2)
  refine hDtInt.congr_deriv ?_
  have hPt : EqOn (fun x => Helicity.timePartial (emMomentumDensity E B eps0 k) (t, Helicity.fromCoordinates x))
      (fun x => Helicity.div (fun i => maxwellStressTensor E B eps0 mu0 i k) (t, Helicity.fromCoordinates x) -
        lorentzForceDensity E B j ρ_q k (t, Helicity.fromCoordinates x)) (Icc a b) := by
    intro x hx
    have hMem : (t, Helicity.fromCoordinates x) ∈ times ×ˢ domain := ⟨ht, hInside x hx⟩
    have hBal := maxwell_local_momentum_balance hMem heps hmu
      (fun i => (hE t ht x hx i).differentiableAt one_ne_zero)
      (fun i => (hB t ht x hx i).differentiableAt one_ne_zero) hMax k
    linarith
  rw [setIntegral_congr_fun measurableSet_Icc hPt, integral_sub hDivIntegrable hForceInt, hDivInt]

/-- Provenance guard (`T033`): EM stress–energy–momentum balance holds conditionally on the
Maxwell–Lorentz bridge; derivation of `ε₀, μ₀` from substrate dynamics remains `UNRESOLVED`. -/
theorem stressEnergyMomentum_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified :=
  independent_provenance_not_verified_while_unresolved

/-- 7-component SI dimensional audit (`T001`) for EM energy density, Maxwell stress tensor,
EM momentum density `S / c²`, and Lorentz force density `ρ_q E`. -/
theorem stressEnergyMomentum_si_dimensions :
    let dLen : SIDimension := ⟨⟨0, 1, 0⟩, 0, 0, 0, 0⟩
    let dTime : SIDimension := ⟨⟨0, 0, 1⟩, 0, 0, 0, 0⟩
    let dMass : SIDimension := ⟨⟨1, 0, 0⟩, 0, 0, 0, 0⟩
    let dC : SIDimension := CanonV0836.dimensionOf .lightSpeed
    let dEnergyDens : SIDimension := dMass / (dLen * dTime ^ (2 : ℕ))
    let dPoynting : SIDimension := dEnergyDens * dC
    let dMomDens : SIDimension := dPoynting / dC ^ (2 : ℕ)
    let dForceDens : SIDimension := dEnergyDens / dLen
    dMomDens / dTime = dForceDens ∧
    dEnergyDens / dLen = dForceDens ∧
    dPoynting / dC = dEnergyDens := by
  decide

end
end SST.Radiation
