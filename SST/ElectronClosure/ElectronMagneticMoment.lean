import SST.ElectronClosure.FermionicExchange
import SST.FiniteCore.TorusAnomalyCoefficients

/-!
# SST_T078: Electron magnetic moment (`D8`), `T058` current-moment no-go, Zeeman/Larmor response, `T059` anomaly exclusions & `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 16 (`T078` / `D8`:
`ElectronMagneticMoment`, blocked on `D5–D7`, separating sign, leading `g ≈ 2`, and anomaly
`a_e = (g - 2) / 2` tests, forbidding fitted `μ_e` in independence claims, and explicitly
recording non-claim from `T059`/`T060` diagnostics alone) while linking directly back to
nineteen registered earlier `SST_T0xx` theorem families (`T001`, `T007`, `T015`, `T033`, `T036`,
`T055`, `T058–T059`, `T066`, `T069–T077`, `T081`). No independent derivation of `μ_e`, `g_e`, or
`a_e`, joint closure (`T079`), Workbench execution (`G8`), or physical closure is claimed:

1. **Physical current-moment integral, origin-shift invariance & `T058` `g = 1` no-go vs. `g = 2(1 + a_e)`.**
   Proves the exact origin-shift law for `μ = ½ ∫ x × j dμ` (`T058` `magneticCurrentMoment`),
   strict origin invariance when net current vanishes (`∫ j = 0`), `C`-parity reversal (`T071`),
   and the exact `T058` split showing proportional current forces `g = 1` (`a_e = -1/2`), whereas
   `g = 2(1 + a_e)` requires a correction-current cross moment `((Q / M)(1 + 2 a_e)) • L`,
   explicitly separating the Dirac leading term `(Q / M) • L` from the anomalous excess
   `(2 a_e Q / M) • L` (including the `T036`/`T058` Ruban vorticity candidate).
2. **Weak external test-field Zeeman response, Bohr magneton & `T076`/`T073`/`T069`/`T081` Larmor precession.**
   Defines `bohrMagneton`, `gyromagneticRatio`, `magneticAnomaly`, `electronMagneticMomentOp`, and
   `zeemanHamiltonian H_Z = -μ · B`. Proves Hermiticity, exact Zeeman spectrum
   `E = ±(g Q ħ ‖B‖ / (4 M))` and splitting `|g| μ_B ‖B‖`, explicit electron sign orientation for
   `Q = -e < 0`, Heisenberg Larmor precession `[S_i, H_Z] = -i ħ γ_g (B × S)_i`, Casimir
   conservation, classical dipole torque `τ = μ × B` orthogonality (`T069`), and `SU(2)` /
   `T081` `PreservesMinkowski` spatial covariance.
3. **Back-mapping to `T059`, `T055`, `T036`, `T074` (conditional anomaly diagnostics & universal `T(p, 2)` exclusion).**
   Integrates `T059`'s exact fourth-order expansion and QED discrepancy (`-141/200` vs.
   `-0.328478965579`, gap `> 0.3765`) and `T074`'s non-uniqueness (`b² = (9/5) x` works for any
   `x ∈ (0, 5/9)`). Proves `T(2, 3)` has negative leading twist coefficient `c₂(2, 3) = -15/16 < 0`
   and proves universally that for **every** `p ∈ ℕ⁺`, no `T(p, 2)` torus winding under pure
   quadratic scaling `b² = a₁ x` can simultaneously satisfy `c₂(p, 2) > 0` and match the 2-loop
   QED window `[-0.328479, -0.328478]`.
4. **Inertia/flux coupling (`T069`/`T070`/`T073`), anti-circularity guard (`T007`/`T074`) & Story 16 falsifiers.**
   Links `μ_B(M_I) = μ_B(E₀ / c²) / K` (`T069`/`T070`), connects `μ_B` to `T073`'s `m_e / e` and
   `Φ₀`, proves fitting `g` to `μ_target` is an algebraic tautology, contrasts Canon's calibrated
   `(α² / 4) μ_B` against the `g = 1` Compton ring `(1 / 2) μ_B`, and formalizes separate sign,
   leading `g ≈ 2`, and anomaly `a_e` interval falsifiers (`|g - g_ref| = 2 |a_e - a_ref|`).
5. **`D8` (`T078`) gate contract, live `CanonV0836` audit, `UNRESOLVED` provenance (`T033`) & 7-component `SIDimension` (`T001`).**
-/

namespace SST

open Matrix MeasureTheory
open SST.FiniteCore
open scoped InnerProductSpace

noncomputable section

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem euclidCross_eq_thinTube_cross (u v : EulerSpace3) :
    euclidCross u v = ThinTube.cross u v := by
  apply WithLp.ofLp_injective 2
  funext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [euclidCross, Helicity.fromCoordinates, crossProduct,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]

/-! ### 1. Current-moment integral, origin-shift invariance & `T058` `g = 1` no-go vs. `g = 2(1 + a_e)` -/

/-- Bohr magneton `μ_B = e ħ / (2 m)`. -/
def bohrMagneton (e hbar m : ℝ) : ℝ :=
  e * hbar / (2 * m)

/-- Gyromagnetic ratio `γ_g = g Q / (2 M)` relating magnetic moment `μ = γ_g S` to spin `S`. -/
def gyromagneticRatio (g Q M : ℝ) : ℝ :=
  g * Q / (2 * M)

/-- Anomalous magnetic moment `a_e = (g - 2) / 2` (so `g = 2 (1 + a_e)`). -/
def magneticAnomaly (g : ℝ) : ℝ :=
  (g - 2) / 2

/-- Spin-½ magnetic dipole moment operator `μ_i = (g Q / (2 M)) S_i` on `ℂ²` (`T076`). -/
def electronMagneticMomentOp (g Q M hbar : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((gyromagneticRatio g Q M : ℝ) : ℂ) • spinOp hbar i

/-- Weak-field Zeeman interaction Hamiltonian `H_Z = -μ · B = -(g Q / (2 M)) (B · S)` on `ℂ²`
(`T073` + `T076`). -/
def zeemanHamiltonian (g Q M hbar : ℝ) (B : EulerSpace3) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(((gyromagneticRatio g Q M : ℝ) : ℂ) • spinProj hbar B)

/-- General `(p, q)` torus leading quadratic twist-anomaly coefficient `c₂(p, q) = q (1 - (q/p)²) / 4`
from `T055`'s `torusTwistAverageFour`. -/
def torusPQLeadingCoeff (p q : ℝ) : ℝ :=
  q * (1 - (q / p) ^ 2) / 4

/-- General `(p, q)` torus quartic twist-anomaly coefficient
`c₄(p, q) = 3 q (1 - 4 (q/p)² + (q/p)⁴) / 16` from `T055`'s `torusTwistAverageFour`. -/
def torusPQQuarticCoeff (p q : ℝ) : ℝ :=
  3 * q * (1 - 4 * (q / p) ^ 2 + (q / p) ^ 4) / 16

/-- **Origin-shift law, localized-current invariance & `C`-parity of `μ = ½ ∫ x × j dμ` (`T058` / `T071`):**
1. Shifting the reference origin by `x₀` changes `μ` by `-(1 / 2) (x₀ × ∫ j dμ)`;
2. Whenever the net current vanishes (`∫ j dμ = 0`), `magneticCurrentMoment μ j` is strictly
   independent of spatial origin `x₀`;
3. Reversing the current (`j ↦ -j`, `T071` `C`-parity) strictly negates the magnetic moment. -/
theorem magneticCurrentMoment_origin_shift_and_invariance {μ : Measure EulerSpace3}
    {j : EulerSpace3 → EulerSpace3}
    (hj : Integrable j μ)
    (hxj : Integrable (fun x => euclidCross x (j x)) μ) (x₀ : EulerSpace3) :
    (1 / 2 : ℝ) • ∫ x, euclidCross (x - x₀) (j x) ∂μ =
      magneticCurrentMoment μ j - (1 / 2 : ℝ) • euclidCross x₀ (∫ x, j x ∂μ) ∧
    ((∫ x, j x ∂μ) = 0 →
      (1 / 2 : ℝ) • ∫ x, euclidCross (x - x₀) (j x) ∂μ = magneticCurrentMoment μ j) ∧
    magneticCurrentMoment μ (fun x => -j x) = -magneticCurrentMoment μ j := by
  have hShift :
      (1 / 2 : ℝ) • ∫ x, euclidCross (x - x₀) (j x) ∂μ =
        magneticCurrentMoment μ j - (1 / 2 : ℝ) • euclidCross x₀ (∫ x, j x ∂μ) := by
    have hpt : (fun x => euclidCross (x - x₀) (j x)) =
        fun x => euclidCross x (j x) - crossCLM x₀ (j x) := by
      funext x
      rw [euclidCross_eq_thinTube_cross, euclidCross_eq_thinTube_cross]
      change crossCLM (x - x₀) (j x) = crossCLM x (j x) - crossCLM x₀ (j x)
      rw [map_sub]
      rfl
    have hx0j : Integrable (fun x => crossCLM x₀ (j x)) μ := (crossCLM x₀).integrable_comp hj
    have hcomm : ∫ x, crossCLM x₀ (j x) ∂μ = euclidCross x₀ (∫ x, j x ∂μ) := by
      rw [euclidCross_eq_thinTube_cross]
      exact (crossCLM x₀).integral_comp_comm hj
    rw [hpt, integral_sub hxj hx0j, hcomm, smul_sub]
    rfl
  refine ⟨hShift, ?_, ?_⟩
  · intro hZero
    rw [hShift, hZero, euclidCross_eq_thinTube_cross]
    have hc0 : ThinTube.cross x₀ (0 : EulerSpace3) = 0 := (crossCLM x₀).map_zero
    rw [hc0, smul_zero, sub_zero]
  · unfold magneticCurrentMoment currentCrossMoment
    have hpt : (fun x => euclidCross x (-j x)) = fun x => -euclidCross x (j x) := by
      funext x
      rw [euclidCross_eq_thinTube_cross, euclidCross_eq_thinTube_cross]
      exact (crossCLM x).map_neg (j x)
    rw [hpt, integral_neg, smul_neg]

/-- **Integration of `T058` proportional-current `g = 1` no-go with Story 16 `g = 2(1 + a_e)` split (`T058` / `T036`):**
1. Exact reparametrization `g = 2 (1 + magneticAnomaly g)` and `g - 1 = 1 + 2 magneticAnomaly g`;
2. Proportional classical current `j = (Q / M) • p` forces `g = 1` (`magneticAnomaly 1 = -1/2 ≠ 0`);
3. A nonproportional current realizes `g = 2 (1 + a_e)` iff its correction cross moment splits
   into the leading Dirac term `(Q / M) • L` plus the anomalous excess `(2 a_e Q / M) • L`;
4. On a certified `T036`/`T058` Ruban vorticity field `c`, the same exact split governs
   `rubanVorticityCurrentCorrection c κ`. -/
theorem t058_proportional_noGo_and_anomaly_split
    {μ : Measure EulerSpace3} {j p : EulerSpace3 → EulerSpace3}
    {M Q g a_e κ : ℝ} (hM : 0 < M) (hQ : Q ≠ 0) (hL : momentumAngularMoment μ p ≠ 0)
    (hj : Integrable (fun x => euclidCross x (j x)) μ)
    (hp : Integrable (fun x => euclidCross x (p x)) μ)
    (c : RubanFiniteCoreFieldCertificate)
    (hpVol : Integrable fun x => euclidCross x (p x)) :
    g = 2 * (1 + magneticAnomaly g) ∧
    magneticAnomaly 1 = -(1 / 2 : ℝ) ∧
    ((∀ᵐ x ∂μ, j x = (Q / M) • p x) →
      magneticCurrentMoment μ j = (gyromagneticRatio g Q M) • momentumAngularMoment μ p →
      g = 1 ∧ magneticAnomaly g = -(1 / 2 : ℝ)) ∧
    (magneticCurrentMoment μ j = (gyromagneticRatio (2 * (1 + a_e)) Q M) • momentumAngularMoment μ p ↔
      currentCrossMoment μ (fun x => j x - (Q / M) • p x) =
        (Q / M) • momentumAngularMoment μ p + (2 * a_e * (Q / M)) • momentumAngularMoment μ p) ∧
    (magneticCurrentMoment volume
        (fun x => (Q / M) • p x + rubanVorticityCurrentCorrection c κ x) =
        (gyromagneticRatio (2 * (1 + a_e)) Q M) • momentumAngularMoment volume p ↔
      currentCrossMoment volume (rubanVorticityCurrentCorrection c κ) =
        ((Q / M) * (1 + 2 * a_e)) • momentumAngularMoment volume p) := by
  refine ⟨by unfold magneticAnomaly; ring, by unfold magneticAnomaly; norm_num, ?_, ?_, ?_⟩
  · intro hProp hRel
    have hg1 : g = 1 := proportional_current_moment_g_eq_one hM hQ hL hProp hRel
    exact ⟨hg1, by rw [hg1]; unfold magneticAnomaly; norm_num⟩
  · unfold gyromagneticRatio
    rw [currentCorrectionMoment_criterion hM hj hp, ← add_smul]
    have hCoeff : Q / M * (2 * (1 + a_e) - 1) = Q / M + 2 * a_e * (Q / M) := by ring
    rw [hCoeff]
  · unfold gyromagneticRatio
    rw [rubanVorticityCurrentCorrection_criterion c κ hM hpVol]
    have hCoeff : 2 * (1 + a_e) - 1 = 1 + 2 * a_e := by ring
    rw [hCoeff]

/-! ### 2. Weak external test-field Zeeman response, Bohr magneton & Larmor precession (`T076`/`T073`/`T069`/`T081`) -/

/-- **Weak-field Zeeman Hamiltonian spectrum, Bohr magneton & electron sign orientation (`T076` / `T073`):**
1. `H_Z = zeemanHamiltonian g Q M hbar B` is Hermitian and squares to `((γ_g (ħ / 2) ‖B‖)²) • 1`;
2. Every eigenvalue `E` of `H_Z` satisfies `E = ±(γ_g (ħ / 2) ‖B‖)`, giving Zeeman splitting
   `2 |γ_g (ħ / 2) ‖B‖| = |g| μ_B ‖B‖` for `|Q| = e`, `M = m > 0`, `hbar > 0`;
3. Along `B = B_z e_z`, `spinUp` has energy `-γ_g (ħ / 2) B_z` and `spinDown` has energy
   `+γ_g (ħ / 2) B_z`; for an electron (`Q = -e < 0`, `g > 0`, `M > 0`, `hbar > 0`, `B_z > 0`),
   `E_down < E_up` (`μ_e = -g (e / (2 M)) S`). -/
theorem zeemanHamiltonian_spectrum_and_bohr_magneton
    (g Q M hbar Bz : ℝ) (B : EulerSpace3) :
    let γ := gyromagneticRatio g Q M
    let HZ := zeemanHamiltonian g Q M hbar B
    let HZz := zeemanHamiltonian g Q M hbar (vec3 0 0 Bz)
    HZᴴ = HZ ∧
    HZ * HZ = (((γ * (hbar / 2) * ‖B‖) ^ 2 : ℝ) : ℂ) • 1 ∧
    (∀ (E : ℂ) (ψ : Fin 2 → ℂ), ψ ≠ 0 → HZ *ᵥ ψ = E • ψ →
      E = ((γ * (hbar / 2) * ‖B‖ : ℝ) : ℂ) ∨ E = -((γ * (hbar / 2) * ‖B‖ : ℝ) : ℂ)) ∧
    (0 < M → 0 < hbar →
      2 * |gyromagneticRatio g Q M * (hbar / 2) * ‖B‖| =
        |g| * bohrMagneton |Q| hbar M * ‖B‖) ∧
    HZz *ᵥ spinUp = ((-(γ * (hbar / 2) * Bz) : ℝ) : ℂ) • spinUp ∧
    HZz *ᵥ spinDown = ((γ * (hbar / 2) * Bz : ℝ) : ℂ) • spinDown ∧
    (0 < g → Q < 0 → 0 < M → 0 < hbar → 0 < Bz →
      γ * (hbar / 2) * Bz < -(γ * (hbar / 2) * Bz)) := by
  dsimp only
  have hNormSq : B.ofLp 0 ^ 2 + B.ofLp 1 ^ 2 + B.ofLp 2 ^ 2 = ‖B‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have heZ : ‖vec3 0 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hSq :
      zeemanHamiltonian g Q M hbar B * zeemanHamiltonian g Q M hbar B =
        (((gyromagneticRatio g Q M * (hbar / 2) * ‖B‖) ^ 2 : ℝ) : ℂ) • 1 := by
    unfold zeemanHamiltonian spinProj
    rw [neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, smul_smul,
      (spinorToSU2_adjoint_matches_T075_spinorToSO3 spinorOne B.ofLp heZ).1, hNormSq, smul_smul]
    congr 1
    push_cast
    ring
  refine ⟨?_, hSq, ?_, ?_, ?_, ?_, ?_⟩
  · unfold zeemanHamiltonian spinProj
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    congr 3
    ext i j
    rw [Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliVec])
  · intro E ψ hψNe hEig
    have h2 : (zeemanHamiltonian g Q M hbar B * zeemanHamiltonian g Q M hbar B) *ᵥ ψ =
        (E ^ 2) • ψ := by
      rw [← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, hEig, smul_smul, sq]
    rw [hSq, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    have hSub : (E ^ 2 - (((gyromagneticRatio g Q M * (hbar / 2) * ‖B‖) ^ 2 : ℝ) : ℂ)) • ψ = 0 := by
      rw [sub_smul, h2, sub_self]
    have hESq : E ^ 2 = (((gyromagneticRatio g Q M * (hbar / 2) * ‖B‖) ^ 2 : ℝ) : ℂ) := by
      rcases smul_eq_zero.mp hSub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact (hψNe h0).elim
    have hProd :
        (E - ((gyromagneticRatio g Q M * (hbar / 2) * ‖B‖ : ℝ) : ℂ)) *
          (E + ((gyromagneticRatio g Q M * (hbar / 2) * ‖B‖ : ℝ) : ℂ)) = 0 := by
      have : E ^ 2 - (((gyromagneticRatio g Q M * (hbar / 2) * ‖B‖ : ℝ) : ℂ)) ^ 2 = 0 := by
        rw [hESq]; push_cast; ring
      linear_combination this
    rcases mul_eq_zero.mp hProd with hpos | hneg
    · exact Or.inl (sub_eq_zero.mp hpos)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hneg)
  · intro hM hh
    unfold gyromagneticRatio bohrMagneton
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_div,
      abs_of_pos hM, abs_of_pos hh,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (norm_nonneg B)]
    field_simp [hM.ne']
  · unfold zeemanHamiltonian spinProj
    rw [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliVec, spinUp] <;> ring)
  · unfold zeemanHamiltonian spinProj
    rw [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;>
      (apply Complex.ext <;> simp [pauliVec, spinDown] <;> ring)
  · intro hg hQ hM hh hBz
    unfold gyromagneticRatio
    have hγNeg : g * Q / (2 * M) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg hQ) (by positivity)
    have hProdNeg : g * Q / (2 * M) * (hbar / 2) * Bz < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hγNeg (by positivity)) hBz
    linarith

/-- **Heisenberg Larmor precession, classical dipole torque & `T081` spatial covariance (`T076` / `T073` / `T069` / `T075` / `T081`):**
1. `[S_i, H_Z] = -i ħ γ_g (B × S)_i` and `[spinCasimir hbar, H_Z] = 0`;
2. Classical dipole torque `τ = μ × B` (`ThinTube.cross`) is orthogonal to both `μ` and `B`, and
   classical dipole energy `-⟪μ, B⟫` lies in `[-‖μ‖ ‖B‖, +‖μ‖ ‖B‖]`;
3. For every unit spinor `spinorNormSq q = 1`, `U(q) H_Z(B) U(q)ᴴ = H_Z(R(q) B)` while `R(q)`
   embeds into `T081`'s `Relativity.PreservesMinkowski` and preserves `Relativity.IsNull`. -/
theorem magneticMoment_larmor_precession_torque_and_T081
    (g Q M hbar : ℝ) (μVec B : EulerSpace3) {q : Fin 4 → ℝ} (hq : spinorNormSq q = 1) :
    let γ := gyromagneticRatio g Q M
    let HZ := zeemanHamiltonian g Q M hbar B
    let R := spinorToSO3 q
    let L : Relativity.MinkowskiSpace → Relativity.MinkowskiSpace := fun v =>
      ![v 0,
        R 0 0 * v 1 + R 0 1 * v 2 + R 0 2 * v 3,
        R 1 0 * v 1 + R 1 1 * v 2 + R 1 2 * v 3,
        R 2 0 * v 1 + R 2 1 * v 2 + R 2 2 * v 3]
    spinOp hbar 0 * HZ - HZ * spinOp hbar 0 =
      (-(Complex.I * (hbar : ℂ) * (γ : ℂ))) •
        ((B 1 : ℂ) • spinOp hbar 2 - (B 2 : ℂ) • spinOp hbar 1) ∧
    spinOp hbar 1 * HZ - HZ * spinOp hbar 1 =
      (-(Complex.I * (hbar : ℂ) * (γ : ℂ))) •
        ((B 2 : ℂ) • spinOp hbar 0 - (B 0 : ℂ) • spinOp hbar 2) ∧
    spinOp hbar 2 * HZ - HZ * spinOp hbar 2 =
      (-(Complex.I * (hbar : ℂ) * (γ : ℂ))) •
        ((B 0 : ℂ) • spinOp hbar 1 - (B 1 : ℂ) • spinOp hbar 0) ∧
    spinCasimir hbar * HZ = HZ * spinCasimir hbar ∧
    ⟪μVec, ThinTube.cross μVec B⟫_ℝ = 0 ∧
    ⟪B, ThinTube.cross μVec B⟫_ℝ = 0 ∧
    -(‖μVec‖ * ‖B‖) ≤ -⟪μVec, B⟫_ℝ ∧ -⟪μVec, B⟫_ℝ ≤ ‖μVec‖ * ‖B‖ ∧
    spinorToSU2 q * HZ * (spinorToSU2 q)ᴴ =
      zeemanHamiltonian g Q M hbar (WithLp.toLp 2 (R.mulVec B.ofLp)) ∧
    Relativity.PreservesMinkowski L ∧
    (∀ v, Relativity.IsNull v → Relativity.IsNull (L v)) := by
  dsimp only
  have hLarm := spinHalf_larmor_precession_and_T081_spatial_covariance hbar B μVec hq
  dsimp only at hLarm
  have hCS : |⟪μVec, B⟫_ℝ| ≤ ‖μVec‖ * ‖B‖ := abs_real_inner_le_norm μVec B
  have hCS' := abs_le.mp hCS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by linarith [hCS'.2], by linarith [hCS'.1], ?_,
    hLarm.2.2.2.2.2.2.2.1, hLarm.2.2.2.2.2.2.2.2⟩
  · unfold zeemanHamiltonian
    rw [mul_neg, neg_mul, sub_neg_eq_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg,
      ← smul_add, neg_add_eq_sub, ← neg_sub, hLarm.1, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring
  · unfold zeemanHamiltonian
    rw [mul_neg, neg_mul, sub_neg_eq_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg,
      ← smul_add, neg_add_eq_sub, ← neg_sub, hLarm.2.1, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring
  · unfold zeemanHamiltonian
    rw [mul_neg, neg_mul, sub_neg_eq_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg,
      ← smul_add, neg_add_eq_sub, ← neg_sub, hLarm.2.2.1, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring
  · unfold zeemanHamiltonian
    rw [mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, hLarm.2.2.2.1]
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]
    ring
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]
    ring
  · unfold zeemanHamiltonian
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      hLarm.2.2.2.2.2.2.1]

/-! ### 3. Back-mapping to `T059`, `T055`, `T036` & `T074` (conditional anomaly diagnostics & universal `T(p, 2)` exclusion) -/

/-- **Conditional `T059` anomaly expansion, QED 2-loop discrepancy & `T074` non-uniqueness (`T059` / `T055` / `T074`):**
1. Under the conditional leading hypothesis `b² = (9 / 5) x`, `T059`'s `torus32GeometricAnomaly b`
   equals `x / 2 - (141 / 200) x²` up to `T055`'s explicit sixth-order remainder;
2. The second-order coefficient `-141 / 200 = -0.705` differs from the supplied QED 2-loop
   benchmark `-328478965579 / 1000000000000` by strictly more than `37 / 100` (ruling out exact
   2-loop QED agreement under pure quadratic scaling);
3. For every `x ∈ (0, 5 / 9)`, `b = √(9 x / 5)` matches `x / 2` at leading order independently of
   whether `x = α / π` (`T074`), so `T059` diagnostics alone cannot derive `a_e` or `α`. -/
theorem t059_conditional_anomaly_and_qed_discrepancy {β b x : ℝ}
    (hβ : β < 1) (hb : |b| ≤ β) (hLeading : b ^ 2 = 9 / 5 * x)
    {xAny : ℝ} (hxPos : 0 < xAny) (hxLt : xAny < 5 / 9) :
    |torus32GeometricAnomaly b - (x / 2 - 141 / 200 * x ^ 2)| ≤
      torusTwistRemainderConstant (2 / 3) β * (9 / 5 * x) ^ 3 ∧
    (-141 / 200 : ℝ) < -328478965579 / 1000000000000 ∧
    (37 / 100 : ℝ) < |(-141 / 200 : ℝ) - (-328478965579 / 1000000000000)| ∧
    ∃ bAny : ℝ, 0 < bAny ∧ bAny < 1 ∧ 5 / 18 * bAny ^ 2 = xAny / 2 := by
  have hT74 := torus32_geometric_anomaly_not_alpha_forced hxPos hxLt
  refine ⟨torus32GeometricAnomaly_conditional_coefficients hβ hb hLeading,
    torus32_conditional_coefficient_discrepancy, by norm_num,
    Real.sqrt (9 / 5 * xAny), hT74.1, hT74.2.1, by rw [hT74.2.2.1]; ring⟩

/-- **General `(p, q)` torus twist-anomaly coefficients, `T(2, 3)` sign obstruction & universal `T(p, 2)` QED exclusion (`T055` / `T036` / `T059`):**
1. `T055`'s `torusTwistAverageFour (q / p) b` expands as `q / 2 * (torusTwistAverageFour (q / p) b - 1) = c₂(p, q) b² + c₄(p, q) b⁴`
   matching `T(3, 2)` (`c₂ = 5 / 18`, `c₄ = -47 / 216`);
2. On the Ruban `T036` winding `T(2, 3)`, `c₂(2, 3) = -15 / 16 < 0` (opposite sign to `+α / (2π) > 0`);
3. **Universal `T(p, 2)` exclusion:** for every positive integer `p : ℕ` (`0 < p`), no `T(p, 2)`
   winding under pure quadratic scaling can simultaneously satisfy `c₂(p, 2) > 0` and land its
   scale-free second-order ratio `c₄(p, 2) / (4 c₂(p, 2)²)` inside the QED window
   `[-328479 / 1000000, -328478 / 1000000]`. -/
theorem torus_pq_anomaly_coefficients_and_Tp2_exclusion (p q b : ℝ) (pNat : ℕ) (hp : 0 < pNat) :
    (q * (torusTwistAverageFour (q / p) b - 1) / 2 =
      torusPQLeadingCoeff p q * b ^ 2 + torusPQQuarticCoeff p q * b ^ 4) ∧
    (torusPQLeadingCoeff 3 2 = 5 / 18 ∧ torusPQQuarticCoeff 3 2 = -(47 / 216)) ∧
    (torusPQLeadingCoeff 2 3 = -(15 / 16) ∧ torusPQLeadingCoeff 2 3 < 0) ∧
    ¬ (0 < torusPQLeadingCoeff (pNat : ℝ) 2 ∧
        -(328479 / 1000000 : ℝ) ≤
          torusPQQuarticCoeff (pNat : ℝ) 2 / (4 * torusPQLeadingCoeff (pNat : ℝ) 2 ^ 2) ∧
        torusPQQuarticCoeff (pNat : ℝ) 2 / (4 * torusPQLeadingCoeff (pNat : ℝ) 2 ^ 2) ≤
          -(328478 / 1000000 : ℝ)) := by
  refine ⟨?_, ⟨by unfold torusPQLeadingCoeff; norm_num, by unfold torusPQQuarticCoeff; norm_num⟩,
    ⟨by unfold torusPQLeadingCoeff; norm_num, by unfold torusPQLeadingCoeff; norm_num⟩, ?_⟩
  · unfold torusTwistAverageFour torusPQLeadingCoeff torusPQQuarticCoeff
    ring
  · rintro ⟨hc2Pos, hLo, hHi⟩
    rcases (show pNat = 1 ∨ pNat = 2 ∨ pNat = 3 ∨ 4 ≤ pNat by omega) with rfl | rfl | rfl | hp4
    · unfold torusPQLeadingCoeff at hc2Pos; norm_num at hc2Pos
    · unfold torusPQLeadingCoeff at hc2Pos; norm_num at hc2Pos
    · unfold torusPQLeadingCoeff torusPQQuarticCoeff at hLo; norm_num at hLo
    · have hpR : (4 : ℝ) ≤ (pNat : ℝ) := by exact_mod_cast hp4
      have hkPos : 0 < (2 : ℝ) / (pNat : ℝ) := by positivity
      have hkLe : (2 : ℝ) / (pNat : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (pNat : ℝ))]
        linarith
      have hk2Le : ((2 : ℝ) / (pNat : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith
      have hQuartPos : 0 < torusPQQuarticCoeff (pNat : ℝ) 2 := by
        unfold torusPQQuarticCoeff
        have hPoly : 0 < 1 - 4 * ((2 : ℝ) / (pNat : ℝ)) ^ 2 + ((2 : ℝ) / (pNat : ℝ)) ^ 4 := by
          have hk4 : 0 < ((2 : ℝ) / (pNat : ℝ)) ^ 4 := pow_pos hkPos 4
          linarith
        linarith
      have hRatioPos :
          0 < torusPQQuarticCoeff (pNat : ℝ) 2 / (4 * torusPQLeadingCoeff (pNat : ℝ) 2 ^ 2) :=
        div_pos hQuartPos (by positivity)
      linarith

/-! ### 4. Inertia/flux bridge (`T069`/`T070`/`T073`), anti-circularity (`T007`/`T074`) & Story 16 falsifiers -/

/-- **Inertia–energy `K`-scaling (`T069`/`T070`), `T073` flux-quantum bridge & Story 16 anti-circularity (`T007`/`T074`):**
1. Under `M_I = K (E₀ / c²)`, `bohrMagneton e hbar M_I = bohrMagneton e hbar (E₀ / c²) / K`
   (a `K = 2` inertial-mass error halves `μ_B`);
2. `bohrMagneton e hbar m_e = hbar / (2 * (m_e / e))`, directly linking `T073`'s `m_e / e` ratio;
3. **Anti-circularity guard:** fitting `g_fit = 2 M μ_target / (e (ħ / 2))` returns `μ_target`
   tautologically for every `μ_target` (forbidding fitted `μ_e` as a prediction);
4. Canon's calibrated ring moment `(1 / 2) e v_* r_c` at `v_* = α c / 2`, `r_c = α ħ / (2 m_e c)`
   equals `(α² / 4) μ_B`, whereas the Compton ring `(1 / 2) e c (ħ / (2 m_e c)) = (1 / 2) μ_B`
   is the classical `g = 1` tautology canceling `c`. -/
theorem magneticMoment_mass_inertia_and_calibrated_circularity
    {e hbar m_e E₀ c K α μ_target : ℝ}
    (he : e ≠ 0) (hh : hbar ≠ 0) (hm : m_e ≠ 0) (hE : E₀ ≠ 0) (hc : c ≠ 0) (hK : K ≠ 0) :
    bohrMagneton e hbar (K * (E₀ / c ^ 2)) = bohrMagneton e hbar (E₀ / c ^ 2) / K ∧
    bohrMagneton e hbar m_e = hbar / (2 * (m_e / e)) ∧
    (let g_fit := 2 * m_e * μ_target / (e * (hbar / 2))
     gyromagneticRatio g_fit e m_e * (hbar / 2) = μ_target) ∧
    (let v_star := α * c / 2
     let r_c := α * hbar / (2 * m_e * c)
     (1 / 2 : ℝ) * e * v_star * r_c = (α ^ 2 / 4) * bohrMagneton e hbar m_e) ∧
    ((1 / 2 : ℝ) * e * c * (hbar / (2 * m_e * c)) = (1 / 2 : ℝ) * bohrMagneton e hbar m_e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold bohrMagneton
    field_simp [hE, hc, hK]
  · unfold bohrMagneton
    field_simp [he, hm]
  · dsimp only
    unfold gyromagneticRatio
    field_simp [he, hh, hm]
  · dsimp only
    unfold bohrMagneton
    field_simp [hm, hc]
    ring
  · unfold bohrMagneton
    field_simp [hm, hc]

/-- **Story 16 separate sign, leading `g ≈ 2` and anomaly `a_e = (g - 2) / 2` comparison falsifiers:**
1. Exact linear sensitivity `|g - g_ref| = 2 |magneticAnomaly g - magneticAnomaly g_ref|`;
2. Opposite signs (`g * g_ref ≤ 0`, `g_ref ≠ 0`) falsify sign agreement (`g ≠ g_ref`);
3. Disjoint `g`-interval or `a_e`-interval falsifies agreement against comparison-only reference
   values without importing `g_ref` or `a_ref` into the prediction. -/
theorem magneticMoment_separate_g_and_anomaly_falsifiers
    (g g_ref g_lo g_hi a_lo a_hi a_ref : ℝ) :
    |g - g_ref| = 2 * |magneticAnomaly g - magneticAnomaly g_ref| ∧
    (g * g_ref ≤ 0 → g_ref ≠ 0 → g ≠ g_ref) ∧
    (g_hi < g_ref ∨ g_ref < g_lo → ¬ (g_lo ≤ g_ref ∧ g_ref ≤ g_hi)) ∧
    (a_hi < a_ref ∨ a_ref < a_lo → ¬ (a_lo ≤ a_ref ∧ a_ref ≤ a_hi)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold magneticAnomaly
    have hEq : g - g_ref = 2 * ((g - 2) / 2 - (g_ref - 2) / 2) := by ring
    rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · intro hProd hNe hEq
    rw [hEq] at hProd
    have hPos : 0 < g_ref * g_ref := mul_self_pos.mpr hNe
    linarith
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith

/-! ### 5. `D8` (`T078`) gate contract, live `CanonV0836` audit, provenance (`T033`) & `T001` SI dimensions -/

/-- RC9 Story 16 `BLOCKED → OPEN` gate contract for `D8` / `T078` (`ElectronMagneticMoment`):
requires `D5` rest energy, `D6` spin-½/exchange, `D7` EM charge/field readiness, a physical
current-moment integral with nonproportional `T058` correction, separate sign / `g ≈ 2` / `a_e`
tests, explicit absence of fitted `μ_e` or `T059`/`T060` promotion, and positive `(M, hbar)`. -/
def d8MagneticMomentGateOpen
    (d5RestEnergyReady d6SpinReady d7EmChargeReady
      hasPhysicalCurrentIntegral hasSeparateGAndAnomalyTests
      noFittedMuOrT059T060Promotion : Bool)
    (M hbar : ℝ) : Prop :=
  d5RestEnergyReady = true ∧
  d6SpinReady = true ∧
  d7EmChargeReady = true ∧
  hasPhysicalCurrentIntegral = true ∧
  hasSeparateGAndAnomalyTests = true ∧
  noFittedMuOrT059T060Promotion = true ∧
  0 < M ∧
  0 < hbar

/-- **RC9 Story 16 `BLOCKED` falsifier for `D8` / `T078`:**
Missing any single prerequisite keeps `d8MagneticMomentGateOpen` closed. -/
theorem d8MagneticMomentGate_blocked_if_any_prerequisite_missing
    (d5RestEnergyReady d6SpinReady d7EmChargeReady
      hasPhysicalCurrentIntegral hasSeparateGAndAnomalyTests
      noFittedMuOrT059T060Promotion : Bool)
    (M hbar : ℝ) :
    (d5RestEnergyReady = false ∨
      d6SpinReady = false ∨
      d7EmChargeReady = false ∨
      hasPhysicalCurrentIntegral = false ∨
      hasSeparateGAndAnomalyTests = false ∨
      noFittedMuOrT059T060Promotion = false ∨
      M ≤ 0 ∨
      hbar ≤ 0) →
    ¬ d8MagneticMomentGateOpen d5RestEnergyReady d6SpinReady d7EmChargeReady
        hasPhysicalCurrentIntegral hasSeparateGAndAnomalyTests
        noFittedMuOrT059T060Promotion M hbar := by
  rintro (h | h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2]

/-- Live `T001` `CanonV0836` provenance audit for magnetic-moment and EM-bridge inputs:
confirms `.electronMassToCharge` and `.qedField` are `.canonCalibrated`, `.fluxQuantum` is
`.canonDefinition`, `.elementaryCharge` is `.exactSI`, `.reducedPlanck` is
`.conventionalDefinition`, and `.electronMass` is `.externalMeasurement` (none supplies an
independent physical derivation of `μ_e`). -/
theorem canon_magneticMoment_inventory_provenance_audit :
    (CanonV0836.entry .electronMassToCharge).origin = .canonCalibrated ∧
    (CanonV0836.entry .qedField).origin = .canonCalibrated ∧
    (CanonV0836.entry .fluxQuantum).origin = .canonDefinition ∧
    (CanonV0836.entry .elementaryCharge).origin = .exactSI ∧
    (CanonV0836.entry .reducedPlanck).origin = .conventionalDefinition ∧
    (CanonV0836.entry .electronMass).origin = .externalMeasurement := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Formal provenance guard (`D0` / `D8` / `T033` / `T078`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem electronMagneticMoment_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for `ElectronMagneticMoment` (`T001` `SIDimension`):**
Verifies magnetic moment `[μ] = I L² = [0,2,0,1,0,0,0]`, current-moment integral
`[x × j d³x] = [μ]` (`T058`/`T071`), Bohr magneton `[e ħ / m_e] = [μ]` (`CanonV0836`), Zeeman
energy `[μ · B] = M L² T⁻²` (`T073` / `CanonV0836.entry .qedField`), Larmor frequency
`[(e / m_e) B] = T⁻¹`, and dimensionless `g` / `a_e`. -/
theorem electronMagneticMoment_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let I := si 0 0 0 1
    let muDim := I * L ^ (2 : ℕ)
    let jDim := I / L ^ (2 : ℕ)
    let energy := M * L ^ (2 : ℕ) / T ^ (2 : ℕ)
    let eDim := (CanonV0836.entry .elementaryCharge).dimension
    let hbarDim := (CanonV0836.entry .reducedPlanck).dimension
    let mDim := (CanonV0836.entry .electronMass).dimension
    let bDim := (CanonV0836.entry .qedField).dimension
    L * jDim * L ^ (3 : ℕ) = muDim ∧
    eDim * hbarDim / mDim = muDim ∧
    muDim * bDim = energy ∧
    (eDim / mDim) * bDim = si 0 0 (-1) 0 ∧
    muDim / muDim = si 0 0 0 0 := by
  decide

end

end SST
