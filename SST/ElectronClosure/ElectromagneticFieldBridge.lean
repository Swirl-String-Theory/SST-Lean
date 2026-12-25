import SST.ElectronClosure.CoulombInteraction

/-!
# SST_T073: Electromagnetic field bridge (`D7` / `D3` / `L11`), Maxwell–Poynting balance, Lorentz covariance, vortex–EM map & `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 14 (`T073` / `D7`:
`ElectromagneticFieldBridge`, requiring `D3` and `T071`) and Story 18 (`L11` conditional
`electromagnetic_bridge`) contracts while linking directly back to eighteen registered earlier
`SST_T0xx` theorem families (`T001`, `T004`, `T006`, `T009–T010`, `T015`, `T017`, `T026`, `T029`,
`T033`, `T037`, `T045`, `T049`, `T058`, `T066`, `T068–T072`, `T081`). No independent physical
derivation of Maxwell electrodynamics, `c`, `Z₀`, `e`, or `α`, Workbench numerical execution (`G8`),
or physical EM closure is claimed:

1. **3D continuum Maxwell equations, charge continuity & Poynting balance (`T010` / `T017` / `T049` / `T071` / `T072`).**
   Formalizes all four continuum Maxwell equations (`MaxwellFieldsOn`), proves that Ampère–Maxwell
   + Gauss imply `T071`'s local charge continuity `∂t ρ_q + ∇·j = 0` (`maxwell_implies_chargeContinuity`),
   proves the local 3D Poynting energy balance `∂t u_EM + ∇·S = -j·E`
   (`maxwell_poynting_local_energy_balance`) and integral box EM energy conservation
   (`maxwell_poynting_box_energy_conservation`), and proves potential representation
   (`B = ∇ × A`, `E = -∇φ - ∂t A`), magnetic zero box flux (`T049`), and full electrodynamic gauge
   invariance (`φ' = φ - ∂t χ`, `A' = A + ∇χ`, generalizing `T026`).
2. **Causal propagation `c = 1 / √(ε₀ μ₀)`, vacuum impedance `Z₀`, Poynting speed ceiling & `T081` Lorentz covariance (`D3` / `T004` / `T068` / `T081`).**
   Proves wave speed `c = (√(ε₀ μ₀))⁻¹`, impedance `Z₀ = √(μ₀ / ε₀) = μ₀ c = (ε₀ c)⁻¹`, plane-wave
   equipartition, the causal energy-transport ceiling `‖S‖ / c ≤ u_EM` (`em_poynting_and_field_momentum_density`),
   null 4-wavevector invariance under `T081` Minkowski maps (`em_wave_null_dispersion_and_D3_bridge`),
   and exact `T081` electromagnetic Lorentz boosts (`emLorentzBoostE`, `emLorentzBoostB`) preserving
   both Lorentz invariants `‖E‖² - c² ‖B‖²` and `⟪E, B⟫` with exact inverse boost `-β`.
3. **Conditional `L11` vortex–EM correspondence, Lorentz force & Canon `m_e / e` / `Φ₀` / `B_QED` bridge (`T009` / `T010` / `T015` / `T029` / `T058` / `T066` / `T068`–`T071`).**
   Proves the kinematic hydrodynamic–EM analogy (`B_eff = κ_B ω` obeys `div B_eff = 0` and Faraday's
   law under Lamb-form rotational Euler) alongside the Galilean/superluminal `T068` obstruction
   proving why classical Euler cannot reproduce full causal Maxwell dynamics without `D3`; proves
   Lorentz-force magnetic zero-work and `E × B` drift cancellation; exposes Canon's `B = (m_e / e) ω`
   bridge to `Φ₀ = h / (2 e)` (`T029`/`T066`) and `B_QED` (`T001`), plus `T058`/`T069`/`T070`
   gyromagnetic bridge coupling.
4. **Anti-circularity of `ε₀ μ₀ c² = 1` & `Z₀ = 2 α R_K`, `D7` (`T073`) gate contract, wave-speed falsifier, live `CanonV0836` audit & 7-component `SIDimension` (`T001` / `T033`).**
-/

namespace SST

open MeasureTheory Set
open SST.FiniteCore
open SST.FiniteCore.TwistClosure
open scoped InnerProductSpace Topology

noncomputable section

/-! ### Private 3D spacetime vector-calculus helpers -/

private theorem partial_add_at (d : Helicity.SpaceTime) {f g : Helicity.ScalarField}
    {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    Helicity.directional d (f + g) q =
      Helicity.directional d f q + Helicity.directional d g q := by
  unfold Helicity.directional
  rw [fderiv_add hf hg, add_apply]

private theorem partial_sub_at (d : Helicity.SpaceTime) {f g : Helicity.ScalarField}
    {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    Helicity.directional d (f - g) q =
      Helicity.directional d f q - Helicity.directional d g q := by
  unfold Helicity.directional
  rw [fderiv_sub hf hg, sub_apply]

private theorem partial_mul_at (d : Helicity.SpaceTime) {f g : Helicity.ScalarField}
    {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    Helicity.directional d (f * g) q =
      Helicity.directional d f q * g q + f q * Helicity.directional d g q := by
  unfold Helicity.directional
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem partial_const_mul_at (d : Helicity.SpaceTime) (a : ℝ)
    {f : Helicity.ScalarField} {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) :
    Helicity.directional d (fun x => a * f x) q = a * Helicity.directional d f q := by
  unfold Helicity.directional
  rw [fderiv_const_mul hf, smul_apply, smul_eq_mul]

private theorem partial_neg_at (d : Helicity.SpaceTime) (f : Helicity.ScalarField)
    (q : Helicity.SpaceTime) :
    Helicity.directional d (-f) q = -Helicity.directional d f q := by
  unfold Helicity.directional
  rw [fderiv_neg, neg_apply]

private theorem partial_commute_at {f : Helicity.ScalarField} {q : Helicity.SpaceTime}
    (hf : ContDiffAt ℝ 2 f q) (d e : Helicity.SpaceTime) :
    Helicity.directional d (Helicity.directional e f) q =
      Helicity.directional e (Helicity.directional d f) q := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (v : Helicity.SpaceTime) :
      HasFDerivAt (Helicity.directional v f) ((fderiv ℝ (fderiv ℝ f) q).flip v) q := by
    change HasFDerivAt (fun y => (fderiv ℝ f y) v) _ q
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  change fderiv ℝ (Helicity.directional e f) q d = fderiv ℝ (Helicity.directional d f) q e
  rw [(hp e).fderiv, (hp d).fderiv]
  exact hf.isSymmSndFDerivAt (by simp) d e

private theorem partial_contDiffAt {f : Helicity.ScalarField} {q : Helicity.SpaceTime}
    (hf : ContDiffAt ℝ 2 f q) (d : Helicity.SpaceTime) :
    ContDiffAt ℝ 1 (Helicity.directional d f) q :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem div_cross_at {u v : Helicity.VectorField} {q : Helicity.SpaceTime}
    (hu : ∀ i, DifferentiableAt ℝ (u i) q) (hv : ∀ i, DifferentiableAt ℝ (v i) q) :
    Helicity.div (Helicity.cross u v) q =
      Helicity.dot v (Helicity.curl u) q - Helicity.dot u (Helicity.curl v) q := by
  have hm (i j : Fin 3) : DifferentiableAt ℝ (u i * v j) q := (hu i).mul (hv j)
  unfold Helicity.div Helicity.cross Helicity.dot Helicity.curl Helicity.spacePartial
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [partial_sub_at _ (hm 1 2) (hm 2 1), partial_sub_at _ (hm 2 0) (hm 0 2),
    partial_sub_at _ (hm 0 1) (hm 1 0),
    partial_mul_at _ (hu 1) (hv 2), partial_mul_at _ (hu 2) (hv 1),
    partial_mul_at _ (hu 2) (hv 0), partial_mul_at _ (hu 0) (hv 2),
    partial_mul_at _ (hu 0) (hv 1), partial_mul_at _ (hu 1) (hv 0)]
  ring

private theorem time_curl_at {u : Helicity.VectorField} {q : Helicity.SpaceTime}
    (hu : ∀ i, ContDiffAt ℝ 2 (u i) q) (i : Fin 3) :
    Helicity.timePartial (Helicity.curl u i) q =
      Helicity.curl (fun j => Helicity.timePartial (u j)) i q := by
  have hd (j k : Fin 3) : DifferentiableAt ℝ (Helicity.spacePartial j (u k)) q :=
    (partial_contDiffAt (hu k) _).differentiableAt one_ne_zero
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  unfold Helicity.curl Helicity.timePartial Helicity.spacePartial
  rcases hi with rfl | rfl | rfl
  · simp only [Matrix.cons_val_zero]
    rw [partial_sub_at _ (hd 1 2) (hd 2 1),
      partial_commute_at (hu 2) Helicity.timeDirection (Helicity.spaceDirection 1),
      partial_commute_at (hu 1) Helicity.timeDirection (Helicity.spaceDirection 2)]
    rfl
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [partial_sub_at _ (hd 2 0) (hd 0 2),
      partial_commute_at (hu 0) Helicity.timeDirection (Helicity.spaceDirection 2),
      partial_commute_at (hu 2) Helicity.timeDirection (Helicity.spaceDirection 0)]
    rfl
  · simp only [Matrix.cons_val]
    rw [partial_sub_at _ (hd 0 1) (hd 1 0),
      partial_commute_at (hu 1) Helicity.timeDirection (Helicity.spaceDirection 0),
      partial_commute_at (hu 0) Helicity.timeDirection (Helicity.spaceDirection 1)]
    rfl

private theorem dot_self_timePartial {u : Helicity.VectorField} {q : Helicity.SpaceTime}
    (hu : ∀ i, DifferentiableAt ℝ (u i) q) :
    Helicity.timePartial (Helicity.dot u u) q =
      2 * Helicity.dot u (fun i => Helicity.timePartial (u i)) q := by
  have hm (i : Fin 3) : DifferentiableAt ℝ (u i * u i) q := (hu i).mul (hu i)
  unfold Helicity.dot Helicity.timePartial
  rw [partial_add_at _ ((hm 0).add (hm 1)) (hm 2), partial_add_at _ (hm 0) (hm 1),
    partial_mul_at _ (hu 0) (hu 0), partial_mul_at _ (hu 1) (hu 1),
    partial_mul_at _ (hu 2) (hu 2)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private theorem contDiffAt_curl_vec {A : Helicity.VectorField} {q : Helicity.SpaceTime}
    (hA : ∀ i, ContDiffAt ℝ 2 (A i) q) (i : Fin 3) :
    ContDiffAt ℝ 1 (Helicity.curl A i) q := by
  fin_cases i
  · exact (partial_contDiffAt (hA 2) _).sub (partial_contDiffAt (hA 1) _)
  · exact (partial_contDiffAt (hA 0) _).sub (partial_contDiffAt (hA 2) _)
  · exact (partial_contDiffAt (hA 1) _).sub (partial_contDiffAt (hA 0) _)

/-! ### 1. 3D continuum Maxwell equations, charge continuity & Poynting energy balance -/

/-- Pointwise 3D continuum Maxwell equations on `times ×ˢ domain` with vacuum parameters
`(ε₀, μ₀)` and sources `(ρ_q, j)`. -/
def MaxwellFieldsOn (E B j : Helicity.VectorField) (ρ_q : Helicity.ScalarField)
    (eps0 mu0 : ℝ) (times : Set ℝ) (domain : Set EulerSpace3) : Prop :=
  ∀ q ∈ times ×ˢ domain,
    Helicity.div E q = ρ_q q / eps0 ∧
    Helicity.div B q = 0 ∧
    (∀ i, Helicity.curl E i q = -Helicity.timePartial (B i) q) ∧
    (∀ i, Helicity.curl B i q = mu0 * j i q + mu0 * eps0 * Helicity.timePartial (E i) q)

/-- Electromagnetic energy density `u_EM = (ε₀ / 2) ‖E‖² + (1 / (2 μ₀)) ‖B‖²`. -/
def emEnergyDensity (E B : Helicity.VectorField) (eps0 mu0 : ℝ) : Helicity.ScalarField :=
  fun q => (eps0 / 2) * Helicity.dot E E q + (1 / (2 * mu0)) * Helicity.dot B B q

/-- Electromagnetic Poynting energy flux `S = (1 / μ₀) (E × B)`. -/
def poyntingFlux (E B : Helicity.VectorField) (mu0 : ℝ) : Helicity.VectorField :=
  fun i q => (1 / mu0) * Helicity.cross E B i q

/-- **Maxwell equations imply `T071` local charge continuity `∂t ρ_q + ∇·j = 0`:**
Taking the divergence of Ampère–Maxwell (`div (curl B) = 0`), commuting spatial and time
derivatives on `C²` `E`, and substituting Gauss's law `div E = ρ_q / ε₀` yields
`ChargeContinuityOn ρ_q j times domain` identically for nonzero `ε₀, μ₀`. -/
theorem maxwell_implies_chargeContinuity {E B j : Helicity.VectorField}
    {ρ_q : Helicity.ScalarField} {eps0 mu0 : ℝ} {times : Set ℝ} {domain : Set EulerSpace3}
    (hTimes : IsOpen times) (hDomain : IsOpen domain)
    (heps : eps0 ≠ 0) (hmu : mu0 ≠ 0)
    (hE : ∀ q ∈ times ×ˢ domain, ∀ i, ContDiffAt ℝ 2 (E i) q)
    (hB : ∀ q ∈ times ×ˢ domain, ∀ i, ContDiffAt ℝ 2 (B i) q)
    (hj : ∀ q ∈ times ×ˢ domain, ∀ i, DifferentiableAt ℝ (j i) q)
    (hMax : MaxwellFieldsOn E B j ρ_q eps0 mu0 times domain) :
    ChargeContinuityOn ρ_q j times domain := by
  intro q hq
  have hNhd := (hTimes.prod hDomain).mem_nhds hq
  have hDivE_eq : Helicity.div E =ᶠ[𝓝 q] fun z => ρ_q z / eps0 :=
    Filter.Eventually.mono hNhd fun z hz => (hMax z hz).1
  have hAmp_eq (i : Fin 3) :
      Helicity.curl B i =ᶠ[𝓝 q] fun z => mu0 * j i z + mu0 * eps0 * Helicity.timePartial (E i) z :=
    Filter.Eventually.mono hNhd fun z hz => (hMax z hz).2.2.2 i
  have hSpaceAmp (i : Fin 3) :
      Helicity.spacePartial i (Helicity.curl B i) q =
        Helicity.spacePartial i
          (fun z => mu0 * j i z + mu0 * eps0 * Helicity.timePartial (E i) z) q := by
    unfold Helicity.spacePartial Helicity.directional
    exact congrArg (fun L : Helicity.SpaceTime →L[ℝ] ℝ => L (Helicity.spaceDirection i))
      (hAmp_eq i).fderiv_eq
  have hDivCurlZero : Helicity.div (Helicity.curl B) q = 0 := Helicity.div_curl (hB q hq)
  have hDiffTimeE (i : Fin 3) : DifferentiableAt ℝ (Helicity.timePartial (E i)) q :=
    (partial_contDiffAt (hE q hq i) _).differentiableAt one_ne_zero
  have hExp (i : Fin 3) :
      Helicity.spacePartial i (Helicity.curl B i) q =
        mu0 * Helicity.spacePartial i (j i) q +
          mu0 * eps0 * Helicity.timePartial (Helicity.spacePartial i (E i)) q := by
    rw [hSpaceAmp i]
    have hA : DifferentiableAt ℝ (fun z => mu0 * j i z) q := (hj q hq i).const_mul mu0
    have hB' : DifferentiableAt ℝ (fun z => mu0 * eps0 * Helicity.timePartial (E i) z) q :=
      (hDiffTimeE i).const_mul (mu0 * eps0)
    change Helicity.directional (Helicity.spaceDirection i)
      ((fun z => mu0 * j i z) + fun z => mu0 * eps0 * Helicity.timePartial (E i) z) q = _
    rw [partial_add_at _ hA hB', partial_const_mul_at _ mu0 (hj q hq i),
      partial_const_mul_at _ (mu0 * eps0) (hDiffTimeE i),
      partial_commute_at (hE q hq i) (Helicity.spaceDirection i) Helicity.timeDirection]
  have hSumZero :
      mu0 * Helicity.div j q +
        mu0 * eps0 * Helicity.timePartial (Helicity.div E) q = 0 := by
    have hDiffSpE (i : Fin 3) : DifferentiableAt ℝ (Helicity.spacePartial i (E i)) q :=
      (partial_contDiffAt (hE q hq i) _).differentiableAt one_ne_zero
    have hTimeDivE :
        Helicity.timePartial (Helicity.div E) q =
          Helicity.timePartial (Helicity.spacePartial 0 (E 0)) q +
            Helicity.timePartial (Helicity.spacePartial 1 (E 1)) q +
            Helicity.timePartial (Helicity.spacePartial 2 (E 2)) q := by
      unfold Helicity.div Helicity.timePartial
      rw [partial_add_at _ ((hDiffSpE 0).add (hDiffSpE 1)) (hDiffSpE 2),
        partial_add_at _ (hDiffSpE 0) (hDiffSpE 1)]
    have h0 := hExp 0
    have h1 := hExp 1
    have h2 := hExp 2
    rw [hTimeDivE]
    unfold Helicity.div at hDivCurlZero ⊢
    simp only [Pi.add_apply] at hDivCurlZero ⊢
    linarith
  have hTimeDivE_rho :
      Helicity.timePartial (Helicity.div E) q = Helicity.timePartial ρ_q q / eps0 := by
    have hEq1 : Helicity.timePartial (Helicity.div E) q =
        Helicity.timePartial (fun z => eps0⁻¹ * ρ_q z) q := by
      unfold Helicity.timePartial Helicity.directional
      have hDivE_eq' : Helicity.div E =ᶠ[𝓝 q] fun z => eps0⁻¹ * ρ_q z :=
        hDivE_eq.mono fun z hz => by dsimp only at hz ⊢; rw [hz, div_eq_inv_mul]
      exact congrArg (fun L : Helicity.SpaceTime →L[ℝ] ℝ => L Helicity.timeDirection)
        hDivE_eq'.fderiv_eq
    rw [hEq1]
    have hDiffDivE : DifferentiableAt ℝ (Helicity.div E) q := by
      have hDiffSpE (i : Fin 3) : DifferentiableAt ℝ (Helicity.spacePartial i (E i)) q :=
        (partial_contDiffAt (hE q hq i) _).differentiableAt one_ne_zero
      exact ((hDiffSpE 0).add (hDiffSpE 1)).add (hDiffSpE 2)
    have hDiffRho : DifferentiableAt ℝ ρ_q q := by
      have hRhoEq : ρ_q =ᶠ[𝓝 q] fun z => eps0 * Helicity.div E z :=
        hDivE_eq.mono fun z hz => by dsimp only at hz ⊢; rw [hz, mul_div_cancel₀ _ heps]
      exact (hDiffDivE.const_mul eps0).congr_of_eventuallyEq hRhoEq
    unfold Helicity.timePartial
    rw [partial_const_mul_at _ eps0⁻¹ hDiffRho, inv_mul_eq_div]
  rw [hTimeDivE_rho] at hSumZero
  have hFact : mu0 * (Helicity.timePartial ρ_q q + Helicity.div j q) = 0 := by
    have hCancel : mu0 * eps0 * (Helicity.timePartial ρ_q q / eps0) =
        mu0 * Helicity.timePartial ρ_q q := by
      field_simp [heps]
    linarith
  exact (mul_eq_zero.mp hFact).resolve_left hmu

/-- **Exact 3D local Poynting energy balance `∂t u_EM + ∇·S = -j·E` (`T017` Euler parallel):**
Under `MaxwellFieldsOn` with `C¹` `E, B` and `μ₀ ≠ 0`, electromagnetic energy density and
Poynting flux satisfy exact local conservation with Ohmic dissipation rate `-j · E`. -/
theorem maxwell_poynting_local_energy_balance {E B j : Helicity.VectorField}
    {ρ_q : Helicity.ScalarField} {eps0 mu0 : ℝ} {times : Set ℝ} {domain : Set EulerSpace3}
    {q : Helicity.SpaceTime} (hq : q ∈ times ×ˢ domain) (hmu : mu0 ≠ 0)
    (hE : ∀ i, DifferentiableAt ℝ (E i) q) (hB : ∀ i, DifferentiableAt ℝ (B i) q)
    (hMax : MaxwellFieldsOn E B j ρ_q eps0 mu0 times domain) :
    Helicity.timePartial (emEnergyDensity E B eps0 mu0) q +
      Helicity.div (poyntingFlux E B mu0) q = -Helicity.dot j E q := by
  have hDotE : DifferentiableAt ℝ (Helicity.dot E E) q :=
    (((hE 0).mul (hE 0)).add ((hE 1).mul (hE 1))).add ((hE 2).mul (hE 2))
  have hDotB : DifferentiableAt ℝ (Helicity.dot B B) q :=
    (((hB 0).mul (hB 0)).add ((hB 1).mul (hB 1))).add ((hB 2).mul (hB 2))
  have hCross (i : Fin 3) : DifferentiableAt ℝ (Helicity.cross E B i) q := by
    fin_cases i
    · exact ((hE 1).mul (hB 2)).sub ((hE 2).mul (hB 1))
    · exact ((hE 2).mul (hB 0)).sub ((hE 0).mul (hB 2))
    · exact ((hE 0).mul (hB 1)).sub ((hE 1).mul (hB 0))
  have hTimeU : Helicity.timePartial (emEnergyDensity E B eps0 mu0) q =
      eps0 * Helicity.dot E (fun i => Helicity.timePartial (E i)) q +
        (1 / mu0) * Helicity.dot B (fun i => Helicity.timePartial (B i)) q := by
    change Helicity.directional Helicity.timeDirection
      ((fun z => (eps0 / 2) * Helicity.dot E E z) +
        fun z => (1 / (2 * mu0)) * Helicity.dot B B z) q = _
    rw [partial_add_at _ (hDotE.const_mul _) (hDotB.const_mul _),
      partial_const_mul_at _ (eps0 / 2) hDotE,
      partial_const_mul_at _ (1 / (2 * mu0)) hDotB]
    change (eps0 / 2) * Helicity.timePartial (Helicity.dot E E) q +
      (1 / (2 * mu0)) * Helicity.timePartial (Helicity.dot B B) q = _
    rw [dot_self_timePartial hE, dot_self_timePartial hB]
    ring
  have hDivS : Helicity.div (poyntingFlux E B mu0) q =
      (1 / mu0) * (Helicity.dot B (Helicity.curl E) q - Helicity.dot E (Helicity.curl B) q) := by
    have hP (i : Fin 3) :
        Helicity.spacePartial i (poyntingFlux E B mu0 i) q =
          (1 / mu0) * Helicity.spacePartial i (Helicity.cross E B i) q :=
      partial_const_mul_at _ (1 / mu0) (hCross i)
    unfold Helicity.div
    simp only [Pi.add_apply, hP]
    rw [← mul_add, ← mul_add]
    congr 1
    exact div_cross_at hE hB
  obtain ⟨_, _, hFar, hAmp⟩ := hMax q hq
  rw [hTimeU, hDivS]
  unfold Helicity.dot
  simp only [Pi.add_apply, Pi.mul_apply, hFar, hAmp]
  field_simp [hmu]
  ring

/-- **Integral 3D box electromagnetic energy conservation (`T017` / `T071` parallel):**
On an open preconnected `times` and closed box `[a, b] ⊆ domain` with `C¹` Maxwell fields,
zero Ohmic work `j · E = 0`, and zero net outward Poynting flux, total enclosed electromagnetic
field energy is strictly constant in time. -/
theorem maxwell_poynting_box_energy_conservation {E B j : Helicity.VectorField}
    {ρ_q : Helicity.ScalarField} {eps0 mu0 : ℝ} {times : Set ℝ} {domain : Set EulerSpace3}
    {a b : Helicity.Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times) (hDomain : IsOpen domain)
    (hmu : mu0 ≠ 0) (hab : a ≤ b)
    (hInside : ∀ x ∈ Icc a b, Helicity.fromCoordinates x ∈ domain)
    (hE : ∀ i, ContDiffOn ℝ 1 (E i) (times ×ˢ domain))
    (hB : ∀ i, ContDiffOn ℝ 1 (B i) (times ×ˢ domain))
    (hMax : MaxwellFieldsOn E B j ρ_q eps0 mu0 times domain)
    (hWork : ∀ q ∈ times ×ˢ domain, Helicity.dot j E q = 0)
    (hFlux : ∀ t ∈ times, Helicity.boxBoundaryFlux (poyntingFlux E B mu0) a b t = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    (∫ x in Icc a b, emEnergyDensity E B eps0 mu0 (t₁, Helicity.fromCoordinates x)) =
      ∫ x in Icc a b, emEnergyDensity E B eps0 mu0 (t₀, Helicity.fromCoordinates x) := by
  have hUSmooth : ContDiffOn ℝ 1 (emEnergyDensity E B eps0 mu0) (times ×ˢ domain) := by
    have hDotS {F : Helicity.VectorField} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (times ×ˢ domain)) :
        ContDiffOn ℝ 1 (Helicity.dot F F) (times ×ˢ domain) :=
      (((hF 0).mul (hF 0)).add ((hF 1).mul (hF 1))).add ((hF 2).mul (hF 2))
    exact (contDiffOn_const.mul (hDotS hE)).add (contDiffOn_const.mul (hDotS hB))
  have hSSmooth (t : ℝ) (ht : t ∈ times) (x : Helicity.Coordinates) (hx : x ∈ Icc a b) (i : Fin 3) :
      ContDiffAt ℝ 1 (poyntingFlux E B mu0 i) (t, Helicity.fromCoordinates x) := by
    have hNhd := (hTimes.prod hDomain).mem_nhds
      (show (t, Helicity.fromCoordinates x) ∈ times ×ˢ domain from ⟨ht, hInside x hx⟩)
    have hEa (k : Fin 3) := (hE k).contDiffAt hNhd
    have hBa (k : Fin 3) := (hB k).contDiffAt hNhd
    have hCr : ContDiffAt ℝ 1 (Helicity.cross E B i) (t, Helicity.fromCoordinates x) := by
      fin_cases i
      · exact ((hEa 1).mul (hBa 2)).sub ((hEa 2).mul (hBa 1))
      · exact ((hEa 2).mul (hBa 0)).sub ((hEa 0).mul (hBa 2))
      · exact ((hEa 0).mul (hBa 1)).sub ((hEa 1).mul (hBa 0))
    exact contDiffAt_const.mul hCr
  have hDeriv (t : ℝ) (ht : t ∈ times) :
      HasDerivAt (fun z => ∫ x in Icc a b, emEnergyDensity E B eps0 mu0 (z, Helicity.fromCoordinates x))
        0 t := by
    have hD := Helicity.integral_time_derivative hTimes hDomain ht isCompact_Icc hInside hUSmooth
    have hInt :
        (∫ x in Icc a b,
            Helicity.timePartial (emEnergyDensity E B eps0 mu0) (t, Helicity.fromCoordinates x)) =
          -(∫ x in Icc a b, Helicity.div (poyntingFlux E B mu0) (t, Helicity.fromCoordinates x)) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hMem : (t, Helicity.fromCoordinates x) ∈ times ×ˢ domain := ⟨ht, hInside x hx⟩
      have hNhd := (hTimes.prod hDomain).mem_nhds hMem
      have hBal := maxwell_poynting_local_energy_balance hMem hmu
        (fun i => ((hE i).contDiffAt hNhd).differentiableAt one_ne_zero)
        (fun i => ((hB i).contDiffAt hNhd).differentiableAt one_ne_zero) hMax
      rw [hWork _ hMem, neg_zero] at hBal
      exact eq_neg_of_add_eq_zero_left hBal
    rw [hInt, Helicity.integral_div_eq_boxBoundaryFlux hab (hSSmooth t ht), hFlux t ht, neg_zero]
      at hD
    exact hD
  exact hTimes.is_const_of_deriv_eq_zero hConnected
    (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDeriv t ht).deriv) ht₁ ht₀

/-- **Electrodynamic potentials (`B = ∇ × A`, `E = -∇φ - ∂t A`), magnetic zero flux (`T049`)
& full gauge invariance (`T026` generalization):**
For `C²` potentials `(φ, A)` and any `C²` gauge function `χ`, `B = curl A` is divergence-free
with zero net box flux (`T049`), `(E, B)` satisfies Faraday's law identically, and the gauge
transformation `(φ', A') = (φ - ∂t χ, A + ∇χ)` leaves both `E` and `B` pointwise invariant. -/
theorem maxwell_magnetic_zero_box_flux_and_potentials
    {φ χ : Helicity.ScalarField} {A : Helicity.VectorField}
    {a b : Helicity.Coordinates} {t : ℝ} {q : Helicity.SpaceTime}
    (hab : a ≤ b)
    (hAbox : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 2 (A i) (t, Helicity.fromCoordinates x))
    (hφq : ContDiffAt ℝ 2 φ q) (hAq : ∀ i, ContDiffAt ℝ 2 (A i) q) (hχq : ContDiffAt ℝ 2 χ q) :
    let B := Helicity.curl A
    let E : Helicity.VectorField := fun i => -Helicity.grad φ i - Helicity.timePartial (A i)
    let φ' : Helicity.ScalarField := φ - Helicity.timePartial χ
    let A' : Helicity.VectorField := fun i => A i + Helicity.grad χ i
    Helicity.div B q = 0 ∧
    Helicity.boxBoundaryFlux B a b t = 0 ∧
    (∀ i, Helicity.curl E i q = -Helicity.timePartial (B i) q) ∧
    (∀ i, Helicity.curl A' i q = B i q) ∧
    (∀ i, (-Helicity.grad φ' i - Helicity.timePartial (A' i)) q = E i q) := by
  dsimp only
  have hBox : Helicity.boxBoundaryFlux (Helicity.curl A) a b t = 0 :=
    curl_zero_box_flux hab hAbox (fun x hx => contDiffAt_curl_vec (hAbox x hx))
  have hDiffGradφ (k : Fin 3) : DifferentiableAt ℝ (Helicity.grad φ k) q :=
    (partial_contDiffAt hφq _).differentiableAt one_ne_zero
  have hDiffTimeA (k : Fin 3) : DifferentiableAt ℝ (Helicity.timePartial (A k)) q :=
    (partial_contDiffAt (hAq k) _).differentiableAt one_ne_zero
  have hDiffGradχ (k : Fin 3) : DifferentiableAt ℝ (Helicity.grad χ k) q :=
    (partial_contDiffAt hχq _).differentiableAt one_ne_zero
  have hDiffTimeχ : DifferentiableAt ℝ (Helicity.timePartial χ) q :=
    (partial_contDiffAt hχq _).differentiableAt one_ne_zero
  have hFar : ∀ i, Helicity.curl (fun j => -Helicity.grad φ j - Helicity.timePartial (A j)) i q =
      -Helicity.timePartial (Helicity.curl A i) q := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rw [time_curl_at hAq i]
    unfold Helicity.curl Helicity.spacePartial
    rcases hi with rfl | rfl | rfl
    · simp only [Matrix.cons_val_zero, Pi.sub_apply]
      rw [partial_sub_at _ (hDiffGradφ 2).neg (hDiffTimeA 2),
        partial_sub_at _ (hDiffGradφ 1).neg (hDiffTimeA 1),
        partial_neg_at, partial_neg_at]
      unfold Helicity.grad Helicity.spacePartial
      rw [partial_commute_at hφq (Helicity.spaceDirection 1) (Helicity.spaceDirection 2)]
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply]
      rw [partial_sub_at _ (hDiffGradφ 0).neg (hDiffTimeA 0),
        partial_sub_at _ (hDiffGradφ 2).neg (hDiffTimeA 2),
        partial_neg_at, partial_neg_at]
      unfold Helicity.grad Helicity.spacePartial
      rw [partial_commute_at hφq (Helicity.spaceDirection 2) (Helicity.spaceDirection 0)]
      ring
    · simp only [Matrix.cons_val, Pi.sub_apply]
      rw [partial_sub_at _ (hDiffGradφ 1).neg (hDiffTimeA 1),
        partial_sub_at _ (hDiffGradφ 0).neg (hDiffTimeA 0),
        partial_neg_at, partial_neg_at]
      unfold Helicity.grad Helicity.spacePartial
      rw [partial_commute_at hφq (Helicity.spaceDirection 0) (Helicity.spaceDirection 1)]
      ring
  have hGaugeB : ∀ i, Helicity.curl (fun j => A j + Helicity.grad χ j) i q = Helicity.curl A i q := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    unfold Helicity.curl Helicity.spacePartial
    rcases hi with rfl | rfl | rfl
    · simp only [Matrix.cons_val_zero, Pi.sub_apply]
      rw [partial_add_at _ ((hAq 2).differentiableAt (by norm_num)) (hDiffGradχ 2),
        partial_add_at _ ((hAq 1).differentiableAt (by norm_num)) (hDiffGradχ 1)]
      unfold Helicity.grad Helicity.spacePartial
      rw [partial_commute_at hχq (Helicity.spaceDirection 1) (Helicity.spaceDirection 2)]
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply]
      rw [partial_add_at _ ((hAq 0).differentiableAt (by norm_num)) (hDiffGradχ 0),
        partial_add_at _ ((hAq 2).differentiableAt (by norm_num)) (hDiffGradχ 2)]
      unfold Helicity.grad Helicity.spacePartial
      rw [partial_commute_at hχq (Helicity.spaceDirection 2) (Helicity.spaceDirection 0)]
      ring
    · simp only [Matrix.cons_val, Pi.sub_apply]
      rw [partial_add_at _ ((hAq 1).differentiableAt (by norm_num)) (hDiffGradχ 1),
        partial_add_at _ ((hAq 0).differentiableAt (by norm_num)) (hDiffGradχ 0)]
      unfold Helicity.grad Helicity.spacePartial
      rw [partial_commute_at hχq (Helicity.spaceDirection 0) (Helicity.spaceDirection 1)]
      ring
  have hGaugeE : ∀ i, (-Helicity.grad (φ - Helicity.timePartial χ) i -
      Helicity.timePartial (A i + Helicity.grad χ i)) q =
      (-Helicity.grad φ i - Helicity.timePartial (A i)) q := by
    intro i
    simp only [Pi.sub_apply, Pi.neg_apply]
    change -Helicity.directional (Helicity.spaceDirection i) (φ - Helicity.timePartial χ) q -
        Helicity.directional Helicity.timeDirection (A i + Helicity.grad χ i) q = _
    rw [partial_sub_at _ (hφq.differentiableAt (by norm_num)) hDiffTimeχ,
      partial_add_at _ ((hAq i).differentiableAt (by norm_num)) (hDiffGradχ i)]
    unfold Helicity.grad Helicity.spacePartial Helicity.timePartial
    rw [partial_commute_at hχq (Helicity.spaceDirection i) Helicity.timeDirection]
    ring
  exact ⟨Helicity.div_curl hAq, hBox, hFar, hGaugeB, hGaugeE⟩

/-! ### 2. Causal wave speed, vacuum impedance, Poynting ceiling & `T081` Lorentz covariance -/

/-- **Vacuum electromagnetic wave speed, impedance `Z₀` & plane-wave equipartition (`T001`/`D3`):**
For positive `(ε₀, μ₀, c)` with `ε₀ μ₀ c² = 1`:
1. `c = (√(ε₀ μ₀))⁻¹`;
2. `Z₀ = μ₀ c = √(μ₀ / ε₀) = (ε₀ c)⁻¹`;
3. For any plane wave `E_amp = c · B_amp` (`B_amp ≥ 0`), electric and magnetic energy densities
   are in exact equipartition and Poynting flux magnitude equals `c · u_EM = E_amp² / Z₀`. -/
theorem vacuum_em_speed_impedance_identities {eps0 mu0 c E_amp B_amp : ℝ}
    (heps : 0 < eps0) (hmu : 0 < mu0) (hc : 0 < c)
    (hRel : eps0 * mu0 * c ^ 2 = 1) (hWave : E_amp = c * B_amp) :
    c = (Real.sqrt (eps0 * mu0))⁻¹ ∧
    mu0 * c = Real.sqrt (mu0 / eps0) ∧
    mu0 * c = (eps0 * c)⁻¹ ∧
    (eps0 / 2) * E_amp ^ 2 = (1 / (2 * mu0)) * B_amp ^ 2 ∧
    (1 / mu0) * E_amp * B_amp = c * ((eps0 / 2) * E_amp ^ 2 + (1 / (2 * mu0)) * B_amp ^ 2) ∧
    (1 / mu0) * E_amp * B_amp = E_amp ^ 2 / (mu0 * c) := by
  have hInv : eps0 * mu0 = (c ^ 2)⁻¹ := by
    have : eps0 * mu0 * c ^ 2 = 1 := hRel
    field_simp [hc.ne'] at this ⊢
    linarith
  have hC : c = (Real.sqrt (eps0 * mu0))⁻¹ := by
    rw [hInv, Real.sqrt_inv, Real.sqrt_sq hc.le, inv_inv]
  have hZ1 : mu0 * c = Real.sqrt (mu0 / eps0) := by
    have hSq : (mu0 * c) ^ 2 = mu0 / eps0 := by
      have : eps0 * (mu0 * c) ^ 2 = mu0 := by
        calc eps0 * (mu0 * c) ^ 2 = mu0 * (eps0 * mu0 * c ^ 2) := by ring
          _ = mu0 * 1 := by rw [hRel]
          _ = mu0 := mul_one mu0
      exact (eq_div_iff heps.ne').2 (by linarith)
    rw [← hSq, Real.sqrt_sq (by positivity)]
  have hZ2 : mu0 * c = (eps0 * c)⁻¹ := by
    field_simp [heps.ne', hc.ne']
    linarith
  have hEquip : (eps0 / 2) * E_amp ^ 2 = (1 / (2 * mu0)) * B_amp ^ 2 := by
    rw [hWave]
    field_simp [hmu.ne']
    calc eps0 * c ^ 2 * B_amp ^ 2 * mu0 = (eps0 * mu0 * c ^ 2) * B_amp ^ 2 := by ring
      _ = 1 * B_amp ^ 2 := by rw [hRel]
      _ = B_amp ^ 2 := one_mul _
  have hPoynt1 : (1 / mu0) * E_amp * B_amp =
      c * ((eps0 / 2) * E_amp ^ 2 + (1 / (2 * mu0)) * B_amp ^ 2) := by
    rw [hEquip, hWave]
    field_simp [hmu.ne']
    ring
  have hPoynt2 : (1 / mu0) * E_amp * B_amp = E_amp ^ 2 / (mu0 * c) := by
    rw [hWave]
    field_simp [hmu.ne', hc.ne']
  exact ⟨hC, hZ1, hZ2, hEquip, hPoynt1, hPoynt2⟩

/-- **Causal Poynting energy-transport ceiling `‖S‖ / c ≤ u_EM` & `T006` momentum density:**
For any vectors `E, B ∈ ℝ³` and positive `(ε₀, μ₀, c)` with `ε₀ μ₀ c² = 1`:
1. `‖(1 / μ₀) • (E × B)‖ / c ≤ (ε₀ / 2) ‖E‖² + (1 / (2 μ₀)) ‖B‖²` (electromagnetic energy
   cannot propagate faster than `c`);
2. Field momentum density `g_EM = S / c² = ε₀ • (E × B)` matches `massEquivalentDensity` scaling. -/
theorem em_poynting_and_field_momentum_density {eps0 mu0 c : ℝ}
    (heps : 0 < eps0) (hmu : 0 < mu0) (hc : 0 < c) (hRel : eps0 * mu0 * c ^ 2 = 1)
    (E B : EulerSpace3) :
    ‖(1 / mu0) • ThinTube.cross E B‖ / c ≤
      (eps0 / 2) * ‖E‖ ^ 2 + (1 / (2 * mu0)) * ‖B‖ ^ 2 ∧
    (1 / c ^ 2) • ((1 / mu0) • ThinTube.cross E B) = eps0 • ThinTube.cross E B := by
  have hLag : ‖ThinTube.cross E B‖ ^ 2 + ⟪E, B⟫_ℝ ^ 2 = ‖E‖ ^ 2 * ‖B‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, star_trivial, dotProduct, Real.norm_eq_abs, sq_abs,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]
    ring
  have hCrossLe : ‖ThinTube.cross E B‖ ≤ ‖E‖ * ‖B‖ := by
    have hSq : ‖ThinTube.cross E B‖ ^ 2 ≤ (‖E‖ * ‖B‖) ^ 2 := by
      nlinarith [sq_nonneg ⟪E, B⟫_ℝ, hLag]
    nlinarith [norm_nonneg (ThinTube.cross E B), mul_nonneg (norm_nonneg E) (norm_nonneg B)]
  have hMuInv : 1 / mu0 = eps0 * c ^ 2 := by
    field_simp [hmu.ne']
    linarith
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / mu0), hMuInv]
    have hLHS : eps0 * c ^ 2 * ‖ThinTube.cross E B‖ / c = eps0 * c * ‖ThinTube.cross E B‖ := by
      field_simp [hc.ne']
    have hRHS : (eps0 / 2) * ‖E‖ ^ 2 + (1 / (2 * mu0)) * ‖B‖ ^ 2 =
        (eps0 / 2) * (‖E‖ ^ 2 + c ^ 2 * ‖B‖ ^ 2) := by
      have : 1 / (2 * mu0) = (eps0 / 2) * c ^ 2 := by
        field_simp [hmu.ne']
        linarith
      rw [this]; ring
    rw [hLHS, hRHS]
    have hAMGM : 2 * c * (‖E‖ * ‖B‖) ≤ ‖E‖ ^ 2 + c ^ 2 * ‖B‖ ^ 2 := by
      nlinarith [sq_nonneg (‖E‖ - c * ‖B‖)]
    calc eps0 * c * ‖ThinTube.cross E B‖
        ≤ eps0 * c * (‖E‖ * ‖B‖) := by gcongr
      _ = (eps0 / 2) * (2 * c * (‖E‖ * ‖B‖)) := by ring
      _ ≤ (eps0 / 2) * (‖E‖ ^ 2 + c ^ 2 * ‖B‖ ^ 2) := by gcongr
  · rw [smul_smul]
    congr 1
    field_simp [hmu.ne', hc.ne']
    linarith

/-- **Massless `D3` dispersion & `T081` Minkowski null wavevector invariance (`T068` / `T081`):**
For a massless (`m₀ = 0`) electromagnetic wave with spatial wavevector `k ∈ ℝ³` (`k ≠ 0`) and
frequency `ω = causalDispersionOmega c 0 ‖k‖`:
1. `ω = c ‖k‖` and `causalGroupSpeed c 0 ‖k‖ = c` (`T068`);
2. The 4-wavevector `K_4 = ![ω / c, k 0, k 1, k 2]` is strictly null (`Relativity.IsNull K_4`);
3. Every `T081` Minkowski-preserving Lorentz map `L` preserves `Relativity.IsNull (L K_4)`. -/
theorem em_wave_null_dispersion_and_D3_bridge {c : ℝ} (hc : 0 < c) {k : EulerSpace3} (hk : k ≠ 0)
    {L : Relativity.MinkowskiSpace → Relativity.MinkowskiSpace}
    (hL : Relativity.PreservesMinkowski L) :
    let ω := causalDispersionOmega c 0 ‖k‖
    let K4 : Relativity.MinkowskiSpace := ![ω / c, k 0, k 1, k 2]
    ω = c * ‖k‖ ∧
    causalGroupSpeed c 0 ‖k‖ = c ∧
    Relativity.IsNull K4 ∧
    Relativity.IsNull (L K4) := by
  dsimp only
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hLim := causalDispersion_low_freq_limit hc hkn
  have hω : causalDispersionOmega c 0 ‖k‖ = c * ‖k‖ := (div_eq_iff hkn.ne').1 hLim.1
  have hNormSq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = ‖k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hNull : Relativity.IsNull ![causalDispersionOmega c 0 ‖k‖ / c, k 0, k 1, k 2] := by
    unfold Relativity.IsNull Relativity.minkowskiInner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hω]
    have hDiv : c * ‖k‖ / c = ‖k‖ := mul_div_cancel_left₀ _ hc.ne'
    rw [hDiv]
    nlinarith [hNormSq]
  exact ⟨hω, hLim.2, hNull, Relativity.preservesMinkowski_null hL hNull⟩

/-- Standard `T081` `x`-boost of the 3D electric field `E` at speed ratio `β` (`|β| < 1`):
`E' = (E_x, γ (E_y - β c B_z), γ (E_z + β c B_y))`. -/
def emLorentzBoostE (β c : ℝ) (E B : EulerSpace3) : EulerSpace3 :=
  vec3 (E 0)
    (Relativity.lorentzGamma β * (E 1 - β * c * B 2))
    (Relativity.lorentzGamma β * (E 2 + β * c * B 1))

/-- Standard `T081` `x`-boost of the 3D magnetic field `B` at speed ratio `β` (`|β| < 1`):
`B' = (B_x, γ (B_y + (β / c) E_z), γ (B_z - (β / c) E_y))`. -/
def emLorentzBoostB (β c : ℝ) (E B : EulerSpace3) : EulerSpace3 :=
  vec3 (B 0)
    (Relativity.lorentzGamma β * (B 1 + (β / c) * E 2))
    (Relativity.lorentzGamma β * (B 2 - (β / c) * E 1))

/-- **Exact `T081` electromagnetic Lorentz invariants (`‖E‖² - c² ‖B‖²` and `⟪E, B⟫`) & `T004` clock link:**
Under `(emLorentzBoostE β c, emLorentzBoostB β c)` for `|β| < 1` and `c > 0`, both electromagnetic
Lorentz scalars `‖E‖² - c² ‖B‖²` and `⟪E, B⟫` are strictly invariant, and `γ(β) = (swirlClock (β c) c)⁻¹`. -/
theorem em_lorentz_boost_invariants {β c : ℝ} (hβ : |β| < 1) (hc : 0 < c)
    (E B : EulerSpace3) :
    let E' := emLorentzBoostE β c E B
    let B' := emLorentzBoostB β c E B
    ‖E'‖ ^ 2 - c ^ 2 * ‖B'‖ ^ 2 = ‖E‖ ^ 2 - c ^ 2 * ‖B‖ ^ 2 ∧
    ⟪E', B'⟫_ℝ = ⟪E, B⟫_ℝ ∧
    Relativity.lorentzGamma β = (swirlClock (β * c) c)⁻¹ := by
  dsimp only
  have hPos : 0 < 1 - β ^ 2 := Relativity.one_sub_sq_pos_of_abs_lt_one hβ
  have hGammaSq : Relativity.lorentzGamma β ^ 2 * (1 - β ^ 2) = 1 := by
    rw [Relativity.lorentzGamma_sq hβ, inv_mul_cancel₀ hPos.ne']
  have hClock : Relativity.lorentzGamma β = (swirlClock (β * c) c)⁻¹ := by
    unfold Relativity.lorentzGamma swirlClock
    rw [mul_div_cancel_right₀ β hc.ne']
  refine ⟨?_, ?_, hClock⟩
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, emLorentzBoostE, emLorentzBoostB,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hc.ne']
    linear_combination (E 1 ^ 2 + E 2 ^ 2 - c ^ 2 * (B 1 ^ 2 + B 2 ^ 2)) * hGammaSq
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, star_trivial, dotProduct, emLorentzBoostE, emLorentzBoostB,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hc.ne']
    linear_combination (c * (E 1 * B 1 + E 2 * B 2)) * hGammaSq

/-- **Group-inverse property of electromagnetic Lorentz boosts (`T081`):**
Boosting by `-β` after boosting by `β` (`|β| < 1`, `c > 0`) recovers `(E, B)` identically. -/
theorem emLorentzBoost_inverse {β c : ℝ} (hβ : |β| < 1) (hc : 0 < c)
    (E B : EulerSpace3) :
    emLorentzBoostE (-β) c (emLorentzBoostE β c E B) (emLorentzBoostB β c E B) = E ∧
    emLorentzBoostB (-β) c (emLorentzBoostE β c E B) (emLorentzBoostB β c E B) = B := by
  have hPos : 0 < 1 - β ^ 2 := Relativity.one_sub_sq_pos_of_abs_lt_one hβ
  have hGammaEven : Relativity.lorentzGamma (-β) = Relativity.lorentzGamma β := by
    unfold Relativity.lorentzGamma
    rw [neg_sq]
  have hGammaSq : Relativity.lorentzGamma β ^ 2 * (1 - β ^ 2) = 1 := by
    rw [Relativity.lorentzGamma_sq hβ, inv_mul_cancel₀ hPos.ne']
  constructor
  · apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp [emLorentzBoostE]
    · simp only [emLorentzBoostE, emLorentzBoostB, vec3_apply_one, vec3_apply_two, hGammaEven]
      field_simp [hc.ne']
      linear_combination E 1 * hGammaSq
    · simp only [emLorentzBoostE, emLorentzBoostB, vec3_apply_one, vec3_apply_two, hGammaEven]
      field_simp [hc.ne']
      linear_combination E 2 * hGammaSq
  · apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp [emLorentzBoostB]
    · simp only [emLorentzBoostE, emLorentzBoostB, vec3_apply_one, vec3_apply_two, hGammaEven]
      field_simp [hc.ne']
      linear_combination (c * B 1) * hGammaSq
    · simp only [emLorentzBoostE, emLorentzBoostB, vec3_apply_one, vec3_apply_two, hGammaEven]
      field_simp [hc.ne']
      linear_combination (c * B 2) * hGammaSq

/-! ### 3. Conditional `L11` vortex–EM map, Lorentz force & Canon `m_e / e` / `Φ₀` / `B_QED` bridge -/

/-- **Conditional `L11` hydrodynamic–EM analogy & `T068` Galilean obstruction (`T009`/`T010`/`T068`):**
(a) Under the kinematic dictionary `B_eff = κ_B curl u`, `E_eff = -κ_B (u × curl u - ∇H_B)`
for a `C²` velocity field obeying Lamb's rotational Euler equation `∂t u = u × curl u - ∇H_B`,
both `div B_eff = 0` and Faraday's law `curl E_eff = -∂t B_eff` hold identically;
(b) Conversely, unforced constant-density incompressible Euler on `ℝ × ℝ³` is invariant under
every Galilean boost `V` (`T068`) and therefore cannot determine a unique finite Lorentz wave
speed `c` without an external `D3` causal sector. -/
theorem vortex_euler_to_maxwell_kinematic_analogy
    {u : Helicity.SpaceTime → EulerSpace3} {p H_B : Helicity.ScalarField}
    {times : Set ℝ} {domain : Set EulerSpace3} {q : Helicity.SpaceTime}
    (hTimes : IsOpen times) (hDomain : IsOpen domain) (hq : q ∈ times ×ˢ domain)
    (κ_B : ℝ)
    (hu : ∀ z ∈ times ×ˢ domain, ∀ i, ContDiffAt ℝ 2 (Helicity.components u i) z)
    (hLamb : ∀ z ∈ times ×ˢ domain, ∀ i,
      Helicity.timePartial (Helicity.components u i) z =
        Helicity.cross (Helicity.components u) (Helicity.curl (Helicity.components u)) i z -
          Helicity.grad H_B i z) :
    let B_eff : Helicity.VectorField := fun i z => κ_B * Helicity.curl (Helicity.components u) i z
    let E_eff : Helicity.VectorField := fun i z =>
      -κ_B * (Helicity.cross (Helicity.components u) (Helicity.curl (Helicity.components u)) i z -
        Helicity.grad H_B i z)
    Helicity.div B_eff q = 0 ∧
    (∀ i, Helicity.curl E_eff i q = -Helicity.timePartial (B_eff i) q) ∧
    (IncompressibleEulerOn u p univ univ → ∀ V : EulerSpace3,
      IncompressibleEulerOn (galileanBoostVelocity V u) (galileanBoostPressure V p) univ univ) := by
  dsimp only
  have hNhd := (hTimes.prod hDomain).mem_nhds hq
  have hDiffCurl (i : Fin 3) :
      DifferentiableAt ℝ (Helicity.curl (Helicity.components u) i) q :=
    (contDiffAt_curl_vec (hu q hq) i).differentiableAt one_ne_zero
  have hDivB : Helicity.div (fun i z => κ_B * Helicity.curl (Helicity.components u) i z) q = 0 := by
    have hP (i : Fin 3) :
        Helicity.spacePartial i (fun z => κ_B * Helicity.curl (Helicity.components u) i z) q =
          κ_B * Helicity.spacePartial i (Helicity.curl (Helicity.components u) i) q :=
      partial_const_mul_at _ κ_B (hDiffCurl i)
    unfold Helicity.div
    simp only [Pi.add_apply, hP]
    rw [← mul_add, ← mul_add]
    change κ_B * Helicity.div (Helicity.curl (Helicity.components u)) q = 0
    rw [Helicity.div_curl (hu q hq), mul_zero]
  have hFar : ∀ i,
      Helicity.curl (fun j z =>
        -κ_B * (Helicity.cross (Helicity.components u) (Helicity.curl (Helicity.components u)) j z -
          Helicity.grad H_B j z)) i q =
      -Helicity.timePartial (fun z => κ_B * Helicity.curl (Helicity.components u) i z) q := by
    intro i
    have hEeq (j : Fin 3) :
        (fun z => -κ_B * (Helicity.cross (Helicity.components u)
            (Helicity.curl (Helicity.components u)) j z - Helicity.grad H_B j z)) =ᶠ[𝓝 q]
          fun z => -κ_B * Helicity.timePartial (Helicity.components u j) z :=
      Filter.Eventually.mono hNhd fun z hz => by dsimp only; rw [hLamb z hz j]
    have hSpEq (k j : Fin 3) :
        Helicity.spacePartial k (fun z => -κ_B * (Helicity.cross (Helicity.components u)
            (Helicity.curl (Helicity.components u)) j z - Helicity.grad H_B j z)) q =
          -κ_B * Helicity.spacePartial k (Helicity.timePartial (Helicity.components u j)) q := by
      have h1 : Helicity.spacePartial k (fun z => -κ_B * (Helicity.cross (Helicity.components u)
            (Helicity.curl (Helicity.components u)) j z - Helicity.grad H_B j z)) q =
          Helicity.spacePartial k (fun z => -κ_B * Helicity.timePartial (Helicity.components u j) z) q := by
        unfold Helicity.spacePartial Helicity.directional
        exact congrArg (fun L : Helicity.SpaceTime →L[ℝ] ℝ => L (Helicity.spaceDirection k))
          (hEeq j).fderiv_eq
      rw [h1]
      exact partial_const_mul_at _ (-κ_B)
        ((partial_contDiffAt (hu q hq j) _).differentiableAt one_ne_zero)
    have hTimeB :
        Helicity.timePartial (fun z => κ_B * Helicity.curl (Helicity.components u) i z) q =
          κ_B * Helicity.timePartial (Helicity.curl (Helicity.components u) i) q :=
      partial_const_mul_at _ κ_B (hDiffCurl i)
    rw [hTimeB, time_curl_at (hu q hq) i]
    let E_eff : Helicity.VectorField := fun j z =>
      -κ_B * (Helicity.cross (Helicity.components u) (Helicity.curl (Helicity.components u)) j z -
        Helicity.grad H_B j z)
    change Helicity.curl E_eff i q = _
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · change Helicity.spacePartial 1 (E_eff 2) q - Helicity.spacePartial 2 (E_eff 1) q =
        -(κ_B * (Helicity.spacePartial 1 (Helicity.timePartial (Helicity.components u 2)) q -
          Helicity.spacePartial 2 (Helicity.timePartial (Helicity.components u 1)) q))
      rw [hSpEq 1 2, hSpEq 2 1]; ring
    · change Helicity.spacePartial 2 (E_eff 0) q - Helicity.spacePartial 0 (E_eff 2) q =
        -(κ_B * (Helicity.spacePartial 2 (Helicity.timePartial (Helicity.components u 0)) q -
          Helicity.spacePartial 0 (Helicity.timePartial (Helicity.components u 2)) q))
      rw [hSpEq 2 0, hSpEq 0 2]; ring
    · change Helicity.spacePartial 0 (E_eff 1) q - Helicity.spacePartial 1 (E_eff 0) q =
        -(κ_B * (Helicity.spacePartial 0 (Helicity.timePartial (Helicity.components u 1)) q -
          Helicity.spacePartial 1 (Helicity.timePartial (Helicity.components u 0)) q))
      rw [hSpEq 0 1, hSpEq 1 0]; ring
  exact ⟨hDivB, hFar, fun hEuler V => galileanBoost_incompressibleEulerOn V hEuler⟩

/-- **Lorentz force magnetic zero-work & `E × B` drift cancellation (`T015` / `T071`):**
For `F_L(v) = Q • (E + v × B)`:
1. Magnetic force does zero mechanical work (`⟪Q • (v × B), v⟫ = 0`);
2. Total mechanical power equals pure electric power `⟪F_L(v), v⟫ = Q ⟪E, v⟫`;
3. When `⟪E, B⟫ = 0` and `B ≠ 0`, the drift velocity `v_d = (‖B‖²)⁻¹ • (E × B)` cancels the
   Lorentz force identically (`E + v_d × B = 0`). -/
theorem lorentzForce_power_and_magnetic_zero_work (Q : ℝ) (E B v : EulerSpace3) :
    ⟪Q • ThinTube.cross v B, v⟫_ℝ = 0 ∧
    ⟪Q • (E + ThinTube.cross v B), v⟫_ℝ = Q * ⟪E, v⟫_ℝ ∧
    (⟪E, B⟫_ℝ = 0 → B ≠ 0 → E + ThinTube.cross ((‖B‖ ^ 2)⁻¹ • ThinTube.cross E B) B = 0) := by
  have hOrth : ⟪ThinTube.cross v B, v⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, star_trivial, dotProduct,
      FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two]
    ring
  refine ⟨by rw [real_inner_smul_left, hOrth, mul_zero], ?_, ?_⟩
  · rw [real_inner_smul_left, inner_add_left, hOrth, add_zero]
  · intro hEB hB
    have hBn : ‖B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hB)
    have hBac : ThinTube.cross (ThinTube.cross E B) B = ⟪E, B⟫_ℝ • B - ‖B‖ ^ 2 • E := by
      ext i
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;>
        simp only [Fin.sum_univ_three, star_trivial, dotProduct, Real.norm_eq_abs, sq_abs,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two] <;> ring
    have hSmul : ThinTube.cross ((‖B‖ ^ 2)⁻¹ • ThinTube.cross E B) B =
        (‖B‖ ^ 2)⁻¹ • ThinTube.cross (ThinTube.cross E B) B := by
      ext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;>
        simp only [PiLp.smul_apply, smul_eq_mul,
          FiniteCore.cross_apply_zero, FiniteCore.cross_apply_one, FiniteCore.cross_apply_two] <;> ring
    rw [hSmul, hBac, hEB, zero_smul, zero_sub, smul_neg, smul_smul, inv_mul_cancel₀ hBn,
      one_smul, add_neg_cancel]

/-- **Canon vorticity-to-magnetic-field bridge `B = (m_e / e) ω`, flux quantum `Φ₀ = h / (2 e)` &
`B_QED` (`T001` / `T029` / `T066` back-mapping):**
Under Canon's calibrated `m_e / e` prefactor:
1. Quantized circulation `Γ = n (h / (2 m_e))` maps to `Φ_B = (m_e / e) Γ = n (h / (2 e))` (canceling `m_e`);
2. Compton frequency `ω_c = m_e c² / ħ` maps to `B_core = (m_e / e) ω_c = m_e² c² / (e ħ) = B_QED`. -/
theorem electromagnetic_bridge_flux_quantum_and_circulation_mapping
    {m_e e h hbar c : ℝ} (n : ℤ) (hm : m_e ≠ 0) (he : e ≠ 0) (hhbar : hbar ≠ 0) :
    (m_e / e) * ((n : ℝ) * (h / (2 * m_e))) = (n : ℝ) * (h / (2 * e)) ∧
    (m_e / e) * (m_e * c ^ 2 / hbar) = m_e ^ 2 * c ^ 2 / (e * hbar) := by
  constructor
  · field_simp [hm, he]
  · field_simp [he, hhbar]

/-- **Bridge prefactor scale freedom & `T058`/`T069`/`T070` coupling:**
Rescaling `(κ_B, ω) ↦ (λ κ_B, λ⁻¹ ω)` leaves `κ_B ω` invariant (`T066` circulation freedom);
setting `κ_B = M_I / Q` ties the bridge prefactor to `T058`'s gyromagnetic prefactor `Q / (2 M_I)`
and to `T069`/`T070`'s `K = M_I c² / E₀` via `M_I / Q = (E₀ / (Q c²)) · K`. -/
theorem vortex_em_bridge_scale_freedom_and_T058_coupling
    {κ_B ω lam Q M_I E₀ c : ℝ} (hlam : lam ≠ 0) (hQ : Q ≠ 0) (hM : 0 < M_I)
    (hE : 0 < E₀) (hc : 0 < c) :
    (lam * κ_B) * (lam⁻¹ * ω) = κ_B * ω ∧
    (M_I / Q)⁻¹ / 2 = Q / (2 * M_I) ∧
    M_I / Q = (massEquivalentDensity E₀ c / Q) * dimensionlessInertiaRatio M_I c E₀ := by
  refine ⟨by field_simp [hlam], by field_simp [hQ, hM.ne'], ?_⟩
  unfold massEquivalentDensity dimensionlessInertiaRatio
  field_simp [hQ, hE.ne', hc.ne']

/-! ### 4. Anti-circularity of `ε₀ μ₀ c² = 1` & `Z₀`, `D7` (`T073`) gate, audit & SI dimensions -/

/-- **Anti-circularity of Canon vacuum permeability `μ₀ = 1 / (ε₀ c²)` & impedance `Z₀ = 2 α R_K`
(`T001` / `T037` / `T045` / `T071`):**
Defining `μ₀ := 1 / (ε₀ c²)` makes `ε₀ μ₀ c² = 1` tautological for every nonzero `(ε₀, c)`, and
combining with `ε₀ = canonVacuumPermittivity e α hbar c` yields `Z₀ = μ₀ c = 4π α ħ / e²`,
exposing direct dependence on imported `(α, e, ħ)`. -/
theorem em_bridge_calibrated_impedance_and_c_circularity {e α hbar c : ℝ}
    (he : e ≠ 0) (hα : α ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) :
    let eps0 := canonVacuumPermittivity e α hbar c
    let mu0 := 1 / (eps0 * c ^ 2)
    eps0 * mu0 * c ^ 2 = 1 ∧
    mu0 * c = 4 * Real.pi * α * hbar / e ^ 2 := by
  dsimp only
  have heps : canonVacuumPermittivity e α hbar c ≠ 0 := by
    unfold canonVacuumPermittivity
    exact div_ne_zero (pow_ne_zero 2 he)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hα) hhbar) hc)
  refine ⟨by field_simp [heps, hc], ?_⟩
  unfold canonVacuumPermittivity
  field_simp [Real.pi_ne_zero, he, hα, hhbar, hc]

/-- RC9 Story 14 / Story 18 (`L11`) `BLOCKED → OPEN` gate contract for `D7` / `T073`
(`ElectromagneticFieldBridge`): requires `T071`, `T072`, `D3` causal wave propagation, full
Maxwell dynamics, Lorentz covariance, non-circular bridge scale, positive `(ε₀, μ₀, c)`, and
exact wave-speed consistency `ε₀ μ₀ c² = 1`. -/
def d7EmBridgeGateOpen
    (t071ChargeReady t072CoulombReady d3CausalWaveReady hasMaxwellDynamics
      hasLorentzCovariance nonCircularBridgeScale : Bool)
    (eps0 mu0 c : ℝ) : Prop :=
  t071ChargeReady = true ∧
  t072CoulombReady = true ∧
  d3CausalWaveReady = true ∧
  hasMaxwellDynamics = true ∧
  hasLorentzCovariance = true ∧
  nonCircularBridgeScale = true ∧
  0 < eps0 ∧ 0 < mu0 ∧ 0 < c ∧ eps0 * mu0 * c ^ 2 = 1

/-- **RC9 Story 14 `BLOCKED` falsifier for `D7` / `T073`:**
Missing any single prerequisite keeps `d7EmBridgeGateOpen` closed. -/
theorem d7EmBridgeGate_blocked_if_any_prerequisite_missing
    (t071ChargeReady t072CoulombReady d3CausalWaveReady hasMaxwellDynamics
      hasLorentzCovariance nonCircularBridgeScale : Bool)
    (eps0 mu0 c : ℝ) :
    (t071ChargeReady = false ∨
      t072CoulombReady = false ∨
      d3CausalWaveReady = false ∨
      hasMaxwellDynamics = false ∨
      hasLorentzCovariance = false ∨
      nonCircularBridgeScale = false ∨
      eps0 ≤ 0 ∨ mu0 ≤ 0 ∨ c ≤ 0 ∨ eps0 * mu0 * c ^ 2 ≠ 1) →
    ¬ d7EmBridgeGateOpen t071ChargeReady t072CoulombReady d3CausalWaveReady
        hasMaxwellDynamics hasLorentzCovariance nonCircularBridgeScale eps0 mu0 c := by
  rintro (h | h | h | h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2.2.1]
  · exact h hOpen.2.2.2.2.2.2.2.2.2

/-- **Comparison-only EM wave-speed falsifier:**
An external reference light speed `c_ref` outside an independently derived EM wave-speed interval
`[c_lo, c_hi]` (`0 < c_lo`) falsifies compatibility; compatibility bounds `|c_EM - c_ref| ≤ c_hi - c_lo`
and `|c_EM² - c_ref²| ≤ c_hi² - c_lo²`. -/
theorem em_bridge_wave_speed_falsifier {c_lo c_hi c_ref : ℝ} (hlo : 0 < c_lo) :
    ((c_ref < c_lo ∨ c_hi < c_ref) → ¬ (c_lo ≤ c_ref ∧ c_ref ≤ c_hi)) ∧
    ((c_lo ≤ c_ref ∧ c_ref ≤ c_hi) →
      ∀ c_EM : ℝ, c_lo ≤ c_EM → c_EM ≤ c_hi →
        |c_EM - c_ref| ≤ c_hi - c_lo ∧ |c_EM ^ 2 - c_ref ^ 2| ≤ c_hi ^ 2 - c_lo ^ 2) := by
  constructor
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  · rintro ⟨h1, h2⟩ c_EM hEMlo hEMhi
    have hSqLo : c_lo ^ 2 ≤ c_EM ^ 2 := by nlinarith
    have hSqHi : c_EM ^ 2 ≤ c_hi ^ 2 := by nlinarith
    have hRefLo : c_lo ^ 2 ≤ c_ref ^ 2 := by nlinarith
    have hRefHi : c_ref ^ 2 ≤ c_hi ^ 2 := by nlinarith
    exact ⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩,
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩

/-- **Direct audit against `T001` (`SST.CanonV0836`) EM bridge constant provenance:**
Verifies in the live Canon inventory the origins, `m_e` classifications, and 7-component SI
dimensions of `vacuumPermeability`, `vacuumImpedance`, `fluxQuantum`, `electronMassToCharge`,
and `qedField`. -/
theorem canon_em_bridge_inventory_provenance_audit :
    (CanonV0836.entry .vacuumPermeability).origin = .conventionalDefinition ∧
    (CanonV0836.entry .vacuumPermeability).dimension.exponents = [1, 1, -2, -2, 0, 0, 0] ∧
    (CanonV0836.entry .vacuumImpedance).origin = .conventionalDefinition ∧
    (CanonV0836.entry .vacuumImpedance).dimension.exponents = [1, 2, -3, -2, 0, 0, 0] ∧
    (CanonV0836.entry .fluxQuantum).origin = .canonDefinition ∧
    (CanonV0836.entry .fluxQuantum).dimension.exponents = [1, 2, -2, -1, 0, 0, 0] ∧
    (CanonV0836.entry .electronMassToCharge).origin = .canonCalibrated ∧
    CanonV0836.electronMassUse .electronMassToCharge = .direct ∧
    (CanonV0836.entry .qedField).origin = .canonCalibrated ∧
    CanonV0836.electronMassUse .qedField = .inherited :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Formal provenance guard (`D0` / `D7` / `L11` / `T033` / `T073`): unresolved, target-dependent,
and unverified-path statuses are distinct from verified independent provenance. -/
theorem emBridge_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI dimensional audit for `ElectromagneticFieldBridge` (`T001` `SIDimension`):**
Verifies `ε₀ μ₀ c² = 1`, vacuum impedance `Z₀ = μ₀ c`, magnetic field `B = E / c = (m_e / e) ω`,
magnetic flux `B L² = Φ₀`, Poynting energy density `ε₀ E² = B² / μ₀`, Poynting flux
`(E B) / μ₀ = u_EM c`, Faraday `E / L = B / T`, and Ampère–Maxwell `B / L = μ₀ j = μ₀ ε₀ (E / T)`. -/
theorem emBridge_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let I := si 0 0 0 1
    let Q := I * T
    let c := L / T
    let eps0 := si (-1) (-3) 4 2
    let mu0 := si 1 1 (-2) (-2)
    let eField := (M * L / T ^ (2 : ℕ)) / Q
    let bField := eField / c
    let j := I / L ^ (2 : ℕ)
    let uEM := eps0 * eField ^ (2 : ℕ)
    eps0 * mu0 * c ^ (2 : ℕ) = si 0 0 0 0 ∧
    mu0 * c = (CanonV0836.entry .vacuumImpedance).dimension ∧
    bField = (CanonV0836.entry .qedField).dimension ∧
    (M / Q) * (si 0 0 (-1) 0) = bField ∧
    bField * L ^ (2 : ℕ) = (CanonV0836.entry .fluxQuantum).dimension ∧
    uEM = bField ^ (2 : ℕ) / mu0 ∧
    (eField * bField) / mu0 = uEM * c ∧
    eField / L = bField / T ∧
    bField / L = mu0 * j ∧
    bField / L = mu0 * eps0 * (eField / T) := by
  decide

end

end SST
