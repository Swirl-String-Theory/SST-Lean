import SST.ElectronClosure.ElectronRestEnergy
import SST.Constants.CanonV0836
import SST.FiniteCore.CurrentMoment
import SST.FiniteCore.TwistClosure.ClosedTwoForm
import SST.FiniteCore.TwistClosure.EulerPressureChirality

/-!
# SST_T071: Effective electric charge (`D7`), conserved current, Gauss flux, anti-circularity (`C5`), and `T001–T081` back-mapping

Formalizes the mathematical obligations of the RC9 Story 14 (`T071` / `D7`:
`EffectiveElectricCharge`) contract while linking directly back to eighteen earlier `SST_T0xx`
theorem families (`T001`, `T006`, `T009–T010`, `T015`, `T017`, `T026`, `T029`, `T033`, `T036`,
`T037`, `T045`, `T049–T050`, `T058`, `T066`, `T068–T070`). No independent derivation of
elementary charge `e` or fine-structure constant `α`, Workbench numerical execution (`G8`), or
physical EM closure is claimed:

1. **Conserved 3D continuum charge current `∂t ρ_q + ∇·j = 0`, box conservation & curl-current
   invariance (`T010` / `T017` / `T049`).**
   Proves `dQ_box/dt = -boxBoundaryFlux j a b t` on any 3D Cartesian box `[a, b]`, exact charge
   conservation `Q(t₁) = Q(t₀)` under vanishing outward current flux, invariance of both
   continuity and box flux under arbitrary `C²` curl magnetization currents `j ↦ j + ∇ × M`
   (`T049`), and `C`-parity sign reversal `(ρ_q, j) ↦ (-ρ_q, -j)`.
2. **Gauss flux law, surface independence, and solenoidal/harmonic exclusion (`T010` / `T026` / `T049`).**
   Proves `boxBoundaryFlux E a b t = Q_box(t) / ε₀` on any 3D box with `div E = ρ_q / ε₀`,
   surface independence under source-free box enlargement, and zero Gauss charge for both `T026`
   harmonic velocity fields (`div u = 0`) and `T049` curl fields (`curl A`).
3. **Chirality parity, classical Euler non-quantization vs. Madelung quantization (`T029` / `T050` / `T066`).**
   Links `T050` energy-even / helicity-odd chirality parity to emergent charge-sign reversal,
   shows unquantized Euler circulation scaling (`T066`) yields a continuum of charges (no discrete
   elementary charge), whereas `T029`/`T066` Madelung phase-winding quantization `Γ = 2π n κ`
   yields discrete signed integer charge multiples `Q = n (2π κ_Q κ)` obstructing global scalar
   potentials (`T026`).
4. **Current–moment `g`-factor bridge (`T058`) and charge-to-mass coupling (`T006` / `T069` / `T070`).**
   Connects conserved charge `Q` to `T058`'s `g = 1` no-go for proportional currents and proves
   that adding a divergence-free Ruban vorticity correction current shifts `g` without violating
   divergence-freeness or adding net charge; couples `Q / M_I` to `T069`/`T070` via `K = M_I c² / E₀`.
5. **Conventional SI `α` comparison, anti-circularity `C5`, `D7` gate contract, Canon provenance,
   and 7-component SI dimensions (`T001` / `T033` / `T037` / `T045`).**
   Formalizes `α_SI = Q² / (4π ε₀ ħ c)` as a reversible SI comparison identity, proves Canon's
   `ε₀(e, α, ħ, c)` creates a tautological `Q² = e²` circularity (`C5`), shows `(Q, ε₀) ↦ (λ Q, λ² ε₀)`
   invariance blocks deriving `|Q|` from dimensionless `α` or ropelength alone, formalizes the
   `D7` (`BLOCKED → OPEN`) gate and comparison-only falsifier, audits `CanonV0836` EM origins,
   records `UNRESOLVED` provenance, and verifies full 7-component `SIDimension` homogeneity.
-/

namespace SST

open MeasureTheory Set
open SST.FiniteCore
open SST.FiniteCore.TwistClosure

noncomputable section

private theorem directional_neg (d : Helicity.SpaceTime) (f : Helicity.ScalarField)
    (q : Helicity.SpaceTime) :
    Helicity.directional d (-f) q = -Helicity.directional d f q := by
  unfold Helicity.directional
  rw [fderiv_neg, neg_apply]

private theorem directional_add (d : Helicity.SpaceTime) {f g : Helicity.ScalarField}
    {q : Helicity.SpaceTime}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    Helicity.directional d (f + g) q =
      Helicity.directional d f q + Helicity.directional d g q := by
  unfold Helicity.directional
  rw [fderiv_add hf hg, add_apply]

private theorem div_neg_field (j : Helicity.VectorField) (q : Helicity.SpaceTime) :
    Helicity.div (fun i => -j i) q = -Helicity.div j q := by
  unfold Helicity.div Helicity.spacePartial
  simp only [Pi.add_apply, directional_neg]
  ring

private theorem div_add_field {u v : Helicity.VectorField} {q : Helicity.SpaceTime}
    (hu : ∀ i, DifferentiableAt ℝ (u i) q) (hv : ∀ i, DifferentiableAt ℝ (v i) q) :
    Helicity.div (fun i => u i + v i) q = Helicity.div u q + Helicity.div v q := by
  unfold Helicity.div Helicity.spacePartial
  simp only [Pi.add_apply]
  rw [directional_add _ (hu 0) (hv 0), directional_add _ (hu 1) (hv 1),
    directional_add _ (hu 2) (hv 2)]
  ring

private theorem contDiffAt_curl_component {M : Helicity.VectorField} {q : Helicity.SpaceTime}
    (hM : ∀ i, ContDiffAt ℝ 2 (M i) q) (i : Fin 3) :
    ContDiffAt ℝ 1 (Helicity.curl M i) q := by
  have hPart (k : Fin 3) (d : Helicity.SpaceTime) :
      ContDiffAt ℝ 1 (Helicity.directional d (M k)) q :=
    ((hM k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  fin_cases i
  · exact (hPart 2 _).sub (hPart 1 _)
  · exact (hPart 0 _).sub (hPart 2 _)
  · exact (hPart 1 _).sub (hPart 0 _)

/-! ### 1. Local charge continuity `∂t ρ_q + ∇·j = 0`, box conservation & curl-current invariance -/

/-- Local 3D electric charge continuity equation `∂t ρ_q + ∇·j = 0` on `times ×ˢ domain`
(`T010`/`T017` spacetime differential calculus). -/
def ChargeContinuityOn (ρ_q : Helicity.ScalarField) (j : Helicity.VectorField)
    (times : Set ℝ) (domain : Set EulerSpace3) : Prop :=
  ∀ q ∈ times ×ˢ domain, Helicity.timePartial ρ_q q + Helicity.div j q = 0

/-- Total electric charge enclosed in a spatial region at time `t`. -/
def enclosedCharge (ρ_q : Helicity.ScalarField) (region : Set Helicity.Coordinates)
    (t : ℝ) : ℝ :=
  ∫ x in region, ρ_q (t, Helicity.fromCoordinates x)

/-- **Integral charge-balance rate on a 3D Cartesian box (`T010` / `T017` back-mapping):**
Under `ChargeContinuityOn ρ_q j times domain` with `C¹` charge density and `C¹` current density
on a closed Cartesian box `[a, b] ⊆ domain`, the time derivative of `enclosedCharge` equals
minus the outward current flux across the six faces of the box. -/
theorem hasDerivAt_enclosedCharge_box {ρ_q : Helicity.ScalarField} {j : Helicity.VectorField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Helicity.Coordinates} {t : ℝ}
    (hTimes : IsOpen times) (hDomain : IsOpen domain) (ht : t ∈ times)
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, Helicity.fromCoordinates x ∈ domain)
    (hρ : ContDiffOn ℝ 1 ρ_q (times ×ˢ domain))
    (hj : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (j i) (t, Helicity.fromCoordinates x))
    (hCont : ChargeContinuityOn ρ_q j times domain) :
    HasDerivAt (enclosedCharge ρ_q (Icc a b)) (-Helicity.boxBoundaryFlux j a b t) t := by
  have hDeriv := Helicity.integral_time_derivative hTimes hDomain ht isCompact_Icc hInside hρ
  have hInt :
      (∫ x in Icc a b, Helicity.timePartial ρ_q (t, Helicity.fromCoordinates x)) =
        -(∫ x in Icc a b, Helicity.div j (t, Helicity.fromCoordinates x)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact eq_neg_of_add_eq_zero_left
      (hCont (t, Helicity.fromCoordinates x) ⟨ht, hInside x hx⟩)
  rw [hInt, Helicity.integral_div_eq_boxBoundaryFlux hab hj] at hDeriv
  exact hDeriv

/-- **Conservation of total electric charge on a 3D Cartesian box (`T010` / `T017`):**
When the net outward current flux vanishes for all `t ∈ times` on an open preconnected time
interval (in particular when `j` vanishes on the box boundary or matches across opposite periodic
faces), total enclosed electric charge is strictly constant in time. -/
theorem enclosedCharge_conserved_on_box {ρ_q : Helicity.ScalarField} {j : Helicity.VectorField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Helicity.Coordinates} {t₀ t₁ : ℝ}
    (hTimes : IsOpen times) (hConnected : IsPreconnected times) (hDomain : IsOpen domain)
    (hab : a ≤ b) (hInside : ∀ x ∈ Icc a b, Helicity.fromCoordinates x ∈ domain)
    (hρ : ContDiffOn ℝ 1 ρ_q (times ×ˢ domain))
    (hj : ∀ t ∈ times, ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (j i) (t, Helicity.fromCoordinates x))
    (hCont : ChargeContinuityOn ρ_q j times domain)
    (hFlux : ∀ t ∈ times, Helicity.boxBoundaryFlux j a b t = 0)
    (ht₀ : t₀ ∈ times) (ht₁ : t₁ ∈ times) :
    enclosedCharge ρ_q (Icc a b) t₁ = enclosedCharge ρ_q (Icc a b) t₀ := by
  have hDeriv (t : ℝ) (ht : t ∈ times) : HasDerivAt (enclosedCharge ρ_q (Icc a b)) 0 t := by
    simpa only [hFlux t ht, neg_zero] using
      hasDerivAt_enclosedCharge_box hTimes hDomain ht hab hInside hρ (hj t ht) hCont
  exact hTimes.is_const_of_deriv_eq_zero hConnected
    (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDeriv t ht).deriv) ht₁ ht₀

/-- **Magnetization/vortex curl-current invariance (`T049` back-mapping):**
Adding any `C²` curl current `j_M = ∇ × M` to a conserved current `j` preserves the local
continuity equation `∂t ρ_q + ∇·(j + ∇ × M) = 0` pointwise (`div_curl = 0`) and leaves the net
outward box current flux identically unchanged. -/
theorem chargeContinuity_invariant_under_curl_current
    {ρ_q : Helicity.ScalarField} {j M : Helicity.VectorField}
    {times : Set ℝ} {domain : Set EulerSpace3} {a b : Helicity.Coordinates} {t : ℝ}
    (hCont : ChargeContinuityOn ρ_q j times domain)
    (hjD : ∀ q ∈ times ×ˢ domain, ∀ i, DifferentiableAt ℝ (j i) q)
    (hM2 : ∀ q ∈ times ×ˢ domain, ∀ i, ContDiffAt ℝ 2 (M i) q)
    (hab : a ≤ b) (ht : t ∈ times)
    (hInside : ∀ x ∈ Icc a b, Helicity.fromCoordinates x ∈ domain)
    (hj1 : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (j i) (t, Helicity.fromCoordinates x)) :
    ChargeContinuityOn ρ_q (fun i => j i + Helicity.curl M i) times domain ∧
    Helicity.boxBoundaryFlux (fun i => j i + Helicity.curl M i) a b t =
      Helicity.boxBoundaryFlux j a b t := by
  have hDivEq : ∀ q ∈ times ×ˢ domain,
      Helicity.div (fun i => j i + Helicity.curl M i) q = Helicity.div j q := by
    intro q hq
    have hCurlDiff : ∀ i, DifferentiableAt ℝ (Helicity.curl M i) q := fun i =>
      (contDiffAt_curl_component (hM2 q hq) i).differentiableAt one_ne_zero
    rw [div_add_field (hjD q hq) hCurlDiff, Helicity.div_curl (hM2 q hq), add_zero]
  constructor
  · intro q hq
    rw [hDivEq q hq]
    exact hCont q hq
  · have hSum1 : ∀ x ∈ Icc a b, ∀ i,
        ContDiffAt ℝ 1 (j i + Helicity.curl M i) (t, Helicity.fromCoordinates x) := by
      intro x hx i
      exact (hj1 x hx i).add (contDiffAt_curl_component (hM2 _ ⟨ht, hInside x hx⟩) i)
    rw [← Helicity.integral_div_eq_boxBoundaryFlux hab hSum1,
      ← Helicity.integral_div_eq_boxBoundaryFlux hab hj1]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact hDivEq (t, Helicity.fromCoordinates x) ⟨ht, hInside x hx⟩

/-- **Charge-conjugation (`C`-parity) sign symmetry:**
Negating `(ρ_q, j) ↦ (-ρ_q, -j)` preserves `ChargeContinuityOn` identically while reversing both
total enclosed charge `Q ↦ -Q` and net box current flux `Φ_j ↦ -Φ_j`. -/
theorem chargeConjugation_negates_charge_and_preserves_continuity
    {ρ_q : Helicity.ScalarField} {j : Helicity.VectorField}
    {times : Set ℝ} {domain : Set EulerSpace3}
    (region : Set Helicity.Coordinates) (a b : Helicity.Coordinates) (t : ℝ)
    (hCont : ChargeContinuityOn ρ_q j times domain) :
    ChargeContinuityOn (-ρ_q) (fun i => -j i) times domain ∧
    enclosedCharge (-ρ_q) region t = -enclosedCharge ρ_q region t ∧
    Helicity.boxBoundaryFlux (fun i => -j i) a b t = -Helicity.boxBoundaryFlux j a b t := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    unfold Helicity.timePartial
    rw [directional_neg, div_neg_field]
    linarith [hCont q hq]
  · unfold enclosedCharge
    simpa only [Pi.neg_apply] using
      (integral_neg (fun x => ρ_q (t, Helicity.fromCoordinates x)))
  · unfold Helicity.boxBoundaryFlux
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, integral_neg]
    ring

/-! ### 2. Gauss flux law, surface independence & solenoidal/harmonic exclusion -/

/-- Local differential Gauss law `∇·E = ρ_q / ε₀` on a spatial domain at time `t`. -/
def GaussLawOn (E : Helicity.VectorField) (ρ_q : Helicity.ScalarField) (eps0 : ℝ)
    (domain : Set Helicity.Coordinates) (t : ℝ) : Prop :=
  ∀ x ∈ domain,
    Helicity.div E (t, Helicity.fromCoordinates x) =
      ρ_q (t, Helicity.fromCoordinates x) / eps0

/-- **Integral Gauss flux theorem on a 3D Cartesian box (`T010` / `T017`):**
For a `C¹` electric field obeying `∇·E = ρ_q / ε₀` (`ε₀ ≠ 0`) on `[a, b]`, the outward electric
box flux equals `Q_box / ε₀` and recovers enclosed charge `Q_box = ε₀ · Φ_E`. -/
theorem gaussFlux_eq_enclosedCharge_div_eps0 {E : Helicity.VectorField}
    {ρ_q : Helicity.ScalarField} {eps0 : ℝ} {a b : Helicity.Coordinates} {t : ℝ}
    (hab : a ≤ b) (heps : eps0 ≠ 0)
    (hE : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 1 (E i) (t, Helicity.fromCoordinates x))
    (hGauss : GaussLawOn E ρ_q eps0 (Icc a b) t) :
    Helicity.boxBoundaryFlux E a b t = enclosedCharge ρ_q (Icc a b) t / eps0 ∧
    enclosedCharge ρ_q (Icc a b) t = eps0 * Helicity.boxBoundaryFlux E a b t := by
  have hFlux : Helicity.boxBoundaryFlux E a b t = enclosedCharge ρ_q (Icc a b) t / eps0 := by
    rw [← Helicity.integral_div_eq_boxBoundaryFlux hab hE]
    have hCon : (∫ x in Icc a b, Helicity.div E (t, Helicity.fromCoordinates x)) =
        ∫ x in Icc a b, ρ_q (t, Helicity.fromCoordinates x) / eps0 :=
      setIntegral_congr_fun measurableSet_Icc hGauss
    rw [hCon]
    unfold enclosedCharge
    simpa only [div_eq_mul_inv] using
      (integral_mul_const (eps0⁻¹) (fun x => ρ_q (t, Helicity.fromCoordinates x)))
  refine ⟨hFlux, ?_⟩
  rw [hFlux]
  field_simp [heps]

/-- **Surface independence of Gauss electric charge:**
Enlarging a 3D box `[a₁, b₁] ⊆ [a₂, b₂]` across a charge-free shell (`ρ_q = 0` on
`[a₂, b₂] \ [a₁, b₁]`) leaves both enclosed charge and outward Gauss flux strictly invariant. -/
theorem gaussFlux_invariant_under_sourceFree_enlargement {E : Helicity.VectorField}
    {ρ_q : Helicity.ScalarField} {eps0 : ℝ}
    {a₁ b₁ a₂ b₂ : Helicity.Coordinates} {t : ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hSub : Icc a₁ b₁ ⊆ Icc a₂ b₂) (heps : eps0 ≠ 0)
    (hE : ∀ x ∈ Icc a₂ b₂, ∀ i, ContDiffAt ℝ 1 (E i) (t, Helicity.fromCoordinates x))
    (hGauss : GaussLawOn E ρ_q eps0 (Icc a₂ b₂) t)
    (hInt : IntegrableOn (fun x => ρ_q (t, Helicity.fromCoordinates x)) (Icc a₂ b₂))
    (hShell : ∀ x ∈ Icc a₂ b₂ \ Icc a₁ b₁, ρ_q (t, Helicity.fromCoordinates x) = 0) :
    enclosedCharge ρ_q (Icc a₂ b₂) t = enclosedCharge ρ_q (Icc a₁ b₁) t ∧
    Helicity.boxBoundaryFlux E a₂ b₂ t = Helicity.boxBoundaryFlux E a₁ b₁ t := by
  have hQ : enclosedCharge ρ_q (Icc a₂ b₂) t = enclosedCharge ρ_q (Icc a₁ b₁) t := by
    unfold enclosedCharge
    have hPart : Icc a₂ b₂ = Icc a₁ b₁ ∪ (Icc a₂ b₂ \ Icc a₁ b₁) := (union_sdiff_cancel hSub).symm
    rw [hPart, setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Icc.diff measurableSet_Icc)
      (hInt.mono_set hSub) (hInt.mono_set sdiff_subset)]
    have hZero : (∫ x in Icc a₂ b₂ \ Icc a₁ b₁, ρ_q (t, Helicity.fromCoordinates x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hShell
    rw [hZero, add_zero]
  have hF₂ := (gaussFlux_eq_enclosedCharge_div_eps0 hab₂ heps hE hGauss).1
  have hF₁ := (gaussFlux_eq_enclosedCharge_div_eps0 hab₁ heps
    (fun x hx => hE x (hSub hx)) (fun x hx => hGauss x (hSub hx))).1
  exact ⟨hQ, by rw [hF₂, hF₁, hQ]⟩

/-- **Exclusion of harmonic velocity and curl fields as monopolar charge sources (`T026` / `T049`):**
(a) Any `T026` harmonic velocity field (`HarmonicVelocityOn u t (Icc a b)`) has zero net box flux
and zero enclosed Gauss charge;
(b) Any `C²` curl field (`curl A`, `T049`) has zero net box flux identically. -/
theorem harmonic_and_curl_fields_carry_zero_gaussCharge
    {u : Helicity.SpaceTime → EulerSpace3} {A : Helicity.VectorField}
    {ρ_q : Helicity.ScalarField} {eps0 : ℝ} {a b : Helicity.Coordinates} {t : ℝ}
    (hab : a ≤ b) (heps : eps0 ≠ 0)
    (hHarm : HarmonicVelocityOn u t (Icc a b))
    (hGauss : GaussLawOn (Helicity.components u) ρ_q eps0 (Icc a b) t)
    (hA : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ 2 (A i) (t, Helicity.fromCoordinates x)) :
    Helicity.boxBoundaryFlux (Helicity.components u) a b t = 0 ∧
    enclosedCharge ρ_q (Icc a b) t = 0 ∧
    Helicity.boxBoundaryFlux (Helicity.curl A) a b t = 0 := by
  have hFluxU : Helicity.boxBoundaryFlux (Helicity.components u) a b t = 0 := by
    rw [← Helicity.integral_div_eq_boxBoundaryFlux hab (fun x hx => (hHarm x hx).1)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => (hHarm x hx).2.1
  have hQU : enclosedCharge ρ_q (Icc a b) t = 0 := by
    have hEq := (gaussFlux_eq_enclosedCharge_div_eps0 hab heps
      (fun x hx => (hHarm x hx).1) hGauss).2
    rw [hEq, hFluxU, mul_zero]
  have hCurl1 : ∀ x ∈ Icc a b, ∀ i,
      ContDiffAt ℝ 1 (Helicity.curl A i) (t, Helicity.fromCoordinates x) :=
    fun x hx => contDiffAt_curl_component (hA x hx)
  exact ⟨hFluxU, hQU, curl_zero_box_flux hab hA hCurl1⟩

/-! ### 3. Chirality parity & Euler non-quantization vs. Madelung quantization -/

/-- **Chirality parity (`T050` back-mapping):**
Kinetic energy is strictly even under velocity sign flip while helicity is even under joint flip
`(u, ω) ↦ (-u, -ω)` and odd under chirality flip `ω ↦ -ω`; a signed charge coupling `Q = κ_Q · s`
reverses sign `Q ↦ -Q` while preserving `Q²`. -/
theorem chirality_parity_energy_even_helicity_odd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u ω : E) (κ_Q s : ℝ) :
    (1 / 2 : ℝ) * ‖-u‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 ∧
    inner ℝ (-u) (-ω) = inner ℝ u ω ∧
    inner ℝ u (-ω) = -inner ℝ u ω ∧
    κ_Q * (-s) = -(κ_Q * s) ∧
    (κ_Q * (-s)) ^ 2 = (κ_Q * s) ^ 2 := by
  refine ⟨kinetic_even_under_neg u, helicity_even_under_joint_neg u ω,
    helicity_flip_vorticity u ω, by ring, by ring⟩

/-- **Euler circulation non-quantization vs. Madelung integer charge quantization (`T066` / `T029` / `T026`):**
(a) Without circulation quantization, classical Euler scaling `Γ = lam · Γ₀` (`T066`) makes any
linear coupling `Q = κ_Q Γ` realize **every** real value `Q_target ∈ ℝ` continuously (no discrete
elementary charge unit `e`).
(b) Under `T029`/`T066` Madelung phase-winding quantization `Γ = 2π n κ` (`n ∈ ℤ`), `Q = κ_Q Γ`
takes discrete signed integer multiples `n · (2π κ_Q κ)`, is nonzero iff `n ≠ 0` (when
`κ_Q ≠ 0, κ ≠ 0`), and produces a nonzero period obstructing any global scalar potential (`T026`). -/
theorem euler_circulation_scaling_fails_to_quantize_charge
    {κ_Q Γ₀ κ : ℝ} (hκQ : κ_Q ≠ 0) (hΓ₀ : Γ₀ ≠ 0) (hκ : κ ≠ 0) :
    (∀ Q_target : ℝ, ∃ lam : ℝ, κ_Q * (lam * Γ₀) = Q_target) ∧
    (∀ n : ℤ,
      let Γ := 2 * Real.pi * (n : ℝ) * κ
      κ_Q * Γ = (n : ℝ) * (2 * Real.pi * κ_Q * κ) ∧
      (κ_Q * Γ ≠ 0 ↔ n ≠ 0) ∧
      (n ≠ 0 → Γ ≠ 0)) := by
  constructor
  · intro Q_target
    refine ⟨Q_target / (κ_Q * Γ₀), ?_⟩
    field_simp [hκQ, hΓ₀]
  · intro n
    dsimp only
    have hUnit : 2 * Real.pi * κ_Q * κ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hκQ) hκ
    have hFactor : κ_Q * (2 * Real.pi * (n : ℝ) * κ) = (n : ℝ) * (2 * Real.pi * κ_Q * κ) := by ring
    refine ⟨hFactor, ?_, ?_⟩
    · rw [hFactor, mul_ne_zero_iff, and_iff_left hUnit, Int.cast_ne_zero]
    · intro hn
      exact no_global_phase_of_nonzero_winding hκ hn (by ring)

/-! ### 4. Current–moment `g`-factor bridge (`T058`) & charge-to-mass coupling (`T069`/`T070`) -/

/-- **Link to `T058` (`CurrentMoment.lean`) & `T036` (`RubanFiniteCoreFieldCertificate`):**
(a) A globally proportional charge current `j = (Q / M) • p` forces `g = 1`.
(b) Adding a compactly supported Ruban vorticity correction current `rubanVorticityCurrentCorrection c κ`
is strictly divergence-free everywhere (`rubanFiniteCore_div_x = 0`, contributing zero net charge
and preserving continuity) while shifting the magnetic moment to arbitrary `g` iff its cross moment
equals `((Q / M) * (g - 1)) • L`. -/
theorem conservedCharge_currentMoment_g_factor_bridge
    (c : RubanFiniteCoreFieldCertificate) (κ : ℝ)
    {j p : EulerSpace3 → EulerSpace3} {M Q g : ℝ}
    (hM : 0 < M) (hQ : Q ≠ 0) (hL : momentumAngularMoment volume p ≠ 0)
    (hp : Integrable fun x => euclidCross x (p x)) :
    ((∀ᵐ x ∂volume, j x = (Q / M) • p x) →
      magneticCurrentMoment volume j = (g * Q / (2 * M)) • momentumAngularMoment volume p →
      g = 1) ∧
    (∀ y, rubanFiniteCore_div_x (rubanVorticityCurrentCorrection c κ) y = 0) ∧
    (magneticCurrentMoment volume
        (fun x => (Q / M) • p x + rubanVorticityCurrentCorrection c κ x) =
        (g * Q / (2 * M)) • momentumAngularMoment volume p ↔
      currentCrossMoment volume (rubanVorticityCurrentCorrection c κ) =
        ((Q / M) * (g - 1)) • momentumAngularMoment volume p) := by
  refine ⟨fun hProp hRel => proportional_current_moment_g_eq_one hM hQ hL hProp hRel,
    ?_, rubanVorticityCurrentCorrection_criterion c κ hM hp⟩
  intro y
  have hfd : fderiv ℝ (rubanVorticityCurrentCorrection c κ) y = κ • fderiv ℝ c.omega y :=
    ((c.omega_contDiff_one.differentiable one_ne_zero y).hasFDerivAt.const_smul κ).fderiv
  unfold rubanFiniteCore_div_x
  rw [hfd]
  change LinearMap.trace ℝ EulerSpace3 (κ • (fderiv ℝ c.omega y).toLinearMap) = 0
  rw [map_smul]
  change κ * rubanFiniteCore_div_x c.omega y = 0
  rw [c.omega_div_x_eq_zero, mul_zero]

/-- **Charge-to-mass coupling back to `T006`, `T069` (`D1`), and `T070` (`D5`):**
`Q / M_I = (Q / (E₀ / c²)) / K`, so the dynamical charge-to-mass ratio matches the rest-energy
benchmark `Q c² / E₀` (for `Q ≠ 0`) if and only if `K = M_I c² / E₀ = 1`. -/
theorem chargeToMass_ratio_links_T069_T070 {Q M_I E₀ c : ℝ}
    (hQ : Q ≠ 0) (hM : 0 < M_I) (hE : 0 < E₀) (hc : 0 < c) :
    let K := dimensionlessInertiaRatio M_I c E₀
    Q / M_I = (Q / massEquivalentDensity E₀ c) / K ∧
    (Q / M_I = Q / massEquivalentDensity E₀ c ↔ K = 1) := by
  dsimp only
  have hRatio : Q / M_I =
      (Q / massEquivalentDensity E₀ c) / dimensionlessInertiaRatio M_I c E₀ := by
    unfold massEquivalentDensity dimensionlessInertiaRatio
    field_simp [hM.ne', hE.ne', hc.ne']
  refine ⟨hRatio, ?_⟩
  have hEqMass : Q / M_I = Q / massEquivalentDensity E₀ c ↔ M_I = massEquivalentDensity E₀ c := by
    have hMeqPos : 0 < massEquivalentDensity E₀ c := by
      unfold massEquivalentDensity; positivity
    rw [div_eq_div_iff hM.ne' hMeqPos.ne', mul_right_inj' hQ, eq_comm]
  exact hEqMass.trans (inertialMass_eq_restEnergyMass_iff_K_eq_one hE.ne' hc.ne')

/-! ### 5. Conventional SI `α` comparison, anti-circularity `C5`, `D7` gate & SI dimensions -/

/-- Conventional low-energy SI fine-structure comparison ratio `Q² / (4π ε₀ ħ c)`.
Recorded strictly as an SI comparison expression, **not** an SST derivation of `Q` or `α`. -/
def siFineStructureFromCharge (Q eps0 hbar c : ℝ) : ℝ :=
  Q ^ 2 / (4 * Real.pi * eps0 * hbar * c)

/-- Canon's orthodox SI vacuum permittivity `ε₀ = e² / (4π α ħ c)` (`CanonV0836.entry .vacuumPermittivity`). -/
def canonVacuumPermittivity (e α hbar c : ℝ) : ℝ :=
  e ^ 2 / (4 * Real.pi * α * hbar * c)

/-- **RC9 Story 14 rule 2:** `α = Q² / (4π ε₀ ħ c)` is a reversible SI comparison identity for
positive `(ε₀, ħ, c)`. -/
theorem siFineStructure_comparison_reversible {Q eps0 hbar c α : ℝ}
    (heps : 0 < eps0) (hhbar : 0 < hbar) (hc : 0 < c) :
    siFineStructureFromCharge Q eps0 hbar c = α ↔
      Q ^ 2 = 4 * Real.pi * eps0 * hbar * c * α := by
  have hDen : 4 * Real.pi * eps0 * hbar * c ≠ 0 := by
    have hPi : 0 < Real.pi := Real.pi_pos
    positivity
  unfold siFineStructureFromCharge
  rw [div_eq_iff hDen, mul_comm α]

/-- **Anti-circularity `C5` (RC9 Story 14 / `T037` / `T045` back-mapping):**
Using Canon's `ε₀(e, α, ħ, c) = e² / (4π α ħ c)` and inverting `Q² = 4π ε₀ ħ c α` returns
`Q² = e²` tautologically for **every** nonzero `(e, α, ħ, c)`, and evaluating
`siFineStructureFromCharge e ε₀ ħ c` returns `α` identically. Importing calibrated `ε₀`/`α`
therefore carries zero independent predictive power for `Q` or `α`. -/
theorem calibrated_permittivity_charge_circularity_C5 {e α hbar c : ℝ}
    (he : e ≠ 0) (hα : α ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) :
    let eps0 := canonVacuumPermittivity e α hbar c
    4 * Real.pi * eps0 * hbar * c * α = e ^ 2 ∧
    siFineStructureFromCharge e eps0 hbar c = α := by
  dsimp only
  unfold canonVacuumPermittivity siFineStructureFromCharge
  refine ⟨?_, ?_⟩
  · field_simp [Real.pi_ne_zero, hα, hhbar, hc]
  · field_simp [Real.pi_ne_zero, he, hα, hhbar, hc]

/-- **Non-identifiability of charge magnitude `|Q|` from dimensionless `α` alone (`T045` / Story 14):**
Rescaling `(Q, ε₀) ↦ (lam · Q, lam² · ε₀)` for any `lam > 0` leaves `siFineStructureFromCharge`
strictly invariant, and for any target charge `Q' > 0` there is a positive `ε₀'` giving the exact
same dimensionless `α`. Thus a dimensionless geometric number (such as ropelength `L`) cannot fix
absolute charge `|Q|` without an independent EM normalization scale `ε₀`. -/
theorem calibrated_permittivity_not_identifiable_from_alpha {Q eps0 hbar c : ℝ}
    (hQ : 0 < Q) (heps : 0 < eps0) :
    (∀ lam : ℝ, lam ≠ 0 →
      siFineStructureFromCharge (lam * Q) (lam ^ 2 * eps0) hbar c =
        siFineStructureFromCharge Q eps0 hbar c) ∧
    (∀ Q' : ℝ, 0 < Q' → ∃ eps0' : ℝ, 0 < eps0' ∧
      siFineStructureFromCharge Q' eps0' hbar c =
        siFineStructureFromCharge Q eps0 hbar c) := by
  constructor
  · intro lam hlam
    unfold siFineStructureFromCharge
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    rw [mul_pow]
    have hnum : lam ^ 2 * Q ^ 2 / (4 * Real.pi * (lam ^ 2 * eps0) * hbar * c) =
        (lam ^ 2 * Q ^ 2) / (lam ^ 2 * (4 * Real.pi * eps0 * hbar * c)) := by ring
    rw [hnum, mul_div_mul_left _ _ hlam2]
  · intro Q' hQ'
    let lam := Q' / Q
    have hlam : 0 < lam := div_pos hQ' hQ
    refine ⟨lam ^ 2 * eps0, by positivity, ?_⟩
    have hScale : lam * Q = Q' := by
      change (Q' / Q) * Q = Q'
      field_simp [hQ.ne']
    rw [← hScale]
    unfold siFineStructureFromCharge
    rw [mul_pow]
    have hnum : lam ^ 2 * Q ^ 2 / (4 * Real.pi * (lam ^ 2 * eps0) * hbar * c) =
        (lam ^ 2 * Q ^ 2) / (lam ^ 2 * (4 * Real.pi * eps0 * hbar * c)) := by ring
    rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hlam.ne')]

/-- RC9 Story 14 `BLOCKED → OPEN` gate contract for `D7` / `T071` (`EffectiveElectricCharge`):
requires a conserved 3D current, verified Gauss flux, `D2` independent scales, `D3` causal
consistency, `D4` quantization readiness, no `α`/`e` circularity leakage, and positive SI
comparison scales `(ε₀, ħ, c)`. -/
def d7ChargeGateOpen
    (hasConservedCurrent hasGaussFlux d2ScalesReady d3CausalConsistent
      d4QuantizationReady nonCircularNoAlphaLeak : Bool)
    (eps0 hbar c : ℝ) : Prop :=
  hasConservedCurrent = true ∧
  hasGaussFlux = true ∧
  d2ScalesReady = true ∧
  d3CausalConsistent = true ∧
  d4QuantizationReady = true ∧
  nonCircularNoAlphaLeak = true ∧
  0 < eps0 ∧ 0 < hbar ∧ 0 < c

/-- **RC9 Story 14 `BLOCKED` falsifier for `D7` / `T071`:**
Missing any single prerequisite keeps `d7ChargeGateOpen` closed. -/
theorem d7ChargeGate_blocked_if_any_prerequisite_missing
    (hasConservedCurrent hasGaussFlux d2ScalesReady d3CausalConsistent
      d4QuantizationReady nonCircularNoAlphaLeak : Bool)
    (eps0 hbar c : ℝ) :
    (hasConservedCurrent = false ∨
      hasGaussFlux = false ∨
      d2ScalesReady = false ∨
      d3CausalConsistent = false ∨
      d4QuantizationReady = false ∨
      nonCircularNoAlphaLeak = false ∨
      eps0 ≤ 0 ∨ hbar ≤ 0 ∨ c ≤ 0) →
    ¬ d7ChargeGateOpen hasConservedCurrent hasGaussFlux d2ScalesReady
        d3CausalConsistent d4QuantizationReady nonCircularNoAlphaLeak eps0 hbar c := by
  rintro (h | h | h | h | h | h | h | h | h) hOpen
  · exact Bool.false_ne_true (h.symm.trans hOpen.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.1)
  · exact Bool.false_ne_true (h.symm.trans hOpen.2.2.2.2.2.1)
  · linarith [hOpen.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2.1]
  · linarith [hOpen.2.2.2.2.2.2.2.2]

/-- **Comparison-only charge falsifier and sign certification:**
For any ordered independent charge interval `[Q_lo, Q_hi]`, an external reference charge `q_ref`
outside `[Q_lo, Q_hi]` falsifies compatibility; compatibility bounds `|Q - q_ref| ≤ Q_hi - Q_lo`;
and strict intervals (`Q_hi < 0` or `0 < Q_lo`) certify a definite emergent charge sign across
the entire error budget. -/
theorem charge_comparison_falsifies_disjoint_reference {Q_lo Q_hi q_ref : ℝ} :
    ((q_ref < Q_lo ∨ Q_hi < q_ref) → ¬ (Q_lo ≤ q_ref ∧ q_ref ≤ Q_hi)) ∧
    ((Q_lo ≤ q_ref ∧ q_ref ≤ Q_hi) →
      ∀ Q : ℝ, Q_lo ≤ Q → Q ≤ Q_hi → |Q - q_ref| ≤ Q_hi - Q_lo) ∧
    (Q_hi < 0 → ∀ Q : ℝ, Q_lo ≤ Q → Q ≤ Q_hi → Q < 0) ∧
    (0 < Q_lo → ∀ Q : ℝ, Q_lo ≤ Q → Q ≤ Q_hi → 0 < Q) := by
  refine ⟨?_, ?_, fun hNeg Q _ hQhi => lt_of_le_of_lt hQhi hNeg,
    fun hPos Q hQlo _ => lt_of_lt_of_le hPos hQlo⟩
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  · rintro ⟨h1, h2⟩ Q hQlo hQhi
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Direct audit against `T001` (`SST.CanonV0836`) constant provenance:**
Verifies in the live Canon inventory that `elementaryCharge` is `.exactSI` (`[0,0,1,1,0,0,0]`),
`fineStructure` is `.externalMeasurement` (`[0,0,0,0,0,0,0]`), and `vacuumPermittivity` is
`.conventionalDefinition` (`[-1,-3,4,2,0,0,0]`). -/
theorem canon_em_inventory_provenance_audit :
    (CanonV0836.entry .elementaryCharge).origin = .exactSI ∧
    (CanonV0836.entry .elementaryCharge).dimension.exponents = [0, 0, 1, 1, 0, 0, 0] ∧
    (CanonV0836.entry .fineStructure).origin = .externalMeasurement ∧
    (CanonV0836.entry .fineStructure).dimension.exponents = [0, 0, 0, 0, 0, 0, 0] ∧
    (CanonV0836.entry .vacuumPermittivity).origin = .conventionalDefinition ∧
    (CanonV0836.entry .vacuumPermittivity).dimension.exponents = [-1, -3, 4, 2, 0, 0, 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Formal provenance guard (`D0` / `D7` / `T033` / `T071`): unresolved, target-dependent, and
unverified-path statuses are distinct from verified independent provenance. -/
theorem effectiveCharge_provenance_unresolved :
    MassProvenanceStatus.unresolved ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.targetDependent ≠ MassProvenanceStatus.independentProvenanceVerified ∧
    MassProvenanceStatus.noDeclaredTargetPath ≠
      MassProvenanceStatus.independentProvenanceVerified := by
  decide

/-- **Full 7-component SI electromagnetic dimensional audit (`T001` `SIDimension`):**
Verifies charge `Q = I·T` (`C`), charge density `ρ_q = Q / L³` (`C / m³`), current density
`j = I / L²` (`A / m²`), continuity equation `ρ_q / T = j / L` (`A / m³`), Gauss flux
`ε₀ · E_field · L² = Q`, conventional SI comparison ratio `Q² / (ε₀ · ħ · c) = 1`, and `T058`
gyromagnetic moment homogeneity `j · L⁴ = (Q / M) · L_ang` (`A · m²`). -/
theorem effectiveCharge_si_dimensions :
    let si (m l t i : ℤ) : SIDimension := ⟨⟨m, l, t⟩, i, 0, 0, 0⟩
    let L := si 0 1 0 0
    let T := si 0 0 1 0
    let M := si 1 0 0 0
    let I := si 0 0 0 1
    let Q := I * T
    let rhoQ := Q / L ^ (3 : ℕ)
    let j := I / L ^ (2 : ℕ)
    let eps0 := si (-1) (-3) 4 2
    let eField := (M * L / T ^ (2 : ℕ)) / Q
    let hbar := si 1 2 (-1) 0
    let c := L / T
    let angMom := si 1 2 (-1) 0
    Q = (CanonV0836.entry .elementaryCharge).dimension ∧
    rhoQ / T = j / L ∧
    eps0 * eField * L ^ (2 : ℕ) = Q ∧
    Q ^ (2 : ℕ) / (eps0 * hbar * c) = si 0 0 0 0 ∧
    j * L ^ (4 : ℕ) = (Q / M) * angMom := by
  decide

end

end SST
