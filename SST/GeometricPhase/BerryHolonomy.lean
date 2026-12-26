import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SST.Vorticity.HopfIntegral
import SST.FiniteCore.BiotSavartCirculation
import SST.ElectronClosure.ElectromagneticFieldBridge

open MeasureTheory Set
open scoped Interval
open scoped ComplexConjugate

/-! Local U(1) Berry transport and the Canon material and director guards (SST_T090). -/

namespace SST.GeometricPhase

noncomputable section

def phaseFactor (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem phaseFactor_add (a b : ℝ) :
    phaseFactor (a + b) = phaseFactor a * phaseFactor b := by
  simp [phaseFactor, add_mul, Complex.exp_add]

theorem phaseFactor_add_turns (a : ℝ) (k : ℤ) :
    phaseFactor (a + (k : ℝ) * (2 * Real.pi)) = phaseFactor a := by
  rw [phaseFactor_add, show phaseFactor ((k : ℝ) * (2 * Real.pi)) = 1 by
    unfold phaseFactor
    push_cast
    rw [mul_assoc, Complex.exp_int_mul_two_pi_mul_I], mul_one]

theorem conj_phaseFactor (θ : ℝ) : conj (phaseFactor θ) = phaseFactor (-θ) := by
  simp [phaseFactor, ← Complex.exp_conj]

theorem phaseFactor_neg_mul_self (θ : ℝ) : phaseFactor (-θ) * phaseFactor θ = 1 := by
  rw [← phaseFactor_add]
  simp [phaseFactor]

theorem hasDerivAt_phaseFactor {χ : ℝ → ℝ} {χ' t : ℝ}
    (hχ : HasDerivAt χ χ' t) :
    HasDerivAt (fun s => phaseFactor (χ s)) (((χ' : ℂ) * Complex.I) * phaseFactor (χ t)) t := by
  unfold phaseFactor
  simpa [Function.comp_def, mul_comm] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hχ).mul_const Complex.I).cexp

def spinorPairing {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i, conj (u i) * v i

/-- The imaginary-part convention for the local connection. The physical sign
used for the spin-half phases is its negative, namely i times the pairing. -/
def berryConnection {ι : Type*} [Fintype ι] (ψ dψ : ι → ℂ) : ℝ :=
  (spinorPairing ψ dψ).im

theorem berryConnection_gauge {ι : Type*} [Fintype ι] {ψ dψ : ι → ℂ}
    (hψ : spinorPairing ψ ψ = 1) (χ χ' : ℝ) :
    berryConnection (fun i => phaseFactor χ * ψ i)
      (fun i => phaseFactor χ * dψ i + ((χ' : ℂ) * Complex.I) * phaseFactor χ * ψ i) =
      berryConnection ψ dψ + χ' := by
  have hpoint (i : ι) :
      conj (phaseFactor χ * ψ i) *
        (phaseFactor χ * dψ i + ((χ' : ℂ) * Complex.I) * phaseFactor χ * ψ i) =
      conj (ψ i) * dψ i + ((χ' : ℂ) * Complex.I) * (conj (ψ i) * ψ i) := by
    rw [map_mul, conj_phaseFactor, mul_add]
    calc
      _ = (phaseFactor (-χ) * phaseFactor χ) *
        (conj (ψ i) * dψ i + ((χ' : ℂ) * Complex.I) * (conj (ψ i) * ψ i)) := by ring
      _ = _ := by rw [phaseFactor_neg_mul_self, one_mul]
  simp only [berryConnection, spinorPairing] at hψ ⊢
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hψ]
  simp

/-- Gauge covariance of the derivative-defined connection along a smooth path. -/
theorem berryConnection_path_gauge {ι : Type*} [Fintype ι] {ψ : ℝ → ι → ℂ}
    {dψ : ι → ℂ} {χ : ℝ → ℝ} {χ' t : ℝ}
    (hψ : ∀ i, HasDerivAt (fun s => ψ s i) (dψ i) t)
    (hunit : spinorPairing (ψ t) (ψ t) = 1) (hχ : HasDerivAt χ χ' t) :
    berryConnection (fun i => phaseFactor (χ t) * ψ t i)
      (fun i => deriv (fun s => phaseFactor (χ s) * ψ s i) t) =
      berryConnection (ψ t) dψ + χ' := by
  have hd (i : ι) :
      deriv (fun s => phaseFactor (χ s) * ψ s i) t =
        phaseFactor (χ t) * dψ i + ((χ' : ℂ) * Complex.I) * phaseFactor (χ t) * ψ t i := by
    rw [add_comm]
    exact ((hasDerivAt_phaseFactor hχ).fun_mul (hψ i)).deriv
  simp_rw [hd]
  exact berryConnection_gauge hunit (χ t) χ'

/-- Closed-lift holonomy is independent of the integer winding of the phase change. -/
theorem berryHolonomy_gauge {A χ χ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hχ : ∀ t ∈ Icc a b, HasDerivAt χ (χ' t) t)
    (hA : IntervalIntegrable A volume a b) (hχ' : IntervalIntegrable χ' volume a b)
    {k : ℤ} (hwind : χ b - χ a = (k : ℝ) * (2 * Real.pi)) :
    phaseFactor (∫ t in a..b, (A t + χ' t)) = phaseFactor (∫ t in a..b, A t) := by
  rw [intervalIntegral.integral_add hA hχ',
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hab] using hχ) hχ',
    hwind, phaseFactor_add_turns]

private theorem pairing_conj_swap {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    conj (spinorPairing u v) = spinorPairing v u := by
  simp [spinorPairing, map_sum, mul_comm]

private theorem hasDerivAt_pairing {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℂ}
    {du dv : ι → ℂ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun x => u x i) (du i) t)
    (hv : ∀ i, HasDerivAt (fun x => v x i) (dv i) t) :
    HasDerivAt (fun x => spinorPairing (u x) (v x))
      (spinorPairing du (v t) + spinorPairing (u t) dv) t := by
  simp only [spinorPairing, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ =>
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hu i)).mul (hv i))

/-- The curl of the connection at a coordinate point. The same mixed partial
is used in both directions. -/
theorem berryCurvature_mixed {ι : Type*} [Fintype ι] {x y : ℝ}
    {ψ ψx ψy : ℝ → ℝ → ι → ℂ} {dxy : ι → ℂ}
    (hx : ∀ i, HasDerivAt (fun t => ψ t y i) (ψx x y i) x)
    (hy : ∀ i, HasDerivAt (fun t => ψ x t i) (ψy x y i) y)
    (hxy : ∀ i, HasDerivAt (fun t => ψy t y i) (dxy i) x)
    (hyx : ∀ i, HasDerivAt (fun t => ψx x t i) (dxy i) y) :
    deriv (fun t => berryConnection (ψ t y) (ψy t y)) x -
      deriv (fun t => berryConnection (ψ x t) (ψx x t)) y =
      2 * (spinorPairing (ψx x y) (ψy x y)).im := by
  have hdx := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pairing hx hxy)
  have hdy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pairing hy hyx)
  simp only [Function.comp_def, Complex.imCLM_apply] at hdx hdy
  unfold berryConnection
  rw [hdx.deriv, hdy.deriv, ← pairing_conj_swap (ψx x y) (ψy x y)]
  simp
  ring

/-- Apply the T012 Stokes theorem to real connection components. -/
theorem berryCurvature_rectangular_stokes {A B : ℝ × ℝ → ℝ} {a b c d : ℝ}
    {A' B' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hA : ContinuousOn A (Icc a b ×ˢ Icc c d)) (hB : ContinuousOn B (Icc a b ×ˢ Icc c d))
    (hDA : ∀ p ∈ Ioo a b ×ˢ Ioo c d, HasFDerivAt A (A' p) p)
    (hDB : ∀ p ∈ Ioo a b ×ˢ Ioo c d, HasFDerivAt B (B' p) p)
    (hI : IntegrableOn (fun p => B' p (1, 0) - A' p (0, 1)) (Icc a b ×ˢ Icc c d)) :
    phaseFactor (SST.ThinTube.Hopf.rectangularBoundary A B a b c d) =
      phaseFactor (∫ p in Icc a b ×ˢ Icc c d, B' p (1, 0) - A' p (0, 1)) := by
  rw [SST.ThinTube.Hopf.rectangular_green hab hcd hA hB hDA hDB hI]


/-- The circulation period in units of the calibrated circulation scale. -/
def materialHolonomy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ₀ : ℝ) (v : E → E) (path : ℝ → E) (a b : ℝ) : ℝ :=
  Γ₀⁻¹ * SST.circulationAlong v path a b

open SST.FiniteCore in
open scoped InnerProductSpace in
/-- The circulation-normalized holonomy equals the normalized vorticity
flux for a positively oriented planar disk. -/
theorem materialHolonomy_polar_stokes {v : EulerSpace3 → EulerSpace3}
    (hv : ContDiff ℝ 1 v) (Γ₀ t a : ℝ) (c N B : EulerSpace3) :
    materialHolonomy Γ₀ v (fun θ => c + a • polarDir N B θ) 0 (2 * Real.pi) =
      Γ₀⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..a,
        ⟪ThinTube.vorticity (rubanFiniteCoreTimeIndependentLift v) (t, c + r • polarDir N B θ),
          ThinTube.cross N B⟫_ℝ * r := by
  have hd (θ : ℝ) : HasDerivAt (fun x => c + a • polarDir N B x) (a • polarTan N B θ) θ :=
    ((hasDerivAt_polarDir N B θ).const_smul a).const_add c
  simp_rw [materialHolonomy, SST.circulationAlong, (hd _).deriv]
  rw [circulation_polar_eq_curl_flux hv t c N B a]
open scoped InnerProductSpace in
/-- Equal pointwise curls allow distinct material velocities and kinetic energy
densities. At such a point a common parametrized streamline cannot satisfy
both material velocity equations. -/
theorem materialVelocity_gradient_guard {v : Helicity.VectorField} {χ : Helicity.ScalarField}
    {q : Helicity.SpaceTime} (hv : ∀ i, ContDiffAt ℝ 2 (v i) q)
    (hχ : ContDiffAt ℝ 2 χ q) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : Helicity.fromCoordinates (fun i => Helicity.grad χ i q) ≠ 0)
    (hangle : 0 ≤ ⟪Helicity.fromCoordinates (fun i => v i q),
      Helicity.fromCoordinates (fun i => Helicity.grad χ i q)⟫_ℝ) :
    let V := Helicity.fromCoordinates (fun i => v i q)
    let G := Helicity.fromCoordinates (fun i => Helicity.grad χ i q)
    (∀ i, Helicity.curl (fun j => v j + Helicity.grad χ j) i q = Helicity.curl v i q) ∧
    (ρ / 2 * ‖V‖ ^ 2 < ρ / 2 * ‖V + G‖ ^ 2) ∧
    (∀ (path : ℝ → SST.EulerSpace3) (t : ℝ),
      HasDerivAt path V t → ¬ HasDerivAt path (V + G) t) := by
  dsimp only
  let V := Helicity.fromCoordinates (fun i => v i q)
  let G := Helicity.fromCoordinates (fun i => Helicity.grad χ i q)
  change _ ∧ (ρ / 2 * ‖V‖ ^ 2 < ρ / 2 * ‖V + G‖ ^ 2) ∧ _
  have h := SST.maxwell_magnetic_zero_box_flux_and_potentials
    (φ := fun _ => 0) (χ := χ) (A := v)
    (a := q.2.ofLp) (b := q.2.ofLp) (t := q.1) (q := q)
    le_rfl (fun x hx => by
      have heq : x = q.2.ofLp := le_antisymm hx.2 hx.1
      subst x
      exact hv) contDiffAt_const hv hχ
  refine ⟨h.2.2.2.1, ?_, ?_⟩
  · rw [norm_add_sq_real]
    have hn : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith
  · intro path t hV hVG
    have heq := hV.unique hVG
    apply hg
    exact add_left_cancel (heq.symm.trans (add_zero V).symm)

/-- Right Maurer–Cartan identity written in local derivative data.
The product-rule hypotheses come from differentiating O Q = 1, with Q = O⁻¹.
The common mixed derivative comes from commuting the two differentiations. -/
theorem rightMaurerCartan {R : Type*} [Ring R]
    (O Q Ox Oy Oxy Qx Qy : R) (hQO : Q * O = 1)
    (hx : Ox * Q + O * Qx = 0) (hy : Oy * Q + O * Qy = 0) :
    (Oxy * Q + Oy * Qx) - (Oxy * Q + Ox * Qy) -
      ((Ox * Q) * (Oy * Q) - (Oy * Q) * (Ox * Q)) = 0 := by
  have invDeriv (dO dQ : R) (hd : dO * Q + O * dQ = 0) : dQ = -(Q * dO * Q) := by
    calc
      dQ = (Q * O) * dQ := by simp [hQO]
      _ = Q * (O * dQ) := mul_assoc ..
      _ = -(Q * dO * Q) := by
        have hprod : O * dQ = -(dO * Q) := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hd)
        rw [hprod, mul_neg, mul_assoc]
  rw [invDeriv _ _ hx, invDeriv _ _ hy]
  noncomm_ring

/-- Dimensions in real tangent coordinates. A three-director rotation has
three coordinates per director and a common three-coordinate rotation.
For su(3) and su(2), tracelessness removes one real diagonal coordinate.
Each independent off-diagonal entry carries two real coordinates. -/
theorem director_gauge_dimension_guard :
    Module.finrank ℝ (Fin 2 → Fin 3 → ℝ) = 6 ∧
    Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ) ×
      (ℝ × (Fin 2 → ℝ)) × ℝ) = 12 ∧ (6 : ℕ) ≠ 12 := by
  norm_num [Module.finrank_prod, Module.finrank_pi_fintype]
end
end SST.GeometricPhase
