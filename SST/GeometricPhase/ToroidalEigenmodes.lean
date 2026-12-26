import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.RiemannZeta
import SST.FiniteCore.RubanIntrinsicTwist
import SST.FiniteCore.TorusPoloidalSymmetry
import SST.GeometricPhase.BerryHolonomy

/-! Framing holonomy and flat torus mode calculations (SST_T091). -/

open Filter MeasureTheory Set
open scoped Interval Topology ComplexConjugate

namespace SST.GeometricPhase

noncomputable section

/-- Rotation angle that takes a normal frame with connection A to a Bishop
frame, using the T047 convention that frame rotation adds the angle rate. -/
def bishopAngle (A : ℝ → ℝ) (a t : ℝ) : ℝ :=
  -(∫ s in a..t, A s)

theorem bishopAngle_parallel {A : ℝ → ℝ} (hA : Continuous A) (a t : ℝ) :
    HasDerivAt (bishopAngle A a) (-A t) t ∧
    A t + deriv (bishopAngle A a) t = 0 := by
  have h := (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable a t)
    hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).neg
  change HasDerivAt (bishopAngle A a) (-A t) t at h
  exact ⟨h, by rw [h.deriv, add_neg_cancel]⟩

/-- For an oriented loop, changing a periodic reference frame changes the
integrated connection by complete turns and preserves the Bishop holonomy. -/
theorem bishopHolonomy_frame_invariant {A χ χ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hχ : ∀ t ∈ Icc a b, HasDerivAt χ (χ' t) t)
    (hA : IntervalIntegrable A volume a b) (hχ' : IntervalIntegrable χ' volume a b)
    {k : ℤ} (hwind : χ b - χ a = (k : ℝ) * (2 * Real.pi)) :
    phaseFactor (bishopAngle (fun t => A t + χ' t) a b) =
      phaseFactor (bishopAngle A a b) := by
  simp only [bishopAngle, ← conj_phaseFactor]
  rw [berryHolonomy_gauge hab hχ hA hχ' hwind]

/-- Holonomy of the T054 candidate twist integral has unit phase in the thin
limit for integral toroidal winding q. -/
theorem torusNativeTwistHolonomy_tendsto {p : ℝ} (hp : 0 < p) (q : ℤ) :
    Tendsto (fun b => phaseFactor (-(2 * Real.pi) * SST.FiniteCore.torusNativeTwistIntegral p q b))
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  have hphase : Continuous phaseFactor := by unfold phaseFactor; fun_prop
  have h := hphase.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (SST.FiniteCore.torusNativeTwistIntegral_tendsto_thin
      (q := (q : ℝ)) hp) (a := -(2 * Real.pi)))
  have heq : phaseFactor (-(2 * Real.pi) * (-(q : ℝ))) = 1 := by
    rw [show -(2 * Real.pi) * (-(q : ℝ)) = 0 + (q : ℝ) * (2 * Real.pi) by ring,
      phaseFactor_add_turns]
    simp [phaseFactor]
  rwa [heq] at h

/-- Complete orthonormal Fourier basis for the flat two-torus in unit-period
coordinates, with normalized Haar measure. -/
abbrev torusFourierBasis := UnitAddTorus.mFourierBasis (d := Fin 2)

/-- An angular Fourier mode, also allowing a real longitudinal index for
quasiperiodic sections. -/
def torusMode (m n θ φ : ℝ) : ℂ := phaseFactor (m * θ + n * φ)

theorem torusFourier_lift (k : Fin 2 → ℤ) (θ φ : ℝ) :
    UnitAddTorus.mFourier k
      ![((θ / (2 * Real.pi) : ℝ) : UnitAddCircle), ((φ / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
      torusMode (k 0) (k 1) θ φ := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply, torusMode, phaseFactor,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, Complex.ofReal_one, div_one]
  rw [← Complex.exp_add]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  field_simp [hpi]

private theorem torusMode_deriv_left (m n θ φ : ℝ) :
    deriv (fun t => torusMode m n t φ) θ = (↑m * Complex.I) * torusMode m n θ φ := by
  have h := ((hasDerivAt_id θ).const_mul m).add_const (n * φ)
  simpa [torusMode] using (hasDerivAt_phaseFactor h).deriv

private theorem torusMode_deriv_right (m n θ φ : ℝ) :
    deriv (fun t => torusMode m n θ t) φ = (↑n * Complex.I) * torusMode m n θ φ := by
  have h := ((hasDerivAt_id φ).const_mul n).const_add (m * θ)
  simpa [torusMode] using (hasDerivAt_phaseFactor h).deriv

/-- The nonnegative Laplace–Beltrami operator in angular coordinates for the
flat product metric R² dθ² + a² dφ². -/
def torusPositiveLaplacian (R a : ℝ) (u : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -(deriv (fun s => deriv (fun t => u t φ) s) θ) / (R : ℂ) ^ 2 -
    (deriv (fun s => deriv (fun t => u θ t) s) φ) / (a : ℂ) ^ 2

theorem torusMode_eigenvalue (R a m n θ φ : ℝ) :
    torusPositiveLaplacian R a (torusMode m n) θ φ =
      (((m / R) ^ 2 + (n / a) ^ 2 : ℝ) : ℂ) * torusMode m n θ φ := by
  unfold torusPositiveLaplacian
  simp_rw [torusMode_deriv_left, torusMode_deriv_right, deriv_const_mul_field,
    torusMode_deriv_left, torusMode_deriv_right]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Restriction of a torus Fourier mode along the (p,q) winding. -/
theorem torusMode_winding (m n p q t : ℝ) :
    torusMode m n (p * t) (q * t) = phaseFactor ((m * p + n * q) * t) := by
  unfold torusMode
  congr 1
  ring

/-- The C_q generator acts on the m-th longitudinal mode by its cyclic character. -/
theorem torusMode_cyclic_character (m n θ φ : ℝ) (q : ℕ) :
    torusMode m n (θ + 2 * Real.pi / q) φ =
      phaseFactor (m * (2 * Real.pi / q)) * torusMode m n θ φ := by
  rw [torusMode, show m * (θ + 2 * Real.pi / q) + n * φ =
    m * (2 * Real.pi / q) + (m * θ + n * φ) by ring, phaseFactor_add]
  rfl

theorem torusMode_cyclic_character_periodic {q : ℕ} (hq : q ≠ 0) (m k : ℤ) :
    phaseFactor (((m : ℝ) + (q : ℝ) * (k : ℝ)) * (2 * Real.pi / q)) =
      phaseFactor ((m : ℝ) * (2 * Real.pi / q)) := by
  have h : ((m : ℝ) + (q : ℝ) * (k : ℝ)) * (2 * Real.pi / q) =
      (m : ℝ) * (2 * Real.pi / q) + (k : ℝ) * (2 * Real.pi) := by
    field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq]
  rw [h, phaseFactor_add_turns]

/-- Distinct longitudinal residues have distinct characters for the cyclic generator. -/
theorem torusMode_cyclic_character_eq_iff {q : ℕ} (hq : q ≠ 0) (m n : ℤ) :
    phaseFactor ((m : ℝ) * (2 * Real.pi / q)) = phaseFactor ((n : ℝ) * (2 * Real.pi / q)) ↔
      (q : ℤ) ∣ (m - n) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  constructor
  · intro heq
    unfold phaseFactor at heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hr : (m : ℝ) * (2 * Real.pi / q) =
        (n : ℝ) * (2 * Real.pi / q) + (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
    field_simp [hqR] at hr
    exact ⟨k, by exact_mod_cast (sub_eq_iff_eq_add'.mpr hr)⟩
  · rintro ⟨k, hk⟩
    have hcast : (m : ℝ) = (n : ℝ) + (q : ℝ) * (k : ℝ) := by
      exact_mod_cast (sub_eq_iff_eq_add'.mp hk)
    rw [hcast]
    exact torusMode_cyclic_character_periodic hq n k

/-- The twisted boundary condition and its shifted spectrum are verified
together for each integer mode and prescribed holonomy. -/
theorem torusMode_holonomy_shift (R a γ θ φ : ℝ) (m n : ℤ) :
    let k := (m : ℝ) + γ / (2 * Real.pi)
    torusMode k n (θ + 2 * Real.pi) φ = phaseFactor γ * torusMode k n θ φ ∧
      torusPositiveLaplacian R a (torusMode k n) θ φ =
        ((((k / R) ^ 2 + ((n : ℝ) / a) ^ 2 : ℝ) : ℂ)) * torusMode k n θ φ := by
  dsimp only
  refine ⟨?_, torusMode_eigenvalue ..⟩
  let k := (m : ℝ) + γ / (2 * Real.pi)
  change torusMode k n (θ + 2 * Real.pi) φ = _
  have h : k * (θ + 2 * Real.pi) + (n : ℝ) * φ =
      (γ + (m : ℝ) * (2 * Real.pi)) + (k * θ + (n : ℝ) * φ) := by
    unfold k
    field_simp [Real.pi_ne_zero]
    ring
  rw [torusMode, h, phaseFactor_add, phaseFactor_add_turns]
  rfl

/-- The n+1 mode with gap ω₀ and angular frequency spacing s = 2π cφ / L. -/
def carrierFrequency (s ω₀ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (ω₀ ^ 2 + (s * ((n : ℝ) + 1)) ^ 2)

private theorem carrierFrequency_lower (s ω₀ : ℝ) (n : ℕ) :
    s * ((n : ℝ) + 1) ≤ carrierFrequency s ω₀ n := by
  apply Real.le_sqrt_of_sq_le
  linarith [sq_nonneg ω₀]

private theorem carrierFrequency_zero {s : ℝ} (hs : 0 < s) (n : ℕ) :
    carrierFrequency s 0 n = s * ((n : ℝ) + 1) := by
  simp [carrierFrequency, Real.sqrt_sq (show 0 ≤ s * ((n : ℝ) + 1) by positivity)]

/-- At any fixed gap the high-mode frequency per longitudinal index tends to s. -/
theorem carrierFrequency_tendsto_spacing {s : ℝ} (hs : 0 < s) (ω₀ : ℝ) :
    Tendsto (fun n : ℕ => carrierFrequency s ω₀ n / ((n : ℝ) + 1)) atTop (𝓝 s) := by
  have hz : Tendsto (fun n : ℕ => ω₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul ω₀
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((hz.pow 2).add (tendsto_const_nhds (x := s ^ 2)))
  have hpoint (n : ℕ) :
      carrierFrequency s ω₀ n / ((n : ℝ) + 1) =
        Real.sqrt ((ω₀ / ((n : ℝ) + 1)) ^ 2 + s ^ 2) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ = Real.sqrt ((ω₀ ^ 2 + (s * ((n : ℝ) + 1)) ^ 2) / ((n : ℝ) + 1) ^ 2) := by
        rw [carrierFrequency, Real.sqrt_div (by positivity), Real.sqrt_sq hn.le]
      _ = _ := by
        congr 1
        field_simp [hn.ne']
  simp_rw [hpoint]
  simpa [Function.comp_def, Real.sqrt_sq hs.le] using hroot

/-- The exact zero-gap reference sum defines the leading ζ(3) factor. -/
theorem zetaThree_eq_series :
    (riemannZeta 3).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
  have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := 3) (by norm_num)
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num] at h
  simp only [Complex.cpow_natCast] at h
  change riemannZeta 3 = _ at h
  have hcast := Complex.ofReal_tsum (L := SummationFilter.unconditional ℕ) (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3)
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast] at hcast
  rw [h, ← hcast, Complex.ofReal_re]

/-- For positive spacing and a gap tending to zero, dominated convergence
gives the exact leading coefficient for the entire inverse-cubic sum. -/
theorem carrierCubicSum_tendsto_zetaThree {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ω₀ => ∑' n : ℕ, (carrierFrequency s ω₀ n)⁻¹ ^ 3)
      (𝓝 0) (𝓝 (s⁻¹ ^ 3 * (riemannZeta 3).re)) := by
  have hscale (n : ℕ) : (s * ((n : ℝ) + 1))⁻¹ ^ 3 =
      s⁻¹ ^ 3 * (1 / ((n : ℝ) + 1) ^ 3) := by
    simp only [mul_inv, mul_pow, one_div, inv_pow]
  have h₀ : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    (Real.summable_one_div_nat_pow (p := 3)).2 (by decide)
  have h₁ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) 1).2 h₀
  have hsum : Summable (fun n : ℕ => (s * ((n : ℝ) + 1))⁻¹ ^ 3) :=
    (h₁.mul_left (s⁻¹ ^ 3)).congr (fun n => (hscale n).symm)
  have hpoint (n : ℕ) : Tendsto (fun ω₀ : ℝ => (carrierFrequency s ω₀ n)⁻¹ ^ 3)
      (𝓝 0) (𝓝 ((s * ((n : ℝ) + 1))⁻¹ ^ 3)) := by
    have hfreq : Continuous (fun ω₀ => carrierFrequency s ω₀ n) := by
      unfold carrierFrequency
      fun_prop
    have hz : carrierFrequency s 0 n ≠ 0 := by
      rw [carrierFrequency_zero hs]
      positivity
    rw [← carrierFrequency_zero hs n]
    exact ((hfreq.continuousAt.inv₀ hz).pow 3).tendsto
  have hbound (ω₀ : ℝ) (n : ℕ) :
      ‖(carrierFrequency s ω₀ n)⁻¹ ^ 3‖ ≤ (s * ((n : ℝ) + 1))⁻¹ ^ 3 := by
    have hpos : 0 < s * ((n : ℝ) + 1) := by positivity
    have hfreq := carrierFrequency_lower s ω₀ n
    have hnonneg : 0 ≤ (carrierFrequency s ω₀ n)⁻¹ :=
      inv_nonneg.mpr (hpos.le.trans hfreq)
    rw [Real.norm_of_nonneg (pow_nonneg hnonneg _)]
    exact pow_le_pow_left₀ hnonneg (inv_anti₀ hpos hfreq) 3
  have hlim := tendsto_tsum_of_dominated_convergence hsum hpoint
    (Eventually.of_forall hbound)
  have hcoeff : (∑' n : ℕ, (s * ((n : ℝ) + 1))⁻¹ ^ 3) =
      s⁻¹ ^ 3 * (riemannZeta 3).re := by
    simp_rw [hscale]
    rw [tsum_mul_left, ← zetaThree_eq_series]
  rwa [hcoeff] at hlim

/-- E012's complex overlap of unit-normalized eigenvectors. -/
def modeOverlap {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℝ :=
  ‖spinorPairing u v‖

theorem modeOverlap_phase_invariant {ι : Type*} [Fintype ι] (u v : ι → ℂ) (α β : ℝ) :
    modeOverlap (fun i => phaseFactor α * u i) (fun i => phaseFactor β * v i) =
      modeOverlap u v := by
  have hp (i : ι) :
      conj (phaseFactor α * u i) * (phaseFactor β * v i) =
        (phaseFactor (-α) * phaseFactor β) * (conj (u i) * v i) := by
    rw [map_mul, conj_phaseFactor]
    ring
  simp only [modeOverlap, spinorPairing]
  simp_rw [hp, ← Finset.mul_sum, norm_mul]
  simp only [phaseFactor, Complex.norm_exp_ofReal_mul_I, one_mul]
open Matrix in
/-- Squared Frobenius overlap of subspace frames, as used for E012 mode groups. -/
def modeSubspaceOverlap {ι k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (X Y : Matrix ι k ℂ) : ℂ := trace ((Xᴴ * Y) * (Xᴴ * Y)ᴴ)

open Matrix in
theorem modeSubspaceOverlap_unitary {ι k : Type*}
    [Fintype ι] [Fintype k] [DecidableEq k]
    (X Y : Matrix ι k ℂ) (U V : Matrix k k ℂ)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    modeSubspaceOverlap (X * U) (Y * V) = modeSubspaceOverlap X Y := by
  let A := Xᴴ * Y
  have h : (X * U)ᴴ * (Y * V) = Uᴴ * A * V := by
    rw [Matrix.conjTranspose_mul]
    simp [A, Matrix.mul_assoc]
  unfold modeSubspaceOverlap
  rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hv : V * (Vᴴ * (Aᴴ * U)) = Aᴴ * U := by
    rw [← Matrix.mul_assoc, hV, one_mul]
  simp only [Matrix.mul_assoc, hv]
  rw [← Matrix.mul_assoc A Aᴴ U, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hU, one_mul]
  simp only [A, Matrix.mul_assoc]

end
end SST.GeometricPhase
